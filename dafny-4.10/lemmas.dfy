// Copyright: Wieger Wesselink 2023 - 2026
//
// Distributed under the Boost Software License, Version 1.0.
// (See accompanying file LICENSE_1_0.txt or copy at
// http://www.boost.org/LICENSE_1_0.txt)

include "definitions.dfy"

abstract module Lemmas
{
  import opened Definitions

  // Proves that slicing children up to i+1 equals slice up to i plus the i-th child
  lemma ChildrenAppendLemma(u: Node, i: nat)
    requires 0 <= i < |u.children|
    ensures u.children[..i+1] == u.children[..i] + [u.children[i]]
  {
  }

  // Proves that slicing all children equals the original children sequence
  lemma ChildrenFinalLemma(u: Node)
    ensures u.children[..|u.children|] == u.children
  {
  }

  // Proves that partial minimax result over all children equals full minimax result
  lemma PartialMinimaxABLemma(value: bounded_int, u: Node, i: nat, alpha: bounded_int, beta: bounded_int)
    requires i == |u.children| > 0
    requires is_partial_minimax_ab_result(value, u, i, alpha, beta)
    ensures is_minimax_ab_result(value, u, alpha, beta)
  {
  }

  // Proves that partial minimax over all children equals full minimax
  lemma PartialMinimaxLemma(u: Node)
    requires |u.children| > 0
    ensures partial_minimax(u, |u.children|) == minimax(u)
  {
    assert u.children[..|u.children|] == u.children;
  }

  // The children of a turn-based node have the opposite color and are
  // turn-based themselves
  lemma TurnBasedChildLemma(u: Node, i: nat)
    requires turn_based(u)
    requires 0 <= i < |u.children|
    ensures color(u.children[i]) == -color(u)
    ensures turn_based(u.children[i])
  {
    assert u.children[i] in u.children;
  }

  // Truncating a turn-based tree yields a turn-based tree
  lemma TurnBasedTruncateLemma(u: Node, depth: nat)
    requires turn_based(u)
    ensures turn_based(truncate_at_depth(u, depth))
  {
    var u' := truncate_at_depth(u, depth);
    if depth > 0
    {
      forall w' | w' in u'.children ensures color(w') == -color(u') && turn_based(w')
      {
        var j :| 0 <= j < |u'.children| && u'.children[j] == w';
        TurnBasedChildLemma(u, j);
        TurnBasedTruncateLemma(u.children[j], depth - 1);
      }
    }
  }

  // Proves that partial negamax over all children equals full negamax
  lemma PartialNegamaxLemma(u: Node)
    requires turn_based(u)
    requires |u.children| > 0
    ensures partial_negamax(u, |u.children|) == negamax(u)
  {
    reveal partial_negamax();
    assert u.children[..|u.children|] == u.children;
    NegamaxChildrenLemma(u);
    assert negamax(u) == -minimum(apply_negamax(u.children));
  }

  // Proves equivalence between minimax and negated negamax for Black nodes
  lemma MinimaxNegamaxLemma(v: seq<Node>)
      requires forall i | 0 <= i < |v| :: color(v[i]) == -1
      ensures apply_minimax(v) == negated(apply_negamax(v))
  {
    forall i | 0 <= i < |v| ensures apply_minimax(v)[i] == negated(apply_negamax(v))[i]
    {
      calc
      {
        negated(apply_negamax(v))[i];
        ==
        -apply_negamax(v)[i];
        ==
        -negamax(v[i]);
        ==
        minimax(v[i]);
        ==
        apply_minimax(v)[i];
      }
    }
  }

  // Proves equivalence between two alpha-beta result definitions
  lemma IsABResultLemma(value: bounded_int, x: bounded_int, alpha: bounded_int, beta: bounded_int)
    requires alpha < beta
    ensures is_ab_result(value, x, alpha, beta) <==> is_ab_result'(value, x, alpha, beta)
  {
  }  

  // Proves equivalence between two negamax definitions in turn-based games
  lemma NegamaxDefinitionsLemma(u: Node)
    requires turn_based(u)
    ensures negamax(u) == negamax'(u)
  {
    if |u.children| > 0
    {
      NegamaxChildrenLemma(u);
    }
  }

  // The maximum of the negated values is minus the minimum
  lemma MaximumNegatedLemma(a: seq<int>)
    requires |a| > 0
    ensures maximum(negated(a)) == -minimum(a)
  {
    var m := minimum(a);
    var i :| 0 <= i < |a| && a[i] == m;
    assert negated(a)[i] == -m;
    var j :| 0 <= j < |a| && negated(a)[j] == maximum(negated(a));
    assert a[j] >= m;
  }

  // Proves negamax equals negative minimum of children's negamax values
  lemma NegamaxChildrenLemma(u: Node)
    requires turn_based(u)
    requires |u.children| > 0
    ensures negamax(u) == -minimum(apply_negamax(u.children))
  {
    var v := u.children;
    forall i | 0 <= i < |v|
      ensures color(v[i]) == -color(u)
    {
      TurnBasedChildLemma(u, i);
    }
    if u.color == Black
    {
      assert apply_minimax(v) == apply_negamax(v);
      assert negamax(u) == -minimum(apply_minimax(v));
    }
    else
    {
      MinimaxNegamaxLemma(v);
      assert apply_minimax(v) == negated(apply_negamax(v));
      MaximumNegatedLemma(apply_negamax(v));
      assert negamax(u) == maximum(apply_minimax(v));
    }
  }

  // partial_negamax(u, i) never exceeds negamax(u): it is the maximum of
  // -negamax over a prefix of the children.
  lemma PartialNegamaxUpperBoundLemma(u: Node, i: nat)
    requires turn_based(u)
    requires 0 <= i <= |u.children|
    ensures partial_negamax(u, i) <= negamax(u)
  {
    reveal partial_negamax();
    if i > 0
    {
      ghost var a := apply_negamax(u.children[..i]);
      ghost var k :| 0 <= k < |a| && a[k] == minimum'(a);
      assert a[k] == negamax(u.children[k]);
      NegamaxChildrenLemma(u);
      assert apply_negamax(u.children)[k] == negamax(u.children[k]);
    }
  }

  lemma ApplyNegamaxLemma(v: seq<Node>, i: nat)
    requires 0 <= i < |v|
    ensures apply_negamax(v[..i+1]) == apply_negamax(v[..i]) + [negamax(v[i])]
  {}

  lemma NegamaxMinMaxLemma(u: Node, i: nat)
    requires 0 <= i < |u.children|
    requires partial_negamax(u, i) == -minimum'(apply_negamax(u.children[..i]))
    ensures partial_negamax(u, i + 1) == max(partial_negamax(u, i), -negamax(u.children[i]))
  {
    reveal partial_negamax();
    ApplyNegamaxLemma(u.children, i);
    var v := u.children[i];
    calc
    {
      partial_negamax(u, i+1);
      ==
      -minimum'(apply_negamax(u.children[..i+1]));
      ==
      -minimum'(apply_negamax(u.children[..i]) + [negamax(u.children[i])]);
      ==
      -minimum'(apply_negamax(u.children[..i]) + [negamax(v)]);
      ==
      -min(minimum'(apply_negamax(u.children[..i])), negamax(v));
      ==
      max(partial_negamax(u, i), -negamax(v));
    }
  }

  lemma ApplyMinimaxLemma(v: seq<Node>, i: nat)
    requires 0 <= i < |v|
    ensures apply_minimax(v[..i+1]) == apply_minimax(v[..i]) + [minimax(v[i])]
  {}

  lemma MinimaxMinMaxLemma(u: Node, i: nat)
    requires 0 <= i < |u.children|
    ensures u.color == Black ==> partial_minimax(u, i + 1) == min(partial_minimax(u, i), minimax(u.children[i]))
    ensures u.color == White ==> partial_minimax(u, i + 1) == max(partial_minimax(u, i), minimax(u.children[i]))
  {
    ApplyMinimaxLemma(u.children, i);
    var v := u.children[i];
    if u.color == Black {
      calc {
        partial_minimax(u, i+1);
        ==
        minimum'(apply_minimax(u.children[..i+1]));
        ==
        minimum'(apply_minimax(u.children[..i]) + [minimax(v)]);
        ==
        min(minimum'(apply_minimax(u.children[..i])), minimax(v));
        ==
        min(partial_minimax(u, i), minimax(v));
      }
    } else {
      calc {
        partial_minimax(u, i+1);
        ==
        maximum'(apply_minimax(u.children[..i+1]));
        ==
        maximum'(apply_minimax(u.children[..i]) + [minimax(v)]);
        ==
        max(maximum'(apply_minimax(u.children[..i])), minimax(v));
        ==
        max(partial_minimax(u, i), minimax(v));
      }
    }
  }

  // Proves properties of depth truncation: preserves child count and recursive structure
  lemma TruncateLemma(u: Node, i: nat, depth: nat)
    requires 0 <= i < |u.children|
    requires depth > 0
    ensures |truncate_at_depth(u, depth).children| == |u.children|
    ensures truncate_at_depth(u, depth).children[i] == truncate_at_depth(u.children[i], depth - 1)
  { 
  }

  // Proves that partial minimax alpha-beta result over all children equals full result
  lemma PartialMinimaxAlphaBetaLemma(value: bounded_int, u: Node, i: nat, alpha: bounded_int, beta: bounded_int)
    requires i == |u.children| > 0
    requires is_partial_minimax_ab_result(value, u, i, alpha, beta)
    ensures is_minimax_ab_result(value, u, alpha, beta)
  {
    reveal is_minimax_ab_result();
    PartialMinimaxLemma(u);
  }

  // Proves that partial negamax alpha-beta result over all children equals full result
  lemma PartialNegamaxAlphaBetaLemma(value: bounded_int, u: Node, i: nat, alpha: bounded_int, beta: bounded_int)
    requires turn_based(u)
    requires i == |u.children| > 0
    requires is_partial_negamax_ab_result(value, u, i, alpha, beta)
    ensures is_negamax_ab_result(value, u, alpha, beta)
  {
    reveal is_negamax_ab_result();
    PartialNegamaxLemma(u);
  }

  // Proves the alpha-beta result for a leaf node (negamax base case)
  lemma NoChildrenReturnLemma(u: Node, alpha0: bounded_int, beta0: bounded_int)
    requires |u.children| == 0
    ensures is_negamax_ab_result(color(u) * u.eval, u, alpha0, beta0)
  {
    reveal is_negamax_ab_result();
  }

  // Proves that every node is a subtree of itself (reflexivity)
  lemma SubtreeReflexivityLemma(u: Node)
    ensures is_partial_subtree(u, u)
  {
    var u_ := u.children;
    var index := iota(|u_|);
    assert is_subtree_index(index, u, u);
  }  

  // Helper lemma for subtree transitivity: proves index composition preserves subtree mapping
  // This lemma makes the proof much faster
  lemma SubtreeTransitivityHelperLemma(index1: seq<nat>, index2: seq<nat>, u: Node, v: Node, w: Node)
    requires is_subtree_index(index1, u, v)
    requires is_subtree_index(index2, v, w)
    ensures forall i | 0 <= i < |index1| :: 0 <= index1[i] < |index2|
    ensures is_subtree_index(compose_indices(index1, index2), u, w)
  {   
  }

  // Proves transitivity of subtree relation: if u is subtree of v and v is subtree of w, then u is subtree of w
  lemma SubtreeTransitivityLemma(u: Node, v: Node, w: Node)
    requires is_partial_subtree(u, v)
    requires is_partial_subtree(v, w)
    ensures is_partial_subtree(u, w)
  {
    var u_ := u.children;
    var v_ := v.children;
    var w_ := w.children;

    var index1: seq<nat> :|
      is_subtree_index(index1, u, v) && forall i | 0 <= i < |u_| :: is_partial_subtree(u_[i], v_[index1[i]]);

    var index2: seq<nat> :|
      is_subtree_index(index2, v, w) && forall i | 0 <= i < |v_| :: is_partial_subtree(v_[i], w_[index2[i]]);

    SubtreeTransitivityHelperLemma(index1, index2, u, v, w);
    var index3: seq<nat> := compose_indices(index1, index2);

    assert is_subtree_index(index3, u, w);
    assert forall i | 0 <= i < |u_| :: is_partial_subtree(u_[i], w_[index3[i]]);
  }

} // Lemmas
