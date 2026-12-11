// Copyright: Wieger Wesselink 2023 - 2026
//
// Distributed under the Boost Software License, Version 1.0.
// (See accompanying file LICENSE_1_0.txt or copy at
// http://www.boost.org/LICENSE_1_0.txt)

// Core definitions for minimax and negamax game tree algorithms
// Defines game tree nodes, evaluation functions, and alpha-beta pruning predicates
abstract module Definitions
{
  type pos = n: int | n > 0 witness 1
  const UNSPECIFIED_POSITIVE_NUMBER: pos
  const INFINITY: int := UNSPECIFIED_POSITIVE_NUMBER
  type bounded_int = x: int | -INFINITY <= x <= INFINITY

  datatype Color = White | Black  // Player colors in turn-based games
  datatype Node = Node_(eval: bounded_int, color: Color, children: seq<Node>)  // Game tree node

  // Transposition table entries for memoization
  datatype Flag = Lowerbound | Upperbound | Exact
  datatype TableEntry = TableEntry_(depth: nat, value: bounded_int, flag: Flag)
  type TranspositionTable = map<Node, TableEntry>

  // Replaces the i-th child with v
  function replace_child(u: Node, i: nat, v: Node): Node
    requires 0 <= i < |u.children|
  {
    Node_(u.eval, u.color, u.children[i := v])
  }  

  // Truncates game tree at specified depth, removing all nodes beyond that depth
  function truncate_at_depth(u: Node, depth: nat): Node
    ensures depth > 0 ==> |u.children| == |truncate_at_depth(u, depth).children|
  {
    var children := if depth == 0 then [] else truncate_at_depth_list(u.children, depth - 1);
    Node_(u.eval, u.color, children)
  }

  // Applies depth truncation to a sequence of nodes
  function truncate_at_depth_list(v: seq<Node>, depth: nat): seq<Node>
    ensures |truncate_at_depth_list(v, depth)| == |v|
    ensures forall i | 0 <= i < |v| :: truncate_at_depth_list(v, depth)[i] == truncate_at_depth(v[i], depth)
  {
    if |v| == 0 then []
    else truncate_at_depth_list(v[..|v|-1], depth) + [truncate_at_depth(v[|v|-1], depth)]
  }

  // Predicate ensuring alternating player colors in the game tree rooted
  // at u (turn-based games): every child has the opposite color of its
  // parent, recursively. (A global version quantifying over all Node
  // values is false: Node_(0, White, [Node_(0, White, [])]) violates it.)
  ghost predicate turn_based(u: Node)
  {
    forall v | v in u.children :: color(v) == -color(u) && turn_based(v)
  }

  // Converts node color to numeric representation: White=1, Black=-1
  function color(u: Node): int
  {
    if u.color == Color.White then 1 else -1
  }

  // Returns the minimum of two integers
  function min(x: int, y: int): int
  {
    if x < y then x else y
  }

  // Returns the maximum of two integers
  function max(x: int, y: int): int
  {
    if x > y then x else y
  }

  // Returns the minimum value in a non-empty sequence
  function minimum(a: seq<int>): int
    requires |a| > 0
    ensures forall i | 0 <= i < |a| :: a[i] >= minimum(a)
    ensures exists i | 0 <= i < |a| :: a[i] == minimum(a)
  {
    if |a| == 1
    then a[0]
    else
      var m := minimum(a[..|a|-1]);
      if a[|a|-1] > m then m else a[|a|-1]
  }

  // Returns the maximum value in a non-empty sequence
  function maximum(a: seq<int>): int
    requires |a| > 0
    ensures forall i | 0 <= i < |a| :: a[i] <= maximum(a)
    ensures exists i | 0 <= i < |a| :: a[i] == maximum(a)
  {
    if |a| == 1
    then a[0]
    else
      var m := maximum(a[..|a|-1]);
      if a[|a|-1] < m then m else a[|a|-1]
  }

  // Returns minimum of bounded sequence, or INFINITY if empty
  ghost function minimum'(a: seq<bounded_int>): bounded_int
    ensures forall i | 0 <= i < |a| :: a[i] >= minimum'(a)
    ensures |a| > 0 ==> exists i | 0 <= i < |a| :: a[i] == minimum'(a)
    ensures |a| == 0 ==> INFINITY == minimum'(a)
  {
    if |a| == 0
    then INFINITY
    else minimum(a)
  }

  // Returns maximum of bounded sequence, or -INFINITY if empty
  ghost function maximum'(a: seq<bounded_int>): bounded_int
    ensures forall i | 0 <= i < |a| :: a[i] <= maximum'(a)
    ensures |a| > 0 ==> exists i | 0 <= i < |a| :: a[i] == maximum'(a)
    ensures |a| == 0 ==> -INFINITY == maximum'(a)
  {
    if |a| == 0
    then -INFINITY
    else maximum(a)
  }

  // Classic minimax evaluation: minimizing for Black, maximizing for White
  function minimax(u: Node): bounded_int
  {
    if |u.children| == 0
    then u.eval
    else
      if u.color == Black then
        minimum(apply_minimax(u.children))
      else      
        maximum(apply_minimax(u.children))
  }

  // Alternative negamax definition using color multiplication
  function negamax'(u: Node): bounded_int
  {
    if |u.children| == 0
    then color(u) * u.eval
    else
      -minimum(apply_negamax(u.children))
  }

  // Negamax evaluation: simplified minimax using color sign flipping
  // We use this alternative definition of negamax, since it makes the
  // proofs easier
  function negamax(u: Node): bounded_int
  {
    color(u) * minimax(u)
  }

  // Applies minimax evaluation to each node in a sequence
  function apply_minimax(v: seq<Node>): seq<bounded_int>
    ensures |apply_minimax(v)| == |v|
    ensures forall i | 0 <= i < |v| :: apply_minimax(v)[i] == minimax(v[i])
  {
    if |v| == 0 then []
    else apply_minimax(v[..|v|-1]) + [minimax(v[|v|-1])]
  }

  // Applies negamax evaluation to each node in a sequence
  function apply_negamax(v: seq<Node>): seq<bounded_int>
    ensures |apply_negamax(v)| == |v|
    ensures forall i | 0 <= i < |v| :: apply_negamax(v)[i] == negamax(v[i])
  {
    if |v| == 0 then []
    else apply_negamax(v[..|v|-1]) + [negamax(v[|v|-1])]
  }

  // Returns sequence with all elements negated
  function negated(a: seq<int>): seq<int>
    ensures |negated(a)| == |a|
    ensures forall i | 0 <= i < |a| :: negated(a)[i] == -a[i]
  {
    if |a| == 0 then []
    else [-a[0]] + negated(a[1..])
  }

  // Predicate defining valid alpha-beta result: x approximates exact value e within bounds
  // `e` is an exact minimax or negamax value
  // `x` is an approximation
  ghost predicate is_ab_result(x: bounded_int, e: bounded_int, alpha: bounded_int, beta: bounded_int)
  {
    e <= x <= alpha || alpha < e == x < beta || beta <= x <= e
  }

  // Alternative formulation of alpha-beta result predicate used in literature
  ghost predicate is_ab_result'(x: bounded_int, e: bounded_int, alpha: bounded_int, beta: bounded_int)
  {
    (x <= alpha ==> e <= x) &&
    ((alpha < x < beta) ==> x == e) &&
    (x >= beta ==> e >= x)
  }

  // Predicate for valid minimax alpha-beta result
  ghost predicate is_minimax_ab_result(value: bounded_int, u: Node, alpha: bounded_int, beta: bounded_int)
  {
    is_ab_result(value, minimax(u), alpha, beta)
  }

  // Predicate for valid negamax alpha-beta result
  opaque ghost predicate is_negamax_ab_result(value: bounded_int, u: Node, alpha: bounded_int, beta: bounded_int)
  {
    is_ab_result(value, negamax(u), alpha, beta)
  }

  // Computes minimax value considering only first i children
  ghost function partial_minimax(u: Node, i: nat): bounded_int
    requires 0 <= i <= |u.children|
  {
    if u.color == Black then
      minimum'(apply_minimax(u.children[..i]))
    else
      maximum'(apply_minimax(u.children[..i]))
  }

  // Predicate for valid partial minimax alpha-beta result
  ghost predicate is_partial_minimax_ab_result(value: bounded_int, u: Node, i: nat, alpha: bounded_int, beta: bounded_int)
    requires 0 <= i <= |u.children|
  {
    is_ab_result(value, partial_minimax(u, i), alpha, beta)
  }

  // Computes negamax value considering only first i children
  opaque ghost function partial_negamax(u: Node, i: nat): bounded_int
    requires 0 <= i <= |u.children|
  {
    -minimum'(apply_negamax(u.children[..i]))
  }

  // Proves equivalence between partial negamax and maximum of negated values
  lemma PartialNegamaxEquivalenceLemma(u: Node, i: nat)
    requires 0 <= i <= |u.children|
    ensures partial_negamax(u, i) == maximum'(negated(apply_negamax(u.children[..i])))
  {
    reveal partial_negamax();
  }

  // Predicate for valid partial negamax alpha-beta result
  ghost predicate is_partial_negamax_ab_result(value: bounded_int, u: Node, i: nat, alpha: bounded_int, beta: bounded_int)
    requires 0 <= i <= |u.children|
  {
    is_ab_result(value, partial_negamax(u, i), alpha, beta)
  }

  // Composes two index sequences for subtree mapping transitivity
  ghost function compose_indices(index1: seq<nat>, index2: seq<nat>): seq<nat>
    requires forall i | 0 <= i < |index1| :: 0 <= index1[i] < |index2|
    ensures |compose_indices(index1, index2)| == |index1|
    ensures forall i | 0 <= i < |index1| :: compose_indices(index1, index2)[i] == index2[index1[i]]
  {
    if index1 == [] then []
    else [index2[index1[0]]] + compose_indices(index1[1..], index2)
  }

  // Returns sequence [0, 1, ..., n - 1] for identity index mapping
  ghost function iota(n: nat): seq<nat>
    ensures |iota(n)| == n
    ensures forall i | 0 <= i < |iota(n)| :: iota(n)[i] == i
  {
    if n == 0 then []
    else iota(n - 1) + [n - 1]
  }

  // Predicate defining valid index mapping for subtree relationships
  // Maps the children of u to the children of v. The mapping is
  // injective and order preserving.
  //
  // N.B. Moving this into a separate predicate is essential for the verification.
  ghost predicate is_subtree_index(index: seq<nat>, u: Node, v: Node)
  {
    (|index| == |u.children|) && 
    (forall i | 0 <= i < |index| :: 0 <= index[i] < |v.children|) &&
    (forall i, j | 0 <= i < j < |index| :: index[i] < index[j])
  }

  // Predicate defining when node u is a partial subtree of node v
  // u is a subtree of v
  ghost predicate is_partial_subtree(u: Node, v: Node)
    decreases u, v
  {
    u.eval == v.eval &&
    u.color == v.color &&

    // Map the children of u to the children of v
    exists index: seq<nat> ::
      is_subtree_index(index, u, v) &&
      forall i | 0 <= i < |u.children| :: is_partial_subtree(u.children[i], v.children[index[i]])
  }

} // module Definitions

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

// Minimax with alpha-beta pruning for efficient game tree search
// https://en.wikipedia.org/wiki/Negamax

// Based on Knuth 1975 (fail-hard)
abstract module MinimaxKnuth1975Module
{
  import opened Definitions
  import opened Lemmas

  class MinimaxKnuth1975Algorithm
  {
    // Minimax with alpha-beta pruning: prunes branches that cannot affect result
    method Minimax(u: Node, alpha: bounded_int, beta: bounded_int) returns (result: bounded_int)
      requires alpha < beta
      ensures is_minimax_ab_result(result, u, alpha, beta)
    {
      if |u.children| == 0
      {
        return u.eval;
      }
      else if u.color == Black
      {
        var value: bounded_int := beta;

        for i := 0 to |u.children|
          invariant 0 <= i <= |u.children|
          invariant value <= beta
          invariant is_partial_minimax_ab_result(value, u, i, alpha, beta)
          invariant i == |u.children| ==> is_minimax_ab_result(value, u, alpha, beta)
        {
          ghost var old_value := value;

          var v := u.children[i];
          var minimax_v := Minimax(v, alpha, beta);

          value := min(value, minimax_v);
          if value <= alpha
          {
            LoopBreakLemma(u, v, i, alpha, beta, old_value, value, minimax_v);
            break;
          }
          LoopMaintenanceLemma(u, v, i, alpha, beta, old_value, value, minimax_v);
        }

        return value;
      }
      else // if u.color == White
      {
        var value: bounded_int := alpha;

        for i := 0 to |u.children|
          invariant 0 <= i <= |u.children|
          invariant alpha <= value
          invariant is_partial_minimax_ab_result(value, u, i, alpha, beta)
          invariant i == |u.children| ==> is_minimax_ab_result(value, u, alpha, beta)
        {
          ghost var old_value := value;

          var v := u.children[i];
          var minimax_v := Minimax(v, alpha, beta);

          value := max(value, minimax_v);
          if value >= beta
          {
            LoopBreakLemma(u, v, i, alpha, beta, old_value, value, minimax_v);
            break;
          }
          LoopMaintenanceLemma(u, v, i, alpha, beta, old_value, value, minimax_v);
        }

        return value;
      }
    }
  }

  // Proves correctness when alpha-beta pruning triggers early loop termination
  lemma LoopBreakLemma(u: Node, v: Node, i: nat, alpha: bounded_int, beta: bounded_int, old_value: bounded_int, value: bounded_int, minimax_v: bounded_int)
    requires 0 <= i < |u.children|
    requires v == u.children[i]
    requires u.color == Black ==> value == min(old_value, minimax_v)
    requires u.color == White ==> value == max(old_value, minimax_v)
    requires u.color == Black ==> value <= alpha
    requires u.color == White ==> value >= beta
    requires is_partial_minimax_ab_result(old_value, u, i, alpha, beta)
    requires is_minimax_ab_result(minimax_v, v, alpha, beta)
    ensures is_minimax_ab_result(value, u, alpha, beta)
  {
    ChildrenAppendLemma(u, i);
  }

  // Proves loop invariant maintenance for minimax alpha-beta algorithm
  lemma LoopMaintenanceLemma(u: Node, v: Node, i: nat, alpha: bounded_int, beta: bounded_int, old_value: bounded_int, value: bounded_int, minimax_v: bounded_int)
    requires 0 <= i < |u.children|
    requires v == u.children[i]
    requires u.color == Black ==> value == min(old_value, minimax_v)
    requires u.color == White ==> value == max(old_value, minimax_v)
    requires u.color == Black ==> value > alpha
    requires u.color == White ==> value < beta
    requires is_partial_minimax_ab_result(old_value, u, i, alpha, beta)
    requires is_minimax_ab_result(minimax_v, v, alpha, beta)
    ensures is_partial_minimax_ab_result(value, u, i + 1, alpha, beta)
    ensures i == |u.children| - 1 ==> is_minimax_ab_result(value, u, alpha, beta)
  {
    ChildrenAppendLemma(u, i);
    if i == |u.children| - 1
    {
      assert |u.children| > 0;
    }
  }

} // MinimaxKnuth1975Module

// Based on Fishburn 1983 (fail-soft)
abstract module MinimaxFishburn1983Module
{
  import opened Definitions
  import opened Lemmas

  class MinimaxFishburn1983Algorithm
  {
    // Minimax with fail-soft alpha-beta pruning: returns exact values outside window
    method Minimax(u: Node, alpha: bounded_int, beta: bounded_int) returns (result: bounded_int)
      requires alpha < beta
      ensures is_minimax_ab_result(result, u, alpha, beta)
    {
      if |u.children| == 0
      {
        return u.eval;
      }
      else if u.color == Black
      {
        var value: bounded_int := INFINITY;

        for i := 0 to |u.children|
          invariant 0 <= i <= |u.children|
          invariant alpha < value
          invariant is_partial_minimax_ab_result(value, u, i, alpha, beta)
        {
          ghost var old_value := value;

          var v := u.children[i];
          var minimax_v := Minimax(v, alpha, min(value, beta));
          value := min(value, minimax_v);

          if value <= alpha
          {
            LoopBreakLemma(u, v, i, alpha, beta, old_value, value, minimax_v);
            break;
          }
          LoopMaintenanceLemma(u, v, i, alpha, beta, old_value, value, minimax_v);
        }

        return value;
      }
      else // if u.color == White
      {
        var value: bounded_int := alpha;

        for i := 0 to |u.children|
          invariant 0 <= i <= |u.children|
          invariant value < beta
          invariant is_partial_minimax_ab_result(value, u, i, alpha, beta)
        {
          ghost var old_value := value;

          var v := u.children[i];
          var minimax_v := Minimax(v, max(value, alpha), beta);
          value := max(value, minimax_v);

          if value >= beta
          {
            LoopBreakLemma(u, v, i, alpha, beta, old_value, value, minimax_v);
            break;
          }
          LoopMaintenanceLemma(u, v, i, alpha, beta, old_value, value, minimax_v);
        }

        return value;
      }
    }
  }

  // Proves correctness when fail-soft alpha-beta pruning triggers early termination
  lemma LoopBreakLemma(u: Node, v: Node, i: nat, alpha: bounded_int, beta: bounded_int, old_value: bounded_int, value: bounded_int, minimax_v: bounded_int)
    requires alpha < beta
    requires 0 <= i < |u.children|
    requires v == u.children[i]
    requires u.color == Black ==> value <= alpha
    requires u.color == Black ==> value == min(old_value, minimax_v)
    requires u.color == Black ==> is_minimax_ab_result(minimax_v, v, alpha, min(old_value, beta))
    requires u.color == White ==> value >= beta
    requires u.color == White ==> value == max(old_value, minimax_v)
    requires u.color == White ==> is_minimax_ab_result(minimax_v, v, max(old_value, alpha), beta)
    requires is_partial_minimax_ab_result(old_value, u, i, alpha, beta)
    ensures is_minimax_ab_result(value, u, alpha, beta)
  {
    ChildrenAppendLemma(u, i);
    PartialMinimaxLemma(u);
  }

  // Proves loop invariant maintenance for fail-soft minimax alpha-beta algorithm
  lemma LoopMaintenanceLemma(u: Node, v: Node, i: nat, alpha: bounded_int, beta: bounded_int, old_value: bounded_int, value: bounded_int, minimax_v: bounded_int)
    requires 0 <= i < |u.children|
    requires v == u.children[i]
    requires u.color == Black ==> value > alpha
    requires u.color == Black ==> value == min(old_value, minimax_v)
    requires u.color == Black ==> is_minimax_ab_result(minimax_v, v, alpha, min(old_value, beta))
    requires u.color == White ==> value < beta
    requires u.color == White ==> value == max(old_value, minimax_v)
    requires u.color == White ==> is_minimax_ab_result(minimax_v, v, max(old_value, alpha), beta)
    requires is_partial_minimax_ab_result(old_value, u, i, alpha, beta)
    ensures is_partial_minimax_ab_result(value, u, i + 1, alpha, beta)
    ensures i == |u.children| - 1 ==> is_minimax_ab_result(value, u, alpha, beta)
  {
    ChildrenAppendLemma(u, i);
    if i == |u.children| - 1
    {
      assert |u.children| > 0;
    }
  }

} // MinimaxFishburn1983Module

// Based on Wikipedia 2025
abstract module MinimaxWikipedia2025Module
{
  import opened Definitions
  import opened Lemmas

  class MinimaxWikipedia2025Algorithm
  {
    // Minimax with enhanced fail-soft alpha-beta pruning: dynamically adjusts window bounds
    method Minimax(u: Node, alpha0: bounded_int, beta0: bounded_int) returns (result: bounded_int)
      requires alpha0 < beta0
      ensures is_minimax_ab_result(result, u, alpha0, beta0)
    {
      var alpha := alpha0;
      var beta := beta0;

      if |u.children| == 0
      {
        return u.eval;
      }
      else if u.color == Black
      {
        var value: bounded_int := INFINITY;

        for i := 0 to |u.children|
          invariant 0 <= i <= |u.children|
          invariant alpha0 == alpha < beta <= beta0
          invariant value >= beta0 ==> beta == beta0
          invariant alpha0 < value < beta0 ==> value == beta
          invariant is_partial_minimax_ab_result(value, u, i, alpha0, beta0)
        {
          ghost var old_value := value;
          ghost var old_beta := beta;

          var v := u.children[i];
          var minimax_v := Minimax(v, alpha, beta);
          value := min(value, minimax_v);
          beta := min(beta, value);

          if alpha >= beta
          {
            LoopBreakLemma(u, v, i, alpha, beta, alpha0, beta0, 0, old_beta, value, old_value, minimax_v);
            break;
          }
          LoopMaintenanceLemma(u, v, i, alpha, beta, alpha0, beta0, 0, old_beta, value, old_value, minimax_v);
        }

        return value;
      }
      else // if u.color == White
      {
        ghost var old_alpha := alpha;

        var value: bounded_int := alpha;

        for i := 0 to |u.children|
          invariant 0 <= i <= |u.children|
          invariant alpha0 <= alpha < beta == beta0
          invariant value <= alpha0 ==> alpha == alpha0
          invariant alpha0 < value < beta0 ==> value == alpha
          invariant is_partial_minimax_ab_result(value, u, i, alpha0, beta0)
        {
          ghost var old_value := value;
          ghost var old_alpha := alpha;

          var v := u.children[i];
          var minimax_v := Minimax(v, alpha, beta);
          value := max(value, minimax_v);
          alpha := max(alpha, value);

          if alpha >= beta
          {
            LoopBreakLemma(u, v, i, alpha, beta, alpha0, beta0, old_alpha, 0, value, old_value, minimax_v);
            break;
          }
          LoopMaintenanceLemma(u, v, i, alpha, beta, alpha0, beta0, old_alpha, 0, value, old_value, minimax_v);
        }

        return value;
      }
    }
  }

  // Proves correctness when enhanced alpha-beta pruning with dynamic bounds triggers termination
  lemma LoopBreakLemma(u: Node, v: Node, i: nat, alpha: bounded_int, beta: bounded_int, alpha0: bounded_int, beta0: bounded_int, old_alpha: bounded_int, old_beta: bounded_int, value: bounded_int, old_value: bounded_int, minimax_v: bounded_int)
    requires 0 <= i < |u.children|
    requires v == u.children[i]
    requires u.color == Black ==> alpha0 == alpha < old_beta <= beta0
    requires u.color == Black ==> is_minimax_ab_result(minimax_v, v, alpha, old_beta)
    requires u.color == Black ==> value == min(old_value, minimax_v)
    requires u.color == Black ==> beta == min(old_beta, value)
    requires u.color == Black ==> alpha >= beta
    requires u.color == White ==> alpha0 <= old_alpha < beta == beta0
    requires u.color == White ==> is_minimax_ab_result(minimax_v, v, old_alpha, beta)
    requires u.color == White ==> value == max(old_value, minimax_v)
    requires u.color == White ==> alpha == max(old_alpha, value)
    requires u.color == White ==> alpha >= beta
    requires is_partial_minimax_ab_result(old_value, u, i, alpha0, beta0)
    ensures is_minimax_ab_result(value, u, alpha0, beta0)
  {
    ChildrenAppendLemma(u, i);
    PartialMinimaxLemma(u);
  }

  // Proves loop invariant maintenance for enhanced minimax alpha-beta with dynamic bounds
  lemma LoopMaintenanceLemma(u: Node, v: Node, i: nat, alpha: bounded_int, beta: bounded_int, alpha0: bounded_int, beta0: bounded_int, old_alpha: bounded_int, old_beta: bounded_int, value: bounded_int, old_value: bounded_int, minimax_v: bounded_int)
    requires 0 <= i < |u.children|
    requires v == u.children[i]
    requires u.color == Black ==> alpha0 == alpha < old_beta <= beta0
    requires u.color == Black ==> is_minimax_ab_result(minimax_v, v, alpha, old_beta)
    requires u.color == Black ==> value == min(old_value, minimax_v)
    requires u.color == Black ==> alpha0 < old_value < beta0 ==> old_value == old_beta
    requires u.color == Black ==> old_value >= beta0 ==> old_beta == beta0
    requires u.color == White ==> alpha0 <= old_alpha < beta == beta0
    requires u.color == White ==> is_minimax_ab_result(minimax_v, v, old_alpha, beta)
    requires u.color == White ==> value == max(old_value, minimax_v)
    requires u.color == White ==> old_value <= alpha0 ==> old_alpha == alpha0
    requires u.color == White ==> alpha0 < old_value < beta0 ==> old_value == old_alpha
    requires is_partial_minimax_ab_result(old_value, u, i, alpha0, beta0)
    ensures is_partial_minimax_ab_result(value, u, i + 1, alpha0, beta0)
    ensures i == |u.children| - 1 ==> is_minimax_ab_result(value, u, alpha0, beta0)
  {
    ChildrenAppendLemma(u, i);
    if i == |u.children| - 1
    {
      assert |u.children| > 0;
      PartialMinimaxLemma(u);
    }
  }

} // MinimaxWikipedia2025Module
