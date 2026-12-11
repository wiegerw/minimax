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

// Negamax with transposition table for memoization and enhanced pruning
// https://en.wikipedia.org/wiki/Negamax

// Shared "is_expansion" infrastructure, reused (via `import opened`) by both
// the TTW and TTP transposition-table module families, so it doesn't need
// to be duplicated across negamax-ttw.dfy and negamax-ttp.dfy.
abstract module ExpansionModule
{
  import opened Definitions

  // This models an all or nothing expansion. We have that u' is an expansion of truncate_at_depth(u, depth),
  // such that nodes at distance greater than depth to the root u have either all children included or none.
  predicate is_expansion(u': Node, u: Node, depth: nat)
  {
    var v := u.children;
    var v' := u'.children;

    u.eval == u'.eval &&
    u.color == u'.color &&
    if depth > 0
    then
      |v| == |v'| && forall i | 0 <= i < |v| :: is_expansion(v'[i], v[i], depth - 1)
    else
      |v'| == 0 ||
      (
        |v| == |v'| && forall i | 0 <= i < |v| :: is_expansion(v'[i], v[i], 0)
      )
  }

  // The is_expansion relation must be reflexive
  lemma ExpansionReflexivityLemma(u: Node, depth: nat)
    ensures is_expansion(u, u, depth)
  {
  }

  // The is_expansion relation must be transitive
  lemma ExpansionTransitivityLemma(u: Node, v: Node, w: Node, depth: nat)
    requires is_expansion(u, v, depth)
    requires is_expansion(v, w, depth)
    ensures is_expansion(u, w, depth)
  {
  }

  // The depth of an expansion can be lowered
  lemma ExpansionDecreaseDepthLemma(u': Node, u: Node, depth: nat)
      requires is_expansion(u', u, depth)
      ensures forall d | 0 <= d <= depth :: is_expansion(u', u, d)
  {
  }

  // An expansion of a turn-based tree is turn-based (it has the same colors,
  // and possibly fewer subtrees)
  lemma TurnBasedExpansionLemma(u': Node, u: Node, depth: nat)
    requires turn_based(u)
    requires is_expansion(u', u, depth)
    ensures turn_based(u')
  {
    var v := u.children;
    var v' := u'.children;
    forall w' | w' in v' ensures color(w') == -color(u') && turn_based(w')
    {
      var j :| 0 <= j < |v'| && v'[j] == w';
      assert |v| == |v'|;
      assert v[j] in v;
      TurnBasedExpansionLemma(w', v[j], if depth > 0 then depth - 1 else 0);
    }
  }

  // Replacing a child v with an expansion v' preserves being an expansion
  lemma ExpansionReplaceChildLemma(u: Node, u': Node, v: Node, v': Node, i: nat, depth: nat)
    requires depth > 0
    requires 0 <= i < |u.children|
    requires v == u.children[i]
    requires is_expansion(v', v, depth - 1)
    requires u' == replace_child(u, i, v')
    ensures is_expansion(u', u, depth)
  {
    var v := u.children;
    var v' := u'.children;

    forall j | 0 <= j < |u.children| ensures is_expansion(v'[j], v[j], depth - 1)
    {
      if j == i
      {
      }
      else
      {
        assert v'[j] == v[j];
        ExpansionReflexivityLemma(v[j], depth - 1);
        assert is_expansion(v'[j], v[j], depth - 1);
      }
    }
  }

} // module ExpansionModule

// Shared NegamaxTTW infrastructure.
abstract module NegamaxTTWCoreModule
{
  import opened Definitions
  import opened Lemmas
  import opened ExpansionModule

  // An expansion must include the truncated tree
  lemma ExpansionInludesTruncatedTreeLemma(u': Node, u: Node, depth: nat)
    requires is_expansion(u', u, depth)
    ensures truncate_at_depth(u, depth) == truncate_at_depth(u', depth)
  {
  }

  // An expansion must be a subtree
  lemma ExpansionIsSubtreeLemma(u': Node, u: Node, depth: nat)
    requires is_expansion(u', u, depth)
    ensures is_partial_subtree(u', u)
  {
    var v := u.children;
    var v' := u'.children;

    assert u.eval == u'.eval;
    assert u.color == u'.color;

    if depth > 0
    {
      var index := iota(|v'|);
      assert is_subtree_index(index, u', u);
    }
    else
    {
      if |v'| == 0
      {
        var index: seq<nat> := [];
        assert is_subtree_index(index, u', u);
      }
      else
      {
        var index := iota(|v'|);
        assert is_subtree_index(index, u', u);
      }
    }
  }

  ghost predicate is_negamax_tt_result(value: bounded_int, u: Node, alpha: bounded_int, beta: bounded_int, depth: nat)
  {
    exists u': Node :: is_expansion(u', u, depth) && is_negamax_ab_result(value, u', alpha, beta)
  }

  ghost predicate is_valid_table_entry(t: TableEntry, u: Node)
  {
    (t.flag == Upperbound && exists u': Node :: is_expansion(u', u, t.depth) && t.value >= negamax(u')) ||
    (t.flag == Exact && exists u': Node :: is_expansion(u', u, t.depth) && t.value == negamax(u')) ||
    (t.flag == Lowerbound && exists u': Node :: is_expansion(u', u, t.depth) && t.value <= negamax(u'))
  }

  ghost predicate is_valid_table(T: TranspositionTable)
  {
    forall u | u in T.Keys :: is_valid_table_entry(T[u], u)
  }

  lemma NegamaxDepthLemma(u: Node, u': Node, alpha: bounded_int, beta: bounded_int, depth: nat)
      requires is_negamax_tt_result(negamax(u'), u', alpha, beta, depth)
      requires is_expansion(u', u, depth)
      ensures is_negamax_tt_result(negamax(u'), u, alpha, beta, depth)
  {
    assert is_negamax_tt_result(negamax(u'), u', alpha, beta, depth);
    var value := negamax(u');
    var u'' :| is_expansion(u'', u', depth) && is_negamax_ab_result(value, u'', alpha, beta);
    ExpansionTransitivityLemma(u'', u', u, depth);
    assert is_expansion(u'', u, depth);
  }

  lemma NegamaxDecreaseDepthLemma(value: bounded_int, u: Node, alpha: bounded_int, beta: bounded_int, depth: nat)
      requires is_negamax_tt_result(value, u, alpha, beta, depth)
      ensures forall d | 0 <= d <= depth :: is_negamax_tt_result(value, u, alpha, beta, d)
  {
    var u': Node :| is_expansion(u', u, depth) && is_negamax_ab_result(value, u', alpha, beta);
    ExpansionDecreaseDepthLemma(u', u, depth);
  }

  lemma TableLookupReturnLemma(u: Node, alpha: bounded_int, beta: bounded_int, depth: nat, t: TableEntry, T: TranspositionTable)
    requires is_valid_table(T)
    requires u in T.Keys
    requires t == T[u]
    requires t.depth >= depth
    requires alpha < beta
    requires (t.flag == Exact) ||
             (t.flag == Lowerbound && t.value >= beta) ||
             (t.flag == Upperbound && t.value <= alpha)
    ensures is_negamax_tt_result(t.value, u, alpha, beta, depth)
  {
    reveal is_negamax_ab_result();
    assert is_valid_table_entry(t, u);
    if t.flag == Exact
    {
      var u': Node :| is_expansion(u', u, t.depth) && t.value == negamax(u');
      ExpansionDecreaseDepthLemma(u', u, t.depth);
      assert is_expansion(u', u, depth);
    }
    else if t.flag == Lowerbound && t.value >= beta
    {
      var u': Node :| is_expansion(u', u, t.depth) && t.value <= negamax(u');
      ExpansionDecreaseDepthLemma(u', u, t.depth);
      assert is_expansion(u', u, depth);
    }
    else if t.flag == Upperbound && t.value <= alpha
    {
      var u': Node :| is_expansion(u', u, t.depth) && t.value >= negamax(u');
      ExpansionDecreaseDepthLemma(u', u, t.depth);
      assert is_expansion(u', u, depth);
    }
  }

  lemma DepthZeroReturnLemma(u: Node, depth: nat, alpha0: bounded_int, beta0: bounded_int)
    requires depth == 0 || |u.children| == 0
    ensures is_negamax_tt_result(color(u) * u.eval, u, alpha0, beta0, depth)
  {
    reveal is_negamax_ab_result();
    ghost var u' := truncate_at_depth(u, 0);
    ghost var value := color(u) * u.eval;
    assert is_expansion(u', u, depth);
    assert is_negamax_ab_result(value, u', alpha0, beta0);
    assert is_negamax_tt_result(color(u) * u.eval, u', alpha0, beta0, 0);
  }

  lemma TableUpdateLemma(value: bounded_int, u: Node, alpha0: bounded_int, beta0: bounded_int, depth: nat, T: TranspositionTable)
    requires alpha0 < beta0
    requires is_valid_table(T)
    requires is_negamax_tt_result(value, u, alpha0, beta0, depth)
    ensures value <= alpha0 ==> is_valid_table(T[u := TableEntry_(depth, value, Upperbound)])
    ensures alpha0 < value < beta0 ==> is_valid_table(T[u := TableEntry_(depth, value, Exact)])
    ensures value >= beta0 ==> is_valid_table(T[u := TableEntry_(depth, value, Lowerbound)])
  {
    reveal is_negamax_ab_result();
    var u': Node :| is_expansion(u', u, depth) && is_negamax_ab_result(value, u', alpha0, beta0);
  }

} // module NegamaxTTWCoreModule

// Shared lemmas related to loops.
abstract module NegamaxTTWLoopModule
{
  import opened Definitions
  import opened Lemmas
  import opened ExpansionModule
  import opened NegamaxTTWCoreModule

  lemma LoopBreakHelperLemma(u: Node, u': Node, v: Node, v': Node, i: nat, depth: nat, alpha0: bounded_int, beta0: bounded_int, old_alpha: bounded_int, old_value: bounded_int, alpha: bounded_int, value: bounded_int, negamax_v: bounded_int)
    requires turn_based(u')
    requires 0 <= i < |u.children|
    requires |u.children| == |u'.children|
    requires u' == replace_child(u, i, v')
    requires alpha >= beta0
    requires alpha0 <= old_alpha < beta0
    requires value == max(old_value, -negamax_v)
    requires alpha == max(old_alpha, value)
    requires is_negamax_ab_result(negamax_v, v', -beta0, -old_alpha)
    requires is_partial_negamax_ab_result(old_value, u, i, alpha0, beta0)
    ensures is_negamax_ab_result(value, u', alpha0, beta0)
  {
    reveal is_negamax_ab_result();
    reveal partial_negamax();

    NegamaxMinMaxLemma(u', i);
    assert partial_negamax(u', i + 1) == max(partial_negamax(u', i), -negamax(v'));
    assert partial_negamax(u', i + 1) >= beta0;
    assert value >= beta0;
    PartialNegamaxLemma(u');
    PartialNegamaxUpperBoundLemma(u', i + 1);
  }

  lemma LoopBreakLemma(u: Node, v: Node, i: nat, depth: nat, alpha0: bounded_int, beta0: bounded_int, old_alpha: bounded_int, old_value: bounded_int, alpha: bounded_int, value: bounded_int, negamax_v: bounded_int)
    requires turn_based(u)
    requires 0 <= i < |u.children|
    requires depth > 0
    requires v == u.children[i]
    requires alpha >= beta0
    requires alpha0 <= old_alpha < beta0
    requires value == max(old_value, -negamax_v)
    requires alpha == max(old_alpha, value)
    requires is_negamax_tt_result(negamax_v, v, -beta0, -old_alpha, depth - 1)
    requires i == 0 ==> old_value == -INFINITY && old_alpha == alpha0
    requires i > 0 ==>
      exists u': Node ::
        is_expansion(u', u, depth) &&
        is_partial_negamax_ab_result(old_value, u', i, alpha0, beta0)
    ensures is_negamax_tt_result(value, u, alpha0, beta0, depth)
  {
    var v': Node :|
      is_expansion(v', v, depth - 1) &&
      is_negamax_ab_result(negamax_v, v', -beta0, -old_alpha);

    if i > 0
    {
      var u': Node :|
        is_expansion(u', u, depth) &&
        is_partial_negamax_ab_result(old_value, u', i, alpha0, beta0);

      var u'' := replace_child(u', i, v');
      assert is_expansion(u'', u, depth);

      TurnBasedExpansionLemma(u'', u, depth);
      LoopBreakHelperLemma(u', u'', v, v', i, depth, alpha0, beta0, old_alpha, old_value, alpha, value, negamax_v);
      assert is_negamax_ab_result(value, u'', alpha0, beta0);
    }
    else
    {
      reveal partial_negamax();
      var u' := replace_child(u, i, v');
      ExpansionReplaceChildLemma(u, u', v, v', i, depth);
      TurnBasedExpansionLemma(u', u, depth);

      LoopBreakHelperLemma(u, u', v, v', i, depth, alpha0, beta0, old_alpha, old_value, alpha, value, negamax_v);
      assert is_negamax_ab_result(value, u', alpha0, beta0);

      ExpansionReplaceChildLemma(u, u', v, v', i, depth);
      assert is_expansion(u', u, depth);

      assert is_negamax_ab_result(value, u', alpha0, beta0);
    }
  }

  lemma LoopMaintenanceHelperLemma(u': Node, u'': Node, v: Node, v': Node, i: nat, depth: nat, alpha0: bounded_int, beta0: bounded_int, old_alpha: bounded_int, old_value: bounded_int, alpha: bounded_int, value: bounded_int, negamax_v: bounded_int)
    requires 0 <= i < |u'.children|
    requires |u'.children| == |u''.children|
    requires u'' == replace_child(u', i, v')
    requires alpha < beta0
    requires old_value <= alpha0 ==> old_alpha == alpha0
    requires alpha0 <= old_alpha < beta0
    requires alpha0 < old_value < beta0 ==> old_alpha == old_value
    requires value == max(old_value, -negamax_v)
    requires alpha == max(old_alpha, value)
    requires is_negamax_ab_result(negamax_v, v', -beta0, -old_alpha)
    requires is_partial_negamax_ab_result(old_value, u', i, alpha0, beta0)
    ensures is_partial_negamax_ab_result(value, u'', i + 1, alpha0, beta0)
  {
    reveal is_negamax_ab_result();
    reveal partial_negamax();

    assert negamax(v') <= -beta0 <==> negamax_v <= -beta0;
    assert -beta0 < negamax(v') < -old_alpha <==> -beta0 < negamax_v == negamax(v') < -old_alpha;
    assert negamax(v') >= -old_alpha <==> negamax_v >= -old_alpha;
    assert value == max(old_value, -negamax_v);
    assert alpha == max(old_alpha, value);
    NegamaxMinMaxLemma(u'', i);
    assert partial_negamax(u'', i + 1) == max(partial_negamax(u'', i), -negamax(u''.children[i]));
    assert partial_negamax(u'', i + 1) == max(partial_negamax(u'', i), -negamax(v'));
    assert partial_negamax(u'', i + 1) < beta0;
    assert value < beta0;
  }

  lemma LoopMaintenanceLemma(u: Node, v: Node, i: nat, depth: nat, alpha0: bounded_int, beta0: bounded_int, old_alpha: bounded_int, old_value: bounded_int, alpha: bounded_int, value: bounded_int, negamax_v: bounded_int)
    requires turn_based(u)
    requires 0 <= i < |u.children|
    requires depth > 0
    requires v == u.children[i]
    requires alpha0 <= old_alpha < beta0
    requires old_value <= alpha0 ==> old_alpha == alpha0
    requires alpha < beta0
    requires alpha0 < old_value < beta0 ==> old_alpha == old_value
    requires value == max(old_value, -negamax_v)
    requires alpha == max(old_alpha, value)
    requires is_negamax_tt_result(negamax_v, v, -beta0, -old_alpha, depth - 1)
    requires i == 0 ==> old_value == -INFINITY && old_alpha == alpha0
    requires i > 0 ==>
      exists u': Node ::
        is_expansion(u', u, depth) &&
        is_partial_negamax_ab_result(old_value, u', i, alpha0, beta0)

    ensures
      exists u': Node ::
        is_expansion(u', u, depth) &&
        is_partial_negamax_ab_result(value, u', i + 1, alpha0, beta0)

    ensures i == |u.children| - 1 ==> is_negamax_tt_result(value, u, alpha0, beta0, depth)
  {
    reveal is_negamax_ab_result();

    var v': Node :|
      is_expansion(v', v, depth - 1) &&
      is_negamax_ab_result(negamax_v, v', -beta0, -old_alpha);

    if i > 0
    {
      var u': Node :|
        is_expansion(u', u, depth) &&
        is_partial_negamax_ab_result(old_value, u', i, alpha0, beta0);

      var u'' := replace_child(u', i, v');
      assert is_expansion(u'', u, depth);

      TurnBasedExpansionLemma(u'', u, depth);
      LoopMaintenanceHelperLemma(u', u'', v, v', i, depth, alpha0, beta0, old_alpha, old_value, alpha, value, negamax_v);

      if i == |u.children| - 1
      {
        assert is_partial_negamax_ab_result(value, u'', i + 1, alpha0, beta0);
        PartialNegamaxAlphaBetaLemma(value, u'', i + 1, alpha0, beta0);
        assert is_negamax_ab_result(value, u'', alpha0, beta0);
      }
    }
    else
    {
      reveal partial_negamax();
      var u' := replace_child(u, i, v');
      ExpansionReplaceChildLemma(u, u', v, v', i, depth);
      assert is_expansion(u', u, depth);

      LoopMaintenanceHelperLemma(u, u', v, v', i, depth, alpha0, beta0, old_alpha, old_value, alpha, value, negamax_v);
      if i == |u.children| - 1
      {
        assert is_partial_negamax_ab_result(value, u', i + 1, alpha0, beta0);
        TurnBasedExpansionLemma(u', u, depth);
        PartialNegamaxAlphaBetaLemma(value, u', i + 1, alpha0, beta0);
        assert is_negamax_ab_result(value, u', alpha0, beta0);
      }
    }
  }

} // module NegamaxTTWLoopModule

abstract module NegamaxTTWModule
{
  import opened Definitions
  import opened Lemmas
  import opened ExpansionModule
  import opened NegamaxTTWCoreModule
  import opened NegamaxTTWLoopModule

  class NegamaxTTWAlgorithm
  {
    var T: TranspositionTable  // Memoization table for previously computed positions

    // Negamax with transposition table: caches results to avoid recomputation
    method Negamax(u: Node, alpha0: bounded_int, beta0: bounded_int, depth:nat)
      returns (result: bounded_int)
      modifies this`T
      requires alpha0 < beta0
      requires turn_based(u)
      requires is_valid_table(T)
      ensures is_negamax_tt_result(result, u, alpha0, beta0, depth)
      ensures is_valid_table(T)
    {
      var alpha, beta := alpha0, beta0;
      if u in T.Keys
      {
        var t := T[u];
        if t.depth >= depth && ((t.flag == Lowerbound && t.value >= beta) ||
            (t.flag == Exact) || (t.flag == Upperbound && t.value <= alpha))
        {
          TableLookupReturnLemma(u, alpha, beta, depth, t, T);
          return t.value;
        }
      }
      if depth == 0 || |u.children| == 0
      {
        DepthZeroReturnLemma(u, depth, alpha0, beta0);
        return color(u) * u.eval;
      }
      var value: bounded_int := -INFINITY;
      for i := 0 to |u.children|
        invariant is_valid_table(T)
        invariant 0 <= i <= |u.children|
        invariant i == 0 ==> value == -INFINITY && alpha == alpha0
        invariant alpha0 <= alpha < beta0
        invariant value <= alpha0 ==> alpha == alpha0
        invariant alpha0 < value < beta0 ==> value == alpha
        invariant i > 0 ==> exists u': Node :: is_expansion(u', u, depth) && is_partial_negamax_ab_result(value, u', i, alpha0, beta0)
        invariant i == |u.children| ==> is_negamax_tt_result(value, u, alpha0, beta0, depth)
      {
        ghost var old_alpha := alpha;
        ghost var old_value := value;
        var v := u.children[i];
        var negamax_v := Negamax(v, -beta, -alpha, depth - 1);
        value := max(value, -negamax_v);
        alpha := max(alpha, value);
        if alpha >= beta
        {
          LoopBreakLemma(u, v, i, depth, alpha0, beta0, old_alpha, old_value, alpha, value, negamax_v);
          break;
        }
        LoopMaintenanceLemma(u, v, i, depth, alpha0, beta0, old_alpha, old_value, alpha, value, negamax_v);
      }
      TableUpdateLemma(value, u, alpha0, beta0, depth, T);
      if value <= alpha0      {T := T[u:=TableEntry_(depth,value,Upperbound)];}
      else if alpha0 < value < beta0 {T:=T[u:=TableEntry_(depth,value,Exact)];}
      else if value >= beta0  {T := T[u:=TableEntry_(depth,value,Lowerbound)];}
      return value;
    }
  }

} // module NegamaxTTWModule

// Implementation of the MT-SSS* / minimax-Plaat algorithm from the paper
// "Best-first Fixed-depth Minimax algorithms" by Plaat et al. (1996).
abstract module MinimaxTTPModule
{
  import opened Definitions
  import opened Lemmas

  datatype PlaatTableEntry = PlaatTableEntry_(lowerbound: bounded_int, upperbound: bounded_int)
  type PlaatTranspositionTable = map<Node, PlaatTableEntry>

  ghost predicate is_valid_table_entry(t: PlaatTableEntry, u: Node)
  {
    (t.upperbound < INFINITY ==> t.upperbound >= minimax(u)) &&
    (t.lowerbound > -INFINITY ==> t.lowerbound <= minimax(u))
  }

  ghost predicate is_valid_table(T: PlaatTranspositionTable)
  {
    forall u | u in T.Keys :: is_valid_table_entry(T[u], u)
  }

  lemma TableLookupReturnLemma(u: Node, alpha: bounded_int, beta: bounded_int, t: PlaatTableEntry, T: PlaatTranspositionTable)
    requires is_valid_table(T)
    requires u in T.Keys
    requires t == T[u]
    requires alpha < beta
    requires (t.lowerbound >= beta) || (t.upperbound <= alpha)
    ensures t.lowerbound >= beta ==> is_minimax_ab_result(t.lowerbound, u, alpha, beta)
    ensures t.upperbound <= alpha ==> is_minimax_ab_result(t.upperbound, u, alpha, beta)
  {
    reveal is_minimax_ab_result();
    if t.lowerbound >= beta
    {
      assert t.lowerbound > -INFINITY;
    }
    if t.upperbound <= alpha
    {
      assert t.upperbound < INFINITY;
    }
  }

  lemma TableUpdateLemma(result: bounded_int, u: Node, alpha0: bounded_int, beta0: bounded_int, T: PlaatTranspositionTable)
    requires alpha0 < beta0
    requires is_valid_table(T)
    requires is_minimax_ab_result(result, u, alpha0, beta0)
    ensures
      var t := if u in T then T[u] else PlaatTableEntry_(-INFINITY, INFINITY);
      var lower := if result > alpha0 then result else t.lowerbound;
      var upper := if result < beta0 then result else t.upperbound;
      is_valid_table(T[u := PlaatTableEntry_(lower, upper)])
  {
    reveal is_minimax_ab_result();
  }

  class MinimaxTTPAlgorithm
  {
    var T: PlaatTranspositionTable

    // Implementation of the MT-SSS* / minimax version of Plaat et al. 1996.
    method Minimax(u: Node, alpha0: bounded_int, beta0: bounded_int) returns (result: bounded_int)
      requires alpha0 < beta0
      requires is_valid_table(T)
      modifies this`T
      ensures is_minimax_ab_result(result, u, alpha0, beta0)
      ensures is_valid_table(T)
      decreases u
    {
      reveal partial_minimax();
      reveal is_minimax_ab_result();

      var alpha := alpha0;
      var beta := beta0;

      // Check if position is in the transposition table
      if u in T
      {
        var t := T[u];
        if t.lowerbound >= beta
        {
          TableLookupReturnLemma(u, alpha, beta, t, T);
          return t.lowerbound;
        }
        if t.upperbound <= alpha
        {
          TableLookupReturnLemma(u, alpha, beta, t, T);
          return t.upperbound;
        }
      }

      if |u.children| == 0
      {
        MinimaxNoChildrenReturnLemma(u, alpha0, beta0);
        result := u.eval;
      }
      else if u.color == Black
      {
        var value: bounded_int := INFINITY;

        for i := 0 to |u.children|
          invariant is_valid_table(T)
          invariant 0 <= i <= |u.children|
          invariant alpha0 < beta <= beta0
          invariant value >= beta0 ==> beta == beta0
          invariant alpha0 < value < beta0 ==> value == beta
          invariant i == 0 ==> value == INFINITY && beta == beta0
          invariant i > 0 ==> is_partial_minimax_ab_result(value, u, i, alpha0, beta0)
          invariant i == |u.children| ==> is_minimax_ab_result(value, u, alpha0, beta0)
        {
          ghost var old_beta := beta;
          ghost var old_value := value;

          var v := u.children[i];
          var minimax_v := Minimax(v, alpha0, beta);
          value := min(value, minimax_v);
          beta := min(beta, value);

          if beta <= alpha0
          {
            LoopBreakBlackLemma(u, v, i, alpha0, beta0, old_beta, old_value, beta, value, minimax_v);
            break;
          }
          LoopMaintenanceBlackLemma(u, v, i, alpha0, beta0, old_beta, old_value, beta, value, minimax_v);
        }
        result := value;
      }
      else // if u.color == White
      {
        var value: bounded_int := -INFINITY;

        for i := 0 to |u.children|
          invariant is_valid_table(T)
          invariant 0 <= i <= |u.children|
          invariant alpha0 <= alpha < beta0
          invariant value <= alpha0 ==> alpha == alpha0
          invariant alpha0 < value < beta0 ==> value == alpha
          invariant i == 0 ==> value == -INFINITY && alpha == alpha0
          invariant i > 0 ==> is_partial_minimax_ab_result(value, u, i, alpha0, beta0)
          invariant i == |u.children| ==> is_minimax_ab_result(value, u, alpha0, beta0)
        {
          ghost var old_alpha := alpha;
          ghost var old_value := value;

          var v := u.children[i];
          var minimax_v := Minimax(v, alpha, beta0);
          value := max(value, minimax_v);
          alpha := max(alpha, value);

          if alpha >= beta0
          {
            LoopBreakWhiteLemma(u, v, i, alpha0, beta0, old_alpha, old_value, alpha, value, minimax_v);
            break;
          }
          LoopMaintenanceWhiteLemma(u, v, i, alpha0, beta0, old_alpha, old_value, alpha, value, minimax_v);
        }
        result := value;
      }

      // Update the transposition table
      TableUpdateLemma(result, u, alpha0, beta0, T);
      var t := if u in T then T[u] else PlaatTableEntry_(-INFINITY, INFINITY);
      var lower := if result > alpha0 then result else t.lowerbound;
      var upper := if result < beta0 then result else t.upperbound;
      T := T[u := PlaatTableEntry_(lower, upper)];

      return result;
    }
  }

  lemma MinimaxNoChildrenReturnLemma(u: Node, alpha0: bounded_int, beta0: bounded_int)
    requires |u.children| == 0
    ensures is_minimax_ab_result(u.eval, u, alpha0, beta0)
  {
    reveal is_minimax_ab_result();
  }

  lemma LoopBreakBlackLemma(u: Node, v: Node, i: nat, alpha0: bounded_int, beta0: bounded_int, old_beta: bounded_int, old_value: bounded_int, beta: bounded_int, value: bounded_int, minimax_v: bounded_int)
    requires u.color == Black
    requires 0 <= i < |u.children|
    requires v == u.children[i]
    requires beta <= alpha0
    requires alpha0 < old_beta <= beta0
    requires value == min(old_value, minimax_v)
    requires beta == min(old_beta, value)
    requires is_minimax_ab_result(minimax_v, v, alpha0, old_beta)
    requires i == 0 ==> old_value == INFINITY && old_beta == beta0
    requires i > 0 ==> is_partial_minimax_ab_result(old_value, u, i, alpha0, beta0)
    ensures is_minimax_ab_result(value, u, alpha0, beta0)
  {
    reveal partial_minimax();
    reveal is_minimax_ab_result();
    ChildrenAppendLemma(u, i);
    PartialMinimaxLemma(u);
  }

  lemma LoopMaintenanceBlackLemma(u: Node, v: Node, i: nat, alpha0: bounded_int, beta0: bounded_int, old_beta: bounded_int, old_value: bounded_int, beta: bounded_int, value: bounded_int, minimax_v: bounded_int)
    requires u.color == Black
    requires 0 <= i < |u.children|
    requires v == u.children[i]
    requires alpha0 < old_beta <= beta0
    requires old_value >= beta0 ==> old_beta == beta0
    requires beta > alpha0
    requires alpha0 < old_value < beta0 ==> old_beta == old_value
    requires value == min(old_value, minimax_v)
    requires beta == min(old_beta, value)
    requires is_minimax_ab_result(minimax_v, v, alpha0, old_beta)
    requires i == 0 ==> old_value == INFINITY && old_beta == beta0
    requires i > 0 ==> is_partial_minimax_ab_result(old_value, u, i, alpha0, beta0)
    ensures is_partial_minimax_ab_result(value, u, i + 1, alpha0, beta0)
    ensures i == |u.children| - 1 ==> is_minimax_ab_result(value, u, alpha0, beta0)
  {
    reveal partial_minimax();
    reveal is_minimax_ab_result();
    ChildrenAppendLemma(u, i);
    MinimaxMinMaxLemma(u, i);
  }

  lemma LoopBreakWhiteLemma(u: Node, v: Node, i: nat, alpha0: bounded_int, beta0: bounded_int, old_alpha: bounded_int, old_value: bounded_int, alpha: bounded_int, value: bounded_int, minimax_v: bounded_int)
    requires u.color == White
    requires 0 <= i < |u.children|
    requires v == u.children[i]
    requires alpha >= beta0
    requires alpha0 <= old_alpha < beta0
    requires value == max(old_value, minimax_v)
    requires alpha == max(old_alpha, value)
    requires is_minimax_ab_result(minimax_v, v, old_alpha, beta0)
    requires i == 0 ==> old_value == -INFINITY && old_alpha == alpha0
    requires i > 0 ==> is_partial_minimax_ab_result(old_value, u, i, alpha0, beta0)
    ensures is_minimax_ab_result(value, u, alpha0, beta0)
  {
    reveal partial_minimax();
    reveal is_minimax_ab_result();
    ChildrenAppendLemma(u, i);
    PartialMinimaxLemma(u);
  }

  lemma LoopMaintenanceWhiteLemma(u: Node, v: Node, i: nat, alpha0: bounded_int, beta0: bounded_int, old_alpha: bounded_int, old_value: bounded_int, alpha: bounded_int, value: bounded_int, minimax_v: bounded_int)
    requires u.color == White
    requires 0 <= i < |u.children|
    requires v == u.children[i]
    requires alpha0 <= old_alpha < beta0
    requires old_value <= alpha0 ==> old_alpha == alpha0
    requires alpha < beta0
    requires alpha0 < old_value < beta0 ==> old_alpha == old_value
    requires value == max(old_value, minimax_v)
    requires alpha == max(old_alpha, value)
    requires is_minimax_ab_result(minimax_v, v, old_alpha, beta0)
    requires i == 0 ==> old_value == -INFINITY && old_alpha == alpha0
    requires i > 0 ==> is_partial_minimax_ab_result(old_value, u, i, alpha0, beta0)
    ensures is_partial_minimax_ab_result(value, u, i + 1, alpha0, beta0)
    ensures i == |u.children| - 1 ==> is_minimax_ab_result(value, u, alpha0, beta0)
  {
    reveal partial_minimax();
    reveal is_minimax_ab_result();
    ChildrenAppendLemma(u, i);
    MinimaxMinMaxLemma(u, i);
  }

} // module MinimaxTTPModule

// Implementation of the depth-limited MT-SSS* / minimax-Plaat algorithm from the paper
// "Best-first Fixed-depth Minimax algorithms" by Plaat et al. (1996).
abstract module MinimaxDepthTTPModule
{
  import opened Definitions
  import opened Lemmas
  import opened ExpansionModule

  opaque ghost predicate is_minimax_tt_result(value: bounded_int, u: Node, alpha: bounded_int, beta: bounded_int, depth: nat)
  {
    exists u': Node :: is_expansion(u', u, depth) && is_minimax_ab_result(value, u', alpha, beta)
  }

  datatype PlaatTableEntry = PlaatTableEntry_(lowerbound: bounded_int, upperbound: bounded_int, depth: nat)
  type PlaatTranspositionTable = map<Node, PlaatTableEntry>

  ghost predicate is_valid_table_entry(t: PlaatTableEntry, u: Node)
  {
    (t.upperbound < INFINITY ==> exists u': Node :: is_expansion(u', u, t.depth) && t.upperbound >= minimax(u')) &&
    (t.lowerbound > -INFINITY ==> exists u': Node :: is_expansion(u', u, t.depth) && t.lowerbound <= minimax(u'))
  }

  ghost predicate is_valid_table(T: PlaatTranspositionTable)
  {
    forall u | u in T.Keys :: is_valid_table_entry(T[u], u)
  }

  lemma TableLookupReturnLemma(u: Node, alpha: bounded_int, beta: bounded_int, depth: nat, t: PlaatTableEntry, T: PlaatTranspositionTable)
    requires is_valid_table(T)
    requires u in T.Keys
    requires t == T[u]
    requires t.depth >= depth
    requires alpha < beta
    ensures t.lowerbound >= beta ==> is_minimax_tt_result(t.lowerbound, u, alpha, beta, depth)
    ensures t.upperbound <= alpha ==> is_minimax_tt_result(t.upperbound, u, alpha, beta, depth)
  {
    reveal is_minimax_tt_result();
    reveal is_minimax_ab_result();
    if t.lowerbound >= beta
    {
      assert t.lowerbound > -INFINITY;
      var u': Node :| is_expansion(u', u, t.depth) && t.lowerbound <= minimax(u');
      ExpansionDecreaseDepthLemma(u', u, t.depth);
      assert is_expansion(u', u, depth);
    }
    if t.upperbound <= alpha
    {
      assert t.upperbound < INFINITY;
      var u': Node :| is_expansion(u', u, t.depth) && t.upperbound >= minimax(u');
      ExpansionDecreaseDepthLemma(u', u, t.depth);
      assert is_expansion(u', u, depth);
    }
  }

  lemma TableUpdateLemma(result: bounded_int, u: Node, alpha0: bounded_int, beta0: bounded_int, depth: nat, T: PlaatTranspositionTable)
    requires alpha0 < beta0
    requires is_valid_table(T)
    requires is_minimax_tt_result(result, u, alpha0, beta0, depth)
    ensures
      var lower := if result > alpha0 then result else -INFINITY;
      var upper := if result < beta0 then result else INFINITY;
      is_valid_table(T[u := PlaatTableEntry_(lower, upper, depth)])
  {
    reveal is_minimax_tt_result();
    reveal is_minimax_ab_result();
  }

  class MinimaxDepthTTPAlgorithm
  {
    var T: PlaatTranspositionTable

    // Implementation of the depth-limited MT-SSS* / minimax version of Plaat et al. 1996.
    method Minimax(u: Node, alpha0: bounded_int, beta0: bounded_int, depth: nat) returns (result: bounded_int)
      requires alpha0 < beta0
      requires is_valid_table(T)
      modifies this`T
      ensures is_minimax_tt_result(result, u, alpha0, beta0, depth)
      ensures is_valid_table(T)
      decreases depth, u
    {
      reveal partial_minimax();
      reveal is_minimax_ab_result();

      var alpha := alpha0;
      var beta := beta0;

      // Check if position is in the transposition table
      if u in T
      {
        var t := T[u];
        if t.depth >= depth
        {
          TableLookupReturnLemma(u, alpha, beta, depth, t, T);
          if t.lowerbound >= beta
          {
            return t.lowerbound;
          }
          if t.upperbound <= alpha
          {
            return t.upperbound;
          }
        }
      }

      if depth == 0 || |u.children| == 0
      {
        DepthZeroReturnLemma(u, depth, alpha0, beta0);
        result := u.eval;
      }
      else if u.color == Black
      {
        var value: bounded_int := INFINITY;

        for i := 0 to |u.children|
          invariant is_valid_table(T)
          invariant 0 <= i <= |u.children|
          invariant alpha0 < beta <= beta0
          invariant value >= beta0 ==> beta == beta0
          invariant alpha0 < value < beta0 ==> value == beta
          invariant i == 0 ==> value == INFINITY && beta == beta0
          invariant i > 0 ==> exists u': Node :: is_expansion(u', u, depth) && is_partial_minimax_ab_result(value, u', i, alpha0, beta0)
          invariant i == |u.children| ==> is_minimax_tt_result(value, u, alpha0, beta0, depth)
        {
          ghost var old_beta := beta;
          ghost var old_value := value;

          var v := u.children[i];
          var minimax_v := Minimax(v, alpha0, beta, depth - 1);
          value := min(value, minimax_v);
          beta := min(beta, value);

          if beta <= alpha0
          {
            LoopBreakBlackLemma(u, v, i, depth, alpha0, beta0, old_beta, old_value, beta, value, minimax_v);
            break;
          }
          LoopMaintenanceBlackLemma(u, v, i, depth, alpha0, beta0, old_beta, old_value, beta, value, minimax_v);
        }
        result := value;
      }
      else // if u.color == White
      {
        var value: bounded_int := -INFINITY;

        for i := 0 to |u.children|
          invariant is_valid_table(T)
          invariant 0 <= i <= |u.children|
          invariant alpha0 <= alpha < beta0
          invariant value <= alpha0 ==> alpha == alpha0
          invariant alpha0 < value < beta0 ==> value == alpha
          invariant i == 0 ==> value == -INFINITY && alpha == alpha0
          invariant i > 0 ==> exists u': Node :: is_expansion(u', u, depth) && is_partial_minimax_ab_result(value, u', i, alpha0, beta0)
          invariant i == |u.children| ==> is_minimax_tt_result(value, u, alpha0, beta0, depth)
        {
          ghost var old_alpha := alpha;
          ghost var old_value := value;

          var v := u.children[i];
          var minimax_v := Minimax(v, alpha, beta0, depth - 1);
          value := max(value, minimax_v);
          alpha := max(alpha, value);

          if alpha >= beta0
          {
            LoopBreakWhiteLemma(u, v, i, depth, alpha0, beta0, old_alpha, old_value, alpha, value, minimax_v);
            break;
          }
          LoopMaintenanceWhiteLemma(u, v, i, depth, alpha0, beta0, old_alpha, old_value, alpha, value, minimax_v);
        }
        result := value;
      }

      // Update the transposition table
      TableUpdateLemma(result, u, alpha0, beta0, depth, T);
      var lower := -INFINITY;
      var upper := INFINITY;
      if result > alpha0
      {
        lower := result;
      }
      if result < beta0
      {
        upper := result;
      }
      T := T[u := PlaatTableEntry_(lower, upper, depth)];

      return result;
    }
  }

  lemma DepthZeroReturnLemma(u: Node, depth: nat, alpha0: bounded_int, beta0: bounded_int)
    requires depth == 0 || |u.children| == 0
    ensures is_minimax_tt_result(u.eval, u, alpha0, beta0, depth)
  {
    reveal is_minimax_tt_result();
    reveal is_minimax_ab_result();
    ghost var u' := truncate_at_depth(u, 0);
    ghost var value := u.eval;
    assert is_expansion(u', u, depth);
    assert is_minimax_ab_result(value, u', alpha0, beta0);
  }

  lemma LoopBreakWhiteHelperLemma(u: Node, u': Node, v: Node, v': Node, i: nat, depth: nat, alpha0: bounded_int, beta0: bounded_int, old_bound: bounded_int, old_value: bounded_int, bound: bounded_int, value: bounded_int, minimax_v: bounded_int)
    requires 0 <= i < |u.children|
    requires |u.children| == |u'.children|
    requires u' == replace_child(u, i, v')
    requires u.color == Black ==> (value == min(old_value, minimax_v) && bound == min(old_bound, value) && value <= alpha0 && alpha0 < old_bound <= beta0)
    requires u.color == White ==> (value == max(old_value, minimax_v) && bound == max(old_bound, value) && value >= beta0 && alpha0 <= old_bound < beta0)
    requires is_minimax_ab_result(minimax_v, v', (if u.color == Black then alpha0 else old_bound), (if u.color == Black then old_bound else beta0))
    requires is_partial_minimax_ab_result(old_value, u, i, alpha0, beta0)
    ensures is_minimax_ab_result(value, u', alpha0, beta0)
  {
    reveal partial_minimax();
    reveal is_minimax_ab_result();
    reveal is_ab_result();

    MinimaxMinMaxLemma(u', i);
    PartialMinimaxLemma(u');
    ChildrenAppendLemma(u, i);
    if u.color == Black {
      assert alpha0 < old_bound;
    } else {
      assert old_bound < beta0;
    }
    IsABResultLemma(minimax_v, minimax(v'), (if u.color == Black then alpha0 else old_bound), (if u.color == Black then old_bound else beta0));
    IsABResultLemma(old_value, partial_minimax(u, i), alpha0, beta0);
    IsABResultLemma(value, minimax(u'), alpha0, beta0);
  }

  lemma LoopBreakBlackLemma(u: Node, v: Node, i: nat, depth: nat, alpha0: bounded_int, beta0: bounded_int, old_beta: bounded_int, old_value: bounded_int, beta: bounded_int, value: bounded_int, minimax_v: bounded_int)
    requires u.color == Black
    requires 0 <= i < |u.children|
    requires depth > 0
    requires v == u.children[i]
    requires beta <= alpha0
    requires alpha0 < old_beta <= beta0
    requires value == min(old_value, minimax_v)
    requires beta == min(old_beta, value)
    requires is_minimax_tt_result(minimax_v, v, alpha0, old_beta, depth - 1)
    requires i == 0 ==> old_value == INFINITY && old_beta == beta0
    requires i > 0 ==> exists u': Node :: is_expansion(u', u, depth) && is_partial_minimax_ab_result(old_value, u', i, alpha0, beta0)
    ensures is_minimax_tt_result(value, u, alpha0, beta0, depth)
  {
    reveal is_minimax_tt_result();
    reveal partial_minimax();
    reveal is_minimax_ab_result();
    var v': Node :| is_expansion(v', v, depth - 1) && is_minimax_ab_result(minimax_v, v', alpha0, old_beta);

    if i > 0
    {
      var u': Node :| is_expansion(u', u, depth) && is_partial_minimax_ab_result(old_value, u', i, alpha0, beta0);
      var u'' := replace_child(u', i, v');
      LoopBreakWhiteHelperLemma(u', u'', v, v', i, depth, alpha0, beta0, old_beta, old_value, beta, value, minimax_v);
      assert is_expansion(u'', u, depth);
    }
    else
    {
      var u' := replace_child(u, i, v');
      ExpansionReplaceChildLemma(u, u', v, v', i, depth);
      LoopBreakWhiteHelperLemma(u, u', v, v', i, depth, alpha0, beta0, old_beta, old_value, beta, value, minimax_v);
    }
  }

  lemma LoopBreakWhiteLemma(u: Node, v: Node, i: nat, depth: nat, alpha0: bounded_int, beta0: bounded_int, old_alpha: bounded_int, old_value: bounded_int, alpha: bounded_int, value: bounded_int, minimax_v: bounded_int)
    requires u.color == White
    requires 0 <= i < |u.children|
    requires depth > 0
    requires v == u.children[i]
    requires alpha >= beta0
    requires alpha0 <= old_alpha < beta0
    requires value == max(old_value, minimax_v)
    requires alpha == max(old_alpha, value)
    requires is_minimax_tt_result(minimax_v, v, old_alpha, beta0, depth - 1)
    requires i == 0 ==> old_value == -INFINITY && old_alpha == alpha0
    requires i > 0 ==> exists u': Node :: is_expansion(u', u, depth) && is_partial_minimax_ab_result(old_value, u', i, alpha0, beta0)
    ensures is_minimax_tt_result(value, u, alpha0, beta0, depth)
  {
    reveal is_minimax_tt_result();
    reveal partial_minimax();
    reveal is_minimax_ab_result();
    var v': Node :| is_expansion(v', v, depth - 1) && is_minimax_ab_result(minimax_v, v', old_alpha, beta0);

    if i > 0
    {
      var u': Node :| is_expansion(u', u, depth) && is_partial_minimax_ab_result(old_value, u', i, alpha0, beta0);
      var u'' := replace_child(u', i, v');
      LoopBreakWhiteHelperLemma(u', u'', v, v', i, depth, alpha0, beta0, old_alpha, old_value, alpha, value, minimax_v);
      assert is_expansion(u'', u, depth);
    }
    else
    {
      var u' := replace_child(u, i, v');
      ExpansionReplaceChildLemma(u, u', v, v', i, depth);
      LoopBreakWhiteHelperLemma(u, u', v, v', i, depth, alpha0, beta0, old_alpha, old_value, alpha, value, minimax_v);
    }
  }

  lemma LoopMaintenanceWhiteLemma(u: Node, v: Node, i: nat, depth: nat, alpha0: bounded_int, beta0: bounded_int, old_alpha: bounded_int, old_value: bounded_int, alpha: bounded_int, value: bounded_int, minimax_v: bounded_int)
    requires u.color == White
    requires 0 <= i < |u.children|
    requires depth > 0
    requires v == u.children[i]
    requires alpha0 <= old_alpha < beta0
    requires old_value <= alpha0 ==> old_alpha == alpha0
    requires alpha < beta0
    requires alpha0 < old_value < beta0 ==> old_alpha == old_value
    requires value == max(old_value, minimax_v)
    requires alpha == max(old_alpha, value)
    requires is_minimax_tt_result(minimax_v, v, old_alpha, beta0, depth - 1)
    requires i == 0 ==> old_value == -INFINITY && old_alpha == alpha0
    requires i > 0 ==> exists u': Node :: is_expansion(u', u, depth) && is_partial_minimax_ab_result(old_value, u', i, alpha0, beta0)
    ensures exists u': Node :: is_expansion(u', u, depth) && is_partial_minimax_ab_result(value, u', i + 1, alpha0, beta0)
    ensures i == |u.children| - 1 ==> is_minimax_tt_result(value, u, alpha0, beta0, depth)
  {
    reveal is_minimax_tt_result();
    reveal partial_minimax();
    reveal is_minimax_ab_result();

    var v': Node :| is_expansion(v', v, depth - 1) && is_minimax_ab_result(minimax_v, v', old_alpha, beta0);

    if i > 0
    {
      var u': Node :| is_expansion(u', u, depth) && is_partial_minimax_ab_result(old_value, u', i, alpha0, beta0);
      var u'' := replace_child(u', i, v');
      assert is_expansion(u'', u, depth);
      LoopMaintenanceWhiteHelperLemma(u', u'', v, v', i, depth, alpha0, beta0, old_alpha, old_value, alpha, value, minimax_v);
      if i == |u.children| - 1
      {
        PartialMinimaxAlphaBetaLemma(value, u'', i + 1, alpha0, beta0);
      }
    }
    else
    {
      var u'' := replace_child(u, i, v');
      ExpansionReplaceChildLemma(u, u'', v, v', i, depth);
      LoopMaintenanceWhiteHelperLemma(u, u'', v, v', i, depth, alpha0, beta0, old_alpha, old_value, alpha, value, minimax_v);
      if i == |u.children| - 1
      {
        PartialMinimaxAlphaBetaLemma(value, u'', i + 1, alpha0, beta0);
      }
    }
  }

  lemma LoopMaintenanceBlackLemma(u: Node, v: Node, i: nat, depth: nat, alpha0: bounded_int, beta0: bounded_int, old_beta: bounded_int, old_value: bounded_int, beta: bounded_int, value: bounded_int, minimax_v: bounded_int)
    requires u.color == Black
    requires 0 <= i < |u.children|
    requires depth > 0
    requires v == u.children[i]
    requires alpha0 < old_beta <= beta0
    requires old_value >= beta0 ==> old_beta == beta0
    requires beta > alpha0
    requires alpha0 < old_value < beta0 ==> old_beta == old_value
    requires value == min(old_value, minimax_v)
    requires beta == min(old_beta, value)
    requires is_minimax_tt_result(minimax_v, v, alpha0, old_beta, depth - 1)
    requires i == 0 ==> old_value == INFINITY && old_beta == beta0
    requires i > 0 ==> exists u': Node :: is_expansion(u', u, depth) && is_partial_minimax_ab_result(old_value, u', i, alpha0, beta0)
    ensures exists u': Node :: is_expansion(u', u, depth) && is_partial_minimax_ab_result(value, u', i + 1, alpha0, beta0)
    ensures i == |u.children| - 1 ==> is_minimax_tt_result(value, u, alpha0, beta0, depth)
  {
    reveal is_minimax_tt_result();
    reveal partial_minimax();
    reveal is_minimax_ab_result();
    var v': Node :| is_expansion(v', v, depth - 1) && is_minimax_ab_result(minimax_v, v', alpha0, old_beta);

    if i > 0
    {
      var u': Node :| is_expansion(u', u, depth) && is_partial_minimax_ab_result(old_value, u', i, alpha0, beta0);
      var u'' := replace_child(u', i, v');
      assert is_expansion(u'', u, depth);
      LoopMaintenanceBlackHelperLemma(u', u'', v, v', i, depth, alpha0, beta0, old_beta, old_value, beta, value, minimax_v);
      if i == |u.children| - 1
      {
        PartialMinimaxAlphaBetaLemma(value, u'', i + 1, alpha0, beta0);
      }
    }
    else
    {
      var u'' := replace_child(u, i, v');
      ExpansionReplaceChildLemma(u, u'', v, v', i, depth);
      LoopMaintenanceBlackHelperLemma(u, u'', v, v', i, depth, alpha0, beta0, old_beta, old_value, beta, value, minimax_v);
      if i == |u.children| - 1
      {
        PartialMinimaxAlphaBetaLemma(value, u'', i + 1, alpha0, beta0);
      }
    }
  }

  lemma LoopMaintenanceWhiteHelperLemma(u': Node, u'': Node, v: Node, v': Node, i: nat, depth: nat, alpha0: bounded_int, beta0: bounded_int, old_alpha: bounded_int, old_value: bounded_int, alpha: bounded_int, value: bounded_int, minimax_v: bounded_int)
    requires u'.color == White
    requires 0 <= i < |u'.children|
    requires |u'.children| == |u''.children|
    requires u'' == replace_child(u', i, v')
    requires alpha < beta0

    requires old_value <= alpha0 ==> old_alpha == alpha0
    requires alpha0 <= old_alpha < beta0
    requires alpha0 < old_value < beta0 ==> old_alpha == old_value

    requires value == max(old_value, minimax_v)
    requires alpha == max(old_alpha, value)
    requires is_minimax_ab_result(minimax_v, v', old_alpha, beta0)
    requires is_partial_minimax_ab_result(old_value, u', i, alpha0, beta0)
    ensures  is_partial_minimax_ab_result(value, u'', i + 1, alpha0, beta0)
  {
    reveal is_minimax_ab_result();
    reveal partial_minimax();
    MinimaxMinMaxLemma(u'', i);
  }

  lemma LoopMaintenanceBlackHelperLemma(u': Node, u'': Node, v: Node, v': Node, i: nat, depth: nat, alpha0: bounded_int, beta0: bounded_int, old_beta: bounded_int, old_value: bounded_int, beta: bounded_int, value: bounded_int, minimax_v: bounded_int)
    requires u'.color == Black
    requires 0 <= i < |u'.children|
    requires |u'.children| == |u''.children|
    requires u'' == replace_child(u', i, v')
    requires beta > alpha0
    requires alpha0 < old_beta <= beta0
    requires old_value >= beta0 ==> old_beta == beta0
    requires alpha0 < old_value < beta0 ==> old_beta == old_value
    requires value == min(old_value, minimax_v)
    requires beta == min(old_beta, value)
    requires is_minimax_ab_result(minimax_v, v', alpha0, old_beta)
    requires is_partial_minimax_ab_result(old_value, u', i, alpha0, beta0)
    ensures  is_partial_minimax_ab_result(value, u'', i + 1, alpha0, beta0)
  {
    reveal is_minimax_ab_result();
    reveal partial_minimax();
    MinimaxMinMaxLemma(u'', i);
  }

} // module MinimaxDepthTTPModule

// Implementation of the MT-SSS* / negamax-Plaat algorithm from the paper
// "Best-first Fixed-depth Minimax algorithms" by Plaat et al. (1996).
abstract module NegamaxTTPModule
{
  import opened Definitions
  import opened Lemmas

  datatype PlaatTableEntry = PlaatTableEntry_(lowerbound: bounded_int, upperbound: bounded_int)
  type PlaatTranspositionTable = map<Node, PlaatTableEntry>

  ghost predicate is_valid_table_entry(t: PlaatTableEntry, u: Node)
  {
    (t.upperbound < INFINITY ==> t.upperbound >= negamax(u)) &&
    (t.lowerbound > -INFINITY ==> t.lowerbound <= negamax(u))
  }

  ghost predicate is_valid_table(T: PlaatTranspositionTable)
  {
    forall u | u in T.Keys :: is_valid_table_entry(T[u], u)
  }

  lemma TableLookupReturnLemma(u: Node, alpha: bounded_int, beta: bounded_int, t: PlaatTableEntry, T: PlaatTranspositionTable)
    requires is_valid_table(T)
    requires u in T.Keys
    requires t == T[u]
    requires alpha < beta
    requires (t.lowerbound >= beta) || (t.upperbound <= alpha)
    ensures t.lowerbound >= beta ==> is_negamax_ab_result(t.lowerbound, u, alpha, beta)
    ensures t.upperbound <= alpha ==> is_negamax_ab_result(t.upperbound, u, alpha, beta)
  {
    reveal is_negamax_ab_result();
    if t.lowerbound >= beta
    {
      assert t.lowerbound > -INFINITY;
    }
    if t.upperbound <= alpha
    {
      assert t.upperbound < INFINITY;
    }
  }

  lemma TableUpdateLemma(result: bounded_int, u: Node, alpha0: bounded_int, beta0: bounded_int, T: PlaatTranspositionTable)
    requires alpha0 < beta0
    requires is_valid_table(T)
    requires is_negamax_ab_result(result, u, alpha0, beta0)
    ensures
      var t := if u in T then T[u] else PlaatTableEntry_(-INFINITY, INFINITY);
      var lower := if result > alpha0 then result else t.lowerbound;
      var upper := if result < beta0 then result else t.upperbound;
      is_valid_table(T[u := PlaatTableEntry_(lower, upper)])
  {
    reveal is_negamax_ab_result();
  }

  class NegamaxTTPAlgorithm
  {
    var T: PlaatTranspositionTable

    // Implementation of the MT-SSS* / negamax version of Plaat et al. 1996.
    method Negamax(u: Node, alpha0: bounded_int, beta0: bounded_int) returns (result: bounded_int)
      requires turn_based(u)
      requires alpha0 < beta0
      requires is_valid_table(T)
      modifies this`T
      ensures is_negamax_ab_result(result, u, alpha0, beta0)
      ensures is_valid_table(T)
      decreases u
    {
      var alpha := alpha0;
      var beta := beta0;

      // Check if position is in the transposition table
      if u in T
      {
        var t := T[u];
        if t.lowerbound >= beta
        {
          TableLookupReturnLemma(u, alpha, beta, t, T);
          return t.lowerbound;
        }
        if t.upperbound <= alpha
        {
          TableLookupReturnLemma(u, alpha, beta, t, T);
          return t.upperbound;
        }
      }

      if |u.children| == 0
      {
        NoChildrenReturnLemma(u, alpha0, beta0);
        result := color(u) * u.eval;
      }
      else
      {
        var value: bounded_int := -INFINITY;

        for i := 0 to |u.children|
          invariant turn_based(u)
          invariant is_valid_table(T)
          invariant 0 <= i <= |u.children|
          invariant alpha0 <= alpha < beta0
          invariant value <= alpha0 ==> alpha == alpha0
          invariant alpha0 < value < beta0 ==> value == alpha
          invariant i == 0 ==> value == -INFINITY && alpha == alpha0
          invariant i > 0 ==> is_partial_negamax_ab_result(value, u, i, alpha0, beta0)
          invariant i == |u.children| ==> is_negamax_ab_result(value, u, alpha0, beta0)
        {
          ghost var old_alpha := alpha;
          ghost var old_value := value;

          var v := u.children[i];
          var negamax_v := Negamax(v, -beta0, -alpha);
          value := max(value, -negamax_v);
          alpha := max(alpha, value);

          if alpha >= beta0
          {
            LoopBreakLemma(u, v, i, alpha0, beta0, old_alpha, old_value, alpha, value, negamax_v);
            break;
          }
          LoopMaintenanceLemma(u, v, i, alpha0, beta0, old_alpha, old_value, alpha, value, negamax_v);
        }
        result := value;
      }

      assert result > alpha0 || result < beta0;

      // Update the transposition table
      TableUpdateLemma(result, u, alpha0, beta0, T);
      var t := if u in T then T[u] else PlaatTableEntry_(-INFINITY, INFINITY);
      var lower := if result > alpha0 then result else t.lowerbound;
      var upper := if result < beta0 then result else t.upperbound;
      T := T[u := PlaatTableEntry_(lower, upper)];

      return result;
    }
  }

  lemma LoopBreakLemma(u: Node, v: Node, i: nat, alpha0: bounded_int, beta0: bounded_int, old_alpha: bounded_int, old_value: bounded_int, alpha: bounded_int, value: bounded_int, negamax_v: bounded_int)
    requires turn_based(u)
    requires 0 <= i < |u.children|
    requires v == u.children[i]
    requires alpha >= beta0
    requires alpha0 <= old_alpha < beta0
    requires value == max(old_value, -negamax_v)
    requires alpha == max(old_alpha, value)
    requires is_negamax_ab_result(negamax_v, v, -beta0, -old_alpha)
    requires i == 0 ==> old_value == -INFINITY && old_alpha == alpha0
    requires i > 0 ==> is_partial_negamax_ab_result(old_value, u, i, alpha0, beta0)
    ensures is_negamax_ab_result(value, u, alpha0, beta0)
  {
    reveal partial_negamax();
    reveal is_negamax_ab_result();

    ChildrenAppendLemma(u, i);
    PartialNegamaxLemma(u);
    PartialNegamaxUpperBoundLemma(u, i + 1);
  }

  lemma LoopMaintenanceLemma(u: Node, v: Node, i: nat, alpha0: bounded_int, beta0: bounded_int, old_alpha: bounded_int, old_value: bounded_int, alpha: bounded_int, value: bounded_int, negamax_v: bounded_int)
    requires turn_based(u)
    requires 0 <= i < |u.children|
    requires v == u.children[i]
    requires alpha0 <= old_alpha < beta0
    requires old_value <= alpha0 ==> old_alpha == alpha0
    requires alpha < beta0
    requires alpha0 < old_value < beta0 ==> old_alpha == old_value
    requires value == max(old_value, -negamax_v)
    requires alpha == max(old_alpha, value)
    requires is_negamax_ab_result(negamax_v, v, -beta0, -old_alpha)
    requires i == 0 ==> old_value == -INFINITY && old_alpha == alpha0
    requires i > 0 ==> is_partial_negamax_ab_result(old_value, u, i, alpha0, beta0)
    ensures is_partial_negamax_ab_result(value, u, i + 1, alpha0, beta0)
    ensures i == |u.children| - 1 ==> is_negamax_ab_result(value, u, alpha0, beta0)
  {
    reveal partial_negamax();
    reveal is_negamax_ab_result();

    ChildrenAppendLemma(u, i);
    if i == |u.children| - 1
    {
      PartialNegamaxLemma(u);
    }
  }

} // module NegamaxTTPModule

// Implementation of the depth-limited MT-SSS* / negamax-Plaat algorithm from the paper
// "Best-first Fixed-depth Minimax algorithms" by Plaat et al. (1996).
abstract module NegamaxDepthTTPModule
{
  import opened Definitions
  import opened Lemmas
  import opened ExpansionModule

  ghost predicate is_negamax_tt_result(value: bounded_int, u: Node, alpha: bounded_int, beta: bounded_int, depth: nat)
  {
    exists u': Node :: is_expansion(u', u, depth) && is_negamax_ab_result(value, u', alpha, beta)
  }

  datatype PlaatTableEntry = PlaatTableEntry_(lowerbound: bounded_int, upperbound: bounded_int, depth: nat)
  type PlaatTranspositionTable = map<Node, PlaatTableEntry>

  ghost predicate is_valid_table_entry(t: PlaatTableEntry, u: Node)
  {
    (t.upperbound < INFINITY ==> exists u': Node :: is_expansion(u', u, t.depth) && t.upperbound >= negamax(u')) &&
    (t.lowerbound > -INFINITY ==> exists u': Node :: is_expansion(u', u, t.depth) && t.lowerbound <= negamax(u'))
  }

  ghost predicate is_valid_table(T: PlaatTranspositionTable)
  {
    forall u | u in T.Keys :: is_valid_table_entry(T[u], u)
  }

  lemma TableLookupReturnLemma(u: Node, alpha: bounded_int, beta: bounded_int, depth: nat, t: PlaatTableEntry, T: PlaatTranspositionTable)
    requires is_valid_table(T)
    requires u in T.Keys
    requires t == T[u]
    requires t.depth >= depth
    requires alpha < beta
    ensures t.lowerbound >= beta ==> is_negamax_tt_result(t.lowerbound, u, alpha, beta, depth)
    ensures t.upperbound <= alpha ==> is_negamax_tt_result(t.upperbound, u, alpha, beta, depth)
  {
    reveal is_negamax_ab_result();
    if t.lowerbound >= beta
    {
      assert t.lowerbound > -INFINITY;
      var u': Node :| is_expansion(u', u, t.depth) && t.lowerbound <= negamax(u');
      ExpansionDecreaseDepthLemma(u', u, t.depth);
      assert is_expansion(u', u, depth);
    }
    if t.upperbound <= alpha
    {
      assert t.upperbound < INFINITY;
      var u': Node :| is_expansion(u', u, t.depth) && t.upperbound >= negamax(u');
      ExpansionDecreaseDepthLemma(u', u, t.depth);
      assert is_expansion(u', u, depth);
    }
  }

  lemma TableUpdateLemma(result: bounded_int, u: Node, alpha0: bounded_int, beta0: bounded_int, depth: nat, T: PlaatTranspositionTable)
    requires alpha0 < beta0
    requires is_valid_table(T)
    requires is_negamax_tt_result(result, u, alpha0, beta0, depth)
    ensures
      var lower := if result > alpha0 then result else -INFINITY;
      var upper := if result < beta0 then result else INFINITY;
      is_valid_table(T[u := PlaatTableEntry_(lower, upper, depth)])
  {
    reveal is_negamax_ab_result();
  }

  class NegamaxDepthTTPAlgorithm
  {
    var T: PlaatTranspositionTable

    // Implementation of the depth-limited MT-SSS* / negamax version of Plaat et al. 1996.
    method Negamax(u: Node, alpha0: bounded_int, beta0: bounded_int, depth: nat) returns (result: bounded_int)
      requires turn_based(u)
      requires alpha0 < beta0
      requires is_valid_table(T)
      modifies this`T
      ensures is_negamax_tt_result(result, u, alpha0, beta0, depth)
      ensures is_valid_table(T)
      decreases depth, u
    {
      var alpha := alpha0;
      var beta := beta0;

      // Check if position is in the transposition table
      if u in T
      {
        var t := T[u];
        if t.depth >= depth
        {
          TableLookupReturnLemma(u, alpha, beta, depth, t, T);
          if t.lowerbound >= beta
          {
            return t.lowerbound;
          }
          if t.upperbound <= alpha
          {
            return t.upperbound;
          }
        }
      }

      if depth == 0 || |u.children| == 0
      {
        DepthZeroReturnLemma(u, depth, alpha0, beta0);
        result := color(u) * u.eval;
      }
      else
      {
        var value: bounded_int := -INFINITY;

        for i := 0 to |u.children|
          invariant turn_based(u)
          invariant is_valid_table(T)
          invariant 0 <= i <= |u.children|
          invariant alpha0 <= alpha < beta0
          invariant value <= alpha0 ==> alpha == alpha0
          invariant alpha0 < value < beta0 ==> value == alpha
          invariant i == 0 ==> value == -INFINITY && alpha == alpha0
          invariant i > 0 ==> exists u': Node :: is_expansion(u', u, depth) && is_partial_negamax_ab_result(value, u', i, alpha0, beta0)
          invariant i == |u.children| ==> is_negamax_tt_result(value, u, alpha0, beta0, depth)
        {
          ghost var old_alpha := alpha;
          ghost var old_value := value;

          var v := u.children[i];
          var negamax_v := Negamax(v, -beta0, -alpha, depth - 1);
          value := max(value, -negamax_v);
          alpha := max(alpha, value);

          if alpha >= beta0
          {
            LoopBreakLemma(u, v, i, depth, alpha0, beta0, old_alpha, old_value, alpha, value, negamax_v);
            break;
          }
          LoopMaintenanceLemma(u, v, i, depth, alpha0, beta0, old_alpha, old_value, alpha, value, negamax_v);
        }
        result := value;
      }

      // Update the transposition table
      TableUpdateLemma(result, u, alpha0, beta0, depth, T);
      var lower := -INFINITY;
      var upper := INFINITY;
      if result > alpha0
      {
        lower := result;
      }
      if result < beta0
      {
        upper := result;
      }
      T := T[u := PlaatTableEntry_(lower, upper, depth)];

      return result;
    }
  }

  lemma DepthZeroReturnLemma(u: Node, depth: nat, alpha0: bounded_int, beta0: bounded_int)
    requires depth == 0 || |u.children| == 0
    ensures is_negamax_tt_result(color(u) * u.eval, u, alpha0, beta0, depth)
  {
    reveal is_negamax_ab_result();
    ghost var u' := truncate_at_depth(u, 0);
    ghost var value := color(u) * u.eval;
    assert is_expansion(u', u, depth);
    assert is_negamax_ab_result(value, u', alpha0, beta0);
  }

  lemma LoopBreakHelperLemma(u: Node, u': Node, v: Node, v': Node, i: nat, depth: nat, alpha0: bounded_int, beta0: bounded_int, old_alpha: bounded_int, old_value: bounded_int, alpha: bounded_int, value: bounded_int, negamax_v: bounded_int)
    requires turn_based(u')
    requires 0 <= i < |u.children|
    requires |u.children| == |u'.children|
    requires u' == replace_child(u, i, v')
    requires alpha >= beta0
    requires alpha0 <= old_alpha < beta0
    requires value == max(old_value, -negamax_v)
    requires alpha == max(old_alpha, value)
    requires is_negamax_ab_result(negamax_v, v', -beta0, -old_alpha)
    requires is_partial_negamax_ab_result(old_value, u, i, alpha0, beta0)
    ensures is_negamax_ab_result(value, u', alpha0, beta0)
  {
    reveal is_negamax_ab_result();
    assert u'.children[..i] == u.children[..i];
    assert partial_negamax(u', i) == partial_negamax(u, i) by { reveal partial_negamax(); }
    assert partial_negamax(u', i) == -minimum'(apply_negamax(u'.children[..i])) by { reveal partial_negamax(); }
    NegamaxMinMaxLemma(u', i);
    assert u'.children[i] == v';
    PartialNegamaxUpperBoundLemma(u', i + 1);
    assert value <= negamax(u');
  }

  lemma LoopBreakLemma(u: Node, v: Node, i: nat, depth: nat, alpha0: bounded_int, beta0: bounded_int, old_alpha: bounded_int, old_value: bounded_int, alpha: bounded_int, value: bounded_int, negamax_v: bounded_int)
    requires turn_based(u)
    requires 0 <= i < |u.children|
    requires depth > 0
    requires v == u.children[i]
    requires alpha >= beta0
    requires alpha0 <= old_alpha < beta0
    requires value == max(old_value, -negamax_v)
    requires alpha == max(old_alpha, value)
    requires is_negamax_tt_result(negamax_v, v, -beta0, -old_alpha, depth - 1)
    requires i == 0 ==> old_value == -INFINITY && old_alpha == alpha0
    requires i > 0 ==> exists u': Node :: is_expansion(u', u, depth) && is_partial_negamax_ab_result(old_value, u', i, alpha0, beta0)
    ensures is_negamax_tt_result(value, u, alpha0, beta0, depth)
  {
    var v': Node :| is_expansion(v', v, depth - 1) && is_negamax_ab_result(negamax_v, v', -beta0, -old_alpha);

    if i > 0
    {
      var u': Node :| is_expansion(u', u, depth) && is_partial_negamax_ab_result(old_value, u', i, alpha0, beta0);
      var u'' := replace_child(u', i, v');
      assert is_expansion(u'', u, depth);
      TurnBasedExpansionLemma(u'', u, depth);
      LoopBreakHelperLemma(u', u'', v, v', i, depth, alpha0, beta0, old_alpha, old_value, alpha, value, negamax_v);
    }
    else
    {
      reveal partial_negamax();
      var u' := replace_child(u, i, v');
      ExpansionReplaceChildLemma(u, u', v, v', i, depth);
      TurnBasedExpansionLemma(u', u, depth);
      LoopBreakHelperLemma(u, u', v, v', i, depth, alpha0, beta0, old_alpha, old_value, alpha, value, negamax_v);
    }
  }

  lemma LoopMaintenanceHelperLemma(u': Node, u'': Node, v: Node, v': Node, i: nat, depth: nat, alpha0: bounded_int, beta0: bounded_int, old_alpha: bounded_int, old_value: bounded_int, alpha: bounded_int, value: bounded_int, negamax_v: bounded_int)
    requires 0 <= i < |u'.children|
    requires |u'.children| == |u''.children|
    requires u'' == replace_child(u', i, v')
    requires alpha < beta0
    requires old_value <= alpha0 ==> old_alpha == alpha0
    requires alpha0 <= old_alpha < beta0
    requires alpha0 < old_value < beta0 ==> old_alpha == old_value
    requires value == max(old_value, -negamax_v)
    requires alpha == max(old_alpha, value)
    requires is_negamax_ab_result(negamax_v, v', -beta0, -old_alpha)
    requires is_partial_negamax_ab_result(old_value, u', i, alpha0, beta0)
    ensures is_partial_negamax_ab_result(value, u'', i + 1, alpha0, beta0)
  {
    reveal is_negamax_ab_result();
    reveal partial_negamax();
    NegamaxMinMaxLemma(u'', i);
  }

  lemma LoopMaintenanceLemma(u: Node, v: Node, i: nat, depth: nat, alpha0: bounded_int, beta0: bounded_int, old_alpha: bounded_int, old_value: bounded_int, alpha: bounded_int, value: bounded_int, negamax_v: bounded_int)
    requires turn_based(u)
    requires 0 <= i < |u.children|
    requires depth > 0
    requires v == u.children[i]
    requires alpha0 <= old_alpha < beta0
    requires old_value <= alpha0 ==> old_alpha == alpha0
    requires alpha < beta0
    requires alpha0 < old_value < beta0 ==> old_alpha == old_value
    requires value == max(old_value, -negamax_v)
    requires alpha == max(old_alpha, value)
    requires is_negamax_tt_result(negamax_v, v, -beta0, -old_alpha, depth - 1)
    requires i == 0 ==> old_value == -INFINITY && old_alpha == alpha0
    requires i > 0 ==> exists u': Node :: is_expansion(u', u, depth) && is_partial_negamax_ab_result(old_value, u', i, alpha0, beta0)
    ensures exists u': Node :: is_expansion(u', u, depth) && is_partial_negamax_ab_result(value, u', i + 1, alpha0, beta0)
    ensures i == |u.children| - 1 ==> is_negamax_tt_result(value, u, alpha0, beta0, depth)
  {
    reveal is_negamax_ab_result();

    var v': Node :| is_expansion(v', v, depth - 1) && is_negamax_ab_result(negamax_v, v', -beta0, -old_alpha);

    if i > 0
    {
      var u': Node :| is_expansion(u', u, depth) && is_partial_negamax_ab_result(old_value, u', i, alpha0, beta0);
      var u'' := replace_child(u', i, v');
      assert is_expansion(u'', u, depth);
      TurnBasedExpansionLemma(u'', u, depth);
      LoopMaintenanceHelperLemma(u', u'', v, v', i, depth, alpha0, beta0, old_alpha, old_value, alpha, value, negamax_v);

      if i == |u.children| - 1
      {
        assert is_partial_negamax_ab_result(value, u'', i + 1, alpha0, beta0);
        PartialNegamaxAlphaBetaLemma(value, u'', i + 1, alpha0, beta0);
      }
    }
    else
    {
      reveal partial_negamax();
      var u' := replace_child(u, i, v');
      ExpansionReplaceChildLemma(u, u', v, v', i, depth);
      LoopMaintenanceHelperLemma(u, u', v, v', i, depth, alpha0, beta0, old_alpha, old_value, alpha, value, negamax_v);
      if i == |u.children| - 1
      {
        TurnBasedExpansionLemma(u', u, depth);
        PartialNegamaxAlphaBetaLemma(value, u', i + 1, alpha0, beta0);
      }
    }
  }
} // module NegamaxDepthTTPModule
