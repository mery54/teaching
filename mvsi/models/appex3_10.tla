-------------------------------- MODULE appex3_10  --------------------------------
(* Maximum of a list f[0..n-1], annotated (algorithm algo:amaximum).
   F, N, M, I of the algorithm are f, n, m, i; f and n are constants,
   i0 and m0 are the initial values of i and m.                              *)
EXTENDS Naturals, Integers, TLC
CONSTANTS n, f, i0, m0
typeInt(u) == u \in Int
Pre == n \in Nat /\ n >= 1 /\ f \in [0..n-1 -> Nat]
ASSUME Pre
(* ran(f[a..b]): the values of f between a and b *)
ran(a, b) == {f[j] : j \in a..b}

---------------------------------------------------------------------
(* --algorithm amaximum {
  variables i = i0, m = m0;
{
l0: assert Pre /\ i = i0 /\ m = m0;
    m := f[0];
l1: assert Pre /\ i = i0 /\ m = f[0];
    i := 1;
l2: assert Pre /\ i = 1 /\ m \in Nat /\ m \in ran(0, i-1)
           /\ \A j \in 0..i-1 : f[j] <= m;
lw: while (i < n) {
    l3: assert Pre /\ i \in 1..n-1 /\ m \in Nat /\ m \in ran(0, i-1)
               /\ \A j \in 0..i-1 : f[j] <= m;
        if (f[i] > m) {
        l4: assert Pre /\ i \in 1..n-1 /\ m \in Nat /\ m \in ran(0, i-1)
                   /\ (\A j \in 0..i-1 : f[j] <= m) /\ f[i] > m;
            m := f[i];
        l5: assert Pre /\ i \in 1..n-1 /\ m \in Nat /\ m \in ran(0, i)
                   /\ \A j \in 0..i : f[j] <= m;
        };
    l6: assert Pre /\ i \in 1..n-1 /\ m \in Nat /\ m \in ran(0, i)
               /\ \A j \in 0..i : f[j] <= m;
        i := i + 1;
    l7: assert Pre /\ i \in 2..n /\ m \in Nat /\ m \in ran(0, i-1)
               /\ \A j \in 0..i-1 : f[j] <= m;
    };
l8: assert Pre /\ i = n /\ m \in Nat /\ m \in ran(0, n-1)
           /\ \A j \in 0..n-1 : f[j] <= m;
}
}
*)
\* BEGIN TRANSLATION (chksum(pcal) = "a0bb9d6c" /\ chksum(tla) = "5d6491d4")
VARIABLES i, m, pc

vars == << i, m, pc >>

Init == (* Global variables *)
        /\ i = i0
        /\ m = m0
        /\ pc = "l0"

l0 == /\ pc = "l0"
      /\ Assert(Pre /\ i = i0 /\ m = m0, 
                "Failure of assertion at line 17, column 5.")
      /\ m' = f[0]
      /\ pc' = "l1"
      /\ i' = i

l1 == /\ pc = "l1"
      /\ Assert(Pre /\ i = i0 /\ m = f[0], 
                "Failure of assertion at line 19, column 5.")
      /\ i' = 1
      /\ pc' = "l2"
      /\ m' = m

l2 == /\ pc = "l2"
      /\ Assert(Pre /\ i = 1 /\ m \in Nat /\ m \in ran(0, i-1)
                /\ \A j \in 0..i-1 : f[j] <= m, 
                "Failure of assertion at line 21, column 5.")
      /\ pc' = "lw"
      /\ UNCHANGED << i, m >>

lw == /\ pc = "lw"
      /\ IF i < n
            THEN /\ pc' = "l3"
            ELSE /\ pc' = "l8"
      /\ UNCHANGED << i, m >>

l3 == /\ pc = "l3"
      /\ Assert(Pre /\ i \in 1..n-1 /\ m \in Nat /\ m \in ran(0, i-1)
                /\ \A j \in 0..i-1 : f[j] <= m, 
                "Failure of assertion at line 24, column 9.")
      /\ IF f[i] > m
            THEN /\ pc' = "l4"
            ELSE /\ pc' = "l6"
      /\ UNCHANGED << i, m >>

l4 == /\ pc = "l4"
      /\ Assert(Pre /\ i \in 1..n-1 /\ m \in Nat /\ m \in ran(0, i-1)
                /\ (\A j \in 0..i-1 : f[j] <= m) /\ f[i] > m, 
                "Failure of assertion at line 27, column 13.")
      /\ m' = f[i]
      /\ pc' = "l5"
      /\ i' = i

l5 == /\ pc = "l5"
      /\ Assert(Pre /\ i \in 1..n-1 /\ m \in Nat /\ m \in ran(0, i)
                /\ \A j \in 0..i : f[j] <= m, 
                "Failure of assertion at line 30, column 13.")
      /\ pc' = "l6"
      /\ UNCHANGED << i, m >>

l6 == /\ pc = "l6"
      /\ Assert(Pre /\ i \in 1..n-1 /\ m \in Nat /\ m \in ran(0, i)
                /\ \A j \in 0..i : f[j] <= m, 
                "Failure of assertion at line 33, column 9.")
      /\ i' = i + 1
      /\ pc' = "l7"
      /\ m' = m

l7 == /\ pc = "l7"
      /\ Assert(Pre /\ i \in 2..n /\ m \in Nat /\ m \in ran(0, i-1)
                /\ \A j \in 0..i-1 : f[j] <= m, 
                "Failure of assertion at line 36, column 9.")
      /\ pc' = "lw"
      /\ UNCHANGED << i, m >>

l8 == /\ pc = "l8"
      /\ Assert(Pre /\ i = n /\ m \in Nat /\ m \in ran(0, n-1)
                /\ \A j \in 0..n-1 : f[j] <= m, 
                "Failure of assertion at line 39, column 5.")
      /\ pc' = "Done"
      /\ UNCHANGED << i, m >>

(* Allow infinite stuttering to prevent deadlock on termination. *)
Terminating == pc = "Done" /\ UNCHANGED vars

Next == l0 \/ l1 \/ l2 \/ lw \/ l3 \/ l4 \/ l5 \/ l6 \/ l7 \/ l8
           \/ Terminating

Spec == Init /\ [][Next]_vars

Termination == <>(pc = "Done")

\* END TRANSLATION

----------------------
(* The annotations as an invariant: at each label, its assertion. *)
inv ==
    /\ typeInt(i) /\ typeInt(m)
    /\ pc \in {"l0","l1","l2","lw","l3","l4","l5","l6","l7","l8","Done"}
    /\ pc="l0" => Pre /\ i = i0 /\ m = m0
    /\ pc="l1" => Pre /\ i = i0 /\ m = f[0]
    /\ pc="l2" => Pre /\ i = 1 /\ m \in Nat /\ m \in ran(0, i-1) /\ \A j \in 0..i-1 : f[j] <= m
    /\ pc="lw" => Pre /\ i \in 1..n /\ m \in Nat /\ m \in ran(0, i-1) /\ \A j \in 0..i-1 : f[j] <= m
    /\ pc="l3" => Pre /\ i \in 1..n-1 /\ m \in Nat /\ m \in ran(0, i-1) /\ \A j \in 0..i-1 : f[j] <= m
    /\ pc="l4" => Pre /\ i \in 1..n-1 /\ m \in Nat /\ m \in ran(0, i-1)
                  /\ (\A j \in 0..i-1 : f[j] <= m) /\ f[i] > m
    /\ pc="l5" => Pre /\ i \in 1..n-1 /\ m \in Nat /\ m \in ran(0, i) /\ \A j \in 0..i : f[j] <= m
    /\ pc="l6" => Pre /\ i \in 1..n-1 /\ m \in Nat /\ m \in ran(0, i) /\ \A j \in 0..i : f[j] <= m
    /\ pc="l7" => Pre /\ i \in 2..n /\ m \in Nat /\ m \in ran(0, i-1) /\ \A j \in 0..i-1 : f[j] <= m
    /\ pc="l8" => Pre /\ i = n /\ m \in Nat /\ m \in ran(0, n-1) /\ \A j \in 0..n-1 : f[j] <= m
(* Partial correctness: at the end, m is the maximum of f. *)
safe == pc = "Done" => m \in ran(0, n-1) /\ \A j \in 0..n-1 : f[j] <= m

----------------------
(* A test list for TLC (amaximum.cfg: f <- ftest) *)
ftest == [j \in 0..5 |-> (5*j + 3) % 7]
=============================================================================
