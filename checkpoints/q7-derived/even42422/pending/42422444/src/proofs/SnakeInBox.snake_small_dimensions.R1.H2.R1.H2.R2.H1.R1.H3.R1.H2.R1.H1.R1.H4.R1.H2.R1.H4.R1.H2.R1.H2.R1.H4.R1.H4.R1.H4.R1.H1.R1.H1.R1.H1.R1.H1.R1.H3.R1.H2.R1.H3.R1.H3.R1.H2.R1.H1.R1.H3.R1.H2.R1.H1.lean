import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
import Mathlib
namespace Q7.Orbit123555
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit123555
namespace Q7.Orbit123555
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit123555
namespace Cert123555
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert123555
namespace Q7.Orbit123555
open Cert123555
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s33991 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1026922976333217803) (lf 972886383511928902) (lf 57349)) (node (lf 783720904639398026) (lf 900814489246040108) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040714443) (lf 1035953265466703962) (lf 16040714443) (lf 16040714443)) (node (lf 8523800639) (lf 5460866824533992112136) (lf 8523800639) (lf 8523800639))) (node (node (lf 1269899) (lf 125351439925259) (lf 1269899) (lf 1269899)) (node (lf 30239992635415) (lf 954863182332723254) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101272277) (lf 1130485979237498892) (lf 15101272277) (lf 15101272277)) (node (lf 3162407) (lf 909801896888844296) (lf 3162407) (lf 3162407))) (node (node (lf 5704491029) (lf 1008892084881113116) (lf 5704491029) (lf 5704491029)) (node (lf 106115691405495) (lf 1026922976736215098) (lf 106115691405495) (lf 106115691405495)) (node (lf 13208400242012121219110) (lf 1103500666028621846) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3424597) (lf 8781559983183671934988) (lf 3424597) (lf 3424597))) (node (node (lf 846763051944411276) (lf 109956934729768) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 98531217785703672605851654) (lf 9150593976835685220424) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 679987) (lf 1130500274902138922) (lf 679987) (lf 679987)) (node (lf 3441023) (lf 107764488110112) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1204359) (lf 109960491647048) (lf 909834882237677636) (lf 1204359)) (node (lf 103915728511117) (lf 94564040491052) (lf 103915728511117) (lf 103915728511117)) (node (lf 14295916739) (lf 1035951068054077536) (lf 14295916739) (lf 14295916739)) (node (lf 3547567) (lf 6124994647185017716744) (lf 3547567) (lf 3547567))) (node (node (lf 1187979) (lf 85767947091996) (lf 1187979) (lf 1187979)) (node (lf 105015642841239) (lf 100062672404534) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510305367) (lf 134699570298892) (lf 6510305367) (lf 6510305367)) (node (lf 3309873) (lf 8781316788803793485836) (lf 3309873) (lf 3309873))) (node (node (lf 12282224791) (lf 1026906484061798428) (lf 12282224791) (lf 12282224791)) (node (lf 106115557171377) (lf 8412670166292385923136) (lf 106115557171377) (lf 106115557171377)) (node (lf 2040039) (lf 1130511268944838682) (lf 2040039) (lf 2040039)) (node (lf 3375461) (lf 7969786154746709934100) (lf 3375461) (lf 3375461))) (node (node (lf 1335331) (lf 6040502312) (lf 1335331) (lf 1335331)) (node (lf 44535120437257) (lf 1117009263874195540) (lf 44535120437257) (lf 44535120437257)) (node (lf 1728691) (lf 1130512369932877872) (lf 1728691) (lf 1728691)) (node (lf 1116978478555529244) (lf 7305703377987562766374) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 172037) (lf 1117009264881107028) (lf 172037) (lf 172037)) (node (lf 16040452263) (lf 1008900882987483180) (lf 16040452263) (lf 16040452263)) (node (lf 9003002018649834406084) (lf 1130484879457419272) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3260687) (lf 972852292208558088) (lf 3260687) (lf 3260687))) (node (node (lf 1140957193) (lf 7822239228152575868956) (lf 1140957193) (lf 1140957193)) (node (lf 34638576115755) (lf 864793389076840506) (lf 34638576115755) (lf 34638576115755)) (node (lf 1585320401054597152) (lf 1130507970007253012) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3244351) (lf 909804095509102604) (lf 3244351) (lf 3244351))) (node (node (lf 118759605043336) (lf 94565113888808) (lf 118759605043336) (lf 118759605043336)) (node (lf 13356277955) (lf 105561572720704) (lf 13356277955) (lf 13356277955)) (node (lf 109412288167125515646877738) (lf 138001460477984) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3539307) (lf 747680006884605974) (lf 3539307) (lf 3539307))) (node (node (lf 335877) (lf 123153758814248) (lf 335877) (lf 335877)) (node (lf 1663051) (lf 1035944469642133588) (lf 1663051) (lf 1663051)) (node (lf 16712130791) (lf 134706147819630) (lf 16712130791) (lf 16712130791)) (node (lf 125351036780551) (lf 972868784883367974) (lf 125351036780551) (lf 125351036780551)))) (node (node (node (lf 1237127) (lf 126453166162010) (lf 1237127) (lf 1237127)) (node (lf 864788446912544912) (lf 837769593363054646) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 103367511405016791359471638) (lf 1103489669972656136) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3244315) (lf 792708306576998408) (lf 3244315) (lf 3244315))) (node (node (lf 5570207763) (lf 864776897476165660) (lf 5570207763) (lf 5570207763)) (node (lf 9224218816401005428890) (lf 9150539925943575281722) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15369789635) (lf 1103473178237517846) (lf 15369789635) (lf 15369789635)) (node (lf 3457353) (lf 7305703363693911605260) (lf 3457353) (lf 3457353))) (node (node (lf 837756402512576650) (lf 102260621656104) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 125908377182403) (lf 9150539933640156676168) (lf 125908377182403) (lf 125908377182403)) (node (lf 69826438291535) (lf 1130500274633703462) (lf 69826438291535) (lf 69826438291535)) (node (lf 3449251) (lf 882806692369694746) (lf 3449251) (lf 3449251))) (node (node (lf 1035927981061849222) (lf 819749698637578284) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436383245) (lf 123153758814294) (lf 5436383245) (lf 5436383245)) (node (lf 1007675) (lf 1130534361507938372) (lf 1007675) (lf 1007675)) (node (lf 1008900880973791243) (lf 7453376415266868084784) (lf 1008900880973791243) (lf 1008900880973791243))))) (node (node (node (node (lf 548869) (lf 102263037575179) (lf 118759604551760) (lf 548869)) (node (lf 1417261) (lf 8486403088396713525292) (lf 1417261) (lf 1417261)) (node (lf 53331750412361) (lf 126450951569498) (lf 53331750412361) (lf 53331750412361)) (node (lf 3187075) (lf 7231754255613330292744) (lf 3187075) (lf 3187075))) (node (node (lf 3020038157) (lf 126452293746699) (lf 3020038157) (lf 3020038157)) (node (lf 11437512784544503578662) (lf 8486457137089800208438) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711950553) (lf 1103473177566429196) (lf 16711950553) (lf 16711950553)) (node (lf 3326247) (lf 5682263784414951669772) (lf 3326247) (lf 3326247))) (node (node (lf 117108525670547) (lf 1008892084881145884) (lf 117108525670547) (lf 117108525670547)) (node (lf 7084410014100092207262) (lf 1116994970223198266) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15504007367) (lf 134700509429786) (lf 15504007367) (lf 15504007367)) (node (lf 3359063) (lf 7231817312605183361044) (lf 3359063) (lf 3359063))) (node (node (lf 990895282651824268) (lf 1035937872303685672) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 8486430125394151096454) (lf 9150611991234194735176) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2007267) (lf 1130511270018580522) (lf 2007267) (lf 2007267)) (node (lf 105562176487435) (lf 118759604551712) (lf 105562176487435) (lf 105562176487435)))) (node (node (node (lf 1335435) (lf 109960223342664) (lf 909835981749305414) (lf 1335435)) (node (lf 1062946280693907596) (lf 1116987273641639980) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 48933972369429) (lf 1035953265735155812) (lf 48933972369429) (lf 48933972369429)) (node (lf 3227913) (lf 675614716265152520) (lf 3227913) (lf 3227913))) (node (node (lf 1695889) (lf 1116978477548240924) (lf 1695889) (lf 1695889)) (node (lf 7010591510958326464662) (lf 1008906379203444790) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8523620439) (lf 1103464382010146836) (lf 8523620439) (lf 8523620439)) (node (lf 3506485) (lf 675616915288408076) (lf 3506485) (lf 3506485))) (node (node (lf 14563860629) (lf 1035913684658733084) (lf 14563860629) (lf 14563860629)) (node (lf 106115624272048) (lf 954868682575216704) (lf 106115624272048) (lf 106115624272048)) (node (lf 2040009) (lf 137999044706330) (lf 2040009) (lf 2040009)) (node (lf 3506533) (lf 882786896194338836) (lf 3506533) (lf 3506533))) (node (node (lf 3422904355) (lf 7114244136) (lf 3422904355) (lf 3422904355)) (node (lf 12101460469257547055112) (lf 1035944469373599828) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 2007253) (lf 1103500667773452336) (lf 2007253) (lf 2007253)) (node (lf 94560953106443) (lf 855785095410728998) (lf 94560953106443) (lf 94560953106443)))) (node (node (node (lf 10000343173) (lf 6040502283) (lf 10000343173) (lf 10000343173)) (node (lf 35737416572945) (lf 1026915281496997932) (lf 35737416572945) (lf 35737416572945)) (node (lf 9003002018649834291348) (lf 1130488177992351752) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3195157) (lf 7305658325498614562824) (lf 3195157) (lf 3195157))) (node (node (lf 2214731785) (lf 8412535038512355262492) (lf 2214731785) (lf 2214731785)) (node (lf 11585104751532957909034) (lf 864793390150582330) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1843416) (lf 1130512368053829652) (lf 1843416) (lf 1843416)) (node (lf 3408193) (lf 828753600296828940) (lf 3408193) (lf 3408193))) (node (node (lf 50031738724379) (lf 864791188308672552) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624729795) (lf 8486529200181396406336) (lf 13624729795) (lf 13624729795)) (node (lf 893035) (lf 138001997414432) (lf 893035) (lf 893035)) (node (lf 3309935) (lf 882787995705966614) (lf 3309935) (lf 3309935))) (node (node (lf 10773348923201055637508) (lf 125352782102568) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 58829979639883) (lf 116556689129556) (lf 58829979639883) (lf 58829979639883)) (node (lf 2039929) (lf 1130514569895690302) (lf 2039929) (lf 2039929)) (node (lf 126453166161960) (lf 909828291207708714) (lf 126453166161960) (lf 126453166161960)))) (node (node (node (lf 40134926016521) (lf 9060728922) (lf 40134926016521) (lf 40134926016521)) (node (lf 417811) (lf 864791190053584950) (lf 417811) (lf 417811)) (node (lf 66526426882133) (lf 1103492968507588616) (lf 66526426882133) (lf 66526426882133)) (node (lf 3440925) (lf 909828288926007304) (lf 3440925) (lf 3440925))) (node (node (lf 3422773267) (lf 8265042150715703230492) (lf 3422773267) (lf 3422773267)) (node (lf 12685107357) (lf 102261695627322) (lf 12685107357) (lf 12685107357)) (node (lf 59930162520133) (lf 1130500273559961622) (lf 59930162520133) (lf 59930162520133)) (node (lf 3342667) (lf 909828289194442764) (lf 3342667) (lf 3342667))) (node (node (lf 15944730714125) (lf 1116994970222805032) (lf 15944730714125) (lf 15944730714125)) (node (lf 954873085387358340) (lf 1035937872303800392) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1958065) (lf 1130507971215212582) (lf 1958065) (lf 1958065)) (node (lf 3187075) (lf 972878684917268506) (lf 3187075) (lf 3187075))) (node (node (lf 26940786663433) (lf 8412553061706957799468) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695823) (lf 125352782102614) (lf 1695823) (lf 1695823)) (node (lf 2056429) (lf 1103500669249847366) (lf 2056429) (lf 2056429)) (node (lf 94566456066059) (lf 882809992917844030) (lf 94566456066059) (lf 94566456066059))))) (node (node (node (node (lf 286739) (lf 1008911876090232843) (lf 891817185193279550) (lf 286739)) (node (lf 3020251149) (lf 954857684774584364) (lf 3020251149) (lf 3020251149)) (node (lf 12396644407632502259728) (lf 8456585306) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3252619) (lf 5682263782215928414216) (lf 3252619) (lf 3252619))) (node (node (lf 95118293049477) (lf 136347898544139) (lf 95118293049477) (lf 95118293049477)) (node (lf 101717107957927) (lf 100061598629942) (lf 101717107957927) (lf 101717107957927)) (node (lf 6107586587) (lf 134702523580428) (lf 6107586587) (lf 6107586587)) (node (lf 3260715) (lf 6493920523659648335884) (lf 3260715) (lf 3260715))) (node (node (lf 1237015) (lf 1116978477548650524) (lf 1237015) (lf 1237015)) (node (lf 864796144030826654) (lf 900825484362317888) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16040911015) (lf 1103475377529241626) (lf 16040911015) (lf 16040911015)) (node (lf 3473755) (lf 882786895388737556) (lf 3473755) (lf 3473755))) (node (node (lf 104464276209814) (lf 116554004594728) (lf 104464276209814) (lf 104464276209814)) (node (lf 1646665) (lf 1117002666804592712) (lf 1646665) (lf 1646665)) (node (lf 2023651) (lf 134701583564842) (lf 2023651) (lf 2023651)) (node (lf 774704906874748956) (lf 891820483057057824) (lf 774704906874748956) (lf 774704906874748956)))) (node (node (node (lf 7158066364012550996100) (lf 109959619084299) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879702699) (lf 1035922479141044268) (lf 11879702699) (lf 11879702699)) (node (lf 1531272257522515988) (lf 1117018060370149476) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3178765) (lf 7231817306008113594376) (lf 3178765) (lf 3178765))) (node (node (lf 1302663) (lf 7822194192156302082076) (lf 1302663) (lf 1302663)) (node (lf 9076653869361651826838) (lf 1026920779055136822) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1576312652178309198) (lf 137998641659924) (lf 1576312652178309198) (lf 1576312652178309198)) (node (lf 3424567) (lf 7231817308207136849932) (lf 3424567) (lf 3424567))) (node (node (lf 12416360585) (lf 837764092583575592) (lf 12416360585) (lf 12416360585)) (node (lf 5033730115) (lf 105560230510656) (lf 5033730115) (lf 5033730115)) (node (lf 59930564976683) (lf 134701314785312) (lf 59930564976683) (lf 59930564976683)) (node (lf 3424615) (lf 7969885233938512265236) (lf 3424615) (lf 3424615))) (node (node (lf 15235080355) (lf 126450683035688) (lf 15235080355) (lf 15235080355)) (node (lf 14564270279) (lf 8412724220483030745172) (lf 14564270279) (lf 14564270279)) (node (lf 8121147479) (lf 134703329247300) (lf 8121147479) (lf 8121147479)) (node (lf 105562176487464) (lf 101166210482214) (lf 105562176487464) (lf 105562176487464)))) (node (node (node (lf 13221666949) (lf 7114244107) (lf 13221666949) (lf 13221666949)) (node (lf 1369129474381381648) (lf 1116987273641803820) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 48934106488855) (lf 1130494775062216712) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162391) (lf 7231889363602151653384) (lf 3162391) (lf 3162391))) (node (node (lf 5436088337) (lf 7379535384781250838556) (lf 5436088337) (lf 5436088337)) (node (lf 103916399583387) (lf 900822186095870010) (lf 103916399583387) (lf 103916399583387)) (node (lf 7181475939) (lf 137998642053140) (lf 7181475939) (lf 7181475939)) (node (lf 3547567) (lf 828755799320117260) (lf 3547567) (lf 3547567))) (node (node (lf 10404369013426366930954) (lf 1008906378532012072) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 15235375299) (lf 1035933475868033088) (lf 15235375299) (lf 15235375299)) (node (lf 892973) (lf 16844980256) (lf 892973) (lf 892973)) (node (lf 3391859) (lf 765696601867157530) (lf 3391859) (lf 3391859))) (node (node (lf 56628540137507) (lf 8456585256) (lf 56628540137507) (lf 56628540137507)) (node (lf 113263322349706) (lf 126450683035734) (lf 113263322349706) (lf 113263322349706)) (node (lf 25233924184) (lf 1130522266477199422) (lf 25233924184) (lf 25233924184)) (node (lf 8456044555) (lf 882806693846089776) (lf 8456044555) (lf 8456044555)))) (node (node (node (lf 9740205152083120300038) (lf 1026943867054456843) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 12282388643) (lf 7822320307239519846454) (lf 12282388643) (lf 12282388643)) (node (lf 53332287332425) (lf 1103500665089097736) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211553) (lf 855758701360300040) (lf 3211553) (lf 3211553))) (node (node (lf 10403111059) (lf 9150485866255372320796) (lf 10403111059) (lf 10403111059)) (node (lf 1564735) (lf 1026922976333479994) (lf 1564735) (lf 1564735)) (node (lf 15369789637) (lf 1130507970141470742) (lf 15369789637) (lf 15369789637)) (node (lf 3178833) (lf 7453340366678639755276) (lf 3178833) (lf 3178833))) (node (node (lf 1279039888305586188) (lf 105559156588584) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1026937276696404100) (lf 1008916274136957000) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 974947) (lf 1130512369261789222) (lf 974947) (lf 974947)) (node (lf 3416479) (lf 792724797103849504) (lf 3416479) (lf 3416479))) (node (node (lf 10994520700901422022666) (lf 864785692227010604) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 7449747535) (lf 136347495776342) (lf 7449747535) (lf 7449747535)) (node (lf 2007261) (lf 1130522267282505802) (lf 2007261) (lf 2007261)) (node (lf 1008906381149601846) (lf 972881985465417790) (lf 1008906381149601846) (lf 1008906381149601846))))) (node (node (node (node (lf 1106053) (lf 105560230330379) (lf 7453376426261984362564) (lf 1106053)) (node (lf 7315234829) (lf 8486457131592242069548) (lf 7315234829) (lf 7315234829)) (node (lf 5704933443) (lf 9150612004428334268512) (lf 5704933443) (lf 5704933443)) (node (lf 3318163) (lf 666607517010395144) (lf 3318163) (lf 3318163))) (node (node (lf 774704907479523466) (lf 864776894657396764) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 101717107859607) (lf 100064014549046) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305045) (lf 1103490769752735756) (lf 15101305045) (lf 15101305045)) (node (lf 3178801) (lf 7305577262904345001996) (lf 3178801) (lf 3178801))) (node (node (lf 1252047979033059334) (lf 1008892085552283676) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 175926223028272) (lf 9150485886046581620800) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407143297191) (lf 138001058578458) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342687) (lf 7305658332095684329492) (lf 3342687) (lf 3342687))) (node (node (lf 1297089471455658000) (lf 1035944469373550632) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 48933703852103) (lf 1008922871206690900) (lf 48933703852103) (lf 48933703852103)) (node (lf 2056403) (lf 1130534359763107882) (lf 2056403) (lf 2056403)) (node (lf 85771235835932) (lf 108857020432416) (lf 85771235835932) (lf 85771235835932)))) (node (node (node (lf 73733) (lf 1008922873824018516) (lf 73733) (lf 73733)) (node (lf 11745452199) (lf 8412724198492798189612) (lf 11745452199) (lf 11745452199)) (node (lf 117112149942421) (lf 16443179131) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293453) (lf 792708304429383688) (lf 3293453) (lf 3293453))) (node (node (lf 1695903) (lf 774704904928591900) (lf 1695903) (lf 1695903)) (node (lf 16711622839) (lf 100064014712886) (lf 16711622839) (lf 16711622839)) (node (lf 6510288977) (lf 1130496974890811412) (lf 6510288977) (lf 6510288977)) (node (lf 3391803) (lf 8781343810401557757964) (lf 3391803) (lf 3391803))) (node (node (lf 101165137297544) (lf 94564040146984) (lf 101165137297544) (lf 101165137297544)) (node (lf 6644359235) (lf 1026926274868363328) (lf 6644359235) (lf 6644359235)) (node (lf 58830516477995) (lf 138000520839200) (lf 58830516477995) (lf 58830516477995)) (node (lf 3391851) (lf 101165136347158) (lf 3391851) (lf 3391851))) (node (node (lf 368675) (lf 1026943867054456872) (lf 368675) (lf 368675)) (node (lf 119310502109321) (lf 8486529211176512684116) (lf 119310502109321) (lf 119310502109321)) (node (lf 8523800631) (lf 138002266783818) (lf 8523800631) (lf 8523800631)) (node (lf 116553870016523) (lf 7453376409769309945894) (lf 116553870016523) (lf 116553870016523)))) (node (node (node (lf 188423) (lf 123151745499147) (lf 188423) (lf 188423)) (node (lf 106114751766673) (lf 837769592020877366) (lf 106114751766673) (lf 106114751766673)) (node (lf 7986667591) (lf 1130500272620437512) (lf 7986667591) (lf 7986667591)) (node (lf 3293463) (lf 828759097586614280) (lf 3293463) (lf 3293463))) (node (node (lf 11879456905) (lf 9150422815860589019164) (lf 11879456905) (lf 11879456905)) (node (lf 102816351084699) (lf 900822187169611834) (lf 102816351084699) (lf 102816351084699)) (node (lf 6913024035) (lf 1103466581167652886) (lf 6913024035) (lf 6913024035)) (node (lf 3260743) (lf 7969759128750899150860) (lf 3260743) (lf 3260743))) (node (node (lf 6862900449933387776138) (lf 100064014286888) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 5704851525) (lf 954873078205808712) (lf 5704851525) (lf 5704851525)) (node (lf 1957999) (lf 138004682096672) (lf 1957999) (lf 1957999)) (node (lf 3252619) (lf 972862187813208090) (lf 3252619) (lf 3252619))) (node (node (lf 10847144912192639614982) (lf 819749696221659180) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7315480645) (lf 1026943867054456918) (lf 7315480645) (lf 7315480645)) (node (lf 2056315) (lf 1103492972534120516) (lf 2056315) (lf 2056315)) (node (lf 900814492802809900) (lf 972878686393663536) (lf 900814492802809900) (lf 900814492802809900)))) (node (node (node (lf 221195) (lf 1117015861950873696) (lf 221195) (lf 221195)) (node (lf 417813) (lf 8486403093894271664182) (lf 417813) (lf 417813)) (node (lf 12691792317210438565960) (lf 1103463281961631756) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3326241) (lf 8781532959386884407304) (lf 3326241) (lf 3326241))) (node (node (lf 7748434236364146507923) (lf 8265096193911231774748) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823216705591) (lf 102263037837370) (lf 69823216705591) (lf 69823216705591)) (node (lf 56631493189671) (lf 1130512368188047382) (lf 56631493189671) (lf 56631493189671)) (node (lf 3293521) (lf 891789697402585100) (lf 3293521) (lf 3293521))) (node (node (lf 103914386186381) (lf 105560230330408) (lf 103914386186381) (lf 103914386186381)) (node (lf 47834058006599) (lf 109959619231816) (lf 47834058006599) (lf 47834058006599)) (node (lf 1007699) (lf 137999850012710) (lf 1007699) (lf 1007699)) (node (lf 3539325) (lf 891806189405683744) (lf 3539325) (lf 3539325))) (node (node (lf 102816082665643) (lf 864785693569187884) (lf 102816082665643) (lf 102816082665643)) (node (lf 647239) (lf 1035951066443415642) (lf 647239) (lf 647239)) (node (lf 1810621) (lf 134706147213392) (lf 1810621) (lf 1810621)) (node (lf 900822189384204346) (lf 972885284000301124) (lf 900822189384204346) (lf 900822189384204346)))))) (node (node (node (node (node (lf 90117) (lf 102261695397899) (lf 1071965575314260038) (lf 90117)) (node (lf 837765199746654346) (lf 900814489514475564) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 16040714439) (lf 125351439925338) (lf 16040714439) (lf 16040714439)) (node (lf 8523735103) (lf 5534653800828964536328) (lf 8523735103) (lf 8523735103))) (node (node (lf 1400971) (lf 1117018059967332363) (lf 1400971) (lf 1400971)) (node (lf 34638307581975) (lf 954863182601158710) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564368585) (lf 1130488178260787212) (lf 14564368585) (lf 14564368585)) (node (lf 3227943) (lf 972852292208951304) (lf 3227943) (lf 3227943))) (node (node (lf 5704425477) (lf 85769021210652) (lf 5704425477) (lf 5704425477)) (node (lf 106115691405487) (lf 1026922978078392378) (lf 106115691405487) (lf 106115691405487)) (node (lf 13208400238163494748198) (lf 1130522263792844822) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3473749) (lf 7305586274501646270484) (lf 3473749) (lf 3473749))) (node (node (lf 990878240020267148) (lf 109957203165224) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 98531217821735768226848774) (lf 1008916276150272072) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13651140118577370775602) (lf 134702523826218) (lf 13651140118577370775602) (lf 13651140118577370775602)) (node (lf 3539327) (lf 108863999754272) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1335431) (lf 1008916276754251848) (lf 972885277557784644) (lf 1335431)) (node (lf 130304007577741) (lf 1008900880974135340) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916691) (lf 1117015860944126048) (lf 14295916691) (lf 14295916691)) (node (lf 3383707) (lf 6493929528659879837704) (lf 3383707) (lf 3383707))) (node (node (lf 1187975) (lf 1008892084880736284) (lf 1187975) (lf 1187975)) (node (lf 100617327796375) (lf 1116992771199811638) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510305359) (lf 137998105182220) (lf 6510305359) (lf 6510305359)) (node (lf 3375413) (lf 6272568601973985820684) (lf 3375413) (lf 3375413))) (node (node (lf 819742003734659206) (lf 9150611967044938924060) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 869299194305118384) (lf 8486457142587358347328) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892553) (lf 1130512368456482842) (lf 1892553) (lf 1892553)) (node (lf 3391845) (lf 101165002522644) (lf 3391845) (lf 3391845))) (node (node (lf 319523) (lf 123151745466408) (lf 319523) (lf 319523)) (node (lf 48933166948361) (lf 116556688965716) (lf 48933166948361) (lf 48933166948361)) (node (lf 9224480056518695862450) (lf 1130514568956166192) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 1116978477548142603) (lf 7453277330577507614758) (lf 1116978477548142603) (lf 1116978477548142603)))) (node (node (node (lf 4630683653) (lf 1117009263874179083) (lf 4630683653) (lf 4630683653)) (node (lf 16040583343) (lf 8486529189186280128556) (lf 16040583343) (lf 16040583343)) (node (lf 9003002018649834406036) (lf 1103464381204840456) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3293455) (lf 828753600028393480) (lf 3293455) (lf 3293455))) (node (node (lf 2214731789) (lf 819740899860201500) (lf 2214731789) (lf 2214731789)) (node (lf 34638576115739) (lf 8265006138411358617658) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101296856) (lf 1103489670777962516) (lf 15101296856) (lf 15101296856)) (node (lf 3277119) (lf 76971182915596) (lf 3277119) (lf 3277119))) (node (node (lf 1269787) (lf 1116987273641295912) (lf 1269787) (lf 1269787)) (node (lf 13624713411) (lf 8412724209487914467392) (lf 13624713411) (lf 13624713411)) (node (lf 109412288176132714901618730) (lf 134703328296992) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3211631) (lf 792716003158392854) (lf 3211631) (lf 3211631))) (node (node (lf 827433) (lf 1035953265466703912) (lf 827433) (lf 827433)) (node (lf 7181262915) (lf 9150621005030519259220) (lf 7181262915) (lf 7181262915)) (node (lf 16712130743) (lf 138004682702958) (lf 16712130743) (lf 16712130743)) (node (lf 125351036780555) (lf 828759099868315690) (lf 125351036780555) (lf 125351036780555)))) (node (node (node (lf 1368199) (lf 7114276875) (lf 1368199) (lf 1368199)) (node (lf 1466419) (lf 837769594705231926) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 1130511267736879112) (lf 1777753) (lf 1777753)) (node (lf 3277083) (lf 7969786148149640167432) (lf 3277083) (lf 3277083))) (node (node (lf 1812127763) (lf 7822320292945868685340) (lf 1812127763) (lf 1812127763)) (node (lf 9224227823600260169882) (lf 954865384040333370) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15369789603) (lf 1130494776001740822) (lf 15369789603) (lf 15369789603)) (node (lf 3490121) (lf 792710505600253964) (lf 3490121) (lf 3490121))) (node (node (lf 1286173) (lf 1008908577555300392) (lf 1286173) (lf 1286173)) (node (lf 125908377215173) (lf 954873080621727816) (lf 125908377215173) (lf 125908377215173)) (node (lf 1648386740300103758) (lf 134702523793446) (lf 1648386740300103758) (lf 1648386740300103758)) (node (lf 3473785) (lf 891813891624452122) (lf 3473785) (lf 3473785))) (node (node (lf 1035927981531652230) (lf 7084387488397454164012) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1495254455284219972) (lf 1035953265466703958) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 2056379) (lf 1130514570432561222) (lf 2056379) (lf 2056379)) (node (lf 1026915279751708683) (lf 891809488611885104) (lf 1026915279751708683) (lf 1026915279751708683))))) (node (node (node (node (lf 155659) (lf 900825487650652224) (lf 130854232637520) (lf 155659)) (node (lf 3288703019) (lf 900814490588217388) (lf 3288703019) (lf 3288703019)) (node (lf 6510223433) (lf 1117019159478976602) (lf 6510223433) (lf 6510223433)) (node (lf 3195139) (lf 7305541231908302716936) (lf 3195139) (lf 3195139))) (node (node (lf 3020136461) (lf 136347495776267) (lf 3020136461) (lf 3020136461)) (node (lf 11437512784544503578646) (lf 954863183674900534) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711885001) (lf 1130494775330652172) (lf 16711885001) (lf 16711885001)) (node (lf 3162411) (lf 666609712812425228) (lf 3162411) (lf 3162411))) (node (node (lf 10537312389) (lf 1026906483659063324) (lf 10537312389) (lf 10537312389)) (node (lf 864796144299327662) (lf 102263037968442) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15504007335) (lf 137999044313114) (lf 15504007335) (lf 15504007335)) (node (lf 3277145) (lf 7305604288900155785236) (lf 3277145) (lf 3277145))) (node (node (lf 10671579287) (lf 109958276907048) (lf 10671579287) (lf 10671579287)) (node (lf 1035937878814244998) (lf 1026930674659786824) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2007251) (lf 1103490771766001706) (lf 2007251) (lf 2007251)) (node (lf 116557292929035) (lf 891817184522125344) (lf 116557292929035) (lf 116557292929035)))) (node (node (node (lf 1335443) (lf 109960491778120) (lf 972886377069412422) (lf 1335443)) (node (lf 8707709976289488486540) (lf 94566456410156) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 46734814781461) (lf 1035953267077333092) (lf 46734814781461) (lf 46734814781461)) (node (lf 3260681) (lf 7969669054559328321544) (lf 3260681) (lf 3260681))) (node (node (lf 1302667) (lf 85770363011100) (lf 1302667) (lf 1302667)) (node (lf 9076653869361651925158) (lf 9150593966940080570422) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8523620431) (lf 1130485979774369812) (lf 8523620431) (lf 8523620431)) (node (lf 3522869) (lf 6272586616372495335436) (lf 3522869) (lf 3522869))) (node (node (lf 12416376969) (lf 1116978477548781596) (lf 12416376969) (lf 12416376969)) (node (lf 106115490054320) (lf 105559156768832) (lf 106115490054320) (lf 106115490054320)) (node (lf 136354878750920) (lf 1103500666297057306) (lf 136354878750920) (lf 136354878750920)) (node (lf 3539301) (lf 7969876226739257507860) (lf 3539301) (lf 3539301))) (node (node (lf 6644129827) (lf 136347495612456) (lf 6644129827) (lf 6644129827)) (node (lf 119310502125765) (lf 116555346821204) (lf 119310502125765) (lf 119310502125765)) (node (lf 2023543) (lf 1130522265537675312) (lf 2023543) (lf 2023543)) (node (lf 100064618266664) (lf 882806693175001126) (lf 100064618266664) (lf 100064618266664)))) (node (node (node (lf 13221568645) (lf 123154362794070) (lf 13221568645) (lf 13221568645)) (node (lf 11215908654132547092496) (lf 1035922479409578028) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 48934106587159) (lf 134699301470216) (lf 48934106587159) (lf 48934106587159)) (node (lf 3227925) (lf 7453232278088559411208) (lf 3227925) (lf 3227925))) (node (node (lf 3288473609) (lf 8486322014807327686684) (lf 3288473609) (lf 3288473609)) (node (lf 11585104751532957909018) (lf 864793391492759610) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101296856) (lf 1103492969312894996) (lf 15101296856) (lf 15101296856)) (node (lf 3440961) (lf 7305658327697637818380) (lf 3440961) (lf 3440961))) (node (node (lf 50031738707987) (lf 900819985864507432) (lf 50031738707987) (lf 50031738707987)) (node (lf 14161600707) (lf 1026926275271098432) (lf 14161600707) (lf 14161600707)) (node (lf 7315742765) (lf 134703730999328) (lf 7315742765) (lf 7315742765)) (node (lf 3342703) (lf 891795194960723990) (lf 3342703) (lf 3342703))) (node (node (lf 1368103) (lf 126450951569448) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 1117009264277127252) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 206716307161176) (lf 134702925742142) (lf 206716307161176) (lf 206716307161176)) (node (lf 9329000488) (lf 972878685991010346) (lf 9329000488) (lf 9329000488)))) (node (node (node (lf 9740061023700435124228) (lf 8456454155) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3959873587) (lf 8412580088802280210486) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348809) (lf 1130514566271811592) (lf 53332287348809) (lf 53332287348809)) (node (lf 3490077) (lf 101164197216264) (lf 3490077) (lf 3490077))) (node (node (lf 5570256915) (lf 8412616103305648078876) (lf 5570256915) (lf 5570256915)) (node (lf 12953559213) (lf 1116994970223034426) (lf 12953559213) (lf 12953559213)) (node (lf 7315693667) (lf 134702523662358) (lf 7315693667) (lf 7315693667)) (node (lf 3391821) (lf 101164465651724) (lf 3391821) (lf 3391821))) (node (node (lf 18143888187405) (lf 102263037575208) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026930679425286276) (lf 109958277021768) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1941681) (lf 1103489671985922086) (lf 1941681) (lf 1941681)) (node (lf 3219847) (lf 7453340374375221149722) (lf 3219847) (lf 3219847))) (node (node (lf 3288670217) (lf 837764095804915756) (lf 3288670217) (lf 3288670217)) (node (lf 5436465227) (lf 126450951569494) (lf 5436465227) (lf 5436465227)) (node (lf 2056413) (lf 1130534361642156102) (lf 2056413) (lf 2056413)) (node (lf 837769590141796363) (lf 891817192172601406) (lf 837769590141796363) (lf 837769590141796363))))) (node (node (node (node (lf 548883) (lf 1026926277217255488) (lf 7969903271426765963326) (lf 548883)) (node (lf 3288702989) (lf 954857685043019820) (lf 3288702989) (lf 3288702989)) (node (lf 1728595) (lf 136347898544218) (lf 1728595) (lf 1728595)) (node (lf 3260675) (lf 666607513789169672) (lf 3260675) (lf 3260675))) (node (node (lf 6346382602072256233604) (lf 774704900767809564) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105015777091751) (lf 1008906378532274230) (lf 105015777091751) (lf 105015777091751)) (node (lf 6107521051) (lf 1130507969470382092) (lf 6107521051) (lf 6107521051)) (node (lf 3309867) (lf 828743704692031500) (lf 3309867) (lf 3309867))) (node (node (lf 1252030384766599174) (lf 85770363420700) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 860289795624386718) (lf 900825484630753344) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 16577781959) (lf 1130496975293464602) (lf 16577781959) (lf 16577781959)) (node (lf 3490139) (lf 891794094777696276) (lf 3490139) (lf 3490139))) (node (node (lf 35736342732817) (lf 116554273030184) (lf 35736342732817) (lf 35736342732817)) (node (lf 44535120453701) (lf 109959619362888) (lf 44535120453701) (lf 44535120453701)) (node (lf 2023635) (lf 138000118448170) (lf 2023635) (lf 2023635)) (node (lf 900805696441352220) (lf 107757508788256) (lf 900805696441352220) (lf 900805696441352220)))) (node (node (node (lf 1089541) (lf 116557292945492) (lf 1089541) (lf 1089541)) (node (lf 11879702695) (lf 94565114265644) (lf 11879702695) (lf 11879702695)) (node (lf 1531270608053633044) (lf 126452293779558) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3195149) (lf 7305604282303086018568) (lf 3195149) (lf 3195149))) (node (node (lf 1433735) (lf 774704903586414620) (lf 1433735) (lf 1433735)) (node (lf 9076653868811560468630) (lf 1035927976967716918) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1576329145255411790) (lf 1103473178103300116) (lf 1576329145255411790) (lf 1576329145255411790)) (node (lf 3473719) (lf 7305604284502109274124) (lf 3473719) (lf 3473719))) (node (node (lf 14563844233) (lf 864785690750451752) (lf 14563844233) (lf 14563844233)) (node (lf 5570601027) (lf 1116998268757917760) (lf 5570601027) (lf 5570601027)) (node (lf 61030076801099) (lf 137999849668640) (lf 61030076801099) (lf 61030076801099)) (node (lf 3457383) (lf 909808493958610964) (lf 3457383) (lf 3457383))) (node (node (lf 12013887651) (lf 7114276904) (lf 12013887651) (lf 12013887651)) (node (lf 119310502125705) (lf 1008922871877861460) (lf 119310502125705) (lf 119310502125705)) (node (lf 8121147447) (lf 134703463465030) (lf 8121147447) (lf 8121147447)) (node (lf 105557411561483) (lf 972878685722574886) (lf 105557411561483) (lf 105557411561483)))) (node (node (node (lf 882786900221427845) (lf 8456421383) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 106114751783085) (lf 94566456573996) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839151175) (lf 1103475376321282056) (lf 5839151175) (lf 5839151175)) (node (lf 3211543) (lf 7305676339897124077576) (lf 3211543) (lf 3211543))) (node (node (lf 5436219409) (lf 837755298369716252) (lf 5436219409) (lf 5436219409)) (node (lf 105015911276715) (lf 8265042167208377647162) (lf 105015911276715) (lf 105015911276715)) (node (lf 6778806339) (lf 1103500665894404116) (lf 6778806339) (lf 6778806339)) (node (lf 3457347) (lf 7010528436916257636364) (lf 3457347) (lf 3457347))) (node (node (lf 10404369013426299748362) (lf 1026920777309929512) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1613893) (lf 1116998268758081600) (lf 1613893) (lf 1613893)) (node (lf 1941733) (lf 134704670638112) (lf 1941733) (lf 1941733)) (node (lf 3424627) (lf 101165404782618) (lf 3424627) (lf 3424627))) (node (node (lf 10846928731713944436742) (lf 136347898544168) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 5436432453) (lf 7114276950) (lf 5436432453) (lf 5436432453)) (node (lf 16712130777) (lf 1130534361105285182) (lf 16712130777) (lf 16712130777)) (node (lf 837764092583575563) (lf 891813893100847152) (lf 837764092583575563) (lf 837764092583575563)))) (node (node (node (lf 13490069641) (lf 1035951068658057312) (lf 13490069641) (lf 13490069641)) (node (lf 12282388627) (lf 900819986804178998) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769429) (lf 1130522262853320712) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244321) (lf 7305793433487435923464) (lf 3244321) (lf 3244321))) (node (node (lf 12013723795) (lf 900805695837372444) (lf 12013723795) (lf 12013723795)) (node (lf 35738356244535) (lf 1035930175722438714) (lf 35738356244535) (lf 35738356244535)) (node (lf 15906676933) (lf 1103489670912180246) (lf 15906676933) (lf 15906676933)) (node (lf 3211601) (lf 7305793435686459179020) (lf 3211601) (lf 3211601))) (node (node (lf 86322065875085) (lf 1008911876090232872) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630279) (lf 1026930672914874440) (lf 1630279) (lf 1630279)) (node (lf 974931) (lf 1103492970520854566) (lf 974931) (lf 974931)) (node (lf 3441021) (lf 101166210138144) (lf 3441021) (lf 3441021))) (node (node (lf 10994736873683535806474) (lf 864785692495446060) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 5302214727) (lf 8456585302) (lf 5302214727) (lf 5302214727)) (node (lf 2007229) (lf 1130534361910591562) (lf 2007229) (lf 2007229)) (node (lf 100064014286859) (lf 891820490707484740) (lf 100064014286859) (lf 100064014286859))))) (node (node (node (node (lf 1204357) (lf 105561572507659) (lf 891820483728162884) (lf 1204357)) (node (lf 11068532859376786292748) (lf 954857686116761644) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5704933395) (lf 1026943868799320160) (lf 5704933395) (lf 5704933395)) (node (lf 3350935) (lf 7969660047360073564168) (lf 3350935) (lf 3350935))) (node (node (lf 774704907278172292) (lf 900805692213231644) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 135802102669479) (lf 1008906378532306998) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101304989) (lf 891789700288266252) (lf 15101304989) (lf 15101304989)) (node (lf 3211569) (lf 7453151215494289850380) (lf 3211569) (lf 3211569))) (node (node (lf 10256777044238822162438) (lf 9150593952646429409308) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 175926223028256) (lf 900825487046672448) (lf 175926223028256) (lf 175926223028256)) (node (lf 9076870067985174806694) (lf 1103486372645683226) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440993) (lf 747678907372978196) (lf 3440993) (lf 3440993))) (node (node (lf 1297089473536073756) (lf 116555346772008) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 44535120453641) (lf 1026937269984608340) (lf 44535120453641) (lf 44535120453641)) (node (lf 2056371) (lf 138001058758704) (lf 2056371) (lf 2056371)) (node (lf 1008892084880637959) (lf 972886377069330464) (lf 1008892084880637959) (lf 1008892084880637959)))) (node (node (node (lf 4630585349) (lf 1026937272333533268) (lf 4630585349) (lf 4630585349)) (node (lf 12819226795) (lf 8486511174787770613804) (lf 12819226795) (lf 12819226795)) (node (lf 121510599237829) (lf 1103458883646619656) (lf 121510599237829) (lf 121510599237829)) (node (lf 3162383) (lf 882780298318970888) (lf 3162383) (lf 3162383))) (node (node (lf 1695919) (lf 9150359765465805717532) (lf 1695919) (lf 1695919)) (node (lf 16711688377) (lf 1116992771602710582) (lf 16711688377) (lf 16711688377)) (node (lf 6510288929) (lf 1130500273425743892) (lf 6510288929) (lf 6510288929)) (node (lf 3440955) (lf 101164465258508) (lf 3440955) (lf 3440955))) (node (node (lf 118757323341960) (lf 1008900880973791272) (lf 118757323341960) (lf 118757323341960)) (node (lf 5570650179) (lf 1035933474257322048) (lf 5570650179) (lf 5570650179)) (node (lf 109412288176133265261609034) (lf 16443179040) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3441003) (lf 891795194289324054) (lf 3441003) (lf 3441003))) (node (node (lf 827427) (lf 1035951066443415592) (lf 827427) (lf 827427)) (node (lf 13490495625) (lf 1026937270387376212) (lf 13490495625) (lf 13490495625)) (node (lf 7986798679) (lf 16443179088) (lf 7986798679) (lf 7986798679)) (node (lf 9060401192) (lf 891803991053746214) (lf 9060401192) (lf 9060401192)))) (node (node (node (lf 319495) (lf 125351037190155) (lf 319495) (lf 319495)) (node (lf 12953460909) (lf 837769592289312822) (lf 12953460909) (lf 12953460909)) (node (lf 5839052823) (lf 134702523547656) (lf 5839052823) (lf 5839052823)) (node (lf 3326231) (lf 7231916385199915925512) (lf 3326231) (lf 3326231))) (node (node (lf 1204243) (lf 837755301054070812) (lf 1204243) (lf 1204243)) (node (lf 9224227824150620029098) (lf 9150485882748046737466) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7181459523) (lf 1130488178931875862) (lf 7181459523) (lf 7181459523)) (node (lf 3293511) (lf 8781415867995595816972) (lf 3293511) (lf 3293511))) (node (node (lf 711654513434574986) (lf 864793387331960872) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 6778593349) (lf 8265096218100487585864) (lf 6778593349) (lf 6778593349)) (node (lf 69826438324327) (lf 1103475378334548006) (lf 69826438324327) (lf 69826438324327)) (node (lf 3375481) (lf 828753601236353050) (lf 3375481) (lf 3375481))) (node (node (lf 127005875298467) (lf 8264961094718503436332) (lf 127005875298467) (lf 127005875298467)) (node (lf 5033730061) (lf 1035951066443415638) (lf 5033730061) (lf 5033730061)) (node (lf 1040507) (lf 134703328395332) (lf 1040507) (lf 1040507)) (node (lf 94564040146951) (lf 7305793455477668479024) (lf 94564040146951) (lf 94564040146951)))) (node (node (node (lf 352267) (lf 1117015860944044043) (lf 352267) (lf 352267)) (node (lf 20669939732) (lf 900819988146356278) (lf 20669939732) (lf 20669939732)) (node (lf 12691900407449987498056) (lf 666609718919331852) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3178789) (lf 7453376393276635529224) (lf 3178789) (lf 3178789))) (node (node (lf 1220629) (lf 954848890023739420) (lf 1220629) (lf 1220629)) (node (lf 1432179870104240182) (lf 8412724206189379584058) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 61029808136231) (lf 1130514567211335702) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342673) (lf 7969885229540465754124) (lf 3342673) (lf 3342673))) (node (node (lf 121506572230797) (lf 1116998268757737512) (lf 121506572230797) (lf 121506572230797)) (node (lf 56630151028807) (lf 8412724213885960978504) (lf 56630151028807) (lf 56630151028807)) (node (lf 1007667) (lf 1103500667102363686) (lf 1007667) (lf 1007667)) (node (lf 3359103) (lf 972870983906312224) (lf 3359103) (lf 3359103))) (node (node (lf 102815948431523) (lf 9150449846254446313516) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731143) (lf 123152416637018) (lf 7449731143) (lf 7449731143)) (node (lf 1126034063100707004) (lf 138004682096720) (lf 1126034063100707004) (lf 1126034063100707004)) (node (lf 102260353220619) (lf 1071964475802632260) (lf 102260353220619) (lf 102260353220619)))))) (node (node (node (node (node (lf 155653) (lf 102263910383674) (lf 111063023091786) (lf 155653)) (node (lf 837764100167843978) (lf 8265042159511796252716) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130855776895174) (lf 1117018059967332442) (lf 130855776895174) (lf 130855776895174)) (node (lf 14093884496544902529086) (lf 5682227753418909384712) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1663115) (lf 125352782102539) (lf 1663115) (lf 1663115)) (node (lf 65425170161703) (lf 8265096208204882935862) (lf 65425170161703) (lf 65425170161703)) (node (lf 16711885013) (lf 134699569905676) (lf 16711885013) (lf 16711885013)) (node (lf 3260711) (lf 1071931485487497224) (lf 3260711) (lf 3260711))) (node (node (lf 10182981046450943836164) (lf 1116978477548617756) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106115691372719) (lf 1035930175990972474) (lf 106115691372719) (lf 106115691372719)) (node (lf 13208400242012120989734) (lf 1103512760656707606) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3490133) (lf 675621313334919188) (lf 3490133) (lf 3490133))) (node (node (lf 990895282651873428) (lf 1008916274136809512) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 98531217821735768159698950) (lf 8486529204579442917448) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2023669) (lf 138001058709546) (lf 2023669) (lf 2023669)) (node (lf 85770966892555) (lf 111063023042592) (lf 85770966892555) (lf 85770966892555)))) (node (node (node (lf 1597575) (lf 1026930675263766600) (lf 1071964470836330564) (lf 1597575)) (node (lf 846773498580123788) (lf 1026915279752052780) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 116562394103954) (lf 123153758896224) (lf 116562394103954) (lf 116562394103954)) (node (lf 3178761) (lf 7231799291609604079624) (lf 3178761) (lf 3178761))) (node (node (lf 1302673) (lf 1026906483658653724) (lf 1302673) (lf 1302673)) (node (lf 105015642742935) (lf 100064014581814) (lf 105015642742935) (lf 105015642742935)) (node (lf 8523620443) (lf 1103500665357533196) (lf 8523620443) (lf 8523620443)) (node (lf 3391797) (lf 7305586270103599759372) (lf 3391797) (lf 3391797))) (node (node (lf 10134659209) (lf 1026906485403975708) (lf 10134659209) (lf 10134659209)) (node (lf 106115624304824) (lf 954868681233039424) (lf 106115624304824) (lf 106115624304824)) (node (lf 2040037) (lf 1130514567479771162) (lf 2040037) (lf 2040037)) (node (lf 3424613) (lf 7231979442191768993812) (lf 3424613) (lf 3424613))) (node (node (lf 352291) (lf 125351037157416) (lf 352291) (lf 352291)) (node (lf 48933703852041) (lf 1008922871206723668) (lf 48933703852041) (lf 48933703852041)) (node (lf 2040053) (lf 134701986218032) (lf 2040053) (lf 2040053)) (node (lf 85770362912779) (lf 792724799251415078) (lf 85770362912779) (lf 85770362912779)))) (node (node (node (lf 565253) (lf 116556688949259) (lf 565253) (lf 565253)) (node (lf 1450033) (lf 1026915280154820652) (lf 1450033) (lf 1450033)) (node (lf 9002984002601856041108) (lf 1130485978969063432) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3326223) (lf 7010510420318724866056) (lf 3326223) (lf 3326223))) (node (node (lf 3288473613) (lf 819740900128636956) (lf 3288473613) (lf 3288473613)) (node (lf 34638576050203) (lf 8412580091001303466042) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101296856) (lf 1130511268542185492) (lf 15101296856) (lf 15101296856)) (node (lf 3350935) (lf 972854491231813644) (lf 3350935) (lf 3350935))) (node (node (lf 32437539397651) (lf 94566456066088) (lf 32437539397651) (lf 32437539397651)) (node (lf 14161584323) (lf 1008911876761583680) (lf 14161584323) (lf 14161584323)) (node (lf 1941613) (lf 138001863180320) (lf 1941613) (lf 1941613)) (node (lf 3244399) (lf 101165136740374) (lf 3244399) (lf 3244399))) (node (node (lf 827437) (lf 125351439925288) (lf 827437) (lf 827437)) (node (lf 7181393995) (lf 1035944470984310868) (lf 7181393995) (lf 7181393995)) (node (lf 16577781943) (lf 1130511271360757822) (lf 16577781943) (lf 16577781943)) (node (lf 126450682626055) (lf 7453277332776530870314) (lf 126450682626055) (lf 126450682626055)))) (node (node (node (lf 1630343) (lf 136347495645191) (lf 1630343) (lf 1630343)) (node (lf 450611) (lf 7379562420672666271798) (lf 450611) (lf 450611)) (node (lf 53332287348821) (lf 1103490769484300296) (lf 53332287348821) (lf 53332287348821)) (node (lf 3375389) (lf 882806691161735176) (lf 3375389) (lf 3375389))) (node (node (lf 3422740499) (lf 900805693153017884) (lf 3422740499) (lf 3422740499)) (node (lf 12953559227) (lf 102260621885498) (lf 12953559227) (lf 12953559227)) (node (lf 15504007363) (lf 1103475377260806166) (lf 15504007363) (lf 15504007363)) (node (lf 3195211) (lf 7969786150348663422988) (lf 3195211) (lf 3195211))) (node (node (lf 18143888236565) (lf 1026922976333217832) (lf 18143888236565) (lf 18143888236565)) (node (lf 125908377182341) (lf 1008916274136924232) (lf 125908377182341) (lf 125908377182341)) (node (lf 1648386740300070990) (lf 101166210834470) (lf 1648386740300070990) (lf 1648386740300070990)) (node (lf 3506553) (lf 909828290133966874) (lf 3506553) (lf 3506553))) (node (node (lf 3288670247) (lf 837764094731173932) (lf 3288670247) (lf 3288670247)) (node (lf 1495254454881517580) (lf 125351439925334) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 1007725) (lf 134703462613062) (lf 1007725) (lf 1007725)) (node (lf 94567328989228) (lf 7969885249331675054128) (lf 94567328989228) (lf 94567328989228))))) (node (node (node (node (lf 286731) (lf 105558888153099) (lf 1071975470918910040) (lf 286731)) (node (lf 26941055131661) (lf 9150485875051465343020) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510223377) (lf 126452293746778) (lf 6510223377) (lf 6510223377)) (node (lf 3219847) (lf 630578719991365640) (lf 3219847) (lf 3219847))) (node (node (lf 80999653353768227677749252) (lf 9060728938) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11437512780695877238806) (lf 9150539923744552026166) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1117015867454554312) (lf 1130496974353940492) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3195179) (lf 6124985642184786214924) (lf 3195179) (lf 3195179))) (node (node (lf 14295474325) (lf 1035913683048022044) (lf 14295474325) (lf 14295474325)) (node (lf 864796144299327646) (lf 1116994970625966138) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 16577847527) (lf 1103473178505953306) (lf 16577847527) (lf 16577847527)) (node (lf 3359067) (lf 7969687075554907602964) (lf 3359067) (lf 3359067))) (node (node (lf 12819095707) (lf 1117002666804314152) (lf 12819095707) (lf 12819095707)) (node (lf 1035941177416278150) (lf 9150620998433449492552) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2007219) (lf 1130512369530224682) (lf 2007219) (lf 2007219)) (node (lf 123154362793995) (lf 104458973855776) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 1597587) (lf 1117002667811340360) (lf 8781623065464292442182) (lf 1597587)) (node (lf 1062952877763674252) (lf 1008900880974168108) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 48933972254741) (lf 1117018059967381604) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293449) (lf 693629111553441800) (lf 3293449) (lf 3293449))) (node (node (lf 1433739) (lf 6715389547731715719196) (lf 1433739) (lf 1433739)) (node (lf 9076653869361651925142) (lf 8486529194683838267446) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8523571287) (lf 1130488178797658132) (lf 8523571287) (lf 8523571287)) (node (lf 3359031) (lf 828747003226963980) (lf 3359031) (lf 3359031))) (node (node (lf 14563860617) (lf 85770363551772) (lf 14563860617) (lf 14563860617)) (node (lf 1597507) (lf 1008911876090413120) (lf 1597507) (lf 1597507)) (node (lf 61030211084363) (lf 1130522264061280282) (lf 61030211084363) (lf 61030211084363)) (node (lf 3359079) (lf 8781532965983954173972) (lf 3359079) (lf 3359079))) (node (node (lf 11476983971) (lf 8456421416) (lf 11476983971) (lf 11476983971)) (node (lf 13490512069) (lf 1117009263874228308) (lf 13490512069) (lf 13490512069)) (node (lf 8523817079) (lf 1130534360165761072) (lf 8523817079) (lf 8523817079)) (node (lf 100059182333963) (lf 891813892429758502) (lf 100059182333963) (lf 100059182333963)))) (node (node (node (lf 10000375941) (lf 123151745466379) (lf 10000375941) (lf 10000375941)) (node (lf 1369121227708629008) (lf 9150620983040286703660) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 5973401671) (lf 137997836353544) (lf 5973401671) (lf 5973401671)) (node (lf 3277077) (lf 747672310303211528) (lf 3277077) (lf 3277077))) (node (node (lf 5435957257) (lf 819740901202378780) (lf 5435957257) (lf 5435957257)) (node (lf 11585104751532957843482) (lf 7822320309438543102010) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1859683) (lf 1130514567077117972) (lf 1859683) (lf 1859683)) (node (lf 3506497) (lf 7453232280287582666764) (lf 3506497) (lf 3506497))) (node (node (lf 10404224881745549475850) (lf 100061329932328) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 15235342531) (lf 9150611986836148224064) (lf 15235342531) (lf 15235342531)) (node (lf 893029) (lf 138002265882656) (lf 893029) (lf 893029)) (node (lf 3482023) (lf 7969885235038023893014) (lf 3482023) (lf 3482023))) (node (node (lf 30239321546787) (lf 126452293746728) (lf 30239321546787) (lf 30239321546787)) (node (lf 13826089098) (lf 123151745499222) (lf 13826089098) (lf 13826089098)) (node (lf 25233924214) (lf 138001460625470) (lf 25233924214) (lf 25233924214)) (node (lf 136348502523944) (lf 7453376411968333201450) (lf 136348502523944) (lf 136348502523944)))) (node (node (node (lf 9740205138888510980100) (lf 1026943867054456839) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3691405347) (lf 8486367065097252634678) (lf 3691405347) (lf 3691405347)) (node (lf 66526963769431) (lf 134699301863432) (lf 66526963769431) (lf 66526963769431)) (node (lf 3522845) (lf 972878683709308936) (lf 3522845) (lf 3522845))) (node (node (lf 10134659219) (lf 8486403079600620503068) (lf 10134659219) (lf 10134659219)) (node (lf 12953559197) (lf 102263037804602) (lf 12953559197) (lf 12953559197)) (node (lf 7315693637) (lf 138001058545686) (lf 7315693637) (lf 7315693637)) (node (lf 3457357) (lf 972878683977744396) (lf 3457357) (lf 3457357))) (node (node (lf 1279039888305635340) (lf 954868679756480552) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 8412670170696942895236) (lf 1117002666804428872) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15973843120) (lf 1130511269750145062) (lf 15973843120) (lf 15973843120)) (node (lf 3375485) (lf 882790194729222170) (lf 3375485) (lf 3375485))) (node (node (lf 1400875) (lf 9150422824656682041388) (lf 1400875) (lf 1400875)) (node (lf 5436465223) (lf 1117019159478976598) (lf 5436465223) (lf 5436465223)) (node (lf 2056381) (lf 134703731048522) (lf 2056381) (lf 2056381)) (node (lf 900819990092513334) (lf 909831590682116158) (lf 900819990092513334) (lf 900819990092513334))))) (node (node (node (node (lf 548899) (lf 1026926274868150283) (lf 972881979022901310) (lf 548899)) (node (lf 7315267629) (lf 8265096202707324796972) (lf 7315267629) (lf 7315267629)) (node (lf 5839167571) (lf 8486529217773582450784) (lf 5839167571) (lf 5839167571)) (node (lf 3285391) (lf 7231790284410349322248) (lf 3285391) (lf 3285391))) (node (node (lf 702640716170477700) (lf 819740897712603164) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 105015777091735) (lf 1026920777310191670) (lf 105015777091735) (lf 105015777091735)) (node (lf 50033349713947) (lf 1103489670241091596) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326251) (lf 7010429357724455305228) (lf 3326251) (lf 3326251))) (node (node (lf 1252047976952643590) (lf 8412724189696705167388) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1581121) (lf 8265042170506912530496) (lf 1581121) (lf 1581121)) (node (lf 16577781927) (lf 1130500273828397082) (lf 16577781927) (lf 16577781927)) (node (lf 3277151) (lf 972858889278324756) (lf 3277151) (lf 3277151))) (node (node (lf 53330676293661) (lf 1008922871206674472) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933166964805) (lf 1117002667207360584) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023603) (lf 1103500667370799146) (lf 2023603) (lf 2023603)) (node (lf 900805696709787676) (lf 972885277557686304) (lf 900805696709787676) (lf 900805696709787676)))) (node (node (node (lf 872488965) (lf 116554004594699) (lf 872488965) (lf 872488965)) (node (lf 12819243183) (lf 1116987273641672748) (lf 12819243183) (lf 12819243183)) (node (lf 1531272257522401300) (lf 1117019159881777254) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3244301) (lf 693629114774667272) (lf 3244301) (lf 3244301))) (node (node (lf 1695879) (lf 774704903854850076) (lf 1695879) (lf 1695879)) (node (lf 12953526455) (lf 1035927978309894198) (lf 12953526455) (lf 12953526455)) (node (lf 1576329144852725838) (lf 1130494775867523092) (lf 1576329144852725838) (lf 1576329144852725838)) (node (lf 3522871) (lf 7453178237092054122508) (lf 3522871) (lf 3522871))) (node (node (lf 14564139157) (lf 954857684640038952) (lf 14564139157) (lf 14564139157)) (node (lf 5033746499) (lf 105561572687936) (lf 5033746499) (lf 5033746499)) (node (lf 61030076801067) (lf 134701583253536) (lf 61030076801067) (lf 61030076801067)) (node (lf 3539303) (lf 972858889278717972) (lf 3539303) (lf 3539303))) (node (node (lf 15235113123) (lf 136347495645224) (lf 15235113123) (lf 15235113123)) (node (lf 13490512009) (lf 9150593983432754987092) (lf 13490512009) (lf 13490512009)) (node (lf 8523800679) (lf 138001998348358) (lf 8523800679) (lf 8523800679)) (node (lf 109960223064104) (lf 7305793449980110340134) (lf 109960223064104) (lf 109960223064104)))) (node (node (node (lf 1105927) (lf 9060728918) (lf 1105927) (lf 1105927)) (node (lf 11879702701) (lf 1116987274044571692) (lf 11879702701) (lf 11879702701)) (node (lf 5839151127) (lf 1130496974085505032) (lf 5839151127) (lf 5839151127)) (node (lf 3227927) (lf 765686708812726280) (lf 3227927) (lf 3227927))) (node (node (lf 9731940489) (lf 837755298638151708) (lf 9731940489) (lf 9731940489)) (node (lf 105015911276699) (lf 8412616119798322495546) (lf 105015911276699) (lf 105015911276699)) (node (lf 7181492323) (lf 1103512760522489876) (lf 7181492323) (lf 7181492323)) (node (lf 3162439) (lf 7305676342096147333132) (lf 3162439) (lf 3162439))) (node (node (lf 102815008792731) (lf 1035927976698888232) (lf 102815008792731) (lf 102815008792731)) (node (lf 4899512387) (lf 105561572851776) (lf 4899512387) (lf 4899512387)) (node (lf 1941677) (lf 138003205521440) (lf 1941677) (lf 1941677)) (node (lf 3473779) (lf 882790193923620890) (lf 3473779) (lf 3473779))) (node (node (lf 10847144904496058220550) (lf 7379517379178834346028) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7315529803) (lf 136347495645270) (lf 7315529803) (lf 7315529803)) (node (lf 16711884985) (lf 1103490773510832196) (lf 16711884985) (lf 16711884985)) (node (lf 864785690750451723) (lf 909828291610361904) (lf 864785690750451723) (lf 864785690750451723)))) (node (node (node (lf 900799099506311300) (lf 123152416636939) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12550824099) (lf 8265042165009354391606) (lf 12550824099) (lf 12550824099)) (node (lf 66526426865737) (lf 1103512759717183496) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277089) (lf 882780299124572168) (lf 3277089) (lf 3277089))) (node (node (lf 14161207443) (lf 954848888681562140) (lf 14161207443) (lf 14161207443)) (node (lf 69823350956091) (lf 102261695660090) (lf 69823350956091) (lf 69823350956091)) (node (lf 1099008066820260036) (lf 1130511268676403222) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3244369) (lf 882782498147827724) (lf 3244369) (lf 3244369))) (node (node (lf 103914386186389) (lf 1026926274868150312) (lf 103914386186389) (lf 103914386186389)) (node (lf 47833655337027) (lf 109958277054536) (lf 47833655337027) (lf 47833655337027)) (node (lf 974899) (lf 1130514568285077542) (lf 974899) (lf 974899)) (node (lf 3473789) (lf 891803990382395424) (lf 3473789) (lf 3473789))) (node (node (lf 10994736881380184383498) (lf 8265006130714777223212) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 647243) (lf 136347898544214) (lf 647243) (lf 647243)) (node (lf 1941725) (lf 134704670638160) (lf 1941725) (lf 1941725)) (node (lf 864793387331960843) (lf 909834889216999492) (lf 864793387331960843) (lf 864793387331960843))))) (node (node (node (node (lf 1335429) (lf 954873081225707592) (lf 7969885260326791331908) (lf 1335429)) (node (lf 103915728511147) (lf 9150539918246993887276) (lf 103915728511147) (lf 103915728511147)) (node (lf 6107619411) (lf 1035951066711900256) (lf 6107619411) (lf 6107619411)) (node (lf 3449251) (lf 5682272789415183171592) (lf 3449251) (lf 3449251))) (node (node (lf 139275) (lf 954848888546983964) (lf 139275) (lf 139275)) (node (lf 135802102669463) (lf 1026920777310224438) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832803997) (lf 1130512367516958732) (lf 14832803997) (lf 14832803997)) (node (lf 3244337) (lf 666609716033650700) (lf 3244337) (lf 3244337))) (node (node (lf 10671546515) (lf 1008892086894460956) (lf 10671546515) (lf 10671546515)) (node (lf 175926222913568) (lf 954868680159297600) (lf 175926222913568) (lf 175926222913568)) (node (lf 1892581) (lf 1130507970409906202) (lf 1892581) (lf 1892581)) (node (lf 3490145) (lf 7969741118750436147220) (lf 3490145) (lf 3490145))) (node (node (lf 10625756967207516209168) (lf 1117009263874179112) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 48933166964745) (lf 1035944469373567060) (lf 48933166964745) (lf 48933166964745)) (node (lf 1859795) (lf 1130507971886301232) (lf 1859795) (lf 1859795)) (node (lf 1008892087498440732) (lf 7969759143044550311974) (lf 1008892087498440732) (lf 1008892087498440732)))) (node (node (node (lf 1409392645) (lf 1035944471588290644) (lf 1409392645) (lf 1409392645)) (node (lf 16040452267) (lf 1008900881645305900) (lf 16040452267) (lf 16040452267)) (node (lf 119311307415701) (lf 1130480481410842632) (lf 119311307415701) (lf 119311307415701)) (node (lf 3211535) (lf 891787497707929608) (lf 3211535) (lf 3211535))) (node (node (lf 7600842271574581133446) (lf 774704906270769180) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 136352328261814) (lf 7379562422871689527354) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510223393) (lf 134702523645972) (lf 6510223393) (lf 6510223393)) (node (lf 3473723) (lf 882782497342226444) (lf 3473723) (lf 3473723))) (node (node (lf 118759605059732) (lf 1026915279751708712) (lf 118759605059732) (lf 118759605059732)) (node (lf 6644392003) (lf 105560230543424) (lf 6644392003) (lf 6644392003)) (node (lf 109412288176133265261609002) (lf 16845832224) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3457387) (lf 82468741054486) (lf 3457387) (lf 3457387))) (node (node (lf 368681) (lf 123152416636968) (lf 368681) (lf 368681)) (node (lf 14564270217) (lf 9150611997831264501844) (lf 14564270217) (lf 14564270217)) (node (lf 7986798647) (lf 16845832272) (lf 7986798647) (lf 7986798647)) (node (lf 123154362794024) (lf 7969885243834116915238) (lf 123154362794024) (lf 123154362794024)))) (node (node (node (lf 581639) (lf 126452897726554) (lf 581639) (lf 581639)) (node (lf 11879686289) (lf 8412553067204515938358) (lf 11879686289) (lf 11879686289)) (node (lf 7986667543) (lf 138001058430984) (lf 7986667543) (lf 7986667543)) (node (lf 3162395) (lf 7305703361494888349704) (lf 3162395) (lf 3162395))) (node (node (lf 1543675923) (lf 864776896402423836) (lf 1543675923) (lf 1543675923)) (node (lf 9224227824150620029082) (lf 900822188511789114) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7181459491) (lf 134700240994326) (lf 7181459491) (lf 7181459491)) (node (lf 3342663) (lf 828759097855049740) (lf 3342663) (lf 3342663))) (node (node (lf 837756402579759242) (lf 900822184887795752) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 55531042054213) (lf 8412670170690432434248) (lf 55531042054213) (lf 55531042054213)) (node (lf 61030076833871) (lf 1130496976098770982) (lf 61030076833871) (lf 61030076833871)) (node (lf 3408249) (lf 765696604417376282) (lf 3408249) (lf 3408249))) (node (node (lf 819750800901554310) (lf 8412535047308448284716) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7315480589) (lf 123152416637014) (lf 7315480589) (lf 7315480589)) (node (lf 1007723) (lf 107760394567748) (lf 1007723) (lf 1007723)) (node (lf 94567328858156) (lf 882802289357127728) (lf 94567328858156) (lf 94567328858156)))) (node (node (node (lf 614411) (lf 123154363039840) (lf 614411) (lf 614411)) (node (lf 1499191) (lf 9150485880549023481910) (lf 1499191) (lf 1499191)) (node (lf 123709622493385) (lf 1130484879725854732) (lf 123709622493385) (lf 123709622493385)) (node (lf 3195173) (lf 891787498379329544) (lf 3195173) (lf 3195173))) (node (node (lf 1946329107) (lf 9150539909450900865052) (lf 1946329107) (lf 1946329107)) (node (lf 1432213955031851066) (lf 9150593969139103825978) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 65427854647335) (lf 134700241387542) (lf 65427854647335) (lf 65427854647335)) (node (lf 3375445) (lf 909804095912099852) (lf 3375445) (lf 3375445))) (node (node (lf 103914386137229) (lf 105561572507688) (lf 103914386137229) (lf 103914386137229)) (node (lf 56630687899719) (lf 8486511190180933402696) (lf 56630687899719) (lf 56630687899719)) (node (lf 811091) (lf 1103512761730449446) (lf 811091) (lf 811091)) (node (lf 3383707) (lf 891809487940616224) (lf 3383707) (lf 3383707))) (node (node (lf 102816082649251) (lf 864785694911365164) (lf 102816082649251) (lf 102816082649251)) (node (lf 909391) (lf 1117015860944044122) (lf 909391) (lf 909391)) (node (lf 8523800687) (lf 1103512765085892696) (lf 8523800687) (lf 8523800687)) (node (lf 102263910252602) (lf 909835988728627270) (lf 102263910252602) (lf 102263910252602)))))) (node (node (node (node (node (lf 286725) (lf 1116994970222805003) (lf 972888582535184458) (lf 286725)) (node (lf 837765199679471754) (lf 8412616112101741101100) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5436465225) (lf 125352782102618) (lf 5436465225) (lf 5436465225)) (node (lf 3162371) (lf 630578716770140168) (lf 3162371) (lf 3162371))) (node (node (lf 1155085) (lf 126450951569419) (lf 1155085) (lf 1155085)) (node (lf 65424633159703) (lf 8412670160794827784246) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101272265) (lf 137998104789004) (lf 15101272265) (lf 15101272265)) (node (lf 3309863) (lf 5534689831825006821388) (lf 3309863) (lf 3309863))) (node (node (lf 10537312403) (lf 85770363387932) (lf 10537312403) (lf 10537312403)) (node (lf 106115691372703) (lf 1035930177333149754) (lf 106115691372703) (lf 106115691372703)) (node (lf 16040911075) (lf 1130534358420930582) (lf 16040911075) (lf 16040911075)) (node (lf 3539285) (lf 828747003763834900) (lf 3539285) (lf 3539285))) (node (node (lf 990895282651873420) (lf 1026930672914726952) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 927851487757353094) (lf 1026930673317609544) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2056437) (lf 1130507971483648042) (lf 2056437) (lf 2056437)) (node (lf 9060024331) (lf 12348686368) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 1204363) (lf 1035937874518523976) (lf 8781623064364780814404) (lf 1204363)) (node (lf 1062952877965025450) (lf 94565114232876) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 1744981) (lf 1117015861346893920) (lf 1744981) (lf 1744981)) (node (lf 3211529) (lf 7305586267904576503816) (lf 3211529) (lf 3211529))) (node (node (lf 1433745) (lf 85769020833820) (lf 1433745) (lf 1433745)) (node (lf 135802505322647) (lf 8412724203990356328502) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510272591) (lf 1130534357749841932) (lf 6510272591) (lf 6510272591)) (node (lf 3424565) (lf 7453160222693544607756) (lf 3424565) (lf 3424565))) (node (node (lf 12416376981) (lf 1035913683316555804) (lf 12416376981) (lf 12416376981)) (node (lf 106115624304816) (lf 9150539929242110165056) (lf 106115624304816) (lf 106115624304816)) (node (lf 1876169) (lf 134700509823002) (lf 1876169) (lf 1876169)) (node (lf 3457381) (lf 7305793440084505690132) (lf 3457381) (lf 3457381))) (node (node (lf 2886000675) (lf 126450683002920) (lf 2886000675) (lf 2886000675)) (node (lf 12101460473106039095364) (lf 1026937269984641108) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 2007269) (lf 138000521101360) (lf 2007269) (lf 2007269)) (node (lf 85771236130844) (lf 7969786164642314584102) (lf 85771236130844) (lf 85771236130844)))) (node (node (node (lf 9463472261) (lf 9060434006) (lf 9463472261) (lf 9463472261)) (node (lf 35737416605737) (lf 9150611975841031946284) (lf 35737416605737) (lf 35737416605737)) (node (lf 9003002017000365523092) (lf 1103466580228128776) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3178773) (lf 7231871349203642138632) (lf 3178773) (lf 3178773))) (node (node (lf 5435957261) (lf 8264961085922410414108) (lf 5435957261) (lf 5435957261)) (node (lf 32439015923739) (lf 8486367067296275890234) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843420) (lf 1103490770289606676) (lf 1843420) (lf 1843420)) (node (lf 3375425) (lf 6272640659568023879692) (lf 3375425) (lf 3375425))) (node (node (lf 50029725442067) (lf 837769590141796392) (lf 50029725442067) (lf 50029725442067)) (node (lf 15235326147) (lf 9150593972437638709312) (lf 15235326147) (lf 15235326147)) (node (lf 7315742821) (lf 134703462531104) (lf 7315742821) (lf 7315742821)) (node (lf 3285391) (lf 7305793441184017317910) (lf 3285391) (lf 3285391))) (node (node (lf 827397) (lf 1117018059967332392) (lf 827397) (lf 827397)) (node (lf 58829174300739) (lf 1117009263874359380) (lf 58829174300739) (lf 58829174300739)) (node (lf 136356019617974) (lf 1130512370872401982) (lf 136356019617974) (lf 136356019617974)) (node (lf 126450682626059) (lf 7969786166841337839658) (lf 126450682626059) (lf 126450682626059)))) (node (node (node (lf 1122313) (lf 136347495645195) (lf 1122313) (lf 1122313)) (node (lf 483379) (lf 864791189785149494) (lf 483379) (lf 483379)) (node (lf 48934106603593) (lf 1130512367248523272) (lf 48934106603593) (lf 48934106603593)) (node (lf 3391773) (lf 891813890416492552) (lf 3391773) (lf 3391773))) (node (node (lf 5570224147) (lf 900805693421453340) (lf 5570224147) (lf 5570224147)) (node (lf 12685107373) (lf 1008908577555529786) (lf 12685107373) (lf 12685107373)) (node (lf 1876069) (lf 1130496975025029142) (lf 1876069) (lf 1876069)) (node (lf 3293515) (lf 882806691430170636) (lf 3293515) (lf 3293515))) (node (node (lf 18143888236557) (lf 102261695397928) (lf 18143888236557) (lf 18143888236557)) (node (lf 1026937276696404162) (lf 1026930672914841672) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 131407076245678) (lf 138001058676774) (lf 131407076245678) (lf 131407076245678)) (node (lf 3539321) (lf 101165405175834) (lf 3539321) (lf 3539321))) (node (node (lf 2751782921) (lf 8264979109117012951084) (lf 2751782921) (lf 2751782921)) (node (lf 1495254455284170764) (lf 1117018059967332438) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 25502367852) (lf 138001997496390) (lf 25502367852) (lf 25502367852)) (node (lf 1116987273641295883) (lf 972874282441506864) (lf 1116987273641295883) (lf 1116987273641295883))))) (node (node (node (node (lf 548875) (lf 105559156588555) (lf 7305793463174249873470) (lf 548875)) (node (lf 59926672416811) (lf 900814491930394668) (lf 59926672416811) (lf 59926672416811)) (node (lf 53331750363153) (lf 136347495776346) (lf 53331750363153) (lf 53331750363153)) (node (lf 3227907) (lf 5534689829625983565832) (lf 3227907) (lf 3227907))) (node (node (lf 95118293082253) (lf 8456585227) (lf 95118293082253) (lf 95118293082253)) (node (lf 105015777091763) (lf 954863185017077814) (lf 105015777091763) (lf 105015777091763)) (node (lf 6107586635) (lf 1130500272888872972) (lf 6107586635) (lf 6107586635)) (node (lf 3244331) (lf 6272559594774731063308) (lf 3244331) (lf 3244331))) (node (node (lf 954848892909928580) (lf 85769021243420) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 864796144299262110) (lf 7822320312737077985344) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 16040911047) (lf 1130494776270176282) (lf 16040911047) (lf 16040911047)) (node (lf 3391835) (lf 101165002129428) (lf 3391835) (lf 3391835))) (node (node (lf 12819095703) (lf 109959619084328) (lf 12819095703) (lf 12819095703)) (node (lf 1035941177349128326) (lf 1035937873914544200) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2056439) (lf 1130514568553513002) (lf 2056439) (lf 2056439)) (node (lf 85770966990876) (lf 972881979022753824) (lf 85770966990876) (lf 85770966990876)))) (node (node (node (lf 1597603) (lf 109960223506504) (lf 8781623067663315697738) (lf 1597603)) (node (lf 1062952877965025420) (lf 1026915279752085548) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1531272257522516036) (lf 125352782151780) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3326217) (lf 828747002958528520) (lf 3326217) (lf 3326217))) (node (node (lf 1695883) (lf 7379472334386467536924) (lf 1695883) (lf 1695883)) (node (lf 9076626847213796245654) (lf 1026920777712959542) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8523571279) (lf 134700106776596) (lf 8523571279) (lf 8523571279)) (node (lf 3408183) (lf 7010456379322219577356) (lf 3408183) (lf 3408183))) (node (node (lf 14564139159) (lf 1116978477951549468) (lf 14564139159) (lf 14564139159)) (node (lf 4765294659) (lf 1026926274868330560) (lf 4765294659) (lf 4765294659)) (node (lf 61030211084331) (lf 1130534358689366042) (lf 61030211084331) (lf 61030211084331)) (node (lf 3408231) (lf 891794095449096212) (lf 3408231) (lf 3408231))) (node (node (lf 12013854883) (lf 125351037190184) (lf 12013854883) (lf 12013854883)) (node (lf 110514274869385) (lf 116556688998484) (lf 110514274869385) (lf 110514274869385)) (node (lf 8121147495) (lf 138001461477438) (lf 8121147495) (lf 8121147495)) (node (lf 102258474024971) (lf 909828290939273254) (lf 102258474024971) (lf 102258474024971)))) (node (node (node (lf 13221601413) (lf 126450683002891) (lf 13221601413) (lf 13221601413)) (node (lf 1369129474381414416) (lf 1035922480751755308) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 5973401623) (lf 1103473177297993736) (lf 5973401623) (lf 5973401623)) (node (lf 3293461) (lf 7969741112153366380552) (lf 3293461) (lf 3293461))) (node (node (lf 3288604689) (lf 819740902544556060) (lf 3288604689) (lf 3288604689)) (node (lf 11585104749883086422042) (lf 900822185827434554) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6913040483) (lf 134700107169812) (lf 6913040483) (lf 6913040483)) (node (lf 3522881) (lf 747674509326467084) (lf 3522881) (lf 3522881))) (node (node (lf 10404368996933625331722) (lf 100061598367784) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 14161633475) (lf 1026926276613275712) (lf 14161633475) (lf 14161633475)) (node (lf 7315693613) (lf 16442327072) (lf 7315693613) (lf 7315693613)) (node (lf 3359091) (lf 972859988790345750) (lf 3359091) (lf 3359091))) (node (node (lf 56628540153895) (lf 136347495776296) (lf 56628540153895) (lf 56628540153895)) (node (lf 13624688778) (lf 125351037190230) (lf 13624688778) (lf 13624688778)) (node (lf 206716307161176) (lf 1103500668712976446) (lf 206716307161176) (lf 206716307161176)) (node (lf 136347495235595) (lf 891806190077001770) (lf 136347495235595) (lf 136347495235595)))) (node (node (node (lf 79791760605864921497911300) (lf 1026943869403299936) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12550856883) (lf 864791191127326774) (lf 12550856883) (lf 12550856883)) (node (lf 66526426882121) (lf 137997836746760) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178785) (lf 7231979435594699227144) (lf 3178785) (lf 3178785))) (node (node (lf 10403094675) (lf 900805694495195164) (lf 10403094675) (lf 10403094675)) (node (lf 12684992669) (lf 1008908577555562554) (lf 12684992669) (lf 12684992669)) (node (lf 1603340847750594628) (lf 1103486372377247766) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3490125) (lf 7305766414088694906892) (lf 3490125) (lf 3490125))) (node (node (lf 1279038238836817932) (lf 105558888153128) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1026937276495052932) (lf 109959619199048) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1007735) (lf 1103490771497566246) (lf 1007735) (lf 1007735)) (node (lf 3391869) (lf 891797393983979546) (lf 3391869) (lf 3391869))) (node (node (lf 58827831877675) (lf 837764097147093036) (lf 58827831877675) (lf 58827831877675)) (node (lf 663631) (lf 126452293746774) (lf 663631) (lf 663631)) (node (lf 2007277) (lf 138002265931850) (lf 2007277) (lf 2007277)) (node (lf 100064618528822) (lf 104465953325118) (lf 100064618528822) (lf 100064618528822))))) (node (node (node (node (lf 77978150488493595035746308) (lf 105560230330375) (lf 8781623061066245931070) (lf 77978150488493595035746308)) (node (lf 59926672416781) (lf 8412670155297269645356) (lf 59926672416781) (lf 59926672416781)) (node (lf 6107603027) (lf 1026943867457142880) (lf 6107603027) (lf 6107603027)) (node (lf 3293443) (lf 7305577260705321746440) (lf 3293443) (lf 3293443))) (node (node (lf 774698310208405636) (lf 837755296490520604) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 135802505339063) (lf 100062672371766) (lf 135802505339063) (lf 135802505339063)) (node (lf 12765696388194831515674) (lf 1130511268005314572) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3391789) (lf 7231790286609372577804) (lf 3391789) (lf 3391789))) (node (node (lf 10256777044238822162438) (lf 8486511165991677591580) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 35738356162593) (lf 8412616123096857378880) (lf 35738356162593) (lf 35738356162593)) (node (lf 15503777959) (lf 134702523695130) (lf 15503777959) (lf 15503777959)) (node (lf 3318163) (lf 828753600833699860) (lf 3318163) (lf 3318163))) (node (node (lf 1297071879269613584) (lf 1026937269984591912) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 40136939708425) (lf 116554273046612) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056419) (lf 1130522265135022122) (lf 2056419) (lf 2056419)) (node (lf 85767946993675) (lf 909835981346619424) (lf 85767946993675) (lf 85767946993675)))) (node (node (node (lf 1409359877) (lf 116554273030155) (lf 1409359877) (lf 1409359877)) (node (lf 16040468655) (lf 94566456442924) (lf 16040468655) (lf 16040468655)) (node (lf 119311307530437) (lf 136347898544234) (lf 119311307530437) (lf 119311307530437)) (node (lf 3260685) (lf 747672307484590088) (lf 3260685) (lf 3260685))) (node (node (lf 1433759) (lf 8412490002516081475612) (lf 1433759) (lf 1433759)) (node (lf 136902151184567) (lf 1116992771199942710) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843297) (lf 1103475377126588436) (lf 1843297) (lf 1843297)) (node (lf 3359035) (lf 7969687071156861091852) (lf 3359035) (lf 3359035))) (node (node (lf 14564139145) (lf 94563771711528) (lf 14564139145) (lf 14564139145)) (node (lf 5570617411) (lf 1008911876090445888) (lf 5570617411) (lf 5570617411)) (node (lf 61030076604459) (lf 138000118136864) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359083) (lf 693636811356061718) (lf 3359083) (lf 3359083))) (node (node (lf 335907) (lf 8456454184) (lf 335907) (lf 335907)) (node (lf 14564270277) (lf 1008922873220038740) (lf 14564270277) (lf 14564270277)) (node (lf 8523800663) (lf 134703731900490) (lf 8523800663) (lf 8523800663)) (node (lf 116557292929064) (lf 882796791798988838) (lf 116557292929064) (lf 116557292929064)))) (node (node (node (lf 73735) (lf 8456421387) (lf 73735) (lf 73735)) (node (lf 12953460911) (lf 7379535399074901999670) (lf 12953460911) (lf 12953460911)) (node (lf 47834326425623) (lf 1103478674856214536) (lf 47834326425623) (lf 47834326425623)) (node (lf 3277079) (lf 7969759126551875895304) (lf 3277079) (lf 3277079))) (node (node (lf 11879456909) (lf 837755299711893532) (lf 11879456909) (lf 11879456909)) (node (lf 105015911211163) (lf 8486403096093294919738) (lf 105015911211163) (lf 105015911211163)) (node (lf 6913024067) (lf 1130534358286712852) (lf 6913024067) (lf 6913024067)) (node (lf 3227975) (lf 7453250294686092181516) (lf 3227975) (lf 3227975))) (node (node (lf 102814874558611) (lf 100062672109608) (lf 102814874558611) (lf 102814874558611)) (node (lf 6778560579) (lf 954873077937373256) (lf 6778560579) (lf 6778560579)) (node (lf 15906676909) (lf 134706147213344) (lf 15906676909) (lf 15906676909)) (node (lf 3506547) (lf 891797393312579610) (lf 3506547) (lf 3506547))) (node (node (lf 10847144912192706764806) (lf 7822239236948668891180) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 5436432397) (lf 8456454230) (lf 5436432397) (lf 5436432397)) (node (lf 1121531563521802424) (lf 1130512371275055172) (lf 1121531563521802424) (lf 1121531563521802424)) (node (lf 900814492534374444) (lf 101166881570864) (lf 900814492534374444) (lf 900814492534374444)))) (node (node (node (lf 106507) (lf 1117015860944044039) (lf 106507) (lf 106507)) (node (lf 837769598262853778) (lf 8412616117599299239990) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526963769417) (lf 1130534357481406472) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293473) (lf 7969876220142187741192) (lf 3293473) (lf 3293473))) (node (node (lf 12013756563) (lf 954848888949997596) (lf 12013756563) (lf 12013756563)) (node (lf 69823350956087) (lf 1116994970223067194) (lf 69823350956087) (lf 69823350956087)) (node (lf 1892455) (lf 1103490770423824406) (lf 1892455) (lf 1892455)) (node (lf 3260753) (lf 7453376395475658784780) (lf 3260753) (lf 3260753))) (node (node (lf 121506572230805) (lf 1035933474257109032) (lf 121506572230805) (lf 121506572230805)) (node (lf 56629748359235) (lf 1117002666804461640) (lf 56629748359235) (lf 56629748359235)) (node (lf 1007715) (lf 134701315129382) (lf 1007715) (lf 1007715)) (node (lf 3506557) (lf 91264834125856) (lf 3506557) (lf 3506557))) (node (node (lf 10994736881380117200906) (lf 8412580083304722071596) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7449731147) (lf 1026943867054456922) (lf 7449731147) (lf 7449731147)) (node (lf 1941693) (lf 138003205521488) (lf 1941693) (lf 1941693)) (node (lf 900822189115768890) (lf 107764488208452) (lf 900822189115768890) (lf 900822189115768890))))) (node (node (node (node (lf 1597573) (lf 109960223178824) (lf 8781541999571487998020) (lf 1597573)) (node (lf 97318390292621) (lf 954857687458938924) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839151171) (lf 9150621011627589025888) (lf 5839151171) (lf 5839151171)) (node (lf 3514795) (lf 675614713043927048) (lf 3514795) (lf 3514795))) (node (node (lf 1216014781417340934) (lf 85767678656540) (lf 1216014781417340934) (lf 1216014781417340934)) (node (lf 105015642841255) (lf 1035927976699183158) (lf 105015642841255) (lf 105015642841255)) (node (lf 123160135106716) (lf 1130514566540247052) (lf 123160135106716) (lf 123160135106716)) (node (lf 3260721) (lf 7969660049559096819724) (lf 3260721) (lf 3260721))) (node (node (lf 12282159251) (lf 8486529180390187106332) (lf 12282159251) (lf 12282159251)) (node (lf 106115691389105) (lf 8265096213702441074752) (lf 106115691389105) (lf 106115691389105)) (node (lf 16711999717) (lf 1103489671180615706) (lf 16711999717) (lf 16711999717)) (node (lf 3514795) (lf 7969759133148945661972) (lf 3514795) (lf 3514795))) (node (node (lf 1297089473536073744) (lf 116556688949288) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 48933703852101) (lf 116555346788436) (lf 48933703852101) (lf 48933703852101)) (node (lf 1859763) (lf 1103490772168654896) (lf 1859763) (lf 1859763)) (node (lf 85769020735499) (lf 828759099599880230) (lf 85769020735499) (lf 85769020735499)))) (node (node (node (lf 106501) (lf 116555346771979) (lf 106501) (lf 106501)) (node (lf 12819226791) (lf 9150593961442522431532) (lf 12819226791) (lf 12819226791)) (node (lf 121510330671253) (lf 1103463281693196296) (lf 121510330671253) (lf 121510330671253)) (node (lf 3244303) (lf 74772159660040) (lf 3244303) (lf 3244303))) (node (node (lf 1187857) (lf 7379517370382741323804) (lf 1187857) (lf 1187857)) (node (lf 1531963) (lf 864793388808405050) (lf 1531963) (lf 1531963)) (node (lf 53332287299617) (lf 138001058529300) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522875) (lf 891789696731185164) (lf 3522875) (lf 3522875))) (node (node (lf 118759605059720) (lf 1035922479140667432) (lf 118759605059720) (lf 118759605059720)) (node (lf 97322144410151951708749891) (lf 1116998268757950528) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 109412288176133265261412394) (lf 134702925594656) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3506539) (lf 828753600967917590) (lf 3506539) (lf 3506539))) (node (node (lf 6778363945) (lf 1117015860944044072) (lf 6778363945) (lf 6778363945)) (node (lf 972888033719779464) (lf 1026937271729553492) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7986667575) (lf 134704671424600) (lf 7986667575) (lf 7986667575)) (node (lf 123151745089547) (lf 8781541983078813581350) (lf 123151745089547) (lf 123151745089547)))) (node (node (node (lf 1122439) (lf 126450683035659) (lf 1122439) (lf 1122439)) (node (lf 12953460881) (lf 8486340043499488362550) (lf 12953460881) (lf 12953460881)) (node (lf 65426780905495) (lf 1130507969201946632) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195163) (lf 7453277314084833198088) (lf 3195163) (lf 3195163))) (node (node (lf 1812111379) (lf 8412580074508629049372) (lf 1812111379) (lf 1812111379)) (node (lf 9224227824150619963546) (lf 954865382698156090) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15504023779) (lf 137998775877654) (lf 15504023779) (lf 15504023779)) (node (lf 3408201) (lf 7010555458514021908492) (lf 3408201) (lf 3408201))) (node (node (lf 837755303000948874) (lf 102260353220648) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 6778691653) (lf 954873079279550536) (lf 6778691653) (lf 6778691653)) (node (lf 69826438324303) (lf 1103478676869480486) (lf 69826438324303) (lf 69826438324303)) (node (lf 3424633) (lf 7969759136447480545306) (lf 3424633) (lf 3424633))) (node (node (lf 1035923583015338118) (lf 819749697295401004) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7315529797) (lf 1117015860944044118) (lf 7315529797) (lf 7315529797)) (node (lf 1007707) (lf 1103500669115629636) (lf 1007707) (lf 1007707)) (node (lf 1008900883591462956) (lf 7969876242132420296752) (lf 1008900883591462956) (lf 1008900883591462956)))) (node (node (node (lf 1155211) (lf 123153758814219) (lf 1155211) (lf 1155211)) (node (lf 34638307680295) (lf 900819989488533558) (lf 34638307680295) (lf 34638307680295)) (node (lf 136904298930389) (lf 1103464381473275916) (lf 136904298930389) (lf 136904298930389)) (node (lf 3309861) (lf 7969885227341442498568) (lf 3309861) (lf 3309861))) (node (node (lf 5704425491) (lf 85767947468828) (lf 5704425491) (lf 5704425491)) (node (lf 1432213954964701238) (lf 1008908579568877626) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 13208400242012121219142) (lf 137998776270870) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3391829) (lf 7969903243938975268876) (lf 3391829) (lf 3391829))) (node (node (lf 121506572181645) (lf 954873077803057192) (lf 121506572181645) (lf 121506572181645)) (node (lf 98530627489893313900199942) (lf 1008916274808094792) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811059) (lf 1130534359494672422) (lf 811059) (lf 811059)) (node (lf 3408255) (lf 96762392346656) (lf 3408255) (lf 3408255))) (node (node (lf 6862972516324592599178) (lf 7822320301741961707564) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893198023) (lf 123153758814298) (lf 13893198023) (lf 13893198023)) (node (lf 69826975227967) (lf 1130534362850115672) (lf 69826975227967) (lf 69826975227967)) (node (lf 1008908580441292858) (lf 108863999836230) (lf 1008908580441292858) (lf 1008908580441292858)))))))
set_option maxRecDepth 524288 in
private def p33991 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45860928184a2530fdc1fd8de28d031b7430dc09f0c36191230cc6810d0e182430c86250db644a28afc61122bb18fc04f515b813e18ec31f86090c22189436b9129a25201ba8acc7590dad455e34387170db5455602d805d1ae1454e0d08206a2a3069c0ea514f8bda178c2cd858f055e0cac185514d866a116c1c2514b8056081a8a4c05b0bc6074c86e81a11b02451e11d8206a28b0fdc1fd91439b4641d46d051418a6e0cd424983caa1b7020486d513f8caa044a89ec0db01c643e4689513b9a4641d4692513981c6185289bc06b000a044a89ac3e922551a6e3b5869aa26744bc04f46158c2a027a898c7590ca944be32a912d8eb218fa30ac6150c8144ae04f8643049e1a8630c86a0a25300241c051278a6e33ea892c07900f6344a891c7690ca14486023911f8a4601d2306c0590c19447602c80392237032488cc06b013e435686a8624a22f116c08d46638e8e198a87dc5ed0bc6029485e50ef8bd215b2873c941128a156c49f4dc38bc6439a3eec5ed0bd2178c3ee90fb00fe096411f8dc3044e439e0d682069b8709646ff8dc2a0af070c5ec4dff8bc60c7c149830a84b343ec12c85eb0b32161c6bf90e703ce31dc6e1805f008e01d41dd83b5077a04ac0988d591bc237ac6ff84411a0e335c6fd905708a212fc2168b98a1cf35fc8738dad21d61f7487d821f1b3201ec02d85e32196027c31f86110d06437413e90eea1d743ac6ac50efa1de0c2a30ac6150cae044a873cd7f034643ec03f87dd041217b42f485e3048a089c11d8207005643e469780792196439c88ac05b0bc6027c86c863f062a1844185868304fa074a889c31504fa0c2a888c07f012943468688680a21f1da4340510d8bda178c189830f22170ad419550fb994e356406180772216063c0c68d071a5e059c02c90faa2171f7486982350bc643bc18751098ed6197a869c5ed0bd208ba12cc7dd0bda17a42f180a5014e0c3c12c822f0fba178c05280a7061e09646d68315218602a405082090bda03541e68dfb065631dc6f9829300ae01f46bf81e921a51b563b486d4a20f1dac31e47dd8fba370a882c609220719bc0cc51018bc60c3c05e831507d243fe0cb809f21aa19ba87ec5e321ef02040ae50cfa19e059c03f8ca6a18f166c2c7806100c60abc86347dd8bc643dc3ee8dad063e0c3c05282608fbb43b46cc820b0fb943d60d390f4a1f7432c306c0e3013e18ec31e863f0c121834308866f0cbe19540cc814f0942045287cc18d216943de3ee90ed1b3208d41058daca1eb016c0f4811303a643ce32b87470d0943c6089806b21cb1944868c7690c4919263b586488fbb43946e1831f1b5a1f7486285e303ca35fc8688293062543963ee85e321a20c3a3eed0e50fb94346862823f046a35fc0f28dac8fbb1f74052818f031a341c8688df320ea37ac22d8a20a1df0c7c6e150ed8bc6438604190e0a1d703446fd50e98c321a1a872c0ab01720634697849321c9439e0678d588e731dc439c50e5879a37ca871c687013e186432150db8bc6436a870c23b0405437e04090daa1bb069c0e950db81e2058286cc24b21af027c34c90d58ed218ea869c0d304961a64304863b013e0fac1f690c8a1a334bc6ac90cf0bda17ac24988b5030e06140268096a19f058c0b2816719ae329c866c04d0125432e1fc83f5219337ac83a8df2a18f178c05880b3062543164a28939095a24da861c5e3218302940538312a17f017c2f685e300ea04dc05280a701b242f6195830ea14316b48508604a17701941a0838aa17316d4311c6050ef6188c85bc76d0bcd42d62f190b381020582821c46f14550c362d6904286170c3405b830aa163178c12185670d6b02e418746218c421ad2857c2cb0d6e188c3ad85cca15b06bc0d885a294871484521461f8c3e1d92850d0a10ef542ae2d785caa15303ec09d5087a10e1ada853c75d214b1dc435245cf8eba173a30ec61d0ebe172a851c75f0c3a1b2c18c50a18c461d6c2e7509f86b210ba84ec5a50572175a84dc5c30b4a0adc2eb46c78c461b1a84cc7010861425e18d828b212b1b1c356c77d0d59424e0ca831aa12304340c2508f8d4e0c6c30e86caa0c709ec2f390630d4d1d4e13281cf05111c363a985828e031d8438046658e1a1df4332508d863e15b42fa85d50995422e37e90898efa1c32843c77d0eb51c263be870884eb178c16e82df04ea0802842c7610d4d420e12f82570179420611d81fea0ff08e4100471b8ebe1d8438d507d8b720bdc144507b88ce41e620a842ea0ef006c0168368a0eb02141ff834907a141ce12690718d021da434c42e18bc60b9c170506f8bc60b82836c2eb0bf541ae032838680030024002800107da0e64228837f022a41a636c90678e8e195a289c3890a13142428985a2a0cb02bc05a8030a0c71d843b9506180ca0ffc1c3505f8bc62c2a82ec05f077601d282dc6d520b31da437850578bd6132a82ac49318d5414e2f383190ede1dc436450518bce1c34827c77d0ed9413611e8202a09706b40ff50498bbe15241e2853ea08f1d74391c7710e4541162ef83c5092d410e2e6860520831d6c81fc77d0ef540f623b85d0a07716cc2e744218842108c01850398bc209ac17982c8a06f11ac2059030a06b40d4236846f162940d65888477165940ce8198a7308ee2a4a819c46d08de29d2818c37d074d) (ReplayFast.packedGroup 6 0x149c036809f03be30cc1f4802f06f616bc1c483d1225214128f4c6a30eb609ec2e880fb08c604ea363c267059607ac36351e7852606348c981eb03ce08d46b051e5a1b6166c2c78139226a0ab28f1c77f236b1dc435c4dc380ae03240cb8113195b44c43394599831a08fc18745878b0e32b42cc91b5189116668df851f0b0e32b42cc8d0b1a2a07a468c8d0f056a04d4093829319b634746e18317166146d60988d188b33161c6568599026604946968d0b19b646b62f591ac8b3331242cc8587195a04d468c45999a5a16641d28d288b33166469651af8d261c5c31c459980ae00e42cc806d0c521d6437a85691a5234bc1f88411097e342a6e1c44f1a591a46089801103e516660668d288b0f161c68a85ed0bd603ec0c28d190a3e0ad42cc90e701ae01fc13e91af236a0a641198cdb1b86098402c917d1a2644941048657034a1a428dac51f1a320ad48df8d0f236a079c0958c48a35f161c68a85ed0bd603ec0c28d190a3e0ad42cc90e701ae09f41498295046a343c66d826100b6068c8be8209043e195c68991250d231d1c34881f28b3317642f188e1125a235c13382f5235d161e2f685eb01f60614685851f1a320ad48df858711c20c5c68e81e50526343a2c3cd0b0bda17ac07d81850a3e346415a85870b32439c03f91e50886478c18b8d1d052a04ec02380d50129479668c91bf026e07ac62451e382022c928f0d1c90d95186e30d86faa35706b411c82068a3f46fc8d5851ea3bf08cc0ee51b78b9a46ce2f3875d0ee21dba8d5c5ed235646dc178832723be06f48d951dfa356096c8db50d5813e435403651dd8036011c0c4815e95d3099c574827aa3b745fc13d51d98bda04c419251d78bda049c192505f85760c92574c6ab0da21d9c8ea461f8c3e1c1228fc51f0bc62bd4574905ea39f178c18f830a95d312b4574451f8a3e473a8eac5ad0b9946b625d844f098a2f72857c51703c51c3e3b8870e8a3f42bc2dc826b237e17648d682cb0d761d8435882890386073c8e991d10a3e30242568beaa3a3300c2568be4a35b16e42ec85cd0eba1dc435c9072a15f09ac2ec91ad186e16cc85751ada35a2d548df85e3057636bc68c818d062608fc11a8d6703ca366a8d6d1bf0bb2473c13582cb0d6e1df43ad91d123a646b40e18525185d46b62ec826b05961aec3b086b1237e46b40f2907ca3a730dc60784ad17e147462d985cca39f2ae48e6caa1095a2a5a8e5c1f3022644c434751c98ec21d7a8e3c643013d471668e90db19e1470e15a8324a383436c68c51bf9366274425689a88dff1dc437f51bd84ce09ea8ddc3d11b9146c61038d86a3570c542f191b12356417a8dbc5e3236d46e62f189eb14a60bd44fc51b7a3622b228d9c5e3236627aa8dacd0f1a3a166c2c785e319b60acc14191b114c146ce52982f913bd46c68d882f305f22d528d8cab905ea29ba8d7c6c7059546b683986c786321b1c35b51ab85ee29828d4d0dd05ee09428d3cdc907ee374a8a7c0810bc6453a8d2c18d0625453e1028203005602dc85a50db8316436a85ec0810bc642f2862c0810bc600d401b8c93198242f6077817302bd41ce13582f90595415668985371a49092612290ef20e609142f685e30486092485e49f1a0aa3122124c24320e643b412285ed0bc602e40c6818f0ace4494195914f0a320c2c13e89f11b6a43141fc824919da346489ec45b01c6462a4f8c9fd13e612b44f8511780b2363489e9116a31b0fe41fa918ca347178c0c78295062544d607790f8a0e7091483990ef04860bc42f685eb2346464c05c818d0ace44d40c290c5026209148778243232602e42b381eb0a2231428b1c5110acd44d62ac85d9234a02940559135219a458c8d381670a2234ca8d3c5111a1d458e2888c8aa19b029405590cca26b0264873d0e7226a31f40b28c82a26b05ac0b38caca1cf32c46858169190d41ce17885ed0bd6161c2cc90e70ab2090c89a81370262110c8d19193014a06340c29163234e41cc06280cf190d464e2f19192a0e7079487687a9126a41cc0808cb8a34f17648d2c8bd061a22ea8d1c5e305760ae41855135a1ce090c2f19193048617ac05c818f0ace43140f48c4d188a143c6338c6f098e116c25e8a22a22b44d42b350738486016c0d3911507d2159c27b907322a1464e18982b5061d439e0f290e6a2fb044c07180dd1959439e8c987dd0396016c2cb858f21ce25043d4851b0abe41d486b917d019e14dc6a651a183e6027c883868c8d171da4345519383ca2512308cd8f20ea3632304c05b013e18fc30886830c76182434c9192a33f020c11d85e30406081c10481a12229464e2f1919321b946760d384fb03b144b689690dca3371d6434151998226339a8cbc673232b1d64314517980b607a48bc519384fa0c2c18a8250a323184489f518f87ee0fec8c6cd7520ea35c28c5c059013e44bc08d518981a6027a8c3c77d0d6d461605c8312a30702141e65181819e032c626517fa14e17328bed0ed017e032c0628c55191a011c8bdc07f012d1a6e346869b049945e601b806aa2ef35d427d8de2a2eb1dac31950d7a1ae09328b9c27d21b945c66878d2509f641d4691504f8b06179c827874ea2df18ec04f516d8ed61a32896d12d0d0545ae02d9150a2d335d46359151019641ca8b3c63b0ed218c28b2c04f012d458e03f80470125)) (q (ReplayFast.packedGroup 6 0x1d1c6458637011932d691691e7032e370c33a91e50e8e32d431b90bd011a322a3fad21d017202dc05591bf214e489c3fa50a78bd601ec03e8d370c22116c2638d93097a21323fad1bf0c66487402b91671a6e032404f863f0fea1d64002913e8feb48748df8d37019206346c38633014a02dc05580570bc618ec31f87690eb218c4337865502261fd406d8315062e057c6c0816304c2429c104808ca2cf4834319921d00ae459c0028614a2cf4834319921d0156015c2f1916702be036c30a52258c82027a8b3c16300ae459c906809f214f18cc90e818d21b6015c2cd858f0c7618fc32087690eb21d1c312866f0caa01b4089811901ba03949129213033212a455282ad0572304c13d90a72079489664390bd1961459e0b182110182015c8b3808ca29b14642b346338396063405c80b70156015c2f1922523ce35a4699918d245a35b46ae914f040e0824015802f02be0f440b18d7500fa47a43b58633011a322c8f68d61062e07ac86c4d6d8396463490e91e70286070405c80b700ae01ec04f863f0eb21b5c6b68d750a6e35fc2b384f7229a143c6b8522d806a00dc64590bd196935b60e5918d243a02e4055805720ea0f446b8832d0686116c1bf83971ad9489605c80b701564894913c3f507fa0fe486585670a320f346f15225a44a1b5c3ac863f237e015c9168d370192489c03e809ea45b489436b87590c7e015c03d922ba41a027a914c31704a148969129227a37e09f490e818d017202dc05880ab00ae178c0ee81e3005600bc0af83d102c635346e48d8f019201ec04f863b0ed219bc28b81971bc60bdc179845b15d948968df827d243a050c0e080b70162015c912853703c613dc28b914d1b19489613e921d016e02c402b81e309ee453490d85171bd5488e1cb8380a44313dc0ef521f897a104290ed0db0396338c8df8ce70286070405c80ab2436341c29b83cd19f5486e05c80b722c548663018a62a2a702dc05585e321ba074c89bd1531a6d43c602b91370e2e1a1c0e98011000e43c289bc0570c5a196489b41cd87fa432a0e5c1e7039a436c0c6859b0b1e072c159921912b2073486d818d0b36163c0e582b30bd612b425284c7152548660f381cd21b606342cd858f03960acc4a752178bc62a9417a8a5aa42b353483a8d48a42719d432b80ab00ae178c089811901b612840af8163033148360649203819a35428ffc5691ab11fd605580570bc6044c0cb80db240507360e681e723fd07360c690db00ae17b42f18cdf19e203240e6832723f607a418b920d0fea0be440d520da1b6337c0c68cf1062e4814904c09f078718ec3b4869904a1073686d920d190200d49028cdf0192015c05b9209013e18f43b5860b0c761da433786250c62050c0e080a50156178c03581cd0786057c0b18197011a484618a920f841209821e1d0db017202ac01680db07a2005c1e18cfaa41b436c9028cdf0192015c05b9209013e18ec3b48625217a32ac01b920b83ce01aa904c07b00ee339c903d1ed190148161fa83f919f641d467c51ff831a015c14190c51a82032403586250ed218ec32891fea407058c0af51ff831a3504064805723fe330406e811508b6371c83a8dc900fa48061fa809ea3ff06346a080c9017202ac02b90bd192601dc04f83f523fb0f346e451fb9b3a0a0c67451f9834e01ec3208685013e076427b855d0ace432a8fbc5e3046a46928fad1310cc1441e00b809f220e182a8f9c7170d2547c614a91cea3df34bc1628d988dbb1b1436e51ed80fe178c10f8202a2cf459c04f51eb8ed647a631e809ea0b3027c20890590c75479e0648d32a3cb037c06e8d0f21b6338a8bec5e322fa044c04080db02bd472e6c082c51b3946fe04186b6a357035c1304b09a32e065a446c057018202340368819a32a18d23afc0e302251cb616281f08d8f178c353c18d046a0c3a352c07b03e1057604085ed0bd6178c1198261014a035c0ae90b501de06221bdc247063907061bd81c08a0b0bd418c44af8bda17a42f1822f045a08c410341c18382147c2c3806723ca0ae415a91bf0bb2178c5a98b0905ea1b1a1bdd1bf037a06dc0f5851f0b0e019c8f282b50382015c86d80810bda166c2c785e90bc647541bd875f04ce09e43b08ac913d61b2c18e831901920bc415986b70a0a08b485e8cb886f746fc28f858700ce47940e091d50ebe1d84365875d0ee21ae435281bd036e07ac15a805721b6020413e859b0b1e178c13d837b01921a9c18c82f105ea0acc57a88030a0a12bc04f863f0eb2195435b8ce701ba466235bc5e3235514162f188030a0a2bd2353c5d90bc6206459e8ac9059e14160f9868d0ed618f4257809e86f7161c86d851f04fa17642f18cdf063a037440c8ac923960b3a0e0c51f0b0e019c8f282b9056a436c8df85e316162d5461b826703820dec13d80fb03d604ec18e84630d9e1744368876686f707042ec91bf0a3e161c03391e50bc62c2c15a8b55057230dc363826721b617b42f486ab0d461a9c368877d0ec21d9c35b86cb059e0c740f68245048e17448dc8463045642f409d41c18bb246fc28f858700ce47942f18b0b056a2d5415c8c370d8e032486d859b0b1e479c15981cb04ce22344478057010217b42f481c1036e06f40e191b9185e47a43be86b70e5a0b3c0f681f3044e1a3c34682330eb21dac314863d0a3a) (ReplayFast.packedGroup 6 0x15c01c81a5002e07cc19685372375432e8948deb07e637ca561d0ef0c67486c1e1c1cb016e02ac02b85ed0bd6178c319818f0786343c6998d69231a01e406490cb064e358418b912b0412080c6ae84c71af20b1425e8ac2a19715a486543c3817202dc865856709ee072c05580570bc648c41e18d0b01921a1489c8207005e06841e8913f00fa349289cd1251a26069c89f468587ea0fe489d43c3a46202e405b90cb0ace13dc02b807907861a14901913f07ea0fe490a4685816e02ac2f181a1034e491a1e1c0c900f248c434290cb00ae15a489c91b1013e0c5c1e15139817202dc2b380ab0bc60fd41fc923f062e44e40d081a7040e184291fc50f1b4148c6865855903d248c42b480c923620fbc6d351b18396432c91b80790ab248c402b861b236148de2b48d14a46347fc69c51b1817202dc86585670ad2143c6d08da7097a0e6c2085137858a2bba342c0b9016e432c2b384f70c66063c3428057238a35048d880790192488c89f81e9226d488e1fa83f91b9241d46e351378ad23672865d20d0396015c89b8d7f1a5e432c03c9153813e18ec3b49236a26f4834319818f00ae17b41fe9223064e44dc91f8079013e18fc3ac86d72462454c6998d691aea35843019248a2a7068c0f39152a4930c5c2498b40a2a70ff402b8079013e18fc3ac86830bda063c193913f03a613ec13e924b0c0649248a98d4d0926485a925c4f7017202dc05880ab0bc6371c6c38207005e0e3a924c60322a60c5c9249216a2a701e41fe8b4122a649262498da2a47f17b4319818f064e0ff40e58d0f1a3a342c68a860303d20c5c40d9152a26f18cc0c7922307fa072c03d91371a1e34746858d1503d20c5c8a9522387fa48340e580b90156015c91f81c11a1e49248928d1320aa027c29b907507a218fc8b88d23065a0d0c3ac8d210dae488a924c1cb017202dc05880ab00ae178c10391ed005e06846418077006a079c04f913f0c7613dc27d87691a4649163129244a47f0ff4906805700f2027c31d87690c4a48fc3fa8d32a47f0ff4906805700f2027c31f87590dae44dc918863b0ed21894319818f039602dc91f920d0fe948fe2f685eb1ad235d46ae8603092647b40c38c8b02ce244a918c0b9016e02ac02b85e307820f44017832d0686081c6c48d5d2462184289bc3fd241a015c03c809f0c821d1c361863d0ed61b943468633031e02e405583cd226d48c627d9222a26f01e41fe85d90bc648bc6b491b11b92124c29b8af503e630441e582c70bfa44da917c5d90bc6180c1628af905fe2c2c24984910a6a14bc6ba8285850a09fc82752078bc635046a682c5240b14dc2498af48c671a140e580b70156015c2f18cdb19c601e483892050c66339c103802f03ce48bc6839231227e032c060920719d148c605c80b109ee13ec1c78cf8a45f1a140e58cdb017202dc67181e7240a41c403c80570ace13dc917513fa1c60752319c685240a338c83881cb19b601e405c80b700ae18cc683856709ee44fc917c1d50d0e1c5c321809f019a33fa89fc1e90ad233a2319c68519c6481483881cb19b601e402b85d90bc618cc67d84930a6e304457a85fd058e337c064809f0c7a1dac34686e503e60f2c89bc55106760cf48275071816e02ac2f181a1034e081c6734685a27e48c434291369adb0a0c6b641d7a0e2075a89bd13f226e35028a9c0570196482289cc0b9016e159c27b81d520e341c41285137a27e48bc91881cb1a1644e489b9152a2a3096c87651378396342c03c80b9016e02ac02b85e31a7a0c7c69c80cb247e35642b384f704a21a743ac868303aa454489b5247840e34da91fcd3907fa467c3048d36a273072c685807900ae07a469e8d392272473a917d13f0396342c91881e7245d44e613e920d23fe0ff489c522fa47e0c5491891532362038c03c80b9016e02c402b8dcd019a0fbc04f863b0c7a18fc3b4876b0eb21894305865f0d06075427b85671ba613ec6e390751b92124c0a78163245e0cb4004924587120e44037522f814a02ac02b922f002d490e3b892418ea2160a8a9d231227e178c185827d00ae454c34387170cb21d7a91fd231227e1a160e586851a15251e17a89468d0b0a0c02b875f0cae1d1c34281e722a548ee0d382c5041207c2918d13f1a65485e2f1921705e60bdc57c52278bc629a45a082f91581482e2568abea27f48c4913913f2476482c13e91cf1acd48ee9139231227e02e405b90ef2476159a91ec341087a0da291dc5eb0a1e148c6bc84c71ae212f422d839b16c944fe2f1913f0192072c05b80ab00ae079c3fa86250c521da43ac86510ce61a740cf923b1a2a092c104820b0406344a91dc0e3022a48e625084a9136d44fe89f827d0192473c3fa86290eb219cc0cf84bd1b7948de31287f4a46b096c1935233a32a1a72918c5e3062a482c13e830b244d48be0198035012a324a8d8c0b70156178c0d081a72361489e08881cb032148760b281671982324c909c04d0129482e06481cb00ae44fc68780790ebe195c3a3864123cf463404f51e5819207a4878516789ee159a89fc0c91adb079c8784cb58c561fd601c8057241518ce05c80ab0799072e05c80b70156166c2c785e321b606340e5921d0c661fd415991e71ad234cc9168d6d1aba453c1038209005600bc0af83d102c635d403e8cb5062e485c6b0921323da))) (q (q (ReplayFast.packedGroup 6 0x33402b83ef013e18fc3ac86d70c7a1dac346865f0c761da43128061015e02a42018de3073648840f89203029a48c6002806ca443015c0d08015034e0e049108d74a407058c10480990116327a8ebc49300f2475c90a9113a22618428ebc5e31bde363c1f780830d6e081c31981a12405052e561814a8493082c124414ba3ae124c918814b029205142f191291b92090c189830f04fa0c546e18d4ca463124c8eb8ac3243b372412191a31b71475e24980790bc60b148eb814701061adc11e82070342480c90ac5e3240f020c11e8207005e10041e8520380ae378c6f78d75080603341f781e70ace13dc89f51d7858a444e1fc849300f22b0c319c0571b1e37bc04186b7019a18ca561c08508020f32319c39b1aea027c0f38039078718fc8ca806e839745346f3419188b6341a0a2d20d0786072c05c80b7028a06446919075229a493a17ec5fd240607ca0fac00900d9064631983c31586051488982fd039646fc8928057013e06446ff87dd23ae07d483a81cb078646fc8928057013e18f43b586e50c761da431282fd240e49246dc5207817202c402b832d00120e1c1c8806ca3af05146da41f5878646fc6c241918c821d1c38a863d0ed61b94346865f224a06440fa8151029e004c86782c51b8e374c83a92491b91433e32087470e2a361c69b8d990c0612cc25e8d9283eb0294055816303ea433c8a0921d1a8145062f182c50c062be2867cd591ba6433c162820902a600440f841f59b0e34dc9098d990c0612cc0ca91d7168106a62ec85e30a6e125458581f503ee17fc0d45129892633ea866c4932191351668383f719f533161c8838685fb33141e191bf028a072c17e9113224a124c6a290751a9a183467d4d45828a072c1e191bf224a35243068cf8998b05240b181cb078646fc89281452226015c0a3809f0c7a1dac3468493198a41d46a6816502ce333464f90cd04123512662c493017246ea17ec3c3028a444c8df81470396449402b818f192e0b1404f8cc50c7a1dac32f868d0c66053400881f10412072c1e191bf224a015c04f86410e8e1b0c0a28ac3014a02dc24990c90c06495417e5113817202dc0e6914d07de379a662c3c3237e05140a3818f0396449402b809f0c821d1c3618633192e0b1424990c90c060bf46628d4920ea481a662c5eb0bc605940ca8aff098a04bc0948cbe992f371c83a84931b91051e2498610828b072c1e191bf224a015c1fc8145198a027a0a2c1450bc6051c57a8af922820fe431981cb078646fc892805703221f7404f855b192e2bcc894852301c62b441cd8cfe828f0fe40e583c3237e449402b809f2226051c8944145828a0fe40e583c3237e449402b9231013e325e8a08c971586072c1e191bf224a18f43b5865f029e038c90a8cf0a46305141fc81cb078646fc8928057013e444e31f87590caa18ec3b4866f22822b0c1e181cb00ae178c0c88dff1a7a48c40cb91130ebd48c68a083f9078602e405b80b10156124c67d83d124620d0c67a5141992e0fe431981cb078646fc8928057031e361c6e9809f0c7a1dac372925d2282372292ec1cb078646fc89283f900ae325c04f80b9016e02c4055925987a248c41a18dc4828b0514894d129031e2b0c1e18dff07f2072c8df912500ae027c31f87590caa33b492bc45b24b544a60b18c9707f218cc0e583c3237e449402b8dd31a8205940b3809f1982324c31e90cd0ed60824305868d2251325e1fc81cb078646fc8928057013e325c6624d4583960f0c8df9125034a07c2662c3f90c660f0c0e580b9016e02c4055924f07a248c41a18d20992f072c1e191bf224a0fe402b8633013e19043a38715192e36646c98d37198a180c25e84b2992f325c0e583c3237e44941fc8057013e18f43b5868d0cbe0b140a680130022038c0f8820924ae0e741cd8df719fe04a406f8cd0998b0f0c8df80b90156124c1e68d8e992f072c1e191bf224a0fe402b809f0c7a1dac346865f1586029405b80b10156058c6a28c9721ce484c162921102a6004406f81f1198a08240278092a42734dc0b28cb8992f35140b181cb078646fc89283f900ae027c31e876b0d1a197c05280ab24260b140a992590026004464b81f10412024c92b839b1945484e0b183c3237e02940558d3702ce484c6464d458bd6131c6a2525b80ae045292cc1671a6e069410881f09a8b18cc0a481631a8a05940b3925b192e496292dc5e319a2335c25e860315fd496605c80a501560f3404a8493193d325e1e191bf07f22b0c0e59125014a02dc0588051009a32349088c969a8b0f0c8df863305e20fe456181cb224a02e405280b7016202ac6ac8d372422481c6a2834307a1495e0e583c3237e44941fc8057013e19043a386c30c7e1d6436b8ac3014a02dc058838109ee078c130827d062a0bea908c057013e19043a386c30c7e1d6436b863d0ed61a341cb832f070213dc0ef81e3034209f40f8921105f5495618a8260a4a7178c57c8aed0926494622d8cfaa49f0f0c8df81cb249b0704925d0551a5d492629b83caa48f02940558094a46318fc3ac86d7065a00bc02b839724420e0290dc27d03b91916322809ea0b312f482c52159bfe33b20d5d1950de906a60d581a92407154482751bba306378a8adc05722b546c601c918d83d601aa89dc45b231544a61e191bf1b0e072c89280b90156) (ReplayFast.packedGroup 6 0x15c0fa41a9858a01e40d451638482458a917c63b0ed218948d8c057236147b631d87690c4a366404186b70fea35fa8afc28321e144f689e8de307d6379a89ec3f307da37ba6a4c23d0a1e159a17fc0570bc635c46c68da1010608f410381e903420752142c4fb160907c611891ec829748340a590ef0296073403c913d03e2352417f8057013e18fc3ac86d70c761da4378823322be48bc83a85eb0bc649ac142915b810a015c8ad46c3810a1b0a8afc0790292457c917cdcd1bfe36f28afc23300ae027c31d87690cde41d40a2925d00ae027c31d87690de218fc3ac86d7010a456e1cd84110942457a17fc079058a0bfc11990ee85ff0bfc0668dfb0c06497c2f18b0712d601a42918adc8d87456c8b242ff839a015c04f86430e2e1d2432087470d86018c917860305fe09f49298564a45f073402b809f0c821d1c361863f0eb21b5c03190751bd637ec91782ff04fa493c929c4f703c5493e02b809f0c7e1d6436b863b0ed21bc492a4d4983e2499c906814b21de052c0e68079227a493c6e98057013e18fc3ac86830dae18ec3b486f10b1e07c483a85970a3617ac2f1926324d6494c5839269050b35242638284a4d30e6c27d921f1a65494e03c8057013e05249299268a4d741d40a285e3245e371c187831f1b69498e9318de6a4a718ec3b4866f028a494c92ed25d097a3522934c1450bc635a4935830ea4a7190c38b874924a5498e0a280570bc635e46e681a709f60c4c13e81d8a4bb178c6e3830f062a06746a4524f8296163c0f890750b2e146c89e80790bc60b1492e8603160e493c0669268a49f180c0e68057013e18ec32087690e8e1bc436182ff0c06178c2c790750b2e146c58381cd249e13ec9318d78a49f178c9278d70a4c7178c1cd92630821497692e926f819a37ea92ecd7f0b1e41d42cb851b039a015c04f863f0c821d643a386d70d864972936c343079d497683a8deb039a49746fd922f80ae0e6c917525d8bc62c1c17f924f839e25aa917c085095a457e1bf915b865a0f3a89ec14b039a01e40a285e3249e456c8df81471b0e08fc189925d04fa0a9489e8ce6a2b7052c9278dd303e202140e6807922be48bc05d823b04620f4464b8d691b3a0d0c27d80cb03d2456c6e2522fa2be48bc0f8526b863e359a917c0850bc648ba934cd7909f6379a6e9c7dd1ba5457e92781f120ea052c0e6807900ae361c935925d22be49a2935c1f124cf021493352698caa05142f1831304fa445c67391a31b09493e0f88085249e499e05d83cca4cb032c0668da6a4c71284576524f83e2052c92e9261249d454e2f18add0a46454a930d1bf039a01e402b809f0c861c5c3a48d990c06159492fc4f722a7018c042915303bd497606580c1019a364c6d391ed1945493e0a581f1010a178c927922f0c06052c0e6807900ae027c32187170e92051c6ae925389f61592927c0850bc63664917c20722a700bc1e750af813e190c44bc7170e921592248cdf30b2e163c2f1889683e3052c24981cd00f2015c6f780cd03e2027c32087470d8612446c790af1b9208fc11a8d751b4618260f48608a15f17a485782330ad942be249922f1be5225e28d9177160d12462f482310ad907c62498def019a052c6f98491039a01e40a280570bc642bc8a98d8f013e18f431f86410ed61d643a3868d0caa1a0c36181f1248a3724189827d112d49166f982c52443180c57fcdef0bd6178c2638d4d050b12f457f41f1828a178c6ba81f11b920c4c187827d243907c66ba81a700f21764162860303e207dc17f854b0a6a0a128a9c0570bc6020c35b82071aea008c01781a1013e079c01c863b227e1da427b924522ed42be2498def019a052c0e68079028a015c2f180b5080a0dcc8a98d8f013e18fc32087590e8e1a0c36190af192e0c4c187827d243a35d41498db8a43b015c86e81e91b720c7c6d150af892637cc162860305fe09f4857922ea2a702bc0a58493039a01e402b86b722a635d28fed1950d1d444e1f58057066a444a8b2c05722270e6c1c04897854a1d7c89447ff841245920a5c7ff048602ec056849323fa1ffc1208237017602b42488493029601e444b83cd22250f0e1e1809ea2b70e5c8ad5203834e475e0f4913ea227015c2ec8def1b4635d406683ef034e07a404f913f0c7618f431f87690ed61d6434c868d0d0609340fb81d30a96135414248978ffe08f424991128fff480c8c192030ace052c8eb8897092605142f585e31b9248746f7830f2252038c87a9221098e353425e87fea1eb05142f1831304fa368c28890f51ae94886841831f218d480e0a591d7092617ac2f184030802378c90e912924a6116c25284c715cd225e2498079112e460c0a285e31b9237bc6c7830f019a0fbc04186b7040635d412d8da303d2467a44bc079028617b42f585e3015e0fa42008dc91bde363c06686b71aea079c8cf8da323da327c6a6818702ce225a8ebcac323ae493c249814b00f2015c8948def01c603341f7809f0c7618f431f87690ed61d64378865f0d1a1b5c341814d2406159c27b92551bc645346ba8283034e0762901cdef07de02bc05a80a90806378c1cd9221240607c2927c14b23ae2b0c249807900ae37bc06683ef013e18ec31f87690eb21bc436b924f0ace13dc92a850f1bc549561f780cd00ae0e6c20884a10705493e03c84931bde)) (q (ReplayFast.packedGroup 6 0x178c319830f06260c5413e82a50ebe0e6c004807900ae027c31f87590dae195408d87fd0dca49423fec45b19d11d7e1b98d8f19ce0cd488b845b0cb61b741bf463388020e6c03c80570ebe027c31d87690de2104431f87590dae0e6c0a5805709724a046e88dc9066a0f4c1bf86331b891d7e2008151237e0e6c0a5807900ae361c6c7809f0c7649d43b4844d0de2365c1e984111b1218ce25483b716f1054600485e90ada18cc0a280bb0bc60544189827d061e0c54200839b001201e402b809f0c7e1d6436b86830ebe1b9490e8d748dcb01e402b809f0c7e1d6436b863d0ed61b9431d87690de20e6c0a5833522260f2c27b911503de104425b8ae48ebf02ec02b8da3066a0dfc6cd845b234633a2319c151001201e405d80af0bc6051418783150c66080c104840100ae027c31f87590dae1a0c3af911521b213dc0f491131ae91d7e0a280bb0bc60c4c13e80af1ac2079c8a4463380ae36046ae81e924110546200839b001201e402b8151039635a46ce81e900720f0a0e5c5590736052c03c80570bb218cc04f83350c7618f493892750ed21dac22c844d0de21b941e584d50a92104429e84a90e6e2de43be85290eb6172c6094151880202a4057839b001201e402b809f0c761da43788411250235a46e48d9d07ae0f4c0f490d719261ffc6e24009801208cc0a883e907aa1d7c0e581cc8ebf0f541f483f3230637ba1eac3e907da0fc41f590c9229a46ea0a8c151001208cc03c814500ae178c1ea831304fa0a9404f863f0eb2195402b875f19fd14ce6c9852d22823732296cdfb0806379a1eac1511b9a05442b4814b0bc60f541628af90c0637ea1eac151001246fc6c943cd8a6614b4827415190c201e402b800902a2027c31e876b0dca46fc0a585d90bc615a43fe83d482a305440048233237e018c0a5807900ae0f3404f863d0ed61b943fe8d871ba649246e4808524b11ff632087470e2a00248df814b0bc6378489b43cd873601e402b83cd20b235021e6c009046605442b384f7237e0e6c0a5807900ae178c82c8d37013e0b1493887fd079905460048233028a178c0a883131bfe09f4152807900ae027c31f87590caa1d7c6764db5880636d2924c3352491046e1bf8013066a046c67d526d982249865fd84a917a52b962f18af915de12a4572521188b604521c1c25b012d05461c18009237e15a40a5807900ae17642f1809f0c7a1dac372815107ab361c6e38dd320ea372429b927f15ea304419d833d058e17f41ea904e82a300242b4807900ae027c32087470e2a0e0c0a58151237e178c6f0c60315f212cc16284bd1a6d0e0e1cd85690012052c03c814500ae027c31f87590dae37846e98383250a36ba1c1ccf108b62f4c1c1855b17ad378603c8373080a02a405780090466018c0a585e324c20b1457c92110c0649b46f05261801208cc930528580c60a648ef802b024549e61628af515f2027c29885390c0218f43b5865f24f2054a940c14b0bc649d416284a915f149c631f87590dae18f43b5865f222645949388dc880134a0494280090bc608d40a2830f063e36f2942c00910c34a0c0a282350bc60c3c18a8860a507051411a85e3061e0c7c69e486180f2015c04f863b0ed219bc25e819e90bb374c6b485970b1e178c1b984fb0a3621744308c0915e602f41188d8704aa07bc518400980124a062b481cc8013002403c8057013e18ec3b486250fea35e293ec4fb0c06303293cc0eb01d2413a8f6c6f108213316041823101790bf602b839b24f900260a5807900ae49e417e83ef23da35a46e3806520ea37242b48dd3013e18ec31e87690ed61894372927f065a331400451ed85fa49e40a581450ad24a0c03c8057013e052c2f1928523da0b1457c8603226d47b632087470e2a052c94091eca50b18f43b5865f0c761da4312814b00f2015c94282c5246348c40a9528580ca19043a38715029605148f6860309662de425c923b0c22365c1d583d31b114a0e2f18deb0c062be443482c51b1a48ee11885e30106080c6ebc25d01790bf693c814b00f2015c2ec83e91bae371c83a84031b92374c04f863d0ed6197c34686e524fe004c00a833b067a054c91d8d87058e14dc17e8c10a4ff49246c3923b87ae07c4649400980ae00240f3806e9baf0fa493c814b00f2015c6eb809f0c821d1c38a923b24fd4a06301840b096549fe1f48d7f0c0612cc25e8d32a477052c91d81518c7a1dac32f80a9015e052c03c90c923da0b141e983d702a237846538163009e025225ac603096948ee30181e7136d375e1f480790802100c6f18d71013e18f43b5868d015202bc03c83d307ae375c64e81f1009e363491d8096991735740f88c8aa26f17ac263814b0bc635648f684bd226d49f61b9837f07060cb419a926322ee37ca93dcc9303e2361a93cc39b07da01e402b809f0c761da4312927780ae00e4036527580ae18f431f876b0eb2197c36b927106fd49ce1eb8c8aa4e3052c03c8013066a054c1628632a21b374c1218145221949ae04f912f0229075e0a280570bc6090c18783130ace0c5413e84f70a1e48fc6b881e903ad416e120905aa4d30a94189505b87da159c27b905aa4c702141e8505b8706416c208525f8506497629b8a60a4ab018c11980bca4a7328c0f88d9283531a340d4514d84824532927c05709ee44fc0f4923e83eb) (q (ReplayFast.packedGroup 6 0x2bcc03d859b0b1e0acc2f6868102a112d6004920d08060fa402b8d251a52348c03e839b066a027c31d863f0ed21d6437886d708220dfc25c845b1a5a336c0978d18832300240e0814500ae178c2b481911a3a374c0408161218a00b425a807b0a6e372483a83d11b8e0fa49068dcd0736435225ac19116f208c46c341918ad2051425a8191237e08cc67691830a59064625a8009028a178c0c88889010a41d41e88d23005a0582444c1910ad212d40a2859b0b1e222486d8ced056608c42f190db001207046c48dc50c2235d467d86030506298c0f7825513c137162f18081028a058406d90db0012070402b807d07ee14dc6ae8ce70506044c32b87470c82027c0648d369b13178c040814502c2036c86d80571b32371403d81cd0cae1d1c320926f013d222600481451a4614b4032923a85fb14dc6c941918b1e15a42cb83730a3612d4004814500ae06441e0808507a200b41968343216a34846979171072e0fec301838111121b5c3ac863f245506462c785690b2e0dcc28d84b5001207040a2859b21960bf46ff90db19da0acc118853500f6064429b917719f6180c6c441918bc602040a2816101b6436c68381911afe0a0c937918a85fb15a41b990cb001212d40e0814500ae166c2c785e3019a378404090db02c233b415980db046214d403d809f0c7e1d6436b865505fa371422d91269bc303341b990cb001234bc6878d2509f6052a676c5ed0bd6178c676452d8012493225ac009038212d46f091bf222e14b46c9853720aa37ba88bc0b5237e37fc86d85e3015e05140b0802b01b60fa48ef827d241a33fc6c9845b00f6462a864cce71b8634da6ffc0091a51378600484b5017602bc2b481450bc637fc69490db02c200ac06d82071bc2415683a8de69bc348346f04dff8b1e15a42cb83730a3612d40048dfb1a5235e427d90db0c0633fc6c4c45b17dd14d62c7859706e6146c3618534896b0fa405d80b5015e15a40a280570bc6033425a8dff237e362486d81610056036c0ef9055078241d43088cf900f6027c8ef863f04fa464282ac517080937fe25a8569019a0fa405d80af028a015c2f18d8921b6058401580db040e37841e090750c2235c467c807b050618526f0c3e90012070402b8af300f6027c31f87590caa371429b8d751b3633ea6e2c0571a0e366c6bf4af387d202ec057805715e63574673807d0506027c89791989b1300240e08d231a5e41d482a8d2503e20f5c64144b58ad2362425a4db58a6e339a6cdc283022536261b985e3015e05140b0802d079e1012361cd9909f6357229acd991aba339c3018283156912d61cd80cd07d202ec00481c100ae176469786c3237e449468990550a6a14bc04f86030c7618fc32087690eb21d1c37886d70e2a456c8a984b50582116622c8453209d1b0e0048d2f1a1e13ec1b9858f0b2e146c06683e900ae10143018889013e18fc3ac86d70d8533b604090fd02c200840778ced01791a06004840107d202bc0a285e30d0234946ba90db02c233ec06d8283227533b606b818899271b543124b79801205142f18d1d1b0e2186040886095e700240a285e31a4a363c430d14b02c11a0600483c50381052e02b807d0d02444a004c0090192032c69c814b0012032494147ff9ad2374c2cb858f0a36371c27d8c088297002406680c10196052c2f18da71b9a494c16289610012052c2f585e300d22b44572875f890e130a35bc3f51b4503a618b8ac08013002407486b71bce41d41fa8dee8d6f0fe4004465fa42e489a319c5ed1ba6366404186b71afe0c9c6ac81e9062e25c217fd1451b59072e1f492151a9244f2004c07900ae027c917800882a3485c19392268237015c04f863f0eb21a0c31d87690d3207a48d4400981d200246d340e987de00242f4856d023605142f180e904860c4c0a89163052636d20a8c00902a2075c0a285e304860c4c13e807900ae100c6b881e9233e027c8968d8c82a33684201914d03ad03a608d814b00f2015c2ec85e301d246fc8b184010806378c6e392791b1903a608d81510c6601e402b80e91b8e35a46a481e91b0e03ae10590d681d3046c2ac8009029601e402b85d90bc6027c31e876b0cbe072c1628af515f2054c00880eb01d20bfc57984d50b6a13fc372d2430e5d0bfe287924f1ae1072e004807900ae046c0a8809f0c7e1d64341863305fe36340e580650a1e0e441d083890682362217fc23d1a92159c27b82fe8c67052c03c80570bc602bc05d84031ae2371c0f4809f0c7618fc3b487590d321a0c86b82510412485c101827d21ba36320a8c5590012052c03c80570bb2178c6d09075080635246d1914d1b02472c6b081a715ea2be4927809f0a722bcc31e85b50ed613fc32f872f02a61dc407580e92481046e00485e90ada046c1cd814b0bb215640a882f10486159c291852116f20c345bb41518236458c1cd807900ae054404f863b0c7a1da43b586250cbe18cc37282c51ad207a403846e5829601e402b92308c6701e402b8009013e18f43b5865f0c761da431281ed0296472c918415182a2046c1cd807900ae027c0e59215047a459c93841cb80f2015c04f863f0eb21a0c31e876b0cbe18ec3b486990c4a052c6ae8d8703d201bc002800702a6074c179825082a300246ce8d81242a072a08dc0090bd215b42008151237e02ec1cd814500ae) (ReplayFast.packedGroup 6 0x36468991250bda17ac69b8151013e030c646807f008e06468b0809482a336641fb8493219d05161e2865e82371d1c326400983820bfc9068009054a051408d920d03ae00260e08085028a178c0048161005a0f4405d83e90a5900260e0819120ea046c00480570b2e163c6878d231a2a07a40a887dd0a360fec27d91390f8e467a0e0d20d023607040a285e3047e0c4c149830f0bda157419582a58bc602040a2816101b600ac87e8163023608fc18982a504fa0c3c18a91bf00c6015c67690c901520fa403d9101013e14d466f455d823607040a281d78bc608fc1898293001234620e0c11b0b36163c0e081d721b649941c3c6c723ee0c7c15741d78192002468541c1823605142f183870102058401591470c12064408d80090382015c03385e303ae1f7413f83fb07ee463c2ae855f0c2207a44b581ef22d1075e30483e90bc60e1c040814502c2036c87e81630236436c0c882430ace0c3c189831504fa43240eb83f321ea33ea304c387023614b411d860900f601f46c74609801207040c8811b070e14b411d824304fe1f7402b809f0c761da431288890a6e18246ba452d8bc602040a2816101b600ac87e816321b6046c02b830f0626081c18a827d219201ec04f863b0c7e1da43ac866f0caa065c0898cde870f064408d82f1001234546928d0f070e0fdc886438783d20024692807d0236051402b85e3013e467c31f852d1a261d64121868322e60c4a0c8c11b001205142cd858f0bc608d41878313063e4704157411b801205142f1811b1a3a02040b0802d03220f3c6e441918012046c8e28d1d0bc602040a2816101b60084015819124ca070403e83871ad246fc6c385371ba6090431980570a6a027a319c3e907e645346e3453580ae18fc3ac86552436044a1c3c191023636740048d1d0bc602040a2816101de330493291790c4a1da431d807d00ae480208dc19102360bfe56190ee82a341d4004814500ae100490a9263005a0d0c85a8d211a2a348c687912500760e5c06581e900de18943b4863b013e0fb4694411b82360bfc8df852d0bc602040a2816101de036c016802b0322499486d815100ae14d46f18cfb199a363c01b807b070e073404f438780c6015c31d863f0ed21d64312865500da044c1c8827d070d14d608d82ff237e14b42f18081028a058407780db005a00ac0c8926521b6054402b807d240200240e091bf00c6015c31d863f0ed21d6431286550a6a14dc6c68cb9233200dc13e806d07220e1e0ee80bb070d14d631d87690c4a018c02b8cd71bd600dc03683910a2e0e2a17fc19102360544427926521b60bfc655914285ff046c0c8884f001207044f081ed0a6a0bfc1fb83c90c6514d68a7807d0bc602040a2816101b6499486d8057013e18ec31f87690eb2189432a8af30a6a48b48c6453580fa14d2579c05719d2366c6b049e19b8a3622427c0091a5e34546928d0f00fa0fdc0658057013e18ec3b4862501961fd225ac2090499054608d819102a246fc93284b48daf0c5c0cb44b58a5a178c040814502c2036c86d8373219600240e08057096a01f404f863f0eb2195492b86b79b6a341a25ac0571b1e33ec03d845b24d509fe6d18d810a6e36b20a8c11b0322054404090db24ca178c0a2816101b60dcc86580570d6e027c31f87590caa2bcc08d819102a2436c35b85e3010205140b080db0b36163c159926506e6432c13f84b5229e14d610485348d6f163c1b985970a3601f46f98cfb22ee116c427453583d2015c86b44b59b4647ec67487fd00fa462a13fc15121b649941b990cb00ae278429a8d891b4601ec0d3917723ad05461b9858f0b2e146c0048d2f1a1e13ec0048d1503d2180c4e6411b82a2458c0c88151096a046c04081450bc60584010802d04fe35c4287838e84ff06440a884b50236020486d814524ca178c0b080210dae08f4016827f03d21adc65d838f16f2457c67d4cbba2be33e25bcc1a700f60fd4927427f8322368c6d0807d04fe0e3a36bc5670a1e48fc6b88b7919f11ade8af8ce684ff360435b81a7249d046e0048d251a1e00246918d491a26069c0e085310a7201f468a81e90196015c2ec85e30d0a44fc04f811b0c7e1d6434190d721ba07bc2de827f15f2123e247904e896b05448b18151096a436c0c892650b36163c15986d7047a27846d18cab9aea33ec5bcc1e922bd278619a83f300fa178c040814502c2036c86d8057013e18ec31e863f0ed21dac3ac86250c161954341888913c22bce9088ce293c3178c040814502c203bc06d90db00ae069c00b8037197632ac0f4828321b922262f18081028a05840778d81197245e46ae46d78bc602040a28161004200ac86d8567017a081c27b80bf0dae368c6ba8cfb03d2116c141894c8daf015c03e83f30296364c6bc92031b4d12d60a880091a4a458c0c880091a2a002468781e9096a08f468981a707e601f406581c100ae178c04f863b0c7e1da43ac86990d06093412881d303de0bdc1e28af8896b00240e085670a4634a41cd83c5130505460c8814500ae178c05780b501760fa4201920d096a436c0b0802b01b603bc0a88da11bc633e4664807d013e18ec31f87690eb2189432a91790226486c6b841518bc602ec0578145096a058401580b502a21a0628881de82a3064490685e3017602bc0a284b502c200ac10390db01b6))))) (q (q (q (ReplayFast.packedGroup 6 0x35040cb8dcd03ae371c25e805d013e19043a387150962116c2268cf1025a37420e6c0e9237e07346c782c51a9a17ac2f184c71bde2bfc25e8aef095a2b9a0e6c0e90ad246fc0e6855d1b2507362f584c7092615746cc83cd1a6d065e201914c828f020c82640e9828e03a468e8d0f1a2a342c0678d2500fa016c342809f0c761da434c81e5245103a607481471b9243bc0cb8d68835308f42b341979a8201e46ce80cf00b60fd404f86410e8e1c5424985590bd617642f18dcd098e124425e8aef17fe12c42db86050ef61dfc3be87710eda1ae40cb82670591065e29885e681d317b40a3832701d206a46ba8da31a9a016c18b80cf1a9a37cc03c85e3039a180c04f8b41159618ec0a487690cde065a0e5c2c50bfd06a60a381cb0bda051c19380e90352002463b8c4d13e20c5c3018b40839717b419380090a5a3162074c0e90bc608f404182030412051c03c86111aea368c6a6805b03ca0c5c06781cb21b118460a380e9010608f42f182030412072c2f6832700f218440d4800918a231348c081e500b60c5c86c46118bd6178c69c8493098e369c25e8b3715de0bd45ff40e9828e03a46c782c51b4617b41938d4d062e17fe2f18ac124162b2a2afc2c5062e2b241e28ac08a67089c04b40e98bda051c193852d01d106a624985ed064e166c2c781a88a5b166c2c78493035306a432f812b056512562f685eb0bd208ac0c38495058a14b424985e31582279418b820d190d14b62f18d39191e059c24988d4892b36046468d3702ce0c5c24988dc81d300242f18c5518b231344f882c501d10f461f59188835317b42cd858f05560c8c32f415187d6027c06980d11a71051e0a38d2502a214d40f8848e82a3091491b414782a202dc05580090bc606a40a38c5f07a217fc6c343d1828e15a46e98dc90a5a06a2142c047248d051e0d48151016e02ac004859b0b1e178c2b4814718d635d414282b319f60a0c1e885ff1b1d0f466ba805b1be601e42f182c5034e298c530855f0ab607643438717054a471a142c147001214cc63541478352054405b80ab0bda17ac2cd858f0bc6051c159828503e2081c0c3885d001231446228c4d187a0a0c0b388cd078a2312142c1510b36163c0a382b30ad206a41e880a501620a1402387dc828f05442b481a906e602dc05585e3092a04840a385ff90ba081a0a3c55d028d12562f584c7001231dc4f88c6f189a0f3630184bd17fd0a1614282c5079a1254141864c828f17ac26385e31b2634dc0a384bd15362ffc17c8aee879b178c30842859b260f5c64641a983520a146e442c382620612142cd690ad2374c6e384fb0b1e165c28d85ed0bd6350424987ff0a6e361c93d81f102ce061c48641a98b1e15a42cb851b035237cc8bb8def0bd6353426384bd0c0630820d4c5690b1e165c28d90cb22aa01e42cd85e3079a0acc2ff808703e21b0c1618285191635e469982c50a6e03440d48af4850b0a0c14282c519cd0b0e2f182c3058a49721e8c00918aa0b141e846c38bc635fc68391ef0506184653083c514b517fe2c785970a3617fc308864da4e635e2308c7c70d8619322ffcdfb07ae329a1e6c5690bda166c2c785ff02560aac19284930cbd05460a881f1079a3494247cc8307ae34a21e6c5e302a2020c118820700120f3462f885d02a207b41e6927b007e35a402d8569234e372403c85e3010608c410381a11b8e0cd42478cf101c6005c305876b0c7a027c0618d40891f00242478c5e879b178c0a880830462081c0f88611079a217606c884f804600743eec3b500e9123e0a880830bc608c424782068f8f0a0c24a464d8c9a2a7a361c4fb1bce0f5c64e464d878a2aca308c5e302a2020c1188207004615a42ff80d90c03101405e45ff8b1e165c28d800918a231dc63389f124f9125667f83d719010f3600483cd18d5123e01580230b36163c09582ab02450f360048c6f07ae30f20a8c1510ad214d41e6848f092a37246e9852d8a6e0dcc64b8490892b166c2c782b30bc60b1424a8d7519f637cc1419218892b0b142cd858f0566178c24a849315ea1adc29b82831afd125616285e30926296a247c3cd0ad214d42478dc91ba614dc24987fe891f163c2b485970a360f3429a859b02a20acc2f182c5091e35d467d8df322ee0a0c52f448f879a15a42ae8534850b178c1418cf91a0e1adc14243d18012178c6288c4524be31da1e6c5690a6a166c2c781510566361c6c78d5d19ce366414182c306e6051c17fc60315490b0e6cc85970b1e17642f18d8d0a361b0c52f8a9f156a2acc16184950bfe0f32160c6010582123a0a8c1510ad214d429682ff06e60f446e48c970c13374c29b84919a8217ac2638dcd097a2fea1e8c535058a0f4491082c50bc648121e8c373219a17ac1e842ff8b1e165c28d82ff01b217b42f585e3092237246b48dc71ba6217427d8537160a05248b0892689230b142ae8df30c0612422aec2c50bc6157429b8603161515762f5849307a3131c1e88dfa8a6b492c2c34533825636e2296c56902a210141b9852d248a3722296c5eb098e14b20d4d1eb035114b6249853307a235046e984bd0a6e2fea1e8c5e3058a450457784bd1ab10bfe00485e318be31ac63b82c50a6e27c457a42a59bde03446a641d79b9a03446a041c1801231340688c6e82a3363c2b48d9907ee357402d800918aa) (ReplayFast.packedGroup 6 0x47e48f341458bda17ac6898d37092604dc09884c51b2e061490984bb121103a600482a4815f027c2f18235063e0c3c05c80a523e20734122807d05e217646718cdb19be41c489483f504c208240748ce7015e2cf40f98c1115ea1a3c34982c706321d6438b86c90d061b9c3b881d907961d442da833b067a160a074c09f23e20c7c66d912919be091417885ed0bd617640f881871902059c46e83dd20a502be03e86b70ace33fc27b80d121c6076204fc09f1b7202bc074809f0286166c2c790db055a147c2f68323028a36ba04fc0e9015e050c004809f238a317c6e48d411b3a01641e8409f8bda03a419380af21b600242f5809f18d6368c6a68cfb062e04dc6f884c5089e12ec596409f81d2075c8df85ed064e02bc04f8131026e068402c8161016e0fd40a88cb11aaa0374227845882a317ac262827f019e0c5c02c807d0102178c0a8815f02c643fa13fc5e31b56113c25d8b2d15ce0bd45f0415180b2018c01580db03ba09f40a8811282c302bc07485ed064e46fc04f81a100b202042f585e321fa05840c480db01aa0b0413f83d508b304540a8c6570e8e19040a843d5889e3552160c06307d202f4120849484ff02bc87e81630342016403e827f019e0c5c87f427f815e178c040816101b600ac03e80e9237e436c6d582c104fe46b2160c0630482065c0ee8da104fa1ff46d380d12315068603e80e90bda0c9c05790db19be33a418b82c103420fcc6a2819719f10b068df805d102e33e40cb86b6813f01f486d800918b246046228c4d00b20c5c1608c4101ba0fd404f863b0c7e1da43ac866f0caa067c089811504fa128432f42c18012315462c85ed0bb217a42f190bd187a08ac10691b913e627f44f185310a720b020ebc0e9015e436c0a18009039a075c8e28c5f1b9235046ce83d1826201f40678cc101ba04dc6e89223089e49aa17ec0cf00fa0f4425f91050c75075e05790db039a03a400481d718d635d46d18d4d19f604c414180cf062e33340ae81370ca237c43b4866f033e12fc6f741d7815e03a486d859b0b1e0acc2f683270cbe050c1e2851e82a301f40a8809f1b4e033c6a841a1a1b6337c67480cf062e027c31d87690cde067c25d8d0282bb037408940e981d202bc0ae8dc91b5e050c8e2800918be17fc03180d90262330406e81371ba201d41c88d4100b246fc6c38dcd03ae0fac25f81a10a3e477c29b802b1ba642d40cb80b91b8e116c82d41a180b209f408986510ed247b20aec0e9237e018c05790db028617b42cd858f0bd2068419282ad02ba147c8ef822d07aa007485e80d700ea04f41c883b31b72050c28f865f00fa0f2417e80591a7a36f4068905885fb436c67f8cdf19f2034490f805d0c35068605780e900c606848ef802b216a436c0a1851f07aa007405281370bc602040af85eb098e0bf46a68cfb1be212ec2278a9315ce0be45f042fd80c601d41c88163237e436c2b486b700b20bf21eac0e9237e002463582a598aa15a429b8c76834303a405790db04fa116409881a119f6333402c80dd0226195c3a3864121b633ec02c91bf1b1e01ec1528def07aa027a0d0c07d01d208cc22c80d9015e17fc03182b502ba0824098813700ea0e4413e91bf21b602042f685e90ad2125488f83bb03be12440d0822d012a01642ae81630e2e1a4c3a482fd03e63664301856285fb0bf469b853723fd0bf624a807d0abe43ac06882fc8abf027c31d87690cde1bc40cc921f097637da29ac02d06dd116613e80e9237e02bc86d800918d6311462a807d00b215a463b83f70a6e180c15a815d0412158c3a2874b0eb21b1432a86950d21112e0048c5c81d302bc0748dc90012317c04085ed0bd6178c22581f10462081c015815f031204c46d7444b80fa050c8e28d6921b607342cd858f0566147c6c385310a7237340eb83eb013e18fc3ac86551b5e002462f85d9026204dc6608dd101ba044c08a8281050e112c82740e9815e436c2cd858f056603a40a1851f010217b42f585e308b207c4118853488b302bc86d859b0b1e0acc2b485ed0abe0c9422c45ff809217fa22cc14308b2147a2ffc0810bda17ac2f191dc8abf03a409880d900be157c023807505fe036402380810705157e0a1851f21b602042f685eb0bc614b40c4815f01b6157c6ba8d4d1be633ec6668c9f0506180c0b588ce8abf073403e86b7092a027c31f87590caa044c1418d5d0a6e35fa2aec6430cb2027c08980dd196203446684535840e00ac0af818923b204c422c449199fe0f4c67a4459828a36e217fc5290579073602c805b19c503a60a1851f21b600246288c6b188a0a0c2b48c77078a0bfa057c0e9237e02bc29a81cd1a3a342c68a80cf062e34540cb8d2300ba09048df8d13224a082c2889114839b02bc07491bf0ad214d20e5c0630d0102be0578dc901d246fc89281cd21de18cc6a08d9d019e46fc0cb8dc700ba027c32087470e2a361c2f585d90bc637342638493097a124457784b10a6214e41638458815f17b40e6832701d246fc0578da31a9a363c18b81ca8a67047c07c449587d60fdc6fd40af839a43bc07481cd0bda0c9c2ae91bf0bd2458c05780a9092a011c299455da37e00242f18c5518b2157c62641c18ed618f40e0809e8a5b0f346a880c7190d0f3606880c31945073607491bf224a07346e48d87092618241fa800918be)) (q (ReplayFast.packedGroup 6 0x41723bec28302251a6e0f4869a8ef70ef403a4779809e45ea3bbc3ef07f240a23bac2210bf50d3624e85fa86970d341a585a28ee743440ea4771a1e6044a0e9c1a30fea43440e9476f864217ea3b6c3a500da1dae317861308211da62b585fa8ec301348bd4759a246440a3abc18f046a0c7c14a83088e9b0c3c18882e90e991d5600c91108ea30134888474f86221d36137906e8e970bbc2aa822c8e930cbc1bf474781da048a3a2d1750ce1157615382a10b450cfe19f855c8e7b465c0cc473784ce0b22399c63b07c91cc61f786fa8e5b014491e4727897e0662392c3ad20d51c7e08a90670a591c761f7866c8e330d04835471784fa0af238ac34106d11c4e017836a8e1b16942fd470b8976113c0cc8cad02291c1622d81168df719b488146ef822a47d40a746ed868203a2375d1af01191ba629c86a28dcf011c88842298cd6179a112c2290bee089231ac08d0c6a465403546e382ca00dc0e046e186820db21a3c5e70cd60c6a1a2c347068a168a369c20901251b4603586cfa1ca123a34dc0cb0416069434d81f28563105c84f42a98552165415846c5a2ae0e02361c05b227d144e032851282970fcc0a5461980ba1862360c07b0e591afe1f7921e8d7301748ce46b780ee2232186c5db06191ac602f91208d5701943ee469787da4592349c5e120e51a4600489f08d1b176c8504687814e43ea037c05700dd01ae02b806a80db015c036407180ae01c22a1c5dd0a8514fe2ee853e8a8317742a0453d8bba14f229dc5dd0a75053603c814c83a7016c0e941f380f607ca0a7c079029d054e03c8152870301741c0408d80ee02321bfc05d06fd0e1602e838483b3016c0ec41d580b6075208ac0590229045e02c81168233016408c41f780f607da1e5c07d07950b262f082c8892f177c24b42cf8bc20b3a166c5e105990b2e2f082ca8c0b176c30246858ec21c32341c7610e611a063b086b08cff1d8439245d78ee2175a33ec7710dd519d63b886968ccf1dc433344f58eb213d2325c7590c9519b63b4916e89231da4248466b8da21b3a330c6d10d7d197e36886aa8cbb1b4433646578e3e1c7232ac71f0e25194638f87048c9b1c7c37746438e3e1b8a320c71f0cd50cfe3a6833e8c7f1d3439e463d8e9a1cca31dc74d0dd918ce3a686e08c531d3439345398efa14e230dc77d0e6d185e36287188c271b1437d46118e2e1d22307c7170cfd182e3a387148c131d1c38546078e8e19d224ac76b092917fe3b5867c8bcf1de42f345d98eee179a2ebc76f0bcd161e3ba85e68b071dcc2f3455f8eae160a2aec7550b0514e63a78582867f1b4c19f40178c2e005a296c613002d13d63078016892b182c00b44918c0e005a0e0c0c900ae0702247c0e302270164089445980c6477a224c08320fd111e0419080813701fc04d41dd80c607721e7c085079d078603181e083bf018c0ef41e380c6078a103c083040d07fe04181fe8403020c10042038106080a222c08320950816041820485bb178c16e44438b52110a1c4c0650711048e0308122812701fc049409980fe0262220c5a709e90f762d4844887ab16a422243d18b5211021e6c5a9088d01d602f8074871f16942eb42e38bc60b8a16fc5e305bd0b6e2f182da82b702040ad4159810205620afc08102bd0e2e032838a871b01941c64095878202521c3c34920c10e0e0048c76867b0024639433b801231ba161c00918d50b060048c66854b002463142858012316213fc00918a909660048c508497002462641f1801231120ebc009189107360048c5e83832c2403541a18c521d6434e92288323032c8bc418385d6089a0c0c1830bf206020b0c0cf062e092a0a8c1e50499025e03f8209012d03a6032838e815744c43604095813e166c2c7809521b60e1a04ac09f0bc602541859151012a03a404f91cf0156112a074c0e90b0e17b42f5818702a2124c608890f21ce04cc262926082a300244f881508157011c04f82350bc60c4c055830b21860e0a074c09f012a473c68c80950bd6027c24991cf0bc60c2c6c284c704b62b940f78a37145a02be2548a20812b027c11a859b0b1e178c04a82af031e0c3c8a880af0b1e166c04a82af032203a42c385ed0bd6061c09281608323163c2cd82af01b201fc02385ed0bd60642074c48f0bda17ac0c380af0b1e166c04a82af01d2124c3cc812521cd03a607481a0828b1b1437440e9813e163c2cd8095055e063c11a90c7015e036405e807d1b0a14dc12c84030a5a455409290e7220102be225809584fa027c03e85ed0bd602bc0748587012a07c48768187041205140988161a1ce124c48740958bc6027c11a831f061e029405585ed0bd605840e080470262061404a41c18bc6027c11a831f061e029413085ed0bd208b20b0c27d01d2027c2f18235063e0c3c05291f1039a01f40048c5118aa0fd40d38261041207cc0e0868c82a3002462685870bda17ac0c38c3d02ce243a074c0af013e47c40e6807d0bda17ac07481f121da061c1048145026245f487386550eb21984247807d01c60f140a741458012312462689f1187a038c01f8167018602340a786310ed21972074c5e3013e08d418f830f23e203a4057807d028a05840a881a19aa20f5c64341618bc6027c11a831f061e17b42f582c30509054605c81cd0bda17ac0c383cd026245f432b87470c82) (ReplayFast.packedGroup 6 0x42f470b4cdb80be336c87784c31f524404715844d073243f642584bb1c7d3ea603180611f520e7484fc39b1e9e427c22d87ba9f530c8405980a300ca3ef40f382610f761ec43de82ef08d63ea2877c06521fa43bc1ce910587364022877d001074a3ffa66dc39100ca336c86e90ef1c820e6c1cb839d204539066f283a11ba9336e66d87689c57018402f8e411d0638ac881c4bd08b6212a880c06500c2017c71e8e7f0976389c227884aa1ff069c36144f389e617ea0e9c1e703a543f6032805f1cce39b41cc8e6aa1f70b9c0ac50f5a3360752877c06500be31c4632839518c143ae0f286c2a1cf45fc6c050dd804a00642d485a706d909fe1c890ce8493092413f4cdb816a018c02f802524c6025604a82c29077336c1ad883aa1b3032403190cd1f6d43567c8839b1f25433e012801906d1433639e87f48fbf0bbc3ef50cb8aea09ea82ac28320213ef603280631f7a41547dd50c980ca017c70b83a51e6238541c890c4a18f079c3de50c5804a006419cc48106d10cde27d915d22b20e140098339066e462c14382812187172c29c875aa17b386c1cc8e18a1731b648ac906722ba002c08a50a18c861d9284fc1e71f81425e7ff8f57872e3fda759c105084e12323aac0a30ea938b67168f5702d23afa716c16b02ca3aca708c5a718a9381e11082609c0b38147098e0102ce3842702ce051c0e05a47164e0582d6059470244f389e60daa840c3910baa019402f80250032121442585210a4a21cc1b6837d20ff4184733488d802a001c446507385d6096c195507180c2017c09c4e1580ca38541cd83a11e4d3856032805f1c2e0e4c70a506187360e847f9505d8aae17ea40bc32f102d416e032806300be39247d0c1eb1f414156032806300be0e641d28e48a09b018c02f8e4d03d63e92825d04b1046119c425504b88ca11c440f4e6383ca079c7314fa98f1e06547cd4f0f85e20aca3f8c7f110e6073c3de4f0783b243cc08b4edf86323b1633587829bff17ec6fdc49d06d137de6b091bc9be702d401292629be318ac36c839b03ea0dfa30cc61903a937be103820104de37ae17382dc9bcf0cbc1ca837e9bc7068c0ea4de188060e226ebc23f24d1374605480a70acd37361a1926282a7124c0a94dc980f601e472a82d71c69371e1a885a28ddf038c0b286ee9b8b035403a4db58b0e18fc29d4c8385ca320a6d7c06100be04ea014c06303be00a405e416d8cca05b26d6c5e305ca17ea6d0c54d1b4136ae1ae8da789a213ba6b8c5730aea35c26d1c49b098d36861ad84ee8ec317dc2fa81870ec206126cec4cf0a9a13bc1f1864d0e510f9e2c3863b07cd14d600d85349b370bdc18d409b809e026a6ccc485071d365e03f808103011dce3b9806e9b2711dc4fe4d8f87a63eaa6c6c2131da13626244838e8abf157c6c3c651085d36167878f0702ce3a4a3f2c5490fc93606132827a9aff15444fe4d798422082c76f4d75882e10c26b8c4311ad309ec6b0c65f0e0d141e28385a29abb18fc35e4d598b0e18a42774887910e14f26aac5e10bad35462f08d0a9a9316cc6a44d4da36a1aba6a2cd450515352614585cb1a8b18843b34d4184ce418a69ec5b304d60bcc84b4d3988e6105c69bd0990b0534ce622842e9a5b17e41954d2982d23b12690c239035a077a68ed0e5022525fe4cb835b12fd346610c85d69a2b176c2a5855b2171342e2a581ef216e461c16441b5836606d42d14d0780f6471a681c05b0346124267fc0e3196133ee03e83f50cd933e606b821f22f533d60c682d702b133c62da860499db3fe41d0900899d3100c1c64ce38462080266fd0470b99336e1af83591049335e1eb8cd187a63a5a40cd1b320751ffe3ff837e841b08340c8881901193336041823b0179332611f81dc998303740718e88997703dc8594cb9892a189a658c05924d532b68fe86a499570834653c1a70d49328e0d282110d4913962728c9f8b8a168a64ec0bb0152077c00e8074992f062c078812298b30ffc62c4c93a2660462647c18d05ae08ec1844c8b85ae111a643c0d722f5320e1808c8184de0b6a63bc499098931ce0e78fa898df1054232843098d7122424d84c498cf12642fd4c6389320f4262fc0ef02b1317611d831098b30d241c44c558aa617ea628c5a5189b0bbc2aa85fa86e3176c2c3436786ce007c1b84c49809e0d0c1b44c458ca21762620c1010869296e2a38a5a987b1bfc39184ef0afa10ba5bcc35f07c92cb617a82cc961742dc30d853e9613099417b828a960b161c31f854095ff47242e64af588d22bce5798430859f01e403d82ce95e719443b285ca95df16b42e54ae784760c3a572c2551bad2b2e17385fa9593478418d4ac3a39240ea559c48109852a7e086844294c719040b7c10102dd221e31f858690bf217c2a4888690bf221c2ee807900fa01ec2ec90b70caa186c2a0857d092e217a52fc25b0ad90b3e13382ce94b701f403d89e09443472439d49fda366172a4f8c07900ee278e0ca816c93c313442a04927882e125a486c23b05ae469236dc05b0db6456487488dda2ba00340ea48d586820eac83546e58dca1402462c04f222122361c08c9300dd222601e8059018621740ae91230c6121760b5808c85f70c5c17d481780760e5c1c087ff992601b23fec18b01e205623eec48709911d16046874503311f1e06c87998096))) (q (q (ReplayFast.packedGroup 6 0x1df47c5828102c60a1c75f8e2d19ea05647bc82bf19550a1e21f840702360194140816300c63dd40c8862d0d4207a406580a3003212d4049428180ca018479d80dd00c63dd40c886270c9200dc1c88105084e433c1ac8f9082370a0408d8407087e01940318061067e3eec7a58fe3032207a43c38286867f101c21f80c9006e102c0cc8673232a20ec035420d884e041208dc2d1067e102c20383a507420f1c140820d087e032401b839100ca015401280190eaa037408d831f033219cc3259131020a0574213827d06d20af480e84892101046e10683c7080e0cfc1d08731087e0e443aa80dd0502032401b86d1084e041408d8cb48da30e4421f840705020cfc1d0820d078e1cc43aa80dd0da20c54064806500be0b0405980a300aa009400c82610aaa15a41b48e41201e407c2fd828307e2126c30a840b0f191cc6032805f05820e440318025003235bc3988fb48eab019402f82c100c2009400c8cf71e8e1cc66fd87688da300dc0f381c0867f0f1c140820d080e10fc032806300c23ffc7dd8f4b01ba0cfc18a831f20aa370a19fc0650da23dbc05980a304c215540328de500be0b042fd817b1df201dc19f46d180f20cfa1e3c281078d1a6e8ca87f4878f1e14203843f019201541e38e53096e1cc21e3c785067f01840328f4b00c63eec06487f5050f037406480550c4a18ac891866d0c0e496c25381988503101c21f80c90162028c0328063004200640b1816b02ca0a047dd8ef91ede024c0ac8209057e0a1c10f8fcf0fea068c6564287804202c40ac82bf00c201947a580631f763f8c0c881e922be1894808868b19ea329c7e74281887e05ac0b180650146018400c828122223a92140c163087e05ac03280a300c6006414091111d950a0621f80dd02c6008420383a10da20e940b5820d019200dc032805f05820e4402a875519363bcc64c8efb1e9e1da4770819103d247948af86250c4e0a1c1408eef224633d492d8ed500f61a6c22e866d083e0f1c26d833e8da3058c03280a300324444716420d8bf2131c203843f006e08343c8816b1c66102c368479185a2083421f80fb00ca1e440c08e2d1df2394e205879c8f2308342fc85f30bee101c032805f058210fc368840b0f7a20ec3b7883c8da3032401b80b30162019403180611f763d2c7b7816503ce07043c786d1062a0ba413e828306124042106c40700ca381c1068ef90816018c03290c71d950b4621f80fb20e1083621f816b080e00dc0588065004238cc205820d02b20b9c168879104223f3a106c06300ca3eec05980a300460ba417782ed03fe3f3c10682611fc508360b580c9006e0832719c0c90166028c3a2879d1e06082417682611075381e05880a3004200640bc90fb01251c5e38b8888907b02cc0518e069077079c82d44098166028c3b78260880f017c03280611c4e10fc2038e3d01ba045489886731cfa0344205819902c605ac705805f00ca018471380dd022a196435080a30032024c10484091076394a204c0d100be01940308e2701ba045489886730ca645b40318e490162008403d81a719621a9420482bf033205640b28e329077028c00c80930412018c032805f1c92087c72e81e5019e093222ec07b034e1252203c05f00ca0e4422e8e7d080e39fc1cf8e7309961e2e012801909320da2203c43f08ba120402f80651c7a017c0328e7d01a2018471380dd00c639241c8802500320da4739883b0a3a015420383590f1620f43db81cf0c293c66030813a8fe3152c4fe445d80be019473380611c4e113c73f85d500be019473e843f00c2389c2278e3d097a0fbc22e80d101ba018c72488791c761e3402a835b10de14743f8827d0c2938ee2e590a107513896032805f1c7638fc1c98e3c9c2b0e4c7264e139c1a0e4c7044e0f9cb60e4c730443f9c26383c032805f087e399c73283931cd510fe21f8e0f1c2604d470a4e1980c2017c71283931c5120ee1c8883a9c2b017c70a8e189e0b02d4058806100be009401081f124c642d422d8691108d3c0e39e806a9c273c141d08f031c263ef40328f2e9c273c141d08e129e0b3c0c707843f00ca3fcc09a8f269e0710fc707839707363ca409a839b1c27383c03290969c1f10fc1c8802500320da421e8f0300c2017c2408f051c1e384c8818e189e0b018c030839b1e0a3d3478d47758166028c3b7877504c13c0e0328f9b1e5e3c0c25e8f129e07019402f8e1707de018478180631e323c4c864878d03ce44727cdcf9b1f7b04d421f4fa98162008485982e902b53e6e1c8802500320da421f843d20e13d3e01280191e6310ec1b44e2b8b62172a30fc61f085d336e0ca84c0887f336c0328f31099238ac8808fbd087e40ac7cd84bd218d10fe1c8806500c2412c1d183a520363d2c21f844f106538ae264839100be38ac825839d073211341ca8833087e39d2715c06300c2427c7154f4d88b6079c3dd4cdb99b63d347a78fa9098638aa7d4cf4f00be0e6422684c321f93d3e032805f00c239f473f8e270972113c261884a9e9b01940308f4f1f7a3d341d28f4b1fc6113c7d44f4d80ca3ef4030902b1fca3d341f781e909863e6c25e878d22393d3e0318061073a0e6c7e08f4f217a3f9a877c0cb03d219b46588625000a01aa85ec45b1f5307a43dd4f3180ca3ea485e8f31074a3cba85ec39d07363cd27d4c06500be) (ReplayFast.packedGroup 6 0x1042203c0d50dcd0de645b835f11610dde189831105ca41ba1aac50f1bc10cfe0d684488673030431a433783ce3e82190c759091d0b4616881bd038622da168c893038a2292140c49b189908360c78310833f16442c485970b3a42b40c8c23303bd024e02780928237153427740df81be20e4236883281bf11cc234884a81470994827409789f60752004c40700c2017c004811b01be025c70f806100be07c41c8802500320e5c140819f03220da204bc0df0012046c21f820d07220e5c14080c9073600dc030805f03e2028c03180250032067c7a0836906d610ec27387691e86079c0d187f50c4e45d42ff808d0392025c754420d80be00240308c4301be08340f8811b0722067c7148f4f08161da4711805f00c2018c71081e50f79037e168820d00c2017c004811b087e037c70f8e2900be002403082d1087e102c1908e23066e380c70383551c3a0bbc0b2879c866f102c21f816b04261f7c72943218bf217cc2fb806100be07c43ba84091c060bbc0b5879c81bf17e42f985f700c2017c0f88063006e0e6c7a081e71e7a03243fa86250c4e45d406f8f430eea1024754820910b9037e887806100c63d040d181d506ee02347548e071e6e01e406f8d02811b05ac046428180c24374679424f8c4a01aa106c39102360024862819f80c238641cb839b1e91064621d84f2820b105c2174023834643aa004c40700460e44012801906720022021d0a30ba1002621f811b05a2101c00480231be6010c1c880250032102c425837d10e614741b54055a1d20752021c39100be01540128019008601dc01e8e811c7e0fcc0b580c306d21204242832080870e4402f8e3f1c1a04147308f4f0086437419f410580be3a041f9807d01ba116c05ac0cf1961010e05980b12326027a011c0090236017c011804300ee01e47098e071c6a0e4c71840438236002405a805f0322383c71280cf087e037402a820d033e017c02a8e75065e010c12740238236002405a805f0322383c1688e25019e10fc06e8055033e39d4197804300460414106824f83461252082c05f00f601e43c48e551c6a0ad448683268047033c059805f00460c5c738810500f637241038e54820b017c73a8043065e02d406e8055041a192422e8e55066e0d64082420d8ca608348f4419f8236002405a805f0322383c71280cf087e037405180190726102c0cf8315062e39bc1bc819902c605ac8888e12833f033c02f80550046067c3398677050244c4350807b00f21df41278e511c6239bc1048c8a86f3037402f80550ce60a04898807b00f205747288e3106eb09f4647433780be00840b1816519ea38d2190c0dd0cda191c75942818ce619bc898866d041b0de408a41918236017c004843f05a215a40c883fb016a389406e8019041a39d4068828100f601dc7288cf91c110a0605980b100be015430a827d050639bc13fc31f0621083608d805f001210fc2b4819107f602d427d80dd065e116c14390690709064674283931cf102d6031805f1c2a391a004c11b07360e5c21f80370012101c16883910d3602d413f820d01920c840c8828100d60cfc826428187360e5c03182811f6d06460648391072e0e6c34d800900aa06443fa8281067e3f72140c391006e03741404191819203740c881e90c4a4654891910f24b60df41bc88dc8643037419080c90736018c76787f50c4a448c14343218baa03241c8839707361a6c01b800901ba05ac19b832100d6189c3248eb286430c848264337819200dc06e8055066d0c863b4856b064210241048716866f01dc19b420d87220e5c1cd803701ba0194031805521aa3ddc1068ec300ee030419bc1a3066e1fd41ba8cb8841b018c7bb803703ce068c106433781821fd43129123022909fe21f811b05a2101c05a839707220194012801904fe3cc486a427f880e0e447a7840705a217541c8827f093a123213fc40705a2046c1cb839b0baa37740318fb70192118c21f80a300aa00648888ef500ee05ac3d083f908b643bc19b8fdd0ad2409205ac39b072e0e4405a80b1004a008413f878b0936056c9318f931eda408422d84930ddd09fe24084b707220e5c1cd869b0012192c327868b04fe3e4c3b4883d1dea05ac86c468b806e028c031802500323dfc7ee8fa501920db427381e70fea068c781862702c605ac2ff8ee30da60722327c69b0012018c327868b03ce3e9234dd0dd1bb51a2e19087688c9f0c5401b80090f6e04043c781c105da353c3b48f7e8c970e6c325824503d24132325c0cb006e01ac31280550f0e1eec1bc866c8c1f10942d144b582d6059475b4407887e03ec6d7420d8146009400c836b22f6083427382090c9e0f1e30781c8850f116c08a42818c4e1924106c0a3004a0064888836902c60832046c2130119046e203843f00ca018c08d8f831eea0a047be828706aa088c0f380a3003244440328d4700be0b043ba849b0f7a102c7cc4355814600648bd433f8ad61dd2143c06500c23cec06e80631eea00dc1c88055004a006475f807701820a1c3fa81a30c4e12543248355020a3e442138368850f019475f80c100c23cec0318f7502c638b41438d6d1f150a1e01080b102b20afc05980a300ca0c7c67a8f79241e018c0328f75034e0304352869b0d1d0a0621f806500c2046c79d80dd00c63dd420380b100420644312868b2246)) (q (ReplayFast.packedGroup 6 0x29042a38d38a0cb28d42528a3e948730642bec4a51809127e08085dd02c6460c1e780bb017200bc016815b0afa3d2410085490b0647243808f7705ca41bc2c68dad093e132423184310ae6105c2e58a43038a06f44d7457d879e0d0c1a8802d2306100405c80bb0202058c1e082e714be1d3c0f687df20ca329c12284410f3a14842948d130afa2f8c2338b84969b1f7c6898c2a8f3b1f7c2ee85491c262d343ce860320a541961e081632306100452f83cf005a02e405d82e70e9e07b41a18351020217742209065121b152448650658fbe1f9468984751856148c5c5505b8286098c837474f82b61d3c16f505588b63a627cdc1bd132d248e81089229ad304047cd4ca39ad210d2375c35f0bba161c3ef863b07ca0f8c0e38ca3018e1baa826c26f19060c042e182b7067e0aaa825c1c3128940862ee8fa0a03f0df4237901e9b93119c20a8dc8a03f172c3b1863d09fd326e26a855b1935387670e8bb08fe3176c3f8501188ea11cc4744b0b961631ba807c4151fcf37246c04fe588d211d45b246478c8e320a3f8c5ad0fe1191e0f6864713c12b0e2c184731585375e2a58dd69f9f18a46d34fc18b5e17327dec5dd236d3e962a485dd1219287e50f81c5177d3e861af85490bb21f7c326821107c9371e1a78dc69f373d3c5228a5306be176c2ec8651086610545134f9394aa14ec5264f8b8a963dfe2c3863f0a75290e2ee85490b0e18fc1e08f6f1492291c29d8a429ef311a42398bd89eef02ec0548f4c8a7713542ad853a9eeb15247b7c35f1edb13442ee8d589eb30b94137830105b93d3e2a6855114893d361308ca69e9715443e14f4986a20d0c2204f478882149c1b44f4388e63d0608087e48fdb00243f64f3d88da23d279dc195068d3cde0e189d29e6b13446b8c35f02351f966b887e49e63079418c4f2f8b5a11cc2ee89fc9b870bdc6e14f2988e63c9e2a487a89e3713441af811b208e2bba782c55b1b693c0e301831891db13544764efb8b5a375a77cc34320ca498a77ac5db1de716b4777c54d236d1e2620587889dc704048734ee186020ad41914ecb8d52197c32885e70af210ca761c7e3086515f62ee857c9a271524689457d8a9215f2622cc450869385670a8c189d7f2f9457a89209d6f0d7c83c4eb386be153469944e58bc609bc2724ea9869e498a752c5dd1d0b15242eb474f82b61d3a740c469120139e62d38aca9ce30af409c4e6f848615b26dac5dd09a2151c6da4e5f88da2f4a72ac14911d5394e042842107a2110c1a1810900612b2e2f18aca9ca302e41884e3589522f3a718c3431c61187635d85ad0c3938ce39d867f1b4d38c624283d09c5311dc2378bdc9c4b00244174e23801220b2405c009101538860ca8ac985ee2b223c7c5b10f1d1c5e015802d0e2e081a6fdc0b7017237ea70fc23b031a0c3a70ec46d173538660f687de93c3151c4f04e1588ca2f9a709c7df1861383e3ef8c049c1b050c4934e098b720bdc3024d418bc23502510c5dd09aa16d45104e0785ea475484387369c07194439446efa16e224c84486ee9bf71b4c1034df188d211d45b54de188e611d45bf46e984ca1ba46c04ab785e20bdc6f78ab69bbb062c078815a9baf11cc4fe47e58b961d7485286ff0fc937266b084309b8b0d4c2204dc3a11e36026d5c5db121915f644985830afa426265accb5186d2bfe57f873a9b3b175c2c1875d210a432c2e64d47895a2f72697c19502e134a662284329a4b16942f185a31bd6170c1884d23894a12a45cb4d1389aa224a687c46d08ee2d5a67ac417124e422c2174ced8202243a5edc4ad17b532e660984a117e932d62528c0e995b0c748f085cc95eb105457a4cab99da39b2653c4010ad917562ea813e944328846494c9b86fa13fa649c4d50ab6150a645c10118dd31361ae907a95eb04042d88af496171c1c32f8d8095932b2481d4b05a10a09ea510c6850e7524362eb88dd8eba475245bc0591925224e2ee8b04911b11c42398b908f2700243c948738012207242ec0750271212e0d68239040d20f6238847308ca2db241dd1e30c091e8625c87a08fbf17742a387de90733c5425e8f348fcb10c43f1c58104f51f7e2688b048f87176c2d689fc8f5346cc2e847a1897a354a3cec5dd16151e4615e8dbe8f1f11b44fe474581861d12204c0cd08110c860648320811b033c046478d819a37c23c4c35b1b391e160648198829703340a547758a8e36aa3b4c03d10b91afe06886be8eb3033c91446b7806a1ada324c1af0c911ac60c78dd68d570354358415d80b20572345c0d90d551a1e06b86868b1f01e403e8d2520ea348c03d8d13237e343c90a8d2f0b2e163c345415f8bc6057c01690f70172498c0c6809e8eab017c0328f050581067e285819e8e8f15443f24731808e3712222c23908891c5e05d92628b8b13ec2e246ef8afa125a368c5550aa61b42373c0a923051b4636881c3037a1f8a327c64f10e91b4e01792628da31f0c0e287a88d3707940f38e5e8d1713ec28d885e8cef04341e646758bb6177c435464f90a21284431447d88fa130a10dc6750435192e11981e28c930a440f046479442172a31ac5a1055d1866872806c8bab1d1c0a04161841605822e2c88d0c3113ce0d381d8896b1544509445d896a34a47ac44498b7616c42db8c34887f17141c54339806a0ce2204c3a5097e) (q (ReplayFast.packedGroup 6 0x161c31485231b4e070c4bf49d98a8e27646d58bc493b3151c2ee85af236d24ce5df8fa51779248e2a98ab6916b153c2eb474d86ba1dd46c387288e4307140e189328c8f05ec116449f9c3208b213ac123027d098e13a85f5098e09d42aa85530782127c29082630c8e1bac0e28a3d14961e242948a0a8dd71d3460146478a522762131c275079e460c200849f0a42155405d802f0402154c1a185f70a8a0f0437586470a5240843908263094a28ea390ca2d14621e2450146478bba14a4323841704c630545c2835908e234ca375c5550aa614841e085430a5240843f845439de6306a24fc2750aa6155424f86ea89cb28f40e28c16893f0f0413a85450bee15542a9918308020f3c01780bb0402127c2ee80b90bde3ca42728c830a863e8483245438bba16b42a18417094a3e8426885dd0146276a2a1cf2f204228b2272c02f04020d441a790750a86139418882db0b2a128e0ee851a893f0f048c180bb01720f3c016802f0402127c2ee82bf1b86320c3908f25116a128c79648b58bba3e845204721958630c224fc1630e9e34e47964275956e22d413a849f0e42368c45c81c512411c8645a87210b4a09d424f8acb0936248a45ac7210a4a09d439083c10a4214a44ec88b51413300c5fd8c090f122dd24eccc2f184a30cc3c48b928e432adc24f82750e42368c491c9210386229a3cec4e308811bae375879d116b12946a3479d8bb628cc6018c0f17f6153c77d46eb9e9e30446178c37184a177c20b84730dd51c8655b82750e42300c617874d894a305a2fecc11186e30cc5c984171bc217f2390c7210e9a1e7477a8c228f3b1294390474d9dea303a390cc11186e30942ef841708e63aca375c35f1a6515f6238835d085d09d62be849f010a0f043758ab70e4234941728da323060f3c2a480bb01721004017802d0a4208040ad827520de42342ca838f08c61d347e784170f391d36492890b04c6247a390c3c123060f3c2a480bb08023ddc01783430a42413410081df0a521d3426881c50fe20d7c08d87210e52186c326853b07c628242058a3a8fe329045078789149d1d3629482e50a921d343238263094a3052131c4170bba13542ad85b50a76276439d877f0d0a098c302474d98362e2c4e48c2b15620d6420581cf1f6d1bae2be85a5093e0f041738acb23060f3c05d80b9080200b42928a5f0a421bac24d874f03da1f7c689891e8dd70b9c1e09183079e02ec05c8401005a0d0c52f85210a521bac7ba85dd0a92191c2528f7f1829191e5fb8b730c8e3002375ca430fe115f655b857d093e1bac1e0874d116a368c49188ba916b152426484630f851e7645a902112151d366d18925038a22f2375c49f19020f048c183cf017602e42008ca7005a091452f82e704120afc7d286eb0a9217742ec874d0f391bae2a486eb180932062be854919023dbc6184c818a9217742eb875d0ba22d3623184c8948715242ee8b4d0bb21d360f686550e9e249c0a1874d05bd1fc67ba8c068a870f042ee85430fe2129451f8f8b183d1fc62ee8a351f16302a2a1c3c10bba150c3f88a430a96161c31f853b17b5290e2d68a3b11ba276626a84170bba1c3c39c9243124e416c64947f18bba28b47c58bf88a87129423987f10b5a27cc51884d50ab6172c3ae875b0e7240fc2a18e090c0a07b44ec82f119011d0e2d789fc8c8f156c1ac840b204915f655b857c8c3f105c69945fd86b2187c855457d8bba0f042be8f370e86191c521854709a2375c20b8f1b094a249c0a18f591b6a42dc55585fd04ca14e278dc5470bba41426ebd0211469191e1e085ad1bae3c6c20b84a5038a191c2348a228c8f13442ee864713b6422e13290c29e373c6c0e28a2c9e3711cc78d4c3d86be30f26ebcdd7094a42062568bd89baf16b42ee8bf71bae28ba3a1c3c121163cb420b9080894711cc2a384170bba36d42c190b723921c0484490ab0862249c07f84a30aca05348848742a10317748c183cf0a9202ec017820119062b0c0e2908114812b0e60d8ac31561422e6038a37838a28da840c4731f9f0d7c7e78703085d3cde2be849f1b8615247b78f299b56290a6e1d18301760f3c0178201017215242ee808507823ca485b90891e5a249c6e1814305d21d3413a4f2d9862408452a4f29980e3c968108a369ad3329c8c1457d893e15f46b4426385e2098c16d457d84120afc1e08fa50a9215f43758c188afb152410486eb0af935a61e0918307d235a479b8c309ad30b9c15f8f2518362ffc20b8d6908d22f82792cef30412151c23985dd0fbe160c6da91c9215615943a1916d034a1a92779cc071d7f12845f44dc38bba3ca448e4d698a8e0d7c21787030c7618fc1f289e1010e07b4116449f893e2ade7a483ce893f2adc24f8dc3020242042ed9183079e3d3c6b480bb005e160c1009085190636040e28aae9b872adc692cf7723052d4e0ca8dc2956f0f3c1a883430882058c17383cf005a460c05d80b90802297c3a7849f003e043c0ad834306a20d3c017908102023afc6538245156e349416991d106be3cb43018f24956f176c6168b530a9a2adc8294ebf893e058c84085db1de63afa843c54d0bad42066088c2f0bbe105c080854d06be34a282dc1ed20b538360e189430a4224fa69cc1010bba34e42a58583216e42148448d81038a2ac46038e0d1eb134e62ee8a49146e) (ReplayFast.packedGroup 6 0x315454781631266139415f85d90c9a194432a85fd15562e04613887b10ee343c5fe8c2309be09941ac85b9209e0f141f28ba109ba136c01e80ff029a198c29645fd89ca17f45e184751bc22dc41e2861f0a3a2df25e1c5d90ca2206453a82b115352a3e27289d914462a3c5d78b59175a16b46c94a8f94463dbc5478477193e2d8a547c4e5103212945474a238aa2152450d49d9976a2edc7948daa896b0d6424f41fd896a07f226fcd0f17fa411461141fd98aa27646e1826f05d22f0c26f8e0f1446007401781fd06d2154c66f4e0f9c1e176432a865102863dd45bb835920f62f5226fcdc31c1e176432a826f0bc641bc16d814305e23dd45bb8edf06b211c426f84131a653dd62528927078a30da5e1cdc31c1e42dc30d8bfd18460f1428e8bc29edf12945e54f4d803a00bc1b44f498bbe17745fd4f378ae634ca26fc5a709bd327e3e18477094a2d6226fc4df193d13962ee84e48bfb2e0c5ff8f2508ea127a25ac4b50a3a3cbc52985fd0bba175c3ae85d108e62902797cdab12663cb62528d478a92351a499c5490aa228f225acc550a3a24cc6d584b5094a3ca62a48bb2926724cc5e449f3894a27ca792c35917053c6e2ef85dd17552a262d985af15113c165db847716c53bee555847114f93b7e6098c0f146a34546054eb384ca16cc1444b5b96b62c7a50ac995037a2852729c2470631343e5fe841717692e862198bb496b711dc5874a85950a11d453a483d9702309c6118bdf183e0df42ad902c88d72d6c41e8d0f08d52d6e5ad8fe517412d6e5cc8bb508de2d6a5d0cb8108ce2f7a235cba108d62d8271ac5ad0b6616bc55a4e3189c2110270cc4bb09723e32709cf8f097a4052707c5df0bba303a706c5df0bba2a826f9d0b721124112529c5490aa2294a6ebc46d08ee2dba6e1c5490aa2294262ac49d05d2169c2f18c549af304340c44d478aa228ca65ac4a9165528262d8846f13f91fc62a9870c8f133b7c302461f8bb63dfa2d5ce0905ee3b7a272c5db0bbe304224fc5df0c3d0f46364831c82e3065424f817087830d0c1e743518b5a16cc55c434f84c616541e883c109ca1e2427283d10fe20f441a78c111dea300a1a7c3d1079e0d441a782630b52178c2ef84a5185e15348db85ab0b66168c1378ab88fe32fec60b85df0a9a46dc2d68c2489cb35e427247898fe232d42908529141212845f28beb0f122daa3f8cbfb1a8e3092272c3d1079e18a427287f1094212945f947f1946607146014669821a0f72261c5551595127e334865d210a179c2bd827a88ff11b423b8b6a87a3098c1e8849f093211fc261449f87a2098c8c183cf0152007c2908dd70bea17e424e91110a5214941e085430fe20f0424f81c50b920f047828e0c8fe3071424f87f08a87150c3a78dc29baf098c1e883cf069e38c26e1cbd9095a2fda3a7c4a51c6919de0e281c312750f4613183d10b2b126455943d1879e0d0c1a782630cee460c200859515fe0b9c1e7802d017202ec1e883c10e9e07b46eb87df1c1e370c7094dd78b2a35e61e785551e9116561318595079e0d3c1a186768b2b0f441e7802d230602e40ad86290a9200bc05d820106a2100483a83c11af20b9464185951bae17742c3863f038a3e4a6ebcc051862370e2528c189b6b035c2b64d9b838a070c4a14d25895a12945ef4a438a9246da33bc49d0ced165651185950a36128c19f823f05bd288e83782dd047608021e8c26307a20f3c0178343069e007c6f98a43093a394c1e6846301f615242ee8a229487248c8c1840115fe0f3c01780bb04020d4401680b905ca41d40ad8f5920de1654251840115fe15242ee83c11b3607146928a43038624fa6cdc583239247542e685af18550f461318d9b079e0d0c1a7849d0bba15241e84d9b879e00b48c180b9017617741e08d7905ce1d3c0f68549112615c48db4d87838a24e21e8c583210a0f441e6846301f6432c4fe4cad832a32b26bcc3cf005e460c05d8201005a02e4054874f0bee3d3269cd0470b9534962ee8583239207147e08a4e960b03ec6c04a41948206f44e04a2393fa160c2ba8b04940b28142378a22992706f44dc4bc3984e14ec60f4b238906110a52fc0cf004528660ca8d9a84c70f3c13186298aa63d22131c2630c52286450d81c517752866131862917560f3c1a8834f230610042ef8a1912462eea50cc55514be2c942a68a19178e344c2b68bc91516091450fc2f720a528662c191c923aa2f224ebc24720a518a631482630a4a275c8c184010a422bfc29285490782177450f8f7f1772071450c49d7a30602ec31480b9079e0d3c1a88d130622148400f802d0152098c1e08b2322f63ddc2a489d70ad6349464981c51af22efc17b8b20964715246898521017202ec2d283c10aaa0b9c5658ca7048a14a4591849b0e9e07b46924b238a9217745e18b2320a60bdc5df81c3133d2c8e5918b21161e1e2458f4d258fbe224c26a8bb89a2716942f1826f0b86168a66fc79d0401324e50b81c3126932062d98c0893af2a1c0e289d6981315247de4bc3951e2a0c2528a8495ff155452f4ac3a1461732314c9230c5127665d68bcb094a2ed2499c5dd176e2f145b185490b5e364a314c93304c627645e583c11b6a156c3148bc293b324cc13189d8948716b42a38aff0a7524ce13189329477151c66f8da693b32764314c5470bba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12740128553021a0f361e6859d08812a166928bd509522ff220dc2671a15050654284770835023e04785e30aa6169c1748ebf08d6023c0128d150bc6154c2d382e91d7e1474220859f09c2138c24680910e6201fc0a08e230062055c170821f1a423514655886913193516083902c828302443988d45028205fc5654d458e6201fc15e8d4501f6041c01887e510e5351672c813b00c200c268ac5e30aa6169c1748ebf0111023e6d1808e946328cc2ad8a3099f3223452a4bff889237ca5dbc2ab025e0aca5d2c23f03bd2c561218566961316e45844a7d88b633fa0d4c0d71f95023e0478a7d035227ce68a81bd0c0327cc4fa41a9804a1474047860114fa06a42a980250a3a023c58a8a7c8353091406b856904c208d423580bb071212340d4883d907a129443e41a9a3aa1d9c42a866b1e06405c0d49026962b15b42ac846b09ca2c546e190b7207e3f3c17a8a8e962b1a34246885503523e5418b8fde94fb023c28e87439e0a13943a18a530f522232538c2f50635256e7308fdd072e3f8a363cbff176e3c94082408f804a154c2d382ef011e3afc2cb8440811f11ac300895b079e138c04782ef0a3a1cc403f85530b4e29c411382550ad22e940cf817f091a0e2c2028f19017a3f943634a71843e081c11e856c92b7154c01284408c0300942a98e3083530d644ad40258aa6169c01285e305d20d3428e81a8883729c453a847314f906a601285e30aa6169c1748ebf0352022214ec5e3057a09bc2468345053a04ea0d4c0250aa6169c0d442df854e04e2106c5ad1a8a2bba0d4c04f06d200bc62482e90e6206a42b6825519f22e940bf817b05c20b7c137820d1ce109d615e82971bde055430041a9809e0da401790771892178c1748ebf0e62058c2b48b152042089c0bd81a90172123413a8deb068a106c14b846b202909d613782bd04e934564b984a512e1009628e8024971b15245e44b4785ea295a547cafd09522baa4bec03700d9256e54782f5168d25264ac896b05e625f24a3c95b128e2522446c1bd13a511c6238888d1a2a2e327c7cb1905ea2c9c7c78afca09711dc5664b27964e0bd45705047814e02941874fcb9ba215b2643cfd904163f2a527c1bd139e07bc4b44025809e00946438a4ea08b12340a050439c6a27f27a7c06301663d3a58acb150bf5293e2a990430ad9283e5068a3f08e228724f7ca0f14a91d0e4f78a55149e294c2f08742a08700940278dd122f540b615e8e59823e04ea434c8691cb1256e17b82f912b5409600487b4a04309040ef4b15a162027a547ca8f1629403602d90ee9f2715cc2174025878200926ffc40b09812e9612a81df012a17ea43ec4a917a921566918ba48d8f40248038fb3200239b480684fb0295009617785530b4e21f41138025093a04342fd809f0d8e0612012c2ef0aa621f41138255009e215439885a706d200bc0ef80951d7e17ec0bf804f06d20d04012808f0e6201fc20280bd091a408243ec21f009e21542a9856c87c715241f1486983d60794721485585de154c42a8569044d21562a985a7047a06a410380b9080200bc573809f1bfd108643e886909422152084c49d084200c408484429f1f11c456d4f059f263e3c7824cb99972309a810cfe5028140567ec8fb31f1239b480480cf097a43327f2c2bd024204ea7e0cfc115c13f3e6788c0b094a307a7e0c35915b53e86099818096b739b419c8eec9077168415542cd85ea20ec1664b4795a212b45674a5985ea0bdc52c4a8d9df62a3258ccb5b16322c9c2388b4696b72d6c23a847316293e4e5ca8bcb08e2309a7c7c47508e62e0a7c6c2f505912e965cc84ad174939667cf81e71cb13e2e34087809eef073c83e4f75894a3b165d68b7708163b127b7c9bf039e307a7a7c06101620c3c1544f298b6226b276fc5af17dd3b161ac847120453afe24d85fa9be3123409d4a118032009402f806506de0efa507d043141d27fe4ff847508d228024ffca1108de27fa5afcdf116be11bc5cf4e3386ba3db2707c279086537ce2da8bec9bc3029c05283109b8b1e047044da79d8a18126c9d0811835361e841832a99bf0fc49124cb58bba37ca64fc5470f851a1613285b90d09324e2a7854714a1317616b82b298ab105c5be4bc39c6621ea5bec5b3211502be2dc85bf17c1022604480af16fa2e866498a3896fb02bc33b4a37838a412a3a7c1c31b0d190e3218728815f02240578a2b0e9e3afa515c74f180d02be05784a5038a128451540af946e07140574b41951e2d02057c4a5015d2a3e2528cb490f7134429e48778bbe177451948658bbe17746014733839e1402388c4331c06369a352c6ad05151a3e2ef8b748cab06f44c3464d8a923d3a30fc34b01d1137e399871089b70d642af441ba0de317416e4419805600bc21240898a4a02221f3c35920f507f60d284f50d1e1a92044c52703fa02221f1c417078a11c41ac840b085e0f8c31d8702837315cc4fe414d8b6646da044cc55151e053427284db1b861764326865109be2ddc4328867146a11c41ac840b1a6610d41f383e30832106c081808907ea06e488344df89be11c425a44df894a2e5226dc4e508e6136c2a28a531a8e16b426f85fd8aa215244ef44df882e09942e5875d0dfe490c08284dd899a371226dc47309ca206426d87c31549136e2398819093e0d642528a7e829b) (ReplayFast.packedGroup 6 0x39e200cc10905de00940b1849b003209d4246846b0aa608340ab429789c60b4a13ac0190936009413a8263091a11ac776900707b63fe213ac1090032126c17780250aa6058c246846b041b0824116822f1a421f1c085ce6d16b6079c7d9401982120bbc01280190216055e2a9822d045e110412a84e3040d042e00c85531c62061c0ab8e25057a006408480250aa6042a0abc0190aa638c40ab85ad0212061c15e8019004a154c13782ef045a08bc220810b1a4209142c880611e1e2b0a0abc109030e0af400c80250aa6202c718810b85de09bc343822d088207ec690859d0b22042c0188157020e14ca085c26f0216014c0958c5d0301006600c810905de00942a9820d005e07e2106c01902120bbc012820c803341dc0c381090aa6169c0bb80188453112476f4177857a09bc24d85eb05de007c1a2829705ba05dc14e807504ba3f2a00cc369079e007400c84f1033b10940ce420d8aa60da400e81f9845a08bc12a8206833b0424012855305de08bc12e822d03f2061c15e826f0d0e17ac2d385a30ad210fc13a4175963e129458e41098a3a04240ce820d08c61312084c19d021227bc4468dd7148104260448187033a118c10681090cd208a2084c089030e06741bb822906ca0d840ce8025021204340c0410988c602047d48175005604220bac46302ea42cc052818b00ea04ea1bbc089030e067410680251af208a61bb8b18833b14742d38553033a0ba41148a530bfa1ea467c4229830e06742d3855305d208a40c3819d0b4e154c17480251e962bbc3ae91b50d4a171c7d289ea8d4b3e944fc467184ce11c22e3cae904ce171c23842e98bc60ba475f462986fa2fd2300c20b063106760ce8cf90112294c3d485fd8bbe178457c419d8a3a02240c3819d045319c42fe8dc30bb608a40de8968833b02240c38f4b033a1802114c22905ea394c133862883e3082c39b419d83e20bd43468a31094a06722fec5fd13f51a460f687368d0f0204041906e8ce327b44fd8943149a294417a85b509aa156c30287810f061a0c3358f310a0118a64b489cf05ea35422fec1bd12f50b4e2a982d28b8f050c07d818089b736347e144b59fd2180c7fd449f893e3f1c1088ee4893f082c1098ed888e30bd416541f183e2279a124c2850492027a1f1d02f0c06404a056c553194e11c2050c0a1015a098210dc0bb043507fe11881fe841b127425a8187093614743a189f3041a0dde1f18f8f05ea36ac1bb8932841b083417a8f2f1b862b847e0849f15ed12d624d8088843702a41304187804a154c10d849b030d086e012821b0aa612740c344718c52498a0c3c5a705da17ec2cb8dad030e110220dcbd5078a2fc20c3c755030e06240408cab01de44d4028809f068600c21bbc4732095086e2a9802505da024428e821b064a0bc404483771e0a0f8e26d84b5141e12942388bac86ef106c106c37712661f0c6118afd041a28fa1bbc4e507c60ddc832421b88d6086a26dc9331b56283c6118afd041b343c60f8bfd03de099c10644b588e6288c6d5421b804a086c2a982ed0122106e2728a530f5209e65e58279184d086e15a821a86072c54121918485a700740178f468437154c01282ed01220b4c181819d04350c0e18183e39e5a1f0a181c5db20ca0c0c1bbc4a515ee106c6074303894a2bdc17c8aa285a7154c01282ed012202220e0c115001619b20a0c0dd0229024612d822e804b00940a0809120e634520a7c3f50eed02460a080250aa6169c6d6817b1eb20bb40a7831f0a3a12742f18ebf0112024411382d303820da42e3834484f330dc5ca83e3182508361e28a208383009417681410b4e154c6d6817b029e178c75f851d02fe12743988441099a138424684e51eb20c7c18181e305e20c540b1813b022211ac1c584b5041a32e471a85cb0eb61ab41bb81c0841b11ac41e84e502c638d457788550eb6070413c820d0a72105c20a8a9083833cac78e8f151e42386c02281e5038112d6235811105e2156425a8cb917fe136c6928ec489b72ed45558d0f1702099426d44b5861a38d42e5875d0eb61bfc35686c710720dde13c853905162a6420e8aa4829f154c16e83270b3e096c06b87790881050601282ed0e62154c2d38141093a17ec2cb8441009e248c04f814f093a0bb418f828504920ddc6559090829f41cc343917a8283009417685530a3a053c24d817f02f605040278369005e0ddc2a981a90ef105062a9851d0e6211042718377028241121bbc25b067b089c193824b8476081a0a0c731010e08140a0831f040a167c2b68b15048602e415a837682831334193819f028237c210dca3f037a26fa0f8c4a513c9067649987c282830ad41228315022204bc0f88f05033a05046e18a8d141e16e4132828b149e086c35741419e0a38d48ea81410eb60994352419d833a24cc50a8dab1df60be457e41f183e23d7c72b8f9d1ef63c7c0f386e283e313940f8824b1b86293c7628a1d096a2832125c4e52086288c6a38c550bf907c64999043149e28fa0cecf75028211cc23b82f91599053e2a982ed062a1cc40b185a70bf6165c22584411892027c18f828504964604685818503ae049c0f880e3067a12dc0ce867122121a440a74249a1c20922685cc49013e41dc87c433d826a11ac19e4cab805e00ac85990f90172498c04f408f9a4a3b145fe4025811e)) (q (ReplayFast.packedGroup 6 0x148c0ef85ff1a0a33dc67084fb163917fe2ff82871add17fe2ff803900ae16a40f381a303920a1c6ea835f06ae1ee424a4cfb8cb2036c6878021004e2b9468a802d003633f468c8625224633ec1d882871bc933ee1f480570b4e16942d4836d1bb614ac27b88171bca0ffc67d8dec9a331964016801b0b4e16942d492770fea0e446bb836d0a56145c6ed83971bc9345606680c91a9d343e60c865901b6096c01c879104fa047c680811320ce18ac685806d019a37d2685c659005a006c2d385a907220db46ef83a11be91e462d287909833118c510c5f10edb132c57c468b819a1db232cc01b0042009c01585f104ba095412d865900ea0e442b4868b0a460ef43e381df1a162b941f48c1904f20494078875f1a7628546dd8dbf197a12fc5528a209833036c2f885a5057a04ac13e875f15f237d46f48d011bfa35ec6a984fb01a2217c1b04af9958e2a962d385a515f22a942348c19038626fa57cc5a70b4a16a4232846d15f12ba625f8ae89a1716142c685a50b16047413c82bd0262342c15942798b4e36c46e08dbf19d636cc6b1832f08a213ec13c81c317c5342e0c680f899f333dc6f48cb5889e2b1a62ec40301d1196632c8c6c98ab11a45b3465984b6006c655811f188609f42d380db005a16942d48c5507220db4295811318c213dc32c839321d2319428b8c4f0346076262ac25d18ba3152655c5a5057a316a62ec107005a006c2d385a906de444463083e11875315661f8c4b01a217c426386bf097a1bdc303819902022a92624c3d702d6352a61bcd210459308e1b38dda983f0d9c64a46e1809e1b825ffc5a70b520d9a5eaccb1053a2d1e009837e81ef03dc0ac4aed85ee2d1a54ccaed15320bcc59a4bb58e4225d25d0c2b905512e6606c8b81809601d25adc01d005e0db24f6c5491969201624d875e83df1054234843081170404831408183de021403f80830102022c76b8eab078a0524402445d88ba27b23a5c07f01061d2a4f3ce2d13cd09de017802d04ed2d462aa870c96470bd46d38a7084d309a407e827a963f0e6c6f44b1d99fa33dc67980cd102d2c6606680cb1b492c56919825095f32ef40e1899c8cef19dc5d04af7838622a2563cac70b4e169457b84731356070c5f34af78be2118c2d384cb15d3415c4d147358c421cd2563c5a70b5226440e18b9a845717cc2f783b50d161cc41154aa58b4e16a45d88aa38386265254fc3a3074a376a548c4630f4212ec6a74a8d875a3182536c4cf1ab129460668274949f151c7b64a4d923604045da46e18b4e16a437048a38202228a520c36718c128c62f884ca944316a4480810117311cce2de8732869b16a4177834c8e27007438945fd839e17f24f2c0cb13c9283e2f685e9044e09224f2c0cf01a638fa0adc49b02b504260238108926327a40e189308eeb1dd423a8d3885930be413582c89287283c4a189e4942b17cc2f88184941f05ac4f2483b8b2620ea506cb51158e0be453645c587f617124f9c23d040d10ce2de81cf08651bbe2ee86ee82d327cc0b481651d7927ce758816b1ea9279e4f38e9893df007c03a49ed9d3e3c340b38f1493cf3c4c0b38f0a93cb3aec0b28eac928705a47a9469f838606f44ee450b8c0e1a7a223c0db02b506d60da844683af142c2d1415f82be075a01ac03500d9239e2d985b114e5223600d888c859709ac16548c780f601e4755488d805a0daa43dc8f311d21294473472781a21c9a43cce191c2521be46388a3039e245a42ac1ad04720772423c3ff069203a21c0c6db0702005600780150d8513d60cf8440883f2f242408c24851b016402d828c830715540c14141a26213d420f8140908309040f1447d893211f241ec307065120e61759234904715546d647ff89263d6a3dec54d185914b619880450a590f0e02b83c28c93145c376461f8c9203a430f802f053607823c6c3f91bcd1dde1f684511bcd1da61f9833506fd1d0e25d87848dbf1bfc36f46e3a37a358463746c780c2017c09f46c581f6439a13cc3fb034609e2352c009103d1a1e24e8a9e8cd304046c04615893a0434591460d84ce0b2a2fec26b0511108621f84210952129442345c79c123e2c83e453380c60184257c59f0b220aba224c5e104ce14e221fc43f0f7910ce13582f30511109639c8433084910fe00488230a4e070c437443383da089a06fc0df1082119443c408d807a0232212c54710f5108e061876887a3176c2fe43778bc632aa1b2c5c3057236221b0c0590c290b7603c860c853b016485c427989f61b1404b4275874200ec03640058f1a0e6c833925b002600143ff426385d20222129c253042f179410b8d1907a1094e2eb86c904260c720fdc75d0dfe0f9a0cec1012379061e8418d870bee15b20bbc2351cdd055e117822d04a6081a085c11f055d042606a917a811f105c2194025884642ca00cc02502120bbc00c849d1af1006628e810905de00942a9822f02120bbc012810b0032154c2d38acb02ad006624d801904f2042c246808e8217042417780250aa6169c0858acb04e9042e08585530212009417784f105a607e2085c10904c6154c01282ef045a07ec24d8d2120ee00647118209030e058c2d384f10f8e1234235810b02ee0672106d183013d0066012810905de0064106827582ae154c11680830b4e13c416984af0bf5083600c81090aa6) (ReplayFast.packedGroup 6 0x222461f813518e2114408c865b0c2631b413cc3ed097e0e64208411780fe019c2f885a50b52082408b8279188630ec4448c3f026a31c42658c6d07c22a34235427980fe045c098813704122884115cca51a02222466941db9942333c4448cfc822f019c2c2858d04ba096c10482af195632446758889197a012403a83af1b7603e61f08db080ff01fc2b4821f00ce16142c6825b055e32ac39886ab077a1f1c08b839104f101fe03f821f0ad2019c0ed87c7022e03e20edc5f11886314c63681db00f603441f88135116e1adc6384117808e08aa07cc5f10b4e16242c285a50a3614ac3af80f903b60ef457c811683b7310c6298c6d187e01ec06883f1034b03741b0411780b636546f48df500f61ae41f680d121c503e60988135077d01fe2b480670be231d439883bd0ebe2be46fe406781da169412d80f9043e14d415e827d00ce0a4c14a807f019215a40e980c900ae356c08b8d771afa01ec8338cde822f16a4670815d091e32cc6868173009901fe29a825b0b4a0af4033829304fa34c40e980cd1a9d019e29a85a504b6019c097807f19ba04d465780dd06420af413e85691a9e34546ab83f10d9d01fe190807b0a6a019c09780f90072015c064807f0ad233f468283f122ba4654036827507220e6c67986e119ed01fe0648321034a14d4033813501f2082403f807b00ae15a46678cd507e247a48ae916d232a07cc13a85371986045c665407f81920c840d2807b0b1a161412d85a50a6a0af4033812f0566018c13e80f900fe00e402b80ed0b4e03740ae865320ce1254315832d00da0e44295856903b6145c018804f081237e46f283fb0d9d102613a839b1ba90c862c6858504b6169429a82bd00ce04bc159813504fa03e410f80390b4e339465b8d3502ba0324833862b00da0e4429585171b220e6c6c5406784b6169429a82bd04fa03e410f806701da16a43b687b9027601340b18173081234446728d951a6a0c8425f8d90881303e403385a504b614d415e876d0f7204ec2d480ed009a05cc13e8209034a102469f8cdd0cb23422204c0f900ce169412d8535057a1db43dc813b0b5203b4026817302c609f42048cef1a36373c19084bf1b9510260d280f900ce169412d8535027616a4076804d02e60af413e82090812340469586598d16123a204c1a501f2019c09d85a901da01340b982090cb2336436086950c26102232cc0f900ce169412d8535027616a4076804d02e6058c15e827d0be21fd43c28673226219623fac1a504b6169429a82bd04fa082425b84bf154a0464329916d0d82349a3dcc27d024e0a6465787b919651db612d85a50a6a0af413e80670be203ec09d82990eda354c6bd87b98192074a367c07b06c11a2e329916d0d81162e58f8df48a6b34ec06480f9043e360c02b85691b7637041f8858b0c4a49dc13a8391073614d46d8458b80f619b229ac6e11b6503e601c825b0a6a03e4066806d0c4a448c2c58c910b4a0af4345827d18f21b3c097815d18fd1b3e2f8876d19491ade2658aa48d17169415e827d0be204d40938ca518fe196626586ce8b1703e41f083d70b16096c29a82090d6e058c07c80cd007201b41f08625224603b42f885a50b520af413e86590d16043c09a812700a2132c6ef8cf30d9f2a9408c468b81f20f5c1f08cc30782332a32cc16b18920f046a1458b9b620f046db40f98a6a03b42d482090b161964087801f00a232841e780f88cb3058c35b8ca08b17333c29a820919421adc0b58d4e8a6b169c2d285a9072214ac27b858b194214d46bb85170bff37941cb8c228a6b030429a458b8b4a169c1c8852b019a0e6c2c5839b07420e442d385a907ae0d9c6ec83871ba9162e27b8c990a2e322429ac1e70fea43446f144eb8802498a07cc0f91bb512461f784b90d150136026810e822f013c2d385a9022d0476028810e822f0d0c1b741078c5e184c35f40f987b637b2077cca9084631fa076c5a70b5214d432c825b0b4a047415e827d01f2041c07780ed003609742758491022e347c679848f20ce18ac54f927689d7032406091111909045e12d85a5023a0af413e80f9026a03b432c80db0be212441d192770c4a18bc891861309962a9408b8cdd081315a467e8d0507e21022248c25b0b4a047415e827d01f204d407780ed0cb234ac6858d010d9e49da08ec0f901da33ac0778d170cb200ac69d80c909d636c408e84910c4a068c8918d63091e09f422c44eb8b4e16a429a44918cb203e407680ef1a2e34ec0648ceb00f200e402b80db023a18948918491050e0cc46d984a3a0ea36da08ec2751b7503e62d28d0f0be216a4263848d04aa00ac251858d0b16047407c818d0b0a096c2d2865900ce04e415e82b30a46077a251cd0f183219642d3802b0b4a16a412a84a3023e04bc07881dd1a76285468b8c39197a358c0b281e7114a227444f88a9112a10542df89fd09d62df2251c0db0b4e196468782550042009c5728d15005a006c01585a919f617fc1b683e90b4e16942b4852b163a128c31292770fea09d41cd8d6b0a2e3752251c5a50b4e14ac27b91230f72128c1ff85171ae60f4c6b544a38b121614251827d022526365c481c313192c7627b8cf3163a09d428b862519c21ee688781e71bc517fe32c803907d2036c016801b0056169c2d4825504120e441d8806d0c4a189c891836f0ad2))) (q (q (ReplayFast.packedGroup 6 0x3a3402d803b04ea102431281cf224619b403c800b1d12044c0c58e8682333a7409e8e8d00b60464743818b1d123a2c03c80d1031e38041cd889c831f0464743818f025a187a41dc3930e91187e74e8e8b097a3a7c2648399089a2d920c7ce9d02323a1c0c58e8900f204f4746805b1d1603441c8889c8233116c74e8e8b07da03440028e010b8a3a2c74e80d1153e04f47468119031e187a3bdc22b1c011dde09b8e9e8d83235474b4409827a3a3402d911900f23a240c5818d08123a5230fc2831d290b8e0678e8a831f063c0c68e8719820a1a0e5c0cb236104f609e81cb1c021a2c17141cb80723a2c06480570c3e01ac8ca81cb10aa3a3c3c887b883971a2c09e41618a2e077a09ec1610a6a04f20b0ce8b1d0e380430f80c90d823a840e581ad1d1e00e403586250c5a448c35087771d2a05845104777831a2ba466081148d83380462480390c3e2c1c06486c100d6002c68e46c180ae187c88d413d85c631f463c813d05220a6c360834b10751b0674f8e871d16187c74c84510eed0b8e30f8855016e07740d786c11d320b8c7438e93026e3a7c2288e8b0eef12ec26489a285c73a3c0c7818b025a3a5474482e31d3e0b14226895e8c3f1ddc743822b0c3d1dde3bd87770c3d1dee05b81e30a2e02dc0f185111d3202dc0ee801d014a187c03a88551d1e01ec75083fb07223a2c1de8c471d3d1dde3bb85110a2e3a8474c827d1d163a740688c388eef029405b81df03c60074017827d00ea0ef43cc883b1d3e3a5c74c8e9d023241a43bb461f816e380462981e30ef6187c7434c539c02015c27b85110a2e3a8474c83fb0c3e3a1c0c7818b1d2a3a24745860300f20324857461f8c3e3a2a0e5c0b7039531261f88e9c960f09f442a8e8f00f602dc0ee801d03c602947498b0700ea1b0409b83911d323a7c1fd8c4788a22f540688e9c960f380488e83fb160d187e70080c9016e015c30f827d10aa078c74785170a223a6475083fb0f72465493b839b1d39187e70080c9017231f463c81eb1d223a4c2b48ea118723a6428b861e98730fec22d829d116e01ec0078e8f070a13dc6904c239d2e3a6c1e98e9c963f215403d8e8e963b09f40ee424f8d8619b4003824e960f145c74c4b0388b63a1a574c511005e317482a4ac5831e048a552c2791d152a7e13c86130cb52a36119877b03c5297674580d1077a0eec74f8e9704f228c61f686f522b211346f34a218ad23a422b2c4f704723a3c1208ea100b2341c30886030ac9004602c8283142a45748c5919b0022076250ac00b001a3c1a506c20b0499250e74d88471d3122761f79058909f0b5c42541c18dea1bc489881c090770ed428b8c9d07111fd602f80d901791ee603d915c87d70fac1f88e991d363a8428788468f230fbc74e477b83ce3a4c14c8e8c8ee71bc435f46f387da017406984011d3601f48ae91590de61db61cc85c48de71da4367c45b089a3a1c0968e9e8d83213c05483b5005e41aa35cd06b015201d235bc0cd00dd1aae06984108d170a64749432d87360cb434b40ed846216841a7884b1d1a16742c98ea9017210041ff8ea11d32146c27d830f1d2a180c07689cd10760acc0f3812b1c010a4e1498e928cb301ec87f46539d1e18de6478e888b8b3a7c29ac1371d25143606981e90a0f0e6c2e244a3800600343b94443870e3a6a204d15f1d0d0cb600780d307da0174322861306590dbe6908e8e865b1afc74543219d260b4e095812f1c020e7474f422b82563a4a0edc4fb065e0fec1c241b18a1a141a0aec4430d0e317a087c10f1cee0e6c811410f87260e5c74140f992863612076ca0d160e0bcc55a40c395622d3c1798b0280ff01fc53582f9158901fe17b82f514b9019e0338f3307b63a72033c3e1009b0f4c74d403d805e06c4169836e8003019c0008c4b000200f409b812b1aa632d466e403d9a76000603380ed0b4a16a412e825b000209f415e8cab007a012403a810f02660e440b187911b76034425f87270cf2184c13c84111b660fac251403d84b61694000827d057a32f4104804d1922019c6558dbb084618dc303816b007a169415e85a90e8a1c9c25b8791091a0ee407c404d84b6000413e8067195617c412e8731008e1d7c57c877b0f21000603382090186076c6368c4301a2000461f888901ba30ec10f8c5307de1b3a000c0c300ce076c6218c6d01da013400085550be630dc03f852302b9013606885a9009a05cc0b18c47091e44c433984bd0331076e03f83bd02bb17c42d285a901df131c24640c380fe019c096811680ff17c4265807f00ce17c42d380c318e2132c6368aa515d1030e09880c31442334a061c1310b4a096c00082bd053208245108d0104560574398865b0722184c35f8df48003019c1048001189e030c6bd8d63026204ac6598ce1158e22242288c891ade0ed439840c3826e358a000c0670002030c0778117825e316a077c067144231c2061c001025a28c4095807f95f236fa000c20900fe030c00080ef026e33ac4448133026e32f2077c13719210006061811700fe03b412d8209064200040ed80ef193233dc4448cc681df034413c86f50de644c48ba80ef0233114408c40018b5204c4024810f02c632446758db31b7612fc0008744864316142c68791045604c415740c3822e01fc03385850b1a096c1048cab1886319461d82af0186) (ReplayFast.packedGroup 6 0x44746801500423a1c0118e9908b603a474480db0e4a462c03d884f1d1d00563928e9500463a6406d80211d0e005422d918b01563a843018856802b004474680971d220b8c13e80211d0e00ac0f0856503b9004600a8e9100463a640898ea109f603c40108e8708b603a4744811901ea01ec04e8a151d1e004413e8e951d260c7c16b830881e3008c74c80211d0e036c11882351d1e3a5414180f10e0903d639280f48227008474380231d32116c06d8725196202ae016807d09d63a6a00ac0211d0e008c74c845b01b60b8c74580151d4232c4015807b1d1e02ac4f9401585c6008474380231d32116c27d81e5002902ae0748e8900463a640108e8701b60afc16b8e9505061c1405582fa81eb008474380231d32116c06d8cb0802b1b6c00a838481d30084743807900463a643928e9d07da29f2011c0211d0e03d40a98e8d1d260a0c74a81451c02044c07484f704fa04640d0802304fe3a42011c2e3022603a427b81451c0207a432c8e8f00423a1c07a82831d2a09f401181b100f20c5431b41b185c6008c128800d21ea1a720d0c23504763a4474782e303d219620a9c51701d105161da802d00361ae2089c0e91d3a0fc42878ea081d300b407480211d0e036c1f483ff1d363a7403e840919623a7420480211d0e01641f483ff1d3601f43368625005a113c1c58e9f07560ecc74b82751c0103d607a80211d0e0fa474e840901b60ffc74d807d06c103d6016906b01ea196c3098e8b05fa3a7207ac0211d0e036c08940f1a1e613ca04bc23300562c72010c02d012e3a8407889430042025c75082371d22090474680f504863a541718e9302563804169807103423a2a07ac1e90ef503c604b8ea101ea03cc63e8c790361025e01080f11d1201e407a80f318fa31e404b8e91046605140a981d70a123a620ebce8d00b60fec39291e882a7051401080971d2208cc746805b01e23a2403c876d23d208ac70080c91d1505160788e890042025c74882351d2a08c474782c504663a340d380bb005a45b40fb85371461025e04b8e8d005603cc07a8c7d18f23a4c14c81e10a2a075a04bc1e51892016c171802101e23a2403c80f501e600b48e386a121d2025c74a87591d15025e05d823b1d1e069c04b8e9918fa31e40a9402181ea03cc0168c7d18f205140108e9902a7142407440279d3613dc423402182a63a841008027004204640a280bd017e1a5c74684fb07f60c841c04201804e008408c8145017a080474a86971d1a03d4079802d18fa31e41638e990a260ed470081e91d263a4414a831f1bc10b1e0138119028a1a5c746802d02a63a8427d81e51d221fd47008e9d029628c20a9c14501ea03cc63e8c790362159a0a2c2011d2a1a5c74680f101e602a439286c1028a07947488e930eae0c7c1708260828b1c943608e8f01e23a240a28e9907fe100c74d8ea1092614dc4d941459d3a1a5c74687250d823a3c0d383e900b603c4744807901b631ec3678ea108023a6c2498689066a48948ae86450d86198c8ac814509f213f40a9876907960b1c2298531209d1b3e1f484fb0cb11b06360802b069e081a360c0f11d1201e41f486971d1a016c912866301b600ac74d86c102a508060788e8901e6036c01582f10d9e1df43318a2108020802510c6cf01ea03cc63e8c79036228821f9c3f31463498c74d4a218ace1b3a100ce9b02a60b14100494398ba3a623bec0f11d1201e434b8e8d00b61c943c892248d9f1b3c392c4091d3908061008e8e8d9f3a8439286971d1a00b436784fb1d32211c1c58e9b075a334474e476d87f60fdc4a147259d4213dc367c0f11d120bc434b8e8d00b603cc01582011d1e069c16286cf03ee3a4c29b812b1d36380439281e70cb11c9601683e924c51b3e03c916d189247a2100c2071bd6080234bc68b0d2d1b0615f82068d2f00ac0ee468987361db4700436f805e211c1c58e9b075a335a009c059081200e430f8625232a1b5489181130016004c2238ea1032e3a641f686970f7213dc1b7461f881231f463c82751d2e0d14036839107363a6428b838a8c333a84223c3f122b90fae74c8391077a3a7c51886be85fb0e4435f406789ee019a0edc44f00b601f41f7840902320bf467f8cb102c6111c744404b9d1a068c74c80970d12466c36e86cf07f613ec02d81db070a3a5c007804b22ba02fc03a4349819201b20fac39b08120fec02e807b244a19b432290670c4a1b741a481f509f63a34325827d007201bc5468e8708b62d1c38241f580f60fec02e84090c8a1b743368625073607d21a4c05d0812191436e866d0c4a0e6c27b81f583ea1a5a075c07b01d50a7614e837e827b0d241a08c2282330464700813d07223a740528e93026e3a7c5c0839f1d2d046609e8e9d02323a6405c83a507421b0474f418f87660e1a09ece9d027a04641f5413d9d3a10240c786191c02187c745813d1d1a016c44e461f9d3a102408c8e99027a3a3405c807d00f23a6c7448349031606347438e950022113c83583b31d3d186674e8409027a3a3430f80790006002c744818b031a3a1c74a86190ef9187e74e840902323a6409e8e8d00b602e48ae919504ea3a5c1a0872488130344745418f89ee046474c818f1c0210241d78e9702323a64033c84700cd102608c8e9901720e320c7c4f702323a6405c818f0dda3a5a0c7ce9d027a)) (q (ReplayFast.packedGroup 6 0x634666410f8b2618d2025c04b021e0e741cc83951ce9012e025829507460e7c73e4295a0360e94739404b80964072149d07f1ffd0a462c8859f0b2e03aa11fc23f03c509fe1a9903684ef190c81b42758aaa0d32128c6810511093e2de85fc84830bc441c423b857641ca11cc4cf1b4108de17691c284631204343422d88ea0ac2115c5a720b908762a282e8840316a463341f7a3c229c20fac72f0e463682025c04b20550136175804c83bb15442eb41db80f646820ebc2770695075632f87e283a70ab4157823f01d1070684a8288836317841359242835f1a0c39941ad8dfe383c92141a188da38aa0c2c4150b622bca0b0c0091c460c34417400587da00120a9c5471c65052e2888840828b25fc0a28359130d05161af897e827b0bcc17c8b1a82330e8c3a191970691044e2c1857709dd03d61af871081e317f439a873281db15342a48c2e81d70d2c1c540db94b2299a055c5510a9a28ba04ec09d1c72079c7b8409d83d6079471b40978aaa1d82042c5e113f9020e177818480e32f442548bf880df0b94192406b8b261684156404d84b60c8a025c10f074239fa014c1011bee10d2013c44f0515008e2348eb6802b070c4e04013831a0602008c0d10e39001e3c88013000e3a3414980111d0e005405f80a701b638040f185171d3a3a6458180048043015c01c9118800f009c00a80bf00423a440118315162a009c00a80bf01b638040358003000d008e01380130046001e0108e91004e00447438015017e02a406d8e0100ae19b48ae9119201a18948cd800700e207541c8837d09ee0e3474c402380223a1c00a80bf01b6380403d80791d1e3a241ba90f08043009c00980111d0e005405f80db1c0243c4749827d063e008403d80790ca5008600a8e9d017e02a406d8e0100ae19b488c8625007601c401080231d2d009e06d81e71c01008e1cd8e9f11aa3a62009c0111d0e005405f80db1c023a540098d6d1d19004e0138e910026036c7008039002a008c74e80bf00ae116442a81af1d1e14543dc91950c3d009e06d8e0103d6036c700803901b6380402b8015017e446400980111d0e3a5406d8e0103d6009c74682830f59009e58f8013804e3a3474e80db00263802013c27d004d00861d280708023004408c812304fa00847468027802a02fc06d81d31c01008600881190d16048a00ace9d0f22012c74c801500523a3406d8e0103d20b8c0108e9700760e841e184a300fa009a010c79100963a6400a80291d1a036c70081e905c6015c1a0802122ba01f474d804d09ee128c033c391070d01360258e9900fa3a6c1ff86ec8043012c74c802120d600840258e9907fe3a6c03e838b09ee0132010c0db1c0200540148e8d07220082026c791002a00a474680db1c0207a41718057049d012e74e8373002a00a474680db1c0207a417181190a1a012c1cd83ed1d4201347478083047a02f43c380aa809b00a4746807b07da036c700839b002a07a417180aa8053036c700801505c600a411c8e8f1d3a013474c839b00cd01360378e9d005202ec32485171d2e3164026406f8052005411c8e8f05c6036c700839100cf00e40f5806f0c5a1a8450640299d3a005406d8e01010a3a6401484f700ce07ac06d8e01007203aa033c0db1c02189436a832c8053021474c801501b6380408c81eb03be027401440159d22005474e80671d1a08cc042c517012d019e06d8e0103ce3a742048e91002a01940338119010a33141f483ff1d36068c03e86c2810b3a742048e91002a019403380db1c02015c08c8e8f00f645ac8cd90e901e2021405e83e9238d021674780850f9203b474d40f19d1e01ec20480db1c02015c11b861881db143c75085370f95005600a8e9b1d323a7403380db0296380200ac0150232021492a8e8d1d3a3a6406d8e010ad2051475040159d32019c06d8e0118fa31e407885f50bf203d409e85691d423a740a98e8d033e30dc08985150a4614740b08e9b03ea3a3c07680150b45058606d8e010812444c8ac86f507a63a5c1b3843b154a3a7a0a9c0db1c0205160f380db1c021024283413d84b603d2089c855045903d603385691d423a7410d80db1c020e6c1f48e93063e3a2c74a86bf0c06225c37c40f19d3231f463c80f5043615ac07840f58ad6036c7008c7d18f215a47508e9d0bf608740fa8e8e81e31dbc74940eb87361ada033ce9d0ad23a840758e8d09f63a6427b806718b23a6c1e990bb1d2d019e1d680671d2d03ae74e84f71a423a3c2b48ea101d63a6406d81f51c0103ae11980971d3903a685681de81b703a475080db1d320ed409e835481b708ac7438e9d08121714007c3ed0732114406d800f17a903a674e84091d1608ac743805907e203a474c85351d3e09e422881c081b70e6406d40e99d2603ac74683b5088603a47488e9d04563a1c74581db0eed03ae1da8517193a0e32074ce9301d21f1c74b8e9d1d160ed41f540e98f8e3a5c1158e87026e3a7c2278e9d1d3e0e7c74584bf09922d9206dc4510539012e74c8e8d01b63a842868e0114ba012a06dc4011d361a2403e840907d21bcc70080ab80720f0a04ec05d08120fa40d680eb1d1d025e1b781608047192c74e80139d2609f414c829b0522004c743402183d20b8c8ca8070802b0a447494011805a008c74c801107d20fca008c02b00223a3400a823f163a) (q (ReplayFast.packedGroup 6 0x46d4030808505f20b2c0a4865909d5021656a8c9f15b101862ca887a804f064c3298471010a13a4030820f04d60be42d981db03ee1abc0138b5683b723748528668834f15342f340858326194c23881a703b6021434185b30cc50216577875d236a0b24349814904d61d6c35685b305f20a2434683fd096e0b742d980b116b2021445a83090a8e07cc25886170d290b76852866916b9076e23886530326069c577875d214a19a456641a78b66238c0fd88ea83270b74329413d88e204f40c981db05ba16540d384fd206a0e041fd819504d616cc1d586930d761a040138b64875705245b8438191d212ec1c041a795de069c3ae8767236a19ac165887b02922c4c1d58b70870334f422788e485bb2e2c2d980b11ddd076e53f8a57117e29940ed903303b6118c63b41f78a9a35520edc1f7032a165453a41938326076c77a820f98aa2d720edc19302c305845b141a7957a23447108ad2832711c434485b3027a02c43458aef0d1a1d743ad83fd236a1ab4347826b05920a3414481a703b6083c56482dd0326341c04288b523e60e02107c0b1161e0c2458841db95de1d9c335868d07fa1d7405888eb162e175c56483190a5e083c0c981da8d1f02c48438ad48d1702c456e8b8b16c60c245b7468994fe29dc52b85ad0cc71534042465985f22bbc3ae91b5038a1cdc3318a0280c3018456a44719b46196423886828d0f070c4c1447188e212a4342c1c313011a0e5bd84a916cd198e0f681828cb32e2c0e1898e8ca7194c53b44fd95a612a456744718386261216ec26b207613f40fb8d490eba1d9c1fe91b50cd611c428280cf05b919260a486488ca7070c4a54649a16e461c34944eb9caa2dca274c4e911c504f62758a6509d604f455e44eb89d60bcc5768a7e8c8b3774159464383862622210c54d084105b60b684968c0312740c445cf8b9e18041eb83d31dcd18067fa83e11dd1173e775900507b63fda2d0c3530ac914ce502846d140113a6478846911c9126e2d891b6852b035c04c400980120a520c3c009030d10fe0048ae4817b002405e4031801200c2210c549170d0dfe6da8098861316c420a89fd0b961d7437f81b109d241e20dcc1b91a6507ee18485ce83430bac195416188d22dba06fcb6106be2e22059cd711c063ada058c5dd0d1d018e2368ace80c3070c4ae400980c6002415d800906fe1082011c3971f6d00262108009004601843638463016214cc3dd87b70f6a16c40fd85ca80c3018c15a90250b421eac362860080bf15bc2bc8af280471f34004c1611c46017c321816101660024439881f1c561d7437f800900c61d547a081bd0f261f5c176849b0456008c412405f8c860584030805f087e191406f848d034221cc3ae84150dfe42a4218464582c21a92321c595084118de0808b0a8c3f0794627440d881a441a300c4871b5d168e7d181eb1c950fae20a855e86ff1224363434d87da0dfa17fc55706990a3e17986012071018e0318161884211f430f406585de089a031c0090f6a070c412851d05fe019415c8e2300121ed42d1806300be209c2d78161051e0fac56181eb03ca39121f5c00905fe058413787f70b460bd4417416185fe00243da81c3104a169c0de87d70aae168c031806102c20bc4159859108421104417878b05ea2b2c3fb416180ca0bfc15c8009104e20bc0b0855b10510bfe17f800907d620b400487b50a4a070c41246358bbe160a30fc4870a4e284217fc2ff00c90fae1f580648c3b153453640b1890e1b1a032c0650d8e121c2104065a0e203ec0588e2300c2017c0328873027e118c3f240658b4614cc21f907100120194030810d0f26207c0ca8f3908b63e0a299c06100be120409f43118902318a059c0b308ea11bc41940b3903e11a440e40b180c60184058810f0a66344c7a740b18b4602cc058852906221874290861f05ee389230fc00900c6209c63987b48c3b14a43f646198b820e3a2fec5dd1e4d17160f58e4e8b47202c29387b10386204a2d0c5b10b661fba2c9c5af0b6625522bbcecb04f615ec2c08d288acb12741ee4537809201d229ac909120212b448e45318a623bac0698edc8a6303140638fd68a2b01dc03e8eb48a2701ec03b807d1dad020e24d80828a1b11a423989a28a130ae42e18d988a0f176c2f08b0c83e7069c0f940f7831a0b5407b44fda076410470444f980f601dc76a44f39926291c2a58c2c874f119c83d86df074d10ce1778911120a12b449741c183820c6a1d9c3b31a9a10ca275caed15b9128e17a83fa8887152447d44099fb207947d94401810e278a187c475131d05de0bb830e8487090c18743fb863647848ea43f383be3484119822487d7172415e43cb91b6040457143c3a0ee04721d9c2f305950eae0ca8a70870b167c0e943818a5e07ca1bac35d00510dbe30e867086ab25942a3896683ef07dc577432d91ae040456f40c382ca29c203fc07f018503ce0798ac4864330140e189b48613153461e411980760462007c0d1001d09e6068827885fb178c50742fb8bb61a12148c58905210b8e1f6883a85c3030401a418384b6060a169c44d0f190b1e15a883c8453172411440918aaa0242162c077118d062e0c590de82af0bac0ab41f98aaa07e2158c5b1203d0a7624d8ab28493178c12442298b5a08a2048c2eb01210a6e2a38bc28533013c1a1836a852b) (ReplayFast.packedGroup 6 0x154c3ce43dd87ba390a238c49920d9103600f838a87bb3eb41cd8fb087ab1164664832686c7398c2e28fa6810320ac3fc87d90f2a0204410433b96be2fc45e384671721008e0118e4d1c8e0e4c724402380460e841cd8fb48047008c7dd42c19cb60e4c72e42a586760a941c982c085272f9c60284ad186109ce14982731eae39aa15ec3c513690a3e2db8c9a84e741841c98e64845b02ec8c241b99516266c0e78bc0811708b414785450372022c5378273119a2ae48ea875d214a46d43b3866b018629842f182bd0aa2277c173820115163d0423a852714f5030e33880c323790af60dc808b057a2aba0a9c153152d0d4623b8dff0e3640f215ec54d051f022c0dc83511c1a46da139c08b037208b455c8a97053a2a2c2348aef0eba1bfc1f3880514f508b604581b9152e2aa40a9c4a11541022e04585dd0a92054a10ec2730eb5054e8db851d1c69022e0dc821d045a15242ee81530d1646dc2d885750cb2022c5404153900a15242ee91b70f5211c42d888e702a62a02116c21d0902152424c85dd1b3a03ec11683dc84e71354224422d86a613ba10ec1b90a9217742c191c90b9a1ea471a8523206506e6640821d037a16cc13291db037208b44538101133508b62ca82bc843b320413285b3045a476c0dc82bd117204042ca8a1a8373320411685b306c617343ae875b0ece46d4356866b051e09cc15e829d0b4e08740dc4363990208b44fc85511b562d5215ec2bd190208b42d985cd0eba1d9c335875b0d5a46d414789f9037a25e215ecc81045a09cc2d985cd239209948ed80fb01120af43b2865707aa15442a28a3d11723d0c0ca8a1b06c613f423b867e87ab3204116814d10ee06f42ef89b2857b27e42a88635167909ce1168c810b6617348e4869d038a28cc3268634822717343ae91c90e46044a116c5b30a3e17343ad86ad0eba42941168c8104ca09cc15e83d50cd214744cd8bc11eee2f221eacc81045a09cc15e85b30b9a1d7437f88fb0a4e23bc1f38902857b16cc2e6875d214a360439191c9057a19a434a42bd8bd6248447d842d0a9a044a139c5950a3e32042d985cd0eba42946c087670cd608b42e4840d0aae0f5413986691766424c65682970a3a0bcc12282bd13360784196886905ce149c239c731045d09ce1398c81045a16cc2e6875d07aa179420685570dfe246447d847309ba240a1eac40d0aae16cc28f85cd0eba42946408d8101f608b41b182650b6617343ad86ad07aa11fc28e89bd183a3ddc612447f8b6617343b28657032a11fc6ff8b6b09422dd21eac903123212844874273881a08b4640851f090605342d985cd0eba42943b2865704e619a45d9852707a909ce13986ed11f5120e28f8c810b6617343ae90a51b0203ec206855706c608b43b28657239218d4487814d17f60f560ca84c086c7120c1b184410b3a0f52260c47f1bfe02c2206cc81045a147c36d85b30b9a472431a890f0b6617343ae90a504d205348e486351b0201043ad86ad04ca0a343b286570e462f4c7a48c0310c611b40ca81130376130425383570819147e28f822d190223842d9826523b604042ca8b248a3f32045a286c7166108b62d985cd0eba1b7c64090a5160a020c0a1851f0dfe0bbc2e486f30d8615342a28201100a1a5c210822d18051bce36f829d037316cc2e6875d19021bfc8e4880516be18d45d581b9029a0d6405844dd882a137483c46ed8b6617343ae86ff103206e41ac852701611b7e36f86eb8b921a3a36fcc810b6617348e486db0c6a36ac60846db8a9a1bac07646cf88d207ea363c4a916a9137626e8b7c8d87201400c41fd878a07f2360cbbf08d22fa20feca5b03fa27821e6c5f90bee0f3235dc52708d51ae639887c7045d1ade31e85028d4b0f141f245158bba1452349c5b31f791a1e752875c851f0a3c34981bd0d0d0a3e4a0828f12cd1a764e281bd14891a5e2a68bba8d2b2eec0e1899a8d2716cc56181e51d651a3e29380188d1717743d4467f9bfe28f22f5c67f124114f62a88359037114562a585d68283156c29e40278b92009a002c0c9000903ce03c851480930a8407940478bda17ac02380490311039e07381408d13177444340f18b7a03c2336c057223103d62a680f482bb033c336403d803a00f2012c02502b906d687681b48a5b01f4296468785e627aa139c27308e63cf233fc1fb11f5198e2aa820080bf1ea402f8f1a82c305842378475174513be2c191b70cfe15c42d885b309de2a5232cc8c108d2230a1c0c5db070119567c38ebb07c23e020f7cd7503de2f5a329c549182d19267bc8e1c80e301c42528bda8c2f15244534579828627b2297c101194514362d4882289fb15442a48a0a837312c40dc44eb8d461ab483e44b18af210ba238ca7708ea2a1a1d5c5e10bba27aa16ecd2105b90e062ee89d08613029c46242dd83be08cc113413d8a1a04f2164c5491755048615a830702420aa2139ce8111f109ae7a0892c848706546ff420f831a090a0fbc4a1184103a62a483c51efd01ae03580e883e7228c4ca41db88fe2dfa0c9c14913d904f64c8846d132901be180806e821709cc08540bd8bb6188a042c3070179018e32a8a0680c32634013c471027a194c0c9802700c202140f980630d06076c343406380c62b4a0f9c595004d076e058854d0c91021623888eb0386226a030caef0eba))))) (q (q (q (ReplayFast.packedGroup 6 0x26e2e5875d0dfe0f446bf83e6800f027404c8053004a0a540388553052e095c22081df0b3e1644270812102160abc1c58159099204a40968006813302741e1835300a6009414a825f17020f440a982290dda172c494862911b608744964053804a01c46418ce31e9a11fa012c51d0b921a3c038802500630ad40d04025806201c42a9809d065600942f680530652026c36f8098813717b42d382bd079a16742cf812903a502662d3843d086e04e4278855c80a700c40388553013a00942c882bd087a1b7c16f8328804b01c4018809d015a0cac2fc82c700a6154c04d8099062a00942898c871fb23bb48038f69018a0fd424987db2255026e0a3856c810313f4322404d82660422018c5c9003201c4018855705d6089c15a8297009a0c0412540318b9201c404e8053052e08142a98031091a08a404c85cb093e1d7437f83e70102127c2d382bd0b3a165c2cf859103a61ff430783290d620d8c092845c81031724038809d00a60a5c1028031091a026c24f83ab06a608a40a085ca80a70b94180832280631724361855302ae01c422084e302c200c4175833c8063169c03881570882167c2c885970b3a02740e9811f02ae11042cb85910b4e1674038859f013a074c6ee84e302c21384195838b0bf20264018800702521312018c12d0995001e029803101021d1c3e180070f4d05861728ee082af172436185531e9a01c40b082eb044e3b840ab41618786154c0388fcb1702248c12482b520ee169c194813905420a9c278834482a716b457781418eba1bfc36d413b88de2f8204ec2b500e31bac038851d013a2a2409d8c09151504ee0a0809d00e2054c0a0808b02760244203825b013a1474038829703c236ac28e8bc51792073c5d78923078a168a0a0c51d00e2027454485cd0eb61ab4045813b0a92050209dc09d00e2288c09d81538d26266a09dc527027601c40de89fe8277022c09d851d00e2027454485cb0eb61ab42fe814183720904759413b8a3a01c404e8a890b961d7409d81bd0a2a266a09dcea51435027609d846908ea02742938a728277027428e808b0276060c0f68f41119a232c26a85490b5e172c3ae87390282233a09dc09d0a3a04ec29387e502020d6445f413b82761d742e585750b5e14bc465413b8dfe310444a81bd1159027628e8071052e0784045813b013a16cc13291db0202172430b81bd0392096c04884070a4e40440a9409d896e16cc132813b0b9a1d6c356828d0eba1bfc8ed80ff0202179428e8071052e078404583150c2e06f40db81610a4e0724175825b01221cc44918327013a18a4178819b085e3acc303852d0d3507262a488b882c304042d9851d08ea10a42168527035a23b44774153891a0d8a0a6cdab02c104ee28e8071011604ec3e185b30b961d7485286690eb61ab44558929039e06f47598241117904ee2e484750276149c274413b8b663b8a08ac1011b3901c6293814d01160bac2ca809104b61cc4038832705e240cc23185b304ca17343ad86ad05160444362813a80e3022c0a6811504b60bac2ca85d10eba0c9c03881c91d4a054a0e4cea5155101c62e8875b0d5a0bc475981cf0a3a01c208ac1dd0a3a164c2e6875d039211dc08a894f094225320e4cea5131504560e4851d0b2617348e481150c6a228208ac51d0b2617343ae808b029a077475281148393022c0a681dd0a92185c08ac51d0b2617343ae90a504d2360402082650eb61ab410484e710720bc47598d490346072433d91231366128408a41dd8b2a25442d985cd0eba3a944de414d83ba16540a6827f08ee13f437c427f83ba05342ca89330df10536379814d0ba21d7475289de829b1bcc13f8877029909fe379853304fe165449984fd0a3a192c2d985cb0eba42946c0829508160d442a48a4b1172073c0b58ece8de706f4299c51d0b26172c3ae85331d4a2502299c5950aa20e04379427f8b2a077413f85330df306f437c453384fe14cc43b87a88a6706f40ee427f8b2a09fc2a885330b2a11dc499427f89fa15442a489df0ba207743b186330116154438285490eb61ab428e85b321ce03ec52581cf1d660bc41938a2704fe0f32382c59512651be637c8477016205344ea46f993b605342ef8a2c83bb14742c981dd070246da0eec51d0b2617343ae81dd0a9225020eec5e503b91bce3d4814d12a211dc4a546ed81f21ff409c464581621ea2258c4b10bad0c263228dea82af055c18482068dbf1f1c7e58b80813302646e8837e8db727f42a88a23020a152451946c789fa11d451146979a4221a234ac5ad0bb619348db468b8b5a176c8db854d0aa224f219bc3371c92079472e43e7916222cc1f388ae8cff15243de46298c5223d420e88f68ce328745148465147d196670a8bbc8c53105c20a88fe8c3b0d7c30e460f927624e4250893689bb05241d942c192b6137416045eb8c522e5206fc5eb01bd0d161a2860e8a03133c280460597220f145bb44ef81763942084c1090311036e06d8a9884a316e430282510f01036e06d82f914b22afa038c07109dd17ae1ad8359177917163a389fc8a3f105c07a407180e230342508bee89df01c461044c1950a32e215ec553088105a67a28fef05063ec20b3c2bd139d001e4f38e05072e05a400384c102ce3c2226ec3a107363f6a260cf11072e3c4a241c02d06d912060f2825888ff) (ReplayFast.packedGroup 6 0x14840f0825902be252c53d8a7f14f2156c1c1856903ca0a120afc01f028200bc0f0825902be190c5c2415f8bc6057c0e7898b131e156c17c8dd3060607320afca5712ba073c56b41418bc601d405490c1041900662f1852516ee0064478814102bd009e2f18007004d057e2cb815f03b601d428e8dd083e307c45614201895a07e2037c2b700dd045637f90a5022a175a0fec2f9049d07e65b5868516ce07e45b480b10a4a2db42d78a4283f3260428e81c316cd07be2a4853a818719ac32f8661018507764bd896905ea274a0edc55308821f1c2b641d58e422ed40de89f682133e6c50b405f8212017c3d441d38112080a0e4ce69092638ba0dcc30b013d06de2878ce8833f0b5465d419ba2461b5422d83f903272d1c1434187928e2522050c74b0141006e00d8482830b0e2c8004161894a03f201ec55309ea00f40ef4159820226720abca1d020222ea035c5c30b4a01ac15441539b8e0f3a0a6c2ed060e0c920a4c35b04ee08e20a3c41508ce1d320a1c4150b76157a0a0c14915b504ee2f58c348243034c0658e6a823f070c09e40fd895223fa045c315011503b607e80ed0936047a07ec0fd000e219208fc0ed1b5603f40038be881db044c2a88549000e04840768007004a03f45a585450276248408f8652827703f40038a3909522892090c5490242178c2a280fd000e2f94326892115ea0b9c1008bba8243001c07685ad0a9204ec07e80070b9a24840908b00827703f40128007169504863ae8767214a46d433580c2823f06542518b0104de065417385ad23aa0fec656875d05e209143338deb045e050c2004115820213b476140fd822a15346d582bf038a03a408481c706ae13948db90b70b62186c483885317e62f5c07e81fc822b15340e183d1236e15cc2d889a912be227c0c989a0822700940454109822615c42b78d5881d336742b7857b23b5039e2ee80e8818b016407340ad81a2227204dc4751e81017e23185a0804b0094062800700be0e044e080ed023d017e00381c310ca306c0768108804b017c14e805f004a0314056899f13a23cd43948651100a0c3c04d40ad8386009202fc025018a017c08a812107a202b42a68f29236d02b602f80ad0229048624c850c822b009406281c3115603d64cf89d102023cd407a81d50e550096062805f000e272408a829d00be031400389c9022a03b45df8025100a2e2a08ac00701da249408a80ad8b52126441180ac822b219408a8bbe823f1e3c4d641098f1e2fa2062c05f04b6155441c82f1061a15642b640ad85d6155412d818301220804425840709020a1204ec2eb04b6442a04dc35f1f2607ea038c0991391017e03880070d16017a038c1c300e2001c04cc1bd149101c6003869480bf25140e289c8804b11d41ac8070800f14742938025000d012e2ef85dd1cbe3d22003c09d000e149c11480990bb6290c71481da800f149c00382290b961d9432b805f0096026c27291b70a920f7c5aa892d19b6309204dc2290b961d9432b809b0ec618cc6048c33172640dc612404b80be012c05683d10f5212dc2138549083e31da056c05f009612642d384c314a608a427291b680bf027400382290b96149c3e187650cae152402f926d095a240c5b5824317b902762ca804a80bf017c2568b3c81372f8459a8b6f0486241a038c0710eba172c2b78f3680e31bfc258404b80961724293809d0a920cea02fc5491661012e05682290aae001c02582e700be0314164809b00e2052422140c580be172c3ae86ff023e04241a98441099a172c3ad8f410c52112204dc09b018a01c41b78b8c821304240c28549065901c62a48ade809708a42e5875b015a0a5c2ab82dd09ca017c09d852708821334148814100960b240908ae317461074224404b800e0a5c2ab8441099a017c06285cb0ece19ac3ae86ff0eb6047c02581ef079610ac224404b83f2101c2ab84410b22167c2938071028e0914021850505e204245db84ad00962b420a3c557156e01c411389f304962edc1ec83e2828302b42ab813b088216442cf84cd0a4e001c03882290b961d7439c805f018a0a5c16e830905e2010c12282270ada07b42ac868d02820b248248bc8828305047a08929056223ca0a0cf41120d04ee11485cb0eba017c27286ff06a6047c1648b8d024312b45ce8b9701d22e7a08fc10520f23d0447f41099e82234a062c54911c23d0459240ad8a4e172405686c7067617748db85b10b5e2da423a8b9c815b02b402fc05f0f52177c2ee8ced1e3502b651184fd0ba23d043ae81c90dfe14f204ec4e5236e16b42d78929022a2f1204dc9fd0f8617741358f1a810302ec35a40318b3a165c1c240078a4e00c412d800680a742ec1e08404800f001c0408595000e1b1c0a68006806301c4018800700a61654040c099010236aa04ccdd702762e0a040c93308ee13f2029c5c9000e11ac038800708c6442c2fc84c4800f001c012c5c90031001e28e802504b601c40128007056a154c02983d1010211040cf856902420a441148923080a17140c34081856a014c12f829517020f4485d8081087a1ea43768551039102068008e6d220a0202029c30119063d6419f8ddd0551001e012825b00a60f44003809d0132009414a80710b4e17242a9829704ae11040ef85970b3e164425780eb0ffa08a4246809b08ba049402584fd13f9)) (q (ReplayFast.packedGroup 6 0x165428e85530ada00f43ee8525000e059c03481db096e015a034c1e71f7d015e29281670c0a01a402b841b00fa471c91286110c16046409f415b80ae34847e687b9232a072a09fcc0f0ab612ca08cc4ad078a158a065c0cb1c7a033c72e40cb819603247be40e394a20e843b540d586b207e2063cb7704022e5205fc92b078a244204bc525000e1f743988553098e16542648da30bf204cc09b80970f321ae483b80a502b603e445481bd1175025e26481370aa62adc3ee87310b9d00f6119803c80e30e1c2e7406d8b6a1e22029cab7080a014c148844080cf28dc038403b839e000a01bcaa3176214944ec4035875a42ea008c5af02bd001616b824a80073dcc0028f1700223ec401a80d1097a3b2401d8fab118a058c0cc86732262000c7d68067017d000e7d880351d9200ec7d58011118a013c8bd82ef006e000c7d78d67068201b41b5849d0455019e7d88fad00ce0f741cc80c680cf000c7d78335232a45647d880d1000a3c5c1a6809712fa390a01bcfb100063ebc6c780d51f5a0e4401a8ec91f6212f40028f1700220ebc7218067006d03561c880351d923ec40018faf00220cd401d8fab076e3ecc226834d0db2181c03387268077000c01d8fae818f04b47d94037806e0d248cb878480cf058c46240658eb2057434c4035800a00d478b4003800a3c5c7b98003006a3b22001cf7300ce3eac7d880d123060ffc7d68065072612f40cc8163080e000a032c0671f560194339919514a2390c063818f1f59031e0338fab0ce646545288e4322b2025c171407387260fb4143845b0cb61b743a44067800a3c5c03380731d91019e03283b7009e004488887790686359c1b482ff053101967d88fb30972019c7b980d1033219e430980650d7d019e0638ec900ce058c20340c7800a3c5c039cf73006b05ac01a40679f66001478b8e43006e12447d840658732019c7d640359f6200d47d8825700ca019c06a8fb31f623dcc25f80731c860ebc1c3406581aa3ecc7d88fad1ee6031c25f827900ca1bda06acfb1006a035400883b9170103567d88e4301aa0b8431786130d7e3dca06acfb107ba019c12b40c1819e1b5a05fcf3f01ba0a1a04bc44d08b609247d9406d87ae0da40278ec880a30e8452880cd0ed500ee1e98fb0800b3ec401d8fad000a3ecc04b801107da0e6403686f50de246543a88ec905c2390c0928f3f08a20142036c03b1f5a00147d982791ee500ee7d8806d1d920f5c11740058076001405f872d1f5502fe0368ec9047200ec002838680db004404b87508077001404b803b1f5610f41e1403b9ee604cc72180c91f5a0e5c01d806d04821892002c4870009025e6d1800480e7030439e82e080cb181c0cc40518daa448c0c940059ee63ec400280651f5601440398f3f072204fc1d78fad03361dca039cfb100a20e4409280039c861afc068800280cb00147d98fb11ee6019479f81251c8601cc08c406581a201947ad80e300e61c2a032c06502e6093a002c051000a0ec47d6407382c60192002c051076e04a479f8f731f6204cc72183ed01a200446b28fab0076294419788170c4a189c8ca912307c23b240028f5b02e61d42002c00508ae117c02b80d100f2038c247849504da136422386e480cb004405f405180ca004402887511f56093c7d8406580ca01447d58fb1049e00446b3817d02e605fc04b870c80cb0194039848c815b09942758d8080cb3ecc039846b0b923ecc0288fab00223dcc25d80650a423eb41c5838d071e007c05c85c300ea1752028c01100a203547d682691f661134056426980e61234121c52506cd02b60fc839d0159035603980510e2901ce06a8243027e01cc0088536848703547d98fb104860e940928e42848703547d98fb100e6090c7d684b9021a0e1c7d78b711bba1ffa121c0d51f663ec41cc8073089a07e2039c0d51f663ec41358fab04d23eb41df8073048509a61e9822e848703541358fab07223ecc7d8842704863eb41da8e4304d22942121c26b1f560e4406a8fb31f62109c17182430db109ae1c880d51f663ec4213801108720eec1d68e431f5a09ac76486150ea109ae22682e104d318ac121c60908f212fc7b940d5887a3eac7d88011021a02fe3a8824e815b01d4721407388a2049479f403587c23eaa008c0111f6212f47b9401180223eb43738faf00fa3dcc02e8fb1048602b2008cfb107de00d476480d501ae3e7c0398e431ee63ec412180bf0007015c37a86f1232a0044001806c80e7090c3558fb0806b3dcc03b8fb1006a0044039825787ae3eba039c0571c8601cc1c3403584863ec405f862507c20f5c7d58faf070e0ebc01a8e4284873ec4054839104863ecc1cf83991f561c647d64243848602a412b88d51f55095e7d883a11c860354127c3e11d91090e7d883dd1f5a0e4c7d580d504863b22124c12d1e7d090e7d880a907ae37347d74241833604a479f423987b63eba117d0751f5d08760e18962841b105c08086e8840717842f3866120a61cdc12281ed00c1076e6058c35095a2fb20e6c5db143d057e2de85b5157502565d6835916ed0196226839505a61b64304847a80c3155403240279b36271c0de8a468033007c01785e3028200640138061013e025412582fc80c3007c016802f20ea3be415240278bd2332422c8d69013d0066013801f0282178c017801900c2) (q (ReplayFast.packedGroup 6 0x1408c80f300ee01f403d8ed7040e002c77890470011002e03e811900ee00140058f01040e084a005c00500ee01f408c820701e6083c778818b1d4e06e422d844f1dee3bfc005848b19d1002e03b807d001a002c27b85191d9a0a0c3b881d882a7081c002811901e601f403b807b1dae02ec05c88608233081c002821d02320b1403b807b041e3b4c03d8077058a062c751907509f2116c0dc4119800a0b1403b807b191a081c2d2822b061604642e18152845701dc002807b1db6081c1098ed2843b081c903821d15ce027c103800500f201dc75c82131d5d08761038dfa8427180c0dc887f094221aa103c34f00fa01dc00282071d81083603b807b05723b42103c07900fa01dc03d8efd097a21640f888748403203c25288108373203442b82f50ff50016002858f04ea06e429282010a9215344404201840201e403e8077040e216401b892706be137a103c07d00ee129441b835f07ca18ec1b8420190e2129442d41b98cea01e403e886b108a249c84481b9216d07d62a4886283e31524377400582f60014628409f9bf61c5c85940058b1e0ddc2f1813f000a081c933809e827f163c86d807b214e339a06ac0d5027e07be244805e827f03540f786d11116035452d87410e7e19840fa87e7059e07c440388430bc604fa0fac1bf0f9d05be493866502dd07c60f887a300f201dc53141f19b4603520f7c039110503560f780d5112207bc06a84a510cd035606a8849095221aa06ac05f090a122c231807900fa128441a80d519e907be42c887f03d312b442641b98a92223a042c305010906962f181b8833f3f4c7f583171f05066e65e8cbf0bf5059e29a84a902cd05f642a864b044d05ce0de81c30cee24c43718a168293070c0be405f8576017a0a0c259008e0502043c0e90075017e29284c90292017c4e489a5095226e202fc525029213240b9909b010e017a0a4c4c90a5205cc04581c3033626b40a489c08337070c0b985290992022c267819b134626f40fa828e8337071483984a9126d022e0e1808a80bf2a5402f8ab083270bac5a8418f85da417a0b9c5250c3205cc0e281bd138505ce30c817320e624fa0b9c1c30992186460a8be3095230aa08fcbef156a2f145c7841508ce3f9a08ac92902022f1204bc097122d03a611f864b0645021e30c909b039e000c11f864b0651017e2548aa68097012c2ca808708d23c6c02f854d0935017e04384691e36017c5dd85490935021e2e4808700be012c0748be506762fcc5cf91d50eba201408a890281d33e943608ba30a8e293c21680e8810f177c2ee817280bf00e4025c04b00be001c324405f823e012e025810d01d9012e076804b000e021c326849b00be26940bec1bd1449021e00384630aca0d4c02582ef0c02021c0be85870936017c31d8be50d4a2f3a0bec17d08da1534329417d8a9215345f2417397a611a45d5416ba37a02520b3c4a11225057e0f38e6a82b718340b291bc82870bbc2fa864681cb0adc22540cda0a6179c12286610d22089a010c021132e00dc29085291332052404540218b86427401089b91382122c2db85db0f7e118c20a827d011631341ae85210e061bf44dd86330c7a1c241be84cf028640c41d484ff08c20fc406680e506c1008623185210916022c254815b0fa2267c4e684150afa0d741be8703074e18cc253840f00420ea20adc525095227220abc5df041900c62c88030827f16a4238413b8b621dd208cc18d033d00c62c48030820b084c10a81708117263c100898280c72e542568b7680c3018c0308b17023208ec5c4406180c204140458b88820b2e1c5c58b7301ce0412030c06115aa09bc1738b8b02762e142da8421170e156c26a813f05e20b6c0f68688827f2e2c0588622827714845c48119970e3e945c541058a422e12030c10500c22e2c6358682820b018408c810514ed04665c583650d0504160828b1711d601844c38521170a13745b9410580c2018c082825b0122060c4c3873110aa0aec4344105856e261c29081bd140e038e12d809103061cc434b4061971203b45c48061004a2c5a030cb8b171216b42e687670cd61d748da82f51c0e14140f881ed048a018450340cb9ede2aaa064c8c50121026e04d8036817f10ec1b34097820200da04ac095012e001c57e40978a4a025610e8afa80d3215411340578186179a028ca1d02ae15da01cc007007100f6292868e8073165428e85250fba076c028868f007224ac47888fd122202fc1ac81ef0e761c0401e40398fba149428e8595007201440ed805717220df45f840578a92076c0738095175a014e080857680a3149401c851d0fba04ea01ecb4d020900e628e87dd0072154c01e8053071900f63ee81b6807300e41f49183029d00e6292851d000e076c2ca80970fba00e42b480cb099200f403e860502ce0144160805704e6008c097813503d2073c71381a51c2d015e28e8297204101467a69021066d00f604b80390ad2032c2a98d69000e14742928fe11cf6056c7dc81e90f9e008201cc0070b2a14742928553096e15b401e805700d200e47dd8fb9019a038c1e08fb4807301441e08f9703ce00e406487cf0cd9014625b81191f3201447c84119819212dc08c80e3156e40a208ccab7203101a602b8553012e2adc73d40578aa615b46d1809700ae39f41eb83d31c1639cc06b88c480af) (ReplayFast.packedGroup 6 0x368c452404d8b4a16a4026899d028e273a026c5850b1a16a408982b305e21a344cf813b13a1011600085ef0ada169c2d285a9008a148c2888061004a26944d58991135226b41ae85ad147501162d28c190b4e16a402289a51356264411481fa808b00042f785f3004a348411385a70291010e2348ac6804b00940f5861e804b000462b81e71abd00062b480430b4e1694295804f009a010c03085a70b1216142d285a90002024c28d8373070e009463a8c6d189e31a41fb802700b6068c4ff806718e2316c2d6812f026a38ec6218c4b187e0cc402280dd01a2054a012c5a70086169406c8075003e41ac10d8025004d024e00082330a2e024c06c816104c1024e2d3804f008601842d48c6d18ca0e4c520404f8086013403085a70b4a0004027864d004e03b403381630bb60ce45048148809b062c104804300c217c42d385f30b4a16a404987c70e62325465080df073e03b40268ca4812708240c5804f0086169c2d285690a5616242c28c3b004e024c28d8233004a46aa049cc6d00860e1c3708c6907a63182027c04300c2169c2d4804f19420e8460f404f8086169c2d285690a5616a402780930a2e1b846bb8ddb03ce0512049c04300c2169c2d485fe809f035c02180610b4e16242c285f30b520e6c1d083a5034a390428d8093009e08cc1b691ab005e36cc18f823707a9069602185a50b5217bc3708ddf06fe368c246418b8b4e08240b382191b56019a021c04300020586012816681f3192432c40438be21d7c2d282450b4e000457c81d5004e010c07c806707a21ea417a8355038605820b3c5a70b4a009a0b0c5a713d206f44b240f9811203b205ac1330e6203e2058c0c3034d022e2eb85e70efe062a043c4f7010d0186058808b00c1028e2f3865f0bae1dfc35785b5099e028c7048d8105ee2c241a381cd01c2158422a80b48163149405840c7899e16d40e781fd0d5e1acc0d8863d08a6140a058c0b1000e0182058c0c700161d7427380b10842175a0a7c5251735026e04d891480cb11d403240c989b2135c1e380168167133c051407b83b6133c059400d89b600341058edc80c71524557403d82ce14d40b08906800f001c292807a80472bfc0118091007a14742ab81a90191008e29381b30a4e018c2ab825b030614740d28d2119d2096c18a820900460b0402d89e5029e027a0d9c7310121018e292852703f2001c03141a5847a329c2b3411f823e076c005875d1d4a2faa08fc11f0a4a2f8a0c5ce0907fa0bdc132866b0c420c6418d816d20f9047e0e189a6822b045408f4175965205d44b6803903862c82079d0630b0234da060c0c10c0e03ca0bdc00b0eba175c6d585df0095019623b8036800b00140324179800a1c7a0b7c0050df505b60028a5e82bb00140ae40c5800a03120a9c005220d02d600280b4827f00146814119800a22da079c0052449005e002801681ab001486b409f800a44aa03ec21f1a5901ee01c84c080f3121402f40778cd204046e4403b953a300401d89ae809726dc0258077000e304a03bc9b70a4a012e0e18c06801b084426d4009982a26e40e78aa6800b0024002800d0eba19f4025809f107d012e004854d00fa01dc33e804b06a60f92025c70f00f20c440254079800a01e403e8413092e218a025c64f000b0024002807b14b5002600280090096223c8ea875d0cce220401c887513e200f43cf404b800a012c03dc73b2392002a025c0050096217c2ee851d121a2212025c07d00f613542a485408013012c004409f80fa01dc2a68b788097009400240098096002440a404b800e0012006c0050017012c2e8400983861eca002c00500f201f403b800b10d61e94004816f10890026004800b0b2a21fa005c009001607a442c400b80f201f403d800b007207c403e807b0fbe216a005c863095a2142004c00500121e9425287968013035403c807d00ee0024435881b032a05b420e8856801319d400489f10cba12940fa85e68013035404f4005800a01e403e807b111615243778866800b03546d18005011200340798009000a046415c807900fa01dc03d8db91dd23d947e4817b1c3e3fb417a800a823303cc2e18009000a01f403d87d302320bc415c8fc9088a3e141558317036607fc7ea411980f201f408c82b91ec9046603e807b02321a9c70f8fc5048e1eba08cc07d05723fb2079c009000a01e403e8077034a0c2c079811910121fac17b8f6b1de205e40bd807d00f63844400864d100613444494119801203cc18581a500f201f403b81190fe60bcc1658f6b1de21af40bc817b0c7e38444428a5b111d046600480f30616069403c807d00ee0bd47b58ef102f205ec03c807b165a19842f085e70a8a1c32079c2011035027e254880c801b00143ea81bd0f650026004852110bd002e0bc80f2801313dc04f800d000a01dc03d88470012002c08c8857027e13e4226837d1db2122c418413f82f205ec09f80f2823301e403d84a90b6a1fec166880c81e71fa40e287f11109002604f800d09ee211c079813f001103ce03b807b09f213ec76380f30b323b4a079c20d01e5027e04f800c81e7180c40d880905e61fca006c005001a074c10280bb0da50036002800d0a4a19da006c07900f63d7425e8f50801701e403e807b102221fc04a87e110ea2cb42a58d5d0a7d00262d2817902f61b442fd400582a6)))) (q (q (ReplayFast.packedGroup 6 0x37a0c5c00b0981060e005850682f7002c2794171801610ca0b3c00b164d05960058d2482c3002c575415d801622a20a9c00b1235051e00588ba827b002c4df413b8016274a09bc00b143904d60058a3e8263002c4fd412f80162952095c00b1619049e0058bf4824b002c613411d80162f2a08bc00b15c1044e00588d88223002c4b44107801624ba082c00b145103f600589aa81f3002c4bd40ef80162412076c00b133903ae00588fc81d3002c8e940e5801619fa06bc00b00720d7c149402582120404168400b800e002c0128fa523a1002e012800b0eba21947428c2e81ab119c03040c18182094c0b840d388160182060c2171a5e19043668105063902ce1ac806081573fd42498f60814710742dd80b281370d6c030409181222cbc0e1896e81231494599800b0eba3a9459840018002075a043c00101d501f6000828080ef00040da40558002208a026c00104c5012e00082e8808700041a5403d800217ea01dc50504163e3200bc055002d008655384a5003700840268b2b007a012c00d84a918d62cda010c03d00360bb401082bb0656010c12d852101d21d3c01d407384e60182010c03d0a4a00844d78073007a01dc00d8047056e06f403e8a2e8043008401e407d8306024403e8192808f0adc02f82ed01ca011c85f832480ef013401e836516822cda039c5290079013e2ed861c809b0134025804f00ca153402640658bb601da027c03d009a013c010c3650041013e032804d807a14940268a2b17ed013601e8c6b0035010e292803d8096010c7d2803c8087010c00d868f1805010e77a803d800e0c8200dc04b008600e4039803d180a0d942448521135e006c63b80d2807b010c00d803d00e6070c4da8365129e14840258381014626c200dc043003600e4026403d807a02ac01e852500e6010c51a854f010d00f6039804301820004021803d009e1514565849906ca1494025809b0a421534069c90b153a2e9c6008101018f073c056404f80e6006c59f854d009d00f6039801b007a2cfc560804f0036010c0398b3f06ca29a4025852112e22cec0638b2a807b01cc01e804301831534043403d8a4a00f4290854d180100f6025803d013715344d7403d813600f40e1890a8137070c578403d80860d9404d854d0079026e2da82f504ce0ecc0e780ad02ca0702049c35d00c101ce0258073004a3e9460140878072301203dc001098501ce01c8042809f149459c4043808614942a18043009e008628481c30a4a00844d0404f8a9a013c0e188a0809f013c02585db0bce19ac0398a9b00ef028c045407380962864032c1c3129d013e00d80430a4a013659c81c312e1010e0218bfd17f61a1c005404381da21f4025401b803603b402640258a9a05ea00dc06500f214a4030804300be118c03780730096348c021806f00be118c03c852900c2006c025806500e60d7407e80290386258200dc04300de017c231806500f214a40308073009e006c03b86e30202009203bc52515e101ce4848037012a14941ba8bf680cb0d94021404d809a0274021c0ed00ca010c190406581da010c011804d946a06f44da404380be12242928043009a013c5e78a9d0c6e242a027c0790a4a2e9a026c0790576013454185211752071450982eb010e264a026c043009614a4030805f08c60d7407e852f038609944a7404380f214a40308909153600dc03b8bcc807b149454e40258a4a242a00dc525179d003e06780d48003003c00085ef0ad9003e012800f008604ac09b83b5077633e400d803d1a0237d46ef80dd00e5006e0078025026e04ac02183b519f217c4262801b0b4a2a442268bde807b009409b803c8087009400085f30bde11cc0b3801b801e0094026801b026e010a01ec13119a5006e00d80250be217cc07d81890e62003c01281370036058c02685a90002169c01e804f1b52354c6fa80d307de1e8401b81990cde0d7c436815c8037003c0128137001e006c02685a90ab2000401e8043009e36a46a98df501a60fbc3d0803702021e6c48e80c10d19013e2d4842d152200da021c04f0b52169c2d28cd3027a070c07c403d8b5200f45488043006d013e0988024807b00941dd8dde803701342d4800f0b4e0184032807b1bea013c3d08ddf006e006c08e8cd3020200f203dc1370049013e2d480650b4e37d43d0803706ba026a007c04d009e00941dd8db1077a36fc1da8db31b7617c42f985a90bde34ec25f8037085a066c092800f19d5013e02781b71b65013e6dd806117fe0e4c6d8404d8be2131a022c39f00c100960128c19008a0e44026804f19fa34041db8cf314a218bc30986bf19b9013e02680450722013c1db812f1b6236ec69d810714a1013e000804d163201141c88c191bea36fc1f781270f42334c20881ab12f901360128c191886045c6384045983200042f7856d0be216942d481b7008a03bc638404580c217c42d285a901de162a012cc19000217bc2b68045009a00940cb845b1b3e07ac632404d8222169c2d285a9009a14ac027809300f62672049c0010bde15b42ac8111009a16942d3852b009e16a411485cb0ec618f40498999099e116c27f40938b4e044402682290b4a14ac367804f8b4e16942d489c7132e27247a084a9114a20144dc404d800217bc2b685590b4e16942d485230a22018402689c7132e27242548f411372) (ReplayFast.packedGroup 6 0x19a425488aa80bf002c014802500f207bc02f846301ae038a014c00b004a01e40f7805f08c600a407580d7006e254420a806f02d503ae014802501d612a44ac40eb8016149400580eb004a01bc00980ed095222ac0ce896a81db009403c80e881d7002c009802500f214a43548651000e0224074c99720e6071449a40898016017c23180888053002c01280790a52004c02f8463113e26444a6806f12be00a404980e5800e2692071d00f006d009600585250016070c294801301c6002c0f78079037a19dc0a48109004a2c2c0b9806f13b9009603c802481c7014c07140d78362004c03c81f2811341e46458093114902160498ca280e30d9c0a28ff6808f0e240394013a0e6002c0f7808900160bb4195856b031e149402f85d300f2008c1b385210026011c0a6870d010a039408590b301ae01cc043804900e1039614f8c9d010e01ca038c10b2166035c09c807302fe01c206bc7311f41021600582ed0656097c0c780230a42017c1c6808500e604cc6cb401380160bb4195818f046a149403c802306ce148402f8313045a0e3403987310266004a03cc079001503367fd900b00c2400a060c38b00e500ae0f181e1016e00ac09140b1839e076204ec2430015020e00585210719006600585290106006c24c80190015020e24c801b0016148429281d91b26177c02840579686070c4b940198a421494252801880a714840054027914a25d44dc895316a62722011c529001500662ef81d9094201445f440119132070c46f400b8036006400d8011095a002c0d38105037e03f2005c00b00a6006c0088023095a009c0b0402380160044011801b095a0302029c08303150046008805702490046029847d0021015e0dc812680a3153402840278306008c0d38027020e153404e40278306008c0d380b100ae15540b8854d0199008e01380228183049c17a81608107020c008409d8bce19842c1908502b60d1a02bc057004e02740478090813b176c0bd89d701fa023e256801a80af176c0bd8027002204c40a38f3b0b2a04d2029c1a7013603a2028c09b14d900e62b3856c804f006c0d5801980720592008c051004e006400881bd025e04d2028c0270072066a013c0190022009c07e813b095204f201dc5db082a16dc29c40198046015c0288019018203942f090b7230e3554364826700a6047401d813680a703942f085d90ca242dc8c38d550d92099c029907908ca069401d812480a7049c01d810480a3015c02881a10139014600c802300ae0304072805100a6047401b819501d5014e029810703ae054a00cc0570032002c04e401981ca008c00581830aaa006417780cd0326001c0cd4019803207c401140198016060c02b802301ca047408b816701da006202bc02301ca023c08e85db01ae04dc005811701da015a06bc03901ad023e01c81a7038604ec0118039034e03bc0e185e1057e12dc06080e50222175c85b85d90bce1b248c38651011e04040d480f2811f023c00d41118072069c0e185e1096e058c0e285e701e719ac5388505019e0934285819881df00e40d380ef0072068408840ef818203940298113038a002c0284023800e008c0d340d7838a069a060c0c101ae05d2060c0c10342035c08b81d501db047417a80e50405035e1af8007034d03060da80ed01ae03cc09780ef036603040de815c8367176c0de813a81df06cc2ed80ee8353041c0898267007503be0ee80ef0952041a06bc0d701d903ce09285db026a03940d481c501e61aec0d340ed836a04dc07581ed006e03b401c81e9034d07b6072811d032b176c2eb86c9032a0dec07641b581ca002c0c181b5023a045c02bc05701d506d6005818301ca07b42c1870103e206d4637816083e303946a0800b0306155407281f083db002c0c1855501ca07b46a081f18366040417a8171019907b604a80390223069c0e18110825f04bc254810483d306fc09b416b886235840b541dd820203020edc0ab02560722086c10d039205e47b184931ff9076608f84ad03ed075e25480ee83ab04dc0de80ec836706cc08e41c184ca16e40e040e9834e293c07441d38cee129403341cd8196399a0dcc4a10035035606a83ea836b044c08081168343068400580278072009a0d0c00b011104360d090048107043411880e90106104c2bc801a8367040408341b1807207bc0d5c011004d06862498f668337070c0d3416582ca0494250812680c30e4c0304197873201820bcc39b00c105661ce806082570e8403040f98746018206fc39500c1032e1d28060813f16f43a9405980b205e204ec19b025501a649b81c51349015646488a5039e247a025c0010711006600c80368047070c07c401982ea3cec075400b83161554173801b009600e40d385e30cc603a400581c301da056428f401184b615542b685590046004400c80df034e0bac11381ed053603a200cc09d05d6062c24c866300aa03a400888390032006c175825b062a155410490d3045a01a43989263050a0964161805b0792460404f401181d22bfc29187dd04b6068415a8023034e15641758555032e109439780110a02032c25b818a81cb001c07240c1832a0302005c00b15ed06a60058a4c834f002c14941a5801619c20cdc00b151d056600581588197002c0654051801601420cbc00b03b5009e00580268327002c0ee40df8016)) (q (ReplayFast.packedGroup 6 0x38243bf8781214a490c3408d81161203143398198800b151c03240038002004407581c31192099417b805300aa247c128855b12410006002805f00a6000400280790012112c03780e3007a002c0068035036e021c02482a30006001c00981e701663992009c00500de01e40a284b500a100360028079001201cc037809c8017001403c8009089601bc006800b071a0274039400b800202ec040800a801b000400280790012112c03780e304de021c15782ad00e63d345d24009800a01bc00080e3025a00c4004826f01da0abc1568419174900260008005025a01e439880e3002603e41568c9d1a42166c138838d001606441f980a7001a2e0401e800901a6022a009c01301e6001403c8081007a1cc45c08075003a2e94001805b071a03f405b818d016a195406880390ad203341fe84bd02dd004e00280790e62000409680f3170201d400e800701c62e94157810f003e0204099806f0bea17dc0c480f70aaa15ac93180b5003602ac03b800d06f1000600280790036009c0298001000a00ac0018c97025204b402f806f0026001c0168181012e02c407d4027804e00bc00d402780a60004002802b0006017c0378007004a037c013402f800a000464b8129025a014c0098007030200b603982990219004e1c5838d005a02e40914009833e0184085400180a6001403c800901060114003800100a2004c33b84a900d1004e003844b02c6082413a810506ce0514732813902fe0ce47734001800e001403880830012001c0098869007a0014074856b0142000c2258073005e03d4082838b00363164000804303ce072416c8142805f3164025801b009a10fc0aa81da8027078c0f080bb005e1c4c0234009800a01bc0228079000e0d9c04280370066029c06c80ef03c6000c004835f0216004a019c00500de011404180790e62001c1b38085006e058c03a801d00660784001800906be3e0477381c50e890216069803c810700140378007008a014c04880cb004e03ec012800508c609940838b0b010a020a083c0c703862fa2063c03f018e047a07dc027000a118c01281c31562070c04184a91529009e0028463004a014401385db0126311421a85470e0e197c6c0895681970244029804501f6032c0018097004a037e080889f247221ba04bc003012e0094080886f118612a44674097839e047c04b84a90229032e0f181e1014e007442e409180f20012041caa7201e2f62022c05f000b008c02280050122037c08b4045807a014c0028045032e032c06c8b9900ea10347f9401580a2070c615400580461324002803d0222065c022809101c63fcc0418107002904460028111007a065c04880e300a6001c3cc803501de067c25c80128223014c089400580a6008c04880e3022e3f6408881b7029600f480083ed019601740308ff90f3203bc7c48ff10812001208bc023007a032c06c8b9900ea3fe400f80610309044e065803c8223008c003803d0ada1554069867682173fa47e883171f01032e065810b006a073480040cb822201140658e6482233fe40958e6c816702cc0698036802b065c7f98403096a12e400a410b832e05e4736410983a6006a02bc4a1095a0052009c01300ad009e00980268023004c008408180260202050c013014101ae0098186801701ac0054107802613ba06dc01301b50416628800a81fb004c0bb407f802601fa07ccba1001503d6009821a81e7004c82340ef80263782076cd13001503ae15c800a81d3174c00540e38b86002a06fc5c1001503760098b4a81af004c4ba40d5802605d2060c01311bd02fe009830a8153004c5a140a5802625e2051c0131691027e0098a6a8137004c4bb4091871e002a046c01313ed022e00989f48113004c5a740798916002a038c06f06cd019e2ed90b70d5a0bdc04f808a807f004c048403d801614a40058525001601e4244803d0cee00fc91c8068807f002c01e8079091219dc0a484a900cd00f603c8209007a3f5c01f8eeb0a6208940388e6b025a04cc7a28f231f0e2224046827d0c7221543508151000501c60f58070807f08243988e6b039618b435081eb0242093201ec00b00f236f401f8eeb0e62088c110807102be000c119803d0a42077c05f802f018100fe005820900f200fc290825d04aa02240968133173201d47a28f231f0e3fdc00e801f01ba108c0ef838b0c62000c7ff832f027d02260058079090a01c40af800303be00bc5ad80c080e3002c03c848500e101e600585212012022404d80791cd5026e0448083071602a44f74089a0123ffc0ac8e6b0e62002c009900902b239ac06f8ff70f8e14c4292838f111a1e642e180a7014a37840f181231e8a05a41fc844f023101e607c90bb1fed01be242800a80a326b402881b9138101461c08007139215340288805000e27242a6805100de0a744cf406f8016001c4e4809b13a213441b2895904ca26b42df80d480bf12240054051915603d4005850912b226b400d805f0a42273200ac00b0a4a005460d4025804a01444cf405f8bbe028a028c00b004a14940284025811e0092028c1c3177d0096012814f001500a60058525132d00960e189908027002c15d800b004a004c4d685db00a6047c294852500a22692009c00b004a01e4009852501d1004e005805f004a14a400980290a4a0222014c05f0052009400987070cbe) (q (ReplayFast.packedGroup 5 0x4002800d0126070c2ed8001000625543e28265001e16e470485c7020603fc3bf801b0016105c26981ac801300245dc401380122662008c00300210036006800300a6070c04d400d8006014c05140038002004c006801900060074003809f039e13dc00f801b100a005c044401f85de155400d808902fa050403e8017894a02a2006c0070012003400c800301aa007406081010cd21a8c004826501aa13dc04480c7004e00ea006c003003a00a2001c007003e006400680171b46000a00bc00d003e00746d18924801b000400c801d004a003400b8020804b007460d801d1de5007e0048025003a001c00f8001156216f400d815709aa30ba00fc009004a00742ed801f214a175c3348001000e018a00fc00d000e00743bf8e090002023c54a40198026007400f8051000e006400089528033001c3e080d7001a0824704877f214a360402080ff0036032420b8018804f135406e40138026014400e80070131004e00e85b5001a009c00380d7127a00044a980130b56085405e4027800e009c000869e8053001c000809e804f003400e8265039e171c00381bd0119007e0048029003b070c004801d003e006c073899a803f00740e18009133d00760e1804f00a1006600682fb1b89005e0e782f71c1209443c0857f035d004e06b82f712a5003e17b8d81015a1a8c852903f0d92382418c831b001a0ff40b6400b8346005a004c019000e002403d859502110026000806f001202fc43c801b0012128406d40098012001c03f81c300d500260038053001e047c2ca803f012a2a4c5f08bd9015e002c267806d19e22c8c078878301860022007c59500ae006a002c053001e003400289c318520034051854900cd0016007800d0386026c00289ca801f0034007801180a62ab2007c00d00a6070c4aa400d8ab6002c00091cc801715842da85db04ca004c267801d001e0bdc005805b039e0032007c0130ab6070c052400d80222c2400686c924861154007401d838a004e00380130412156c34e401384ca156c2ac8013003a0bdc7bb86810d960c641228007148a15542b6401d800e0372009c08f01c9003e01f85b505ee071426782650ac2176c005805b039e07440088b09001e0c640e386c90e464294921827b01c2004a007c561007e16d417b81c50016016c0e780111612003c132831b0d92429413d85db099e490c0708723038e0744009c0590666046a008c6810d96003618d800f0631002e267826505ee16d40e082890d661a0431e86cb0386140c18c805d001d000607580008013133c0dd81c7019e00240e282650b72003c02d805d051a1adc359400984ca16e42ed83fd0956) (ReplayFast.packedGroup 1 0x11800700a6000c00080090386004a000c003002a00040068003000a002c4e1801104ca16ac0f285c68017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33991 : (runProg 6 (evenMask 217) (s33991,get4 s33991 0) p33991).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h15 h18 h23 h26 h28 h30 h38 h46 h47 h64 h76 h80 h84 h90 h102 h104 h107 h109 h116 h117 h120 h127 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u82 := (R u18 Z864 18)
  have u111 := (R u47 Z2401 47)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s33991 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4399,(R Z7750 u28 28),(R u1 Z3 1)⟩,⟨(R Z1072 u117 117),(R Z5249 u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2019 71),(R Z5823 u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u47 Z3230 47),Z6713,(R u47 Z3230 47),(R u47 Z3230 47)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4679 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1355,(R Z5464 u107 107),Z1355,Z1355⟩,⟨(R u76 Z2281 76),Z6036,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3498,(R Z6869 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u26 Z459 26),(R Z5022 u107 107),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1580,(R Z5573 u117 117),Z1580,Z1580⟩,⟨(R Z2635 u52 52),Z6218,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3710,Z7026,Z3710,Z3710⟩⟩,⟨⟨(R Z699 u80 80),(R (R Z5129 u84 84) u107 107),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1788,Z5691,Z1788,Z1788⟩,⟨(R u57 Z2947 57),Z6452,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3883,(R (R Z7445 u28 28) u80 80),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4484 u109 109),(R Z7803 u104 104),(R u65 Z25 65)⟩,⟨Z1116,(R (R Z5277 u107 107) u109 109),Z1116,Z1116⟩,⟨(R u121 Z2117 121),(R Z5846 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3339,Z6751,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4913 u84 84) u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1379,(R (R Z5484 u109 109) u117 117),Z1379,Z1379⟩,⟨(R u47 Z2402 47),(R Z6082 u104 104),(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3550,Z6900,Z3550,Z3550⟩⟩,⟨⟨(R u76 Z525 76),(R Z5043 u117 117),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1643,Z5611,Z1643,Z1643⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6264,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3775,Z7124,Z3775,Z3775⟩⟩,⟨⟨Z811,(R (R (R Z5157 u84 84) u107 107) u109 109),Z811,Z811⟩,⟨Z1831,(R Z5759 u107 107),Z1831,Z1831⟩,⟨(R u121 Z2963 121),Z6508,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4114,Z7581,Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z4582,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u71 Z1174 71),(R Z5297 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2183,Z5960,Z2183,Z2183⟩,⟨Z3386,(R Z6789 u80 80),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z335 7),Z4956,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1458,(R Z5513 u109 109),Z1458,Z1458⟩,⟨(R (R Z2480 u46 46) u64 64),Z6136,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3609,(R Z6940 u80 80),Z3609,Z3609⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R Z5069 u84 84) u117 117),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u65 Z1689 65),(R (R Z5631 u109 109) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2744,(R Z6316 u80 80),Z2744,Z2744⟩,⟨Z3809,(R Z7222 u104 104),Z3809,Z3809⟩⟩,⟨⟨(R u26 (R u18 Z878 18) 26),(R (R Z5177 u84 84) u127 127),(R u26 (R u18 Z878 18) 26),(R u26 (R u18 Z878 18) 26)⟩,⟨Z1871,(R Z5779 u117 117),Z1871,Z1871⟩,⟨(R u121 Z3046 121),(R Z6566 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R Z4165 u84 84),(R Z7623 u104 104),(R Z4165 u84 84),(R Z4165 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4632 u109 109),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1229 u84 84),(R Z5427 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2213,Z5998,Z2213,Z2213⟩,⟨Z3445,(R Z6834 u104 104),Z3445,Z3445⟩⟩,⟨⟨(R u1 Z396 1),(R Z4987 u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1498,Z5549,Z1498,Z1498⟩,⟨(R u121 Z2541 121),Z6182,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3656,Z6985,Z3656,Z3656⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z5107 u84 84) u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1746,Z5670,Z1746,Z1746⟩,⟨Z2842,Z6408,Z2842,Z2842⟩,⟨Z3861,(R Z7354 u28 28),Z3861,Z3861⟩⟩,⟨⟨(R Z967 u84 84),(R Z5221 u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u38 Z1937 38),(R (R Z5801 u107 107) u127 127),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6628,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,⟨Z4227,Z7712,Z4227,Z4227⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4419 u127 127),(R (R Z7759 u28 28) u104 104),(R u1 Z7 1)⟩,⟨Z1076,Z5253,Z1076,Z1076⟩,⟨Z2035,(R (R Z5828 u109 109) u117 117),Z2035,Z2035⟩,⟨Z3318,Z6723,Z3318,Z3318⟩⟩,⟨⟨(R u38 Z263 38),(R Z4707 u127 127),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R Z1363 u28 28),Z5468,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u76 Z2287 76),Z6050,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3506,Z6885,Z3506,Z3506⟩⟩,⟨⟨Z473,(R Z5029 u109 109),Z473,Z473⟩,⟨Z1600,(R Z5582 u117 117),Z1600,Z1600⟩,⟨(R u116 Z2642 116),(R Z6234 u80 80),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3716,Z7060,Z3716,Z3716⟩⟩,⟨⟨(R Z704 u80 80),(R Z5133 u84 84),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1814,Z5696,Z1814,Z1814⟩,⟨(R u121 Z2951 121),Z6464,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3923,(R (R Z7449 u28 28) u80 80),Z3923,Z3923⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4498 u117 117),(R Z7818 u104 104),(R u65 Z29 65)⟩,⟨(R Z1125 u82 82),(R Z5283 u107 107),(R Z1125 u82 82),(R Z1125 u82 82)⟩,⟨Z2140,(R Z5853 u117 117),Z2140,Z2140⟩,⟨Z3353,(R Z6759 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z322 71),(R Z4919 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1388,(R Z5490 u117 117),Z1388,Z1388⟩,⟨(R u47 Z2407 47),Z6102,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3569,(R Z6912 u104 104),Z3569,Z3569⟩⟩,⟨⟨(R u76 Z576 76),(R Z5050 u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5616 u127 127),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6276 u104 104),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3782,(R Z7147 u104 104),Z3782,Z3782⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1842 u52 52),(R Z5763 u109 109),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6518,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4123 u84 84),(R Z7588 u28 28),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4591 u107 107) u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1199,(R Z5302 u127 127),Z1199,Z1199⟩,⟨Z2188,Z5968,Z2188,Z2188⟩,⟨Z3413,Z6811,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z339 7),Z4960,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1469 u30 30),(R Z5517 u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R (R (R Z2505 u80 80) u104 104) u111 111) u128 128),Z6144,(R (R (R (R Z2505 u80 80) u104 104) u111 111) u128 128),(R (R (R (R Z2505 u80 80) u104 104) u111 111) u128 128)⟩,⟨Z3615,(R Z6961 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z609,(R Z5089 u84 84),Z609,Z609⟩,⟨(R u65 Z1698 65),Z5638,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z6324 u80 80),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,⟨Z3824,(R Z7267 u104 104),Z3824,Z3824⟩⟩,⟨⟨(R u18 Z887 18),(R (R Z5182 u84 84) u127 127),(R u18 Z887 18),(R u18 Z887 18)⟩,⟨Z1885,(R (R Z5785 u117 117) u127 127),Z1885,Z1885⟩,⟨Z3071,Z6580,Z3071,Z3071⟩,⟨(R Z4172 u84 84),(R Z7646 u28 28),(R Z4172 u84 84),(R Z4172 u84 84)⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4646 u109 109) u127 127),Z160,Z160⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5435 u109 109),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2245,Z6006,Z2245,Z2245⟩,⟨Z3454,(R Z6842 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u1 Z404 1),Z4995,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u126 Z1536 126),(R (R Z5555 u107 107) u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2566,Z6192,Z2566,Z2566⟩,⟨Z3670,(R Z6995 u28 28),Z3670,Z3670⟩⟩,⟨⟨Z657,(R Z5113 u84 84),Z657,Z657⟩,⟨(R Z1760 u102 102),(R Z5675 u107 107),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6416,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨Z3866,(R Z7358 u28 28),Z3866,Z3866⟩⟩,⟨⟨Z976,Z5229,Z976,Z976⟩,⟨Z1977,(R (R Z5806 u107 107) u127 127),Z1977,Z1977⟩,⟨(R u126 Z3197 126),Z6638,(R u126 Z3197 126),(R u126 Z3197 126)⟩,⟨(R Z4251 u127 127),(R Z7733 u28 28),(R Z4251 u127 127),(R Z4251 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4443,(R Z7777 u104 104),(R u1 Z15 1)⟩,⟨(R u18 Z1082 18),(R Z5268 u107 107),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R Z2055 u56 56),(R (R (R Z5834 u109 109) u117 117) u127 127),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3322,Z6732,Z3322,Z3322⟩⟩,⟨⟨Z290,(R Z4731 u127 127),Z290,Z290⟩,⟨Z1369,(R (R Z5473 u107 107) u109 109),Z1369,Z1369⟩,⟨(R u47 Z2308 47),(R Z6062 u28 28),(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨Z3522,Z6890,Z3522,Z3522⟩⟩,⟨⟨Z493,(R Z5034 u109 109),Z493,Z493⟩,⟨(R Z1604 u127 127),(R Z5589 u107 107),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u116 Z2646 116),Z6246,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3738,(R Z7074 u80 80),Z3738,Z3738⟩⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R (R Z5148 u84 84) u107 107),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨Z1818,(R Z5703 u117 117),Z1818,Z1818⟩,⟨(R u121 Z2955 121),(R Z6474 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4054,(R Z7461 u80 80),Z4054,Z4054⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4511 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1158 71),(R Z5287 u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5862 u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3372,Z6771,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z327 71),Z4927,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1392,(R Z5498 u127 127),Z1392,Z1392⟩,⟨(R u47 (R Z2423 u15 15) 47),(R Z6112 u80 80),(R u47 (R Z2423 u15 15) 47),(R u47 (R Z2423 u15 15) 47)⟩,⟨Z3575,Z6924,Z3575,Z3575⟩⟩,⟨⟨(R u76 Z586 76),(R Z5059 u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u1 Z1666 1),(R (R Z5621 u107 107) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2729,(R Z6298 u80 80),Z2729,Z2729⟩,⟨Z3787,Z7154,Z3787,Z3787⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5167 u84 84) u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 Z1852 116),Z5768,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u57 Z3021 57),(R Z6538 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4138 u84 84),(R (R Z7592 u28 28) u104 104),(R Z4138 u84 84),(R Z4138 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4607 u107 107) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1207 u23 23) u56 56),(R Z5308 u117 117),(R (R Z1207 u23 23) u56 56),(R (R Z1207 u23 23) u56 56)⟩,⟨Z2198,Z5980,Z2198,Z2198⟩,⟨Z3422,Z6821,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z343 7),Z4967,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1481,(R Z5524 u109 109),Z1481,Z1481⟩,⟨(R u57 Z2512 57),(R Z6152 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3620,(R Z6972 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R Z623 u15 15),(R Z5095 u84 84),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u65 Z1704 65),(R Z5646 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 (R u38 Z2792 38) 62),(R (R Z6332 u80 80) u104 104),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,⟨Z3835,(R Z7295 u80 80),Z3835,Z3835⟩⟩,⟨⟨Z932,(R (R (R Z5189 u84 84) u117 117) u127 127),Z932,Z932⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5791 u107 107) u109 109),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6588,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨(R (R Z4187 u84 84) u127 127),(R Z7689 u28 28),(R (R Z4187 u84 84) u127 127),(R (R Z4187 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4651,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u121 Z1276 121),Z5444,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2253,Z6014,Z2253,Z2253⟩,⟨Z3470,(R Z6851 u104 104),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z424 65),Z5000,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1553,(R Z5560 u109 109),Z1553,Z1553⟩,⟨(R u116 Z2589 116),Z6200,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3689,Z7003,Z3689,Z3689⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5119 u84 84) u109 109),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1764 u102 102),(R Z5680 u109 109),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u57 Z2939 57),Z6424,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3875,(R Z7412 u80 80),Z3875,Z3875⟩⟩,⟨⟨(R Z1044 u23 23),(R Z5238 u107 107),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u7 Z1987 7),(R (R Z5812 u107 107) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3205 126),Z6660,(R u126 Z3205 126),(R u126 Z3205 126)⟩,⟨Z4342,(R Z7737 u28 28),Z4342,Z4342⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4455 u117 117),Z7797,(R u65 Z19 65)⟩,⟨(R u18 Z1095 18),Z5272,(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R u57 Z2091 57),Z5841,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3326,(R Z6743 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R Z297 u102 102),(R Z4908 u84 84),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1375,(R (R Z5480 u107 107) u127 127),Z1375,Z1375⟩,⟨(R u126 Z2386 126),Z6074,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3545,Z6894,Z3545,Z3545⟩⟩,⟨⟨(R (R Z518 u12 12) u15 15),(R Z5038 u117 117),(R (R Z518 u12 12) u15 15),(R (R Z518 u12 12) u15 15)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5596,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2658,(R Z6256 u28 28),Z2658,Z2658⟩,⟨Z3757,Z7100,Z3757,Z3757⟩⟩,⟨⟨(R (R Z780 u12 12) u15 15),(R Z5152 u84 84),(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,⟨Z1823,(R Z5754 u107 107),Z1823,Z1823⟩,⟨(R u121 Z2959 121),Z6492,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4092 u109 109),(R (R Z7469 u80 80) u104 104),(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4562,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u71 Z1167 71),Z5292,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2171,(R Z5915 u28 28),Z2171,Z2171⟩,⟨Z3378,(R Z6782 u80 80),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z331 71),(R Z4933 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u76 Z1430 76),(R (R Z5505 u117 117) u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u47 Z2459 47),Z6124,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3591,Z6931,Z3591,Z3591⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R Z5065 u84 84) u109 109),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R u1 Z1675 1),(R Z5626 u109 109),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2738,(R Z6308 u80 80),Z2738,Z2738⟩,⟨Z3803,(R (R Z7192 u28 28) u80 80),Z3803,Z3803⟩⟩,⟨⟨(R u26 (R u18 Z869 18) 26),(R Z5172 u84 84),(R u26 (R u18 Z869 18) 26),(R u26 (R u18 Z869 18) 26)⟩,⟨Z1859,Z5774,Z1859,Z1859⟩,⟨(R u57 Z3031 57),(R Z6548 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R Z4151 u84 84),Z7612,(R Z4151 u84 84),(R Z4151 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4623 u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1222,(R Z5422 u107 107),Z1222,Z1222⟩,⟨(R u47 Z2206 47),Z5988,(R u47 Z2206 47),(R u47 Z2206 47)⟩,⟨Z3428,(R Z6829 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z366 71),Z4977,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1490,(R Z5528 u117 117),Z1490,Z1490⟩,⟨(R u57 Z2522 57),Z6170,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3647,Z6978,Z3647,Z3647⟩⟩,⟨⟨Z646,(R (R Z5101 u84 84) u127 127),Z646,Z646⟩,⟨(R u38 Z1723 38),(R Z5664 u109 109),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2825,(R Z6348 u80 80),Z2825,Z2825⟩,⟨Z3854,(R Z7303 u80 80),Z3854,Z3854⟩⟩,⟨⟨(R Z943 u23 23),(R Z5214 u109 109),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u38 Z1930 38),(R Z5796 u107 107),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z3124,Z6606,Z3124,Z3124⟩,⟨Z4208,(R Z7693 u28 28),Z4208,Z4208⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4666,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u26 (R u18 Z1296 18) 26),Z5449,(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨(R Z2264 u12 12),Z6030,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3475,Z6862,Z3475,Z3475⟩⟩,⟨⟨Z436,Z5014,Z436,Z436⟩,⟨Z1566,(R (R Z5565 u109 109) u127 127),Z1566,Z1566⟩,⟨Z2629,Z6208,Z2629,Z2629⟩,⟨Z3694,(R Z7017 u104 104),Z3694,Z3694⟩⟩,⟨⟨Z686,(R (R Z5123 u84 84) u117 117),Z686,Z686⟩,⟨Z1770,(R (R Z5686 u109 109) u127 127),Z1770,Z1770⟩,⟨(R u57 Z2943 57),(R Z6432 u104 104),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3879,(R Z7427 u80 80),Z3879,Z3879⟩⟩,⟨⟨Z1051,(R Z5243 u117 117),Z1051,Z1051⟩,⟨(R u47 (R u7 Z1995 7) 47),(R Z5818 u109 109),(R u47 (R u7 Z1995 7) 47),(R u47 (R u7 Z1995 7) 47)⟩,⟨(R u126 Z3209 126),(R Z6686 u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩,⟨Z4376,(R Z7744 u28 28),Z4376,Z4376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4407 u117 117),(R Z7753 u28 28),(R u1 Z4 1)⟩,⟨(R Z1073 u117 117),(R Z5250 u109 109),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u71 Z2022 71),(R (R Z5824 u109 109) u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u47 Z3231 47),Z6714,(R u47 Z3231 47),(R u47 Z3231 47)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4687,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1358,(R Z5465 u109 109),Z1358,Z1358⟩,⟨(R u76 Z2283 76),Z6040,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3501,(R Z6874 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u26 Z460 26),(R (R Z5025 u107 107) u117 117),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1581,(R Z5576 u127 127),Z1581,Z1581⟩,⟨(R Z2637 u52 52),Z6220,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3712,Z7046,Z3712,Z3712⟩⟩,⟨⟨(R Z700 u80 80),(R (R Z5130 u84 84) u109 109),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1790,(R Z5692 u127 127),Z1790,Z1790⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6454 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,⟨Z3886,(R (R Z7446 u28 28) u80 80),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4486,(R Z7808 u104 104),(R u65 Z26 65)⟩,⟨Z1118,(R Z5278 u107 107),Z1118,Z1118⟩,⟨(R u121 Z2119 121),(R Z5848 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3341,Z6753,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z319 71),(R Z4914 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1381,(R Z5486 u109 109),Z1381,Z1381⟩,⟨(R u47 Z2403 47),(R Z6084 u104 104),(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3563,Z6905,Z3563,Z3563⟩⟩,⟨⟨(R Z545 u107 107),Z5045,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1654 u128 128),Z5612,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6268,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3776,(R (R Z7132 u28 28) u104 104),Z3776,Z3776⟩⟩,⟨⟨(R u18 (R u1 Z814 1) 18),(R (R Z5158 u84 84) u107 107),(R u18 (R u1 Z814 1) 18),(R u18 (R u1 Z814 1) 18)⟩,⟨Z1833,(R (R Z5760 u107 107) u127 127),Z1833,Z1833⟩,⟨(R u121 Z2964 121),Z6512,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z4115,Z7582,Z4115,Z4115⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4583,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1175 71),Z5298,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2185,Z5962,Z2185,Z2185⟩,⟨Z3388,(R Z6808 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z336 7),(R Z4957 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1459,Z5514,Z1459,Z1459⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),Z6138,(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,⟨Z3610,(R (R Z6941 u80 80) u104 104),Z3610,Z3610⟩⟩,⟨⟨Z599,(R Z5071 u84 84),Z599,Z599⟩,⟨(R u65 Z1692 65),Z5632,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2745,(R Z6318 u80 80),Z2745,Z2745⟩,⟨Z3820,(R Z7243 u104 104),Z3820,Z3820⟩⟩,⟨⟨(R u26 (R u18 Z879 18) 26),(R Z5178 u84 84),(R u26 (R u18 Z879 18) 26),(R u26 (R u18 Z879 18) 26)⟩,⟨(R u38 Z1877 38),Z5781,(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨(R u121 Z3048 121),(R Z6568 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R Z4167 u84 84),(R Z7633 u28 28),(R Z4167 u84 84),(R Z4167 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4635 u109 109) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1235,(R Z5430 u127 127),Z1235,Z1235⟩,⟨Z2242,Z6000,Z2242,Z2242⟩,⟨Z3446,Z6835,Z3446,Z3446⟩⟩,⟨⟨(R u1 Z398 1),Z4992,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1499,(R Z5550 u127 127),Z1499,Z1499⟩,⟨(R u121 Z2542 121),Z6184,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3658,(R Z6987 u104 104),Z3658,Z3658⟩⟩,⟨⟨Z652,(R Z5108 u84 84),Z652,Z652⟩,⟨Z1752,(R Z5671 u127 127),Z1752,Z1752⟩,⟨(R (R Z2849 u23 23) u56 56),(R Z6410 u28 28),(R (R Z2849 u23 23) u56 56),(R (R Z2849 u23 23) u56 56)⟩,⟨Z3862,(R Z7355 u28 28),Z3862,Z3862⟩⟩,⟨⟨(R Z968 u84 84),Z5222,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R u38 Z1945 38) u46 46),(R Z5802 u107 107),(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6632,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,⟨Z4231,(R Z7713 u104 104),Z4231,Z4231⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4422,(R (R Z7762 u28 28) u104 104),(R u1 Z12 1)⟩,⟨(R u18 Z1077 18),(R Z5254 u117 117),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R u38 Z2041 38),(R Z5830 u109 109),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z3319,Z6724,Z3319,Z3319⟩⟩,⟨⟨(R u38 Z267 38),(R Z4715 u117 117),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1364 u28 28),(R Z5469 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u76 Z2288 76),Z6052,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3517,(R Z6886 u80 80),Z3517,Z3517⟩⟩,⟨⟨(R u76 Z477 76),(R Z5030 u109 109),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1601 u127 127),(R (R Z5583 u117 117) u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u116 Z2643 116),(R Z6236 u80 80),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3729,Z7061,Z3729,Z3729⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5134 u84 84) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1815 u107 107),(R Z5697 u127 127),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2952 121),Z6466,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3935,(R Z7454 u80 80),Z3935,Z3935⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4500 u117 117),(R Z7823 u104 104),(R u65 Z31 65)⟩,⟨Z1126,(R (R Z5284 u107 107) u127 127),Z1126,Z1126⟩,⟨Z2145,(R Z5856 u127 127),Z2145,Z2145⟩,⟨Z3355,Z6760,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4920 u84 84) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1389,Z5492,Z1389,Z1389⟩,⟨(R u47 Z2409 47),Z6104,(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨Z3570,Z6920,Z3570,Z3570⟩⟩,⟨⟨(R u76 Z580 76),(R Z5052 u117 117),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z5617 u107 107) u109 109),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6278,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3783,Z7148,Z3783,Z3783⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5163 u84 84) u107 107),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1846,(R (R Z5764 u109 109) u117 117),Z1846,Z1846⟩,⟨Z3018,Z6520,Z3018,Z3018⟩,⟨(R Z4130 u84 84),(R Z7589 u28 28),(R Z4130 u84 84),(R Z4130 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4594 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1203 u23 23),(R Z5303 u117 117),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨Z2193,(R Z5970 u80 80),Z2193,Z2193⟩,⟨Z3415,Z6812,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z340 7),Z4961,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1470 u30 30),(R Z5520 u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),Z6146,(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3616,Z6964,Z3616,Z3616⟩⟩,⟨⟨Z618,(R Z5090 u84 84),Z618,Z618⟩,⟨(R u65 Z1700 65),(R Z5639 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2781 62),(R Z6326 u80 80),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3825,(R Z7273 u104 104),Z3825,Z3825⟩⟩,⟨⟨Z917,(R (R Z5183 u84 84) u117 117),Z917,Z917⟩,⟨Z1897,(R Z5788 u127 127),Z1897,Z1897⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6582 u104 104),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨(R (R Z4176 u84 84) u117 117),(R Z7648 u28 28),(R (R Z4176 u84 84) u117 117),(R (R Z4176 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4647 u109 109) u127 127),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u57 Z1248 57),Z5437,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2247,Z6008,Z2247,Z2247⟩,⟨Z3456,(R (R Z6843 u28 28) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u1 Z405 1),Z4996,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u126 Z1541 126),(R Z5557 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u18 Z2567 18),(R Z6194 u28 28),(R u18 Z2567 18),(R u18 Z2567 18)⟩,⟨Z3672,(R (R Z6996 u28 28) u104 104),Z3672,Z3672⟩⟩,⟨⟨Z663,(R (R Z5114 u84 84) u127 127),Z663,Z663⟩,⟨(R Z1761 u102 102),(R (R Z5676 u107 107) u117 117),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6418,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,⟨Z3868,Z7364,Z3868,Z3868⟩⟩,⟨⟨(R u18 Z982 18),(R Z5231 u117 117),(R u18 Z982 18),(R u18 Z982 18)⟩,⟨(R u7 Z1981 7),(R (R Z5807 u107 107) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3198 126),Z6652,(R u126 Z3198 126),(R u126 Z3198 126)⟩,⟨Z4315,(R Z7734 u28 28),Z4315,Z4315⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4446,Z7783,(R u1 Z16 1)⟩,⟨(R u18 Z1088 18),(R Z5269 u109 109),(R u18 Z1088 18),(R u18 Z1088 18)⟩,⟨Z2083,(R (R Z5837 u109 109) u127 127),Z2083,Z2083⟩,⟨Z3323,(R Z6733 u80 80),Z3323,Z3323⟩⟩,⟨⟨Z294,(R Z4904 u84 84),Z294,Z294⟩,⟨Z1372,(R Z5474 u107 107),Z1372,Z1372⟩,⟨(R u47 Z2310 47),Z6068,(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3524,(R Z6891 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R (R Z514 u12 12) u15 15),(R (R Z5035 u109 109) u127 127),(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨(R Z1605 u127 127),(R Z5590 u109 109),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u116 Z2647 116),Z6248,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3739,(R Z7075 u80 80),Z3739,Z3739⟩⟩,⟨⟨Z772,(R (R Z5149 u84 84) u109 109),Z772,Z772⟩,⟨Z1819,(R (R Z5704 u117 117) u127 127),Z1819,Z1819⟩,⟨(R u121 Z2956 121),(R Z6476 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4074,(R (R Z7463 u80 80) u104 104),Z4074,Z4074⟩⟩⟩,⟨⟨⟨Z35,(R Z4554 u107 107),Z35,Z35⟩,⟨(R u71 Z1161 71),(R (R Z5288 u109 109) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5865 u117 117) u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3373,Z6772,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z328 71),(R Z4928 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1393,(R Z5499 u117 117),Z1393,Z1393⟩,⟨(R u47 (R Z2425 u15 15) 47),Z6118,(R u47 (R Z2425 u15 15) 47),(R u47 (R Z2425 u15 15) 47)⟩,⟨Z3577,Z6925,Z3577,Z3577⟩⟩,⟨⟨(R u76 Z587 76),(R Z5060 u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u1 Z1668 1),(R Z5623 u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2731,(R Z6300 u80 80),Z2731,Z2731⟩,⟨Z3789,(R Z7158 u104 104),Z3789,Z3789⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1853,(R Z5770 u117 117),Z1853,Z1853⟩,⟨(R u57 Z3022 57),(R Z6542 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4139 u84 84),(R Z7593 u28 28),(R Z4139 u84 84),(R Z4139 u84 84)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4617 u107 107) u127 127),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1210,(R (R Z5309 u117 117) u127 127),Z1210,Z1210⟩,⟨(R u47 Z2200 47),Z5982,(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨Z3424,Z6822,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z344 7),(R Z4970 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1484,Z5525,Z1484,Z1484⟩,⟨(R u57 Z2515 57),Z6154,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3627,Z6973,Z3627,Z3627⟩⟩,⟨⟨(R Z625 u15 15),(R Z5096 u84 84),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1712,(R Z5648 u117 117),Z1712,Z1712⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6334 u80 80),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3837,(R (R Z7297 u28 28) u80 80),Z3837,Z3837⟩⟩,⟨⟨(R Z938 u23 23),(R (R Z5192 u84 84) u127 127),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u38 Z1925 38),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u116 Z3105 116),Z6600,(R u116 Z3105 116),(R u116 Z3105 116)⟩,⟨Z4199,(R Z7690 u28 28),Z4199,Z4199⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4654,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u121 Z1277 121),(R Z5445 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2254,Z6016,Z2254,Z2254⟩,⟨Z3471,Z6856,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z427 65),(R Z5001 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1554,(R Z5561 u109 109),Z1554,Z1554⟩,⟨(R u116 Z2598 116),Z6202,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3690,Z7009,Z3690,Z3690⟩⟩,⟨⟨Z683,(R Z5120 u84 84),Z683,Z683⟩,⟨Z1765,(R Z5681 u109 109),Z1765,Z1765⟩,⟨(R u57 Z2940 57),Z6426,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3876,(R (R Z7413 u28 28) u80 80),Z3876,Z3876⟩⟩,⟨⟨(R Z1046 u23 23),(R Z5239 u109 109),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u7 Z1990 7),(R (R (R Z5813 u107 107) u117 117) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3206 126),Z6672,(R u126 Z3206 126),(R u126 Z3206 126)⟩,⟨(R Z4367 u127 127),(R Z7741 u28 28),(R Z4367 u127 127),(R Z4367 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4467 u127 127),(R Z7798 u104 104),(R u65 Z21 65)⟩,⟨(R Z1100 u30 30),(R Z5273 u117 117),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u57 Z2093 57),(R Z5842 u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3328,Z6744,Z3328,Z3328⟩⟩,⟨⟨(R Z298 u102 102),(R Z4909 u84 84),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1376,(R Z5481 u109 109),Z1376,Z1376⟩,⟨(R u126 Z2390 126),Z6075,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3546,Z6895,Z3546,Z3546⟩⟩,⟨⟨(R Z519 u15 15),Z5040,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5597 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2665,Z6258,Z2665,Z2665⟩,⟨Z3760,(R Z7102 u104 104),Z3760,Z3760⟩⟩,⟨⟨(R (R Z781 u12 12) u15 15),(R (R Z5153 u84 84) u117 117),(R (R Z781 u12 12) u15 15),(R (R Z781 u12 12) u15 15)⟩,⟨Z1825,(R Z5755 u107 107),Z1825,Z1825⟩,⟨(R u121 Z2960 121),(R Z6496 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4093,(R Z7470 u80 80),Z4093,Z4093⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4566,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1169 71),Z5293,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2173,Z5954,Z2173,Z2173⟩,⟨Z3382,(R Z6785 u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z332 71),Z4935,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u76 Z1439 76),(R Z5508 u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u47 Z2461 47),Z6128,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3593,(R (R Z6936 u28 28) u80 80),Z3593,Z3593⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5066 u84 84),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u1 Z1677 1),(R Z5627 u109 109),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2740,(R (R Z6310 u28 28) u80 80),Z2740,Z2740⟩,⟨Z3805,(R Z7195 u80 80),Z3805,Z3805⟩⟩,⟨⟨(R u26 (R u18 Z873 18) 26),(R Z5173 u84 84),(R u26 (R u18 Z873 18) 26),(R u26 (R u18 Z873 18) 26)⟩,⟨(R u116 Z1860 116),(R Z5775 u117 117),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u57 Z3032 57),(R (R Z6550 u28 28) u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R (R Z4154 u84 84) u107 107),(R Z7613 u104 104),(R (R Z4154 u84 84) u107 107),(R (R Z4154 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4627 u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u120 Z1223 120),(R Z5423 u109 109),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u47 Z2207 47),(R Z5990 u28 28),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3430,Z6831,Z3430,Z3430⟩⟩,⟨⟨Z387,(R Z4978 u127 127),Z387,Z387⟩,⟨Z1495,Z5530,Z1495,Z1495⟩,⟨(R u57 Z2524 57),Z6172,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3649,Z6981,Z3649,Z3649⟩⟩,⟨⟨(R Z647 u109 109),(R Z5102 u84 84),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u38 Z1724 38),Z5665,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2836,Z6402,Z2836,Z2836⟩,⟨Z3858,(R Z7322 u28 28),Z3858,Z3858⟩⟩,⟨⟨Z958,Z5215,Z958,Z958⟩,⟨(R u38 Z1931 38),(R Z5797 u107 107),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6610 u104 104),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,⟨(R Z4221 u109 109),Z7705,(R Z4221 u109 109),(R Z4221 u109 109)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4667,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5450 u117 117),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2267 u12 12),Z6031,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3488,Z6863,Z3488,Z3488⟩⟩,⟨⟨Z440,(R Z5017 u117 117),Z440,Z440⟩,⟨(R (R Z1574 u15 15) u23 23),Z5566,(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,⟨Z2632,Z6212,Z2632,Z2632⟩,⟨Z3696,Z7018,Z3696,Z3696⟩⟩,⟨⟨Z687,(R Z5125 u84 84),Z687,Z687⟩,⟨Z1771,Z5687,Z1771,Z1771⟩,⟨(R u57 Z2944 57),Z6434,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3880,(R Z7430 u80 80),Z3880,Z3880⟩⟩,⟨⟨Z1054,Z5245,Z1054,Z1054⟩,⟨(R u7 Z1996 7),(R (R Z5819 u109 109) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z6688 u104 104),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩,⟨(R Z4387 u107 107),(R Z7747 u28 28),(R Z4387 u107 107),(R Z4387 u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4408 u117 117),(R (R Z7754 u28 28) u104 104),(R u1 Z5 1)⟩,⟨(R Z1074 u117 117),Z5251,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5826 u109 109),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R Z3233 u64 64),Z6715,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4691 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1359,Z5466,Z1359,Z1359⟩,⟨(R u76 Z2284 76),(R Z6042 u80 80),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3503,(R Z6877 u104 104),Z3503,Z3503⟩⟩,⟨⟨(R Z462 u12 12),(R Z5027 u107 107),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1584,(R Z5577 u117 117),Z1584,Z1584⟩,⟨(R Z2638 u52 52),Z6230,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3713,(R Z7048 u104 104),Z3713,Z3713⟩⟩,⟨⟨(R Z701 u80 80),(R Z5131 u84 84),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1791,Z5693,Z1791,Z1791⟩,⟨(R u121 Z2949 121),(R Z6456 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3899,(R (R Z7447 u28 28) u80 80),Z3899,Z3899⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4490,(R Z7811 u104 104),(R u65 Z27 65)⟩,⟨(R Z1123 u82 82),(R Z5279 u107 107),(R Z1123 u82 82),(R Z1123 u82 82)⟩,⟨(R (R Z2131 u107 107) u109 109),(R (R Z5849 u117 117) u127 127),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3351,Z6756,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z320 71),(R Z4915 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1384,(R (R Z5487 u109 109) u127 127),Z1384,Z1384⟩,⟨(R u47 Z2404 47),Z6086,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3564,Z6910,Z3564,Z3564⟩⟩,⟨⟨(R u76 Z574 76),(R Z5046 u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5613 u117 117),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6272,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3778,Z7137,Z3778,Z3778⟩⟩,⟨⟨(R u18 (R u1 Z817 1) 18),(R (R Z5159 u84 84) u107 107),(R u18 (R u1 Z817 1) 18),(R u18 (R u1 Z817 1) 18)⟩,⟨Z1836,(R Z5761 u109 109),Z1836,Z1836⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6514 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4119 u127 127),(R Z7583 u104 104),(R Z4119 u127 127),(R Z4119 u127 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z4587 u127 127),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1182,(R Z5299 u117 117),Z1182,Z1182⟩,⟨Z2186,Z5964,Z2186,Z2186⟩,⟨Z3390,Z6809,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z337 7),(R Z4958 u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1461,Z5515,Z1461,Z1461⟩,⟨(R (R (R Z2503 u80 80) u111 111) u128 128),Z6140,(R (R (R Z2503 u80 80) u111 111) u128 128),(R (R (R Z2503 u80 80) u111 111) u128 128)⟩,⟨Z3613,(R Z6942 u80 80),Z3613,Z3613⟩⟩,⟨⟨Z605,(R (R Z5072 u84 84) u127 127),Z605,Z605⟩,⟨(R u65 Z1694 65),(R Z5634 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2772,(R Z6320 u80 80),Z2772,Z2772⟩,⟨Z3821,(R (R Z7252 u28 28) u104 104),Z3821,Z3821⟩⟩,⟨⟨(R u26 (R u18 Z882 18) 26),(R (R Z5179 u84 84) u117 117),(R u26 (R u18 Z882 18) 26),(R u26 (R u18 Z882 18) 26)⟩,⟨(R u38 Z1879 38),(R Z5782 u127 127),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u121 Z3059 121),Z6572,(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R Z4169 u84 84),Z7637,(R Z4169 u84 84),(R Z4169 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4641 u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5431,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2243,Z6002,Z2243,Z2243⟩,⟨Z3451,(R Z6840 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u1 Z401 1),(R Z4993 u107 107),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u126 Z1530 126),(R (R Z5551 u107 107) u109 109),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u121 Z2547 121),Z6186,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3663,Z6988,Z3663,Z3663⟩⟩,⟨⟨Z653,(R Z5109 u84 84),Z653,Z653⟩,⟨Z1758,(R Z5673 u107 107),Z1758,Z1758⟩,⟨(R (R Z2850 u23 23) u56 56),(R Z6411 u28 28),(R (R Z2850 u23 23) u56 56),(R (R Z2850 u23 23) u56 56)⟩,⟨Z3863,(R Z7356 u28 28),Z3863,Z3863⟩⟩,⟨⟨(R u18 Z971 18),(R Z5227 u109 109),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨(R (R u38 Z1949 38) u46 46),(R (R Z5803 u107 107) u117 117),(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R u62 Z3181 62),(R Z6634 u104 104),(R u62 Z3181 62),(R u62 Z3181 62)⟩,⟨(R Z4240 u117 117),Z7714,(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4435 u107 107),(R Z7765 u28 28),(R u1 Z13 1)⟩,⟨Z1079,Z5256,Z1079,Z1079⟩,⟨(R u38 Z2045 38),(R (R Z5831 u109 109) u127 127),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z3320,(R Z6726 u104 104),Z3320,Z3320⟩⟩,⟨⟨Z268,(R (R Z4718 u117 117) u127 127),Z268,Z268⟩,⟨(R Z1365 u28 28),Z5471,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2289 u107 107),Z6056,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3519,Z6888,Z3519,Z3519⟩⟩,⟨⟨(R u76 Z479 76),(R Z5031 u109 109),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1602 u127 127),(R Z5586 u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u116 Z2644 116),Z6242,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3733,Z7064,Z3733,Z3733⟩⟩,⟨⟨(R u71 Z745 71),(R Z5136 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1816 u107 107),Z5700,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2953 121),Z6468,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3947,(R (R Z7456 u80 80) u104 104),Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4506,Z7829,(R u65 Z32 65)⟩,⟨(R Z1127 u82 82),(R Z5285 u109 109),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2151,(R Z5858 u117 117),Z2151,Z2151⟩,⟨Z3357,(R Z6764 u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z325 71),Z4922,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1390,Z5494,Z1390,Z1390⟩,⟨(R u47 Z2413 47),Z6108,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3572,(R Z6922 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z5053 u117 117) u127 127),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1659,(R Z5618 u107 107),Z1659,Z1659⟩,⟨Z2722,Z6280,Z2722,Z2722⟩,⟨Z3784,Z7151,Z3784,Z3784⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5164 u84 84) u107 107) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u116 Z1847 116),(R Z5766 u109 109),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 Z3019 57),Z6532,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R Z4131 u84 84),(R Z7590 u28 28),(R Z4131 u84 84),(R Z4131 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4595 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1205 u23 23) u56 56),Z5305,(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,⟨(R u47 Z2194 47),(R Z5972 u80 80),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3417,(R Z6813 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z341 7),(R Z4962 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1471 u30 30),Z5522,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2507,Z6148,Z2507,Z2507⟩,⟨Z3618,Z6965,Z3618,Z3618⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z5093 u84 84) u107 107),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u65 Z1701 65),Z5641,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 (R u38 Z2789 38) 62),(R Z6328 u80 80),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,⟨Z3830,Z7274,Z3830,Z3830⟩⟩,⟨⟨Z919,(R (R Z5186 u84 84) u127 127),Z919,Z919⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R Z5789 u107 107) u109 109),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6584 u104 104),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨(R Z4182 u84 84),Z7667,(R Z4182 u84 84),(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4649,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u57 Z1250 57),Z5438,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2248,(R Z6010 u104 104),Z2248,Z2248⟩,⟨Z3458,(R Z6844 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z415 65),Z4997,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 Z1542 126),(R (R Z5558 u107 107) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u18 Z2579 18),(R Z6196 u28 28),(R u18 Z2579 18),(R u18 Z2579 18)⟩,⟨Z3675,(R Z6997 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5117 u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1762,(R Z5678 u107 107),Z1762,Z1762⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),Z6420,(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩,⟨Z3873,(R Z7372 u104 104),Z3873,Z3873⟩⟩,⟨⟨Z1023,Z5233,Z1023,Z1023⟩,⟨(R u7 Z1984 7),(R Z5809 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3199 126),(R Z6654 u104 104),(R u126 Z3199 126),(R u126 Z3199 126)⟩,⟨Z4322,(R Z7735 u28 28),Z4322,Z4322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4447,(R Z7787 u104 104),(R u1 Z17 1)⟩,⟨(R u18 Z1089 18),Z5270,(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨(R u57 Z2086 57),Z5838,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3324,Z6740,Z3324,Z3324⟩⟩,⟨⟨(R Z295 u102 102),(R Z4906 u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1373,(R Z5475 u107 107),Z1373,Z1373⟩,⟨Z2313,Z6070,Z2313,Z2313⟩,⟨Z3525,Z6892,Z3525,Z3525⟩⟩,⟨⟨(R (R Z515 u12 12) u15 15),Z5036,(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨Z1606,Z5591,Z1606,Z1606⟩,⟨(R u116 Z2648 116),Z6252,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3754,(R Z7078 u80 80),Z3754,Z3754⟩⟩,⟨⟨Z774,(R Z5150 u84 84),Z774,Z774⟩,⟨Z1820,(R Z5707 u127 127),Z1820,Z1820⟩,⟨(R u121 Z2957 121),Z6478,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4076,(R Z7464 u80 80),Z4076,Z4076⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4555 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1163 71),(R Z5290 u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5868 u127 127),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3375,(R Z6774 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z329 71),(R Z4929 u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u76 Z1426 76),(R Z5502 u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u47 (R Z2427 u15 15) 47),Z6120,(R u47 (R Z2427 u15 15) 47),(R u47 (R Z2427 u15 15) 47)⟩,⟨Z3579,Z6926,Z3579,Z3579⟩⟩,⟨⟨(R u76 Z588 76),(R Z5063 u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u1 Z1672 1),(R (R Z5624 u107 107) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2732,(R Z6302 u80 80),Z2732,Z2732⟩,⟨Z3792,(R Z7163 u104 104),Z3792,Z3792⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5170 u84 84) u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 Z1854 116),Z5772,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u57 Z3029 57),(R Z6544 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R Z4142 u84 84),Z7605,(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4618 u107 107) u127 127),Z88,Z88⟩,⟨(R u120 Z1212 120),(R Z5312 u127 127),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u47 Z2202 47),Z5984,(R u47 Z2202 47),(R u47 Z2202 47)⟩,⟨Z3425,(R Z6824 u104 104),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z361 71),(R Z4971 u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1485,Z5526,Z1485,Z1485⟩,⟨(R u57 Z2518 57),Z6166,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3642,Z6975,Z3642,Z3642⟩⟩,⟨⟨Z628,(R Z5097 u84 84),Z628,Z628⟩,⟨(R u38 Z1713 38),(R (R Z5649 u117 117) u127 127),(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6336 u80 80),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3839,(R Z7299 u80 80),Z3839,Z3839⟩⟩,⟨⟨(R Z940 u23 23),Z5210,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u38 Z1927 38),(R (R Z5794 u107 107) u109 109),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u116 Z3117 116),Z6602,(R u116 Z3117 116),(R u116 Z3117 116)⟩,⟨Z4203,(R Z7691 u28 28),Z4203,Z4203⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4659 u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u121 Z1279 121),Z5447,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2256,Z6026,Z2256,Z2256⟩,⟨Z3472,(R Z6858 u104 104),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z428 65),(R Z5012 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1557,(R (R Z5562 u109 109) u117 117),Z1557,Z1557⟩,⟨(R Z2611 u82 82),Z6204,(R Z2611 u82 82),(R Z2611 u82 82)⟩,⟨Z3691,(R Z7011 u104 104),Z3691,Z3691⟩⟩,⟨⟨Z684,(R Z5121 u84 84),Z684,Z684⟩,⟨Z1767,(R (R Z5683 u109 109) u117 117),Z1767,Z1767⟩,⟨(R u57 Z2941 57),Z6428,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3877,(R Z7416 u80 80),Z3877,Z3877⟩⟩,⟨⟨(R Z1047 u23 23),Z5240,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R u47 (R u7 Z1992 7) 47),(R (R Z5816 u107 107) u127 127),(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,⟨(R u126 Z3207 126),(R Z6674 u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩,⟨Z4371,(R Z7742 u28 28),Z4371,Z4371⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4474,Z7799,(R u65 Z22 65)⟩,⟨Z1104,Z5275,Z1104,Z1104⟩,⟨(R u57 Z2095 57),(R Z5843 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3333,Z6748,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z302 7),(R Z4911 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1377,(R Z5482 u109 109),Z1377,Z1377⟩,⟨(R u126 Z2393 126),Z6076,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3547,(R Z6896 u104 104),Z3547,Z3547⟩⟩,⟨⟨(R u76 Z520 76),(R Z5041 u127 127),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5609 u109 109),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6260,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3762,Z7103,Z3762,Z3762⟩⟩,⟨⟨(R Z782 u15 15),(R Z5155 u84 84),(R Z782 u15 15),(R Z782 u15 15)⟩,⟨Z1827,(R Z5756 u107 107),Z1827,Z1827⟩,⟨(R u121 Z2961 121),Z6500,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4094,Z7574,Z4094,Z4094⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4570,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1171 71),(R Z5294 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2177,Z5956,Z2177,Z2177⟩,⟨Z3384,(R Z6786 u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z333 71),(R Z4936 u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5509,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u47 Z2463 47),(R Z6130 u28 28),(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3594,(R Z6938 u80 80),Z3594,Z3594⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z5067 u84 84),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u1 Z1678 1),(R (R Z5628 u109 109) u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2741,(R (R Z6312 u28 28) u80 80),Z2741,Z2741⟩,⟨Z3806,(R (R Z7197 u80 80) u104 104),Z3806,Z3806⟩⟩,⟨⟨(R u26 (R u18 Z875 18) 26),(R (R Z5174 u84 84) u117 117),(R u26 (R u18 Z875 18) 26),(R u26 (R u18 Z875 18) 26)⟩,⟨(R u116 Z1864 116),Z5777,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u57 Z3033 57),(R (R Z6552 u28 28) u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R Z4162 u84 84),Z7614,(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4630 u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u120 Z1224 120),Z5425,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u47 Z2208 47),(R Z5992 u28 28),(R u47 Z2208 47),(R u47 Z2208 47)⟩,⟨Z3441,Z6832,Z3441,Z3441⟩⟩,⟨⟨(R u1 Z389 1),(R Z4983 u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1496,(R Z5531 u127 127),Z1496,Z1496⟩,⟨(R u57 Z2525 57),(R Z6174 u80 80),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3651,(R Z6982 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R Z649 u109 109),(R Z5103 u84 84),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1726,Z5666,Z1726,Z1726⟩,⟨Z2837,Z6404,Z2837,Z2837⟩,⟨Z3859,(R Z7338 u104 104),Z3859,Z3859⟩⟩,⟨⟨(R Z964 u84 84),Z5216,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u38 Z1934 38),(R (R Z5798 u107 107) u117 117),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6611 u104 104),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,⟨(R Z4224 u109 109),(R Z7707 u104 104),(R Z4224 u109 109),(R Z4224 u109 109)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4670 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1341,Z5452,Z1341,Z1341⟩,⟨Z2279,Z6032,Z2279,Z2279⟩,⟨Z3489,(R Z6864 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u26 Z446 26),Z5019,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R (R Z1577 u15 15) u23 23),Z5570,(R (R Z1577 u15 15) u23 23),(R (R Z1577 u15 15) u23 23)⟩,⟨Z2633,(R Z6214 u104 104),Z2633,Z2633⟩,⟨Z3707,(R Z7022 u104 104),Z3707,Z3707⟩⟩,⟨⟨Z695,(R (R Z5126 u84 84) u127 127),Z695,Z695⟩,⟨Z1773,Z5688,Z1773,Z1773⟩,⟨(R u57 Z2945 57),Z6446,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3881,(R Z7437 u80 80),Z3881,Z3881⟩⟩,⟨⟨Z1060,(R Z5246 u127 127),Z1060,Z1060⟩,⟨(R u47 (R u7 Z1997 7) 47),(R Z5821 u109 109),(R u47 (R u7 Z1997 7) 47),(R u47 (R u7 Z1997 7) 47)⟩,⟨(R u47 Z3228 47),Z6698,(R u47 Z3228 47),(R u47 Z3228 47)⟩,⟨(R Z4392 u109 109),(R Z7748 u28 28),(R Z4392 u109 109),(R Z4392 u109 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4415,(R Z7755 u28 28),(R u1 Z6 1)⟩,⟨(R Z1075 u117 117),Z5252,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u38 Z2031 38),(R (R Z5827 u109 109) u127 127),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z3317,(R Z6716 u80 80),Z3317,Z3317⟩⟩,⟨⟨Z247,(R Z4695 u117 117),Z247,Z247⟩,⟨Z1361,Z5467,Z1361,Z1361⟩,⟨(R u76 Z2286 76),(R Z6044 u80 80),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3505,Z6884,Z3505,Z3505⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z5028 u107 107) u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1585,(R Z5580 u127 127),Z1585,Z1585⟩,⟨(R u116 Z2640 116),Z6232,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3715,(R Z7058 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R Z702 u80 80),(R Z5132 u84 84),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R Z1813 u107 107),(R Z5694 u117 117),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2950 121),Z6460,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z3903 u84 84),(R (R (R Z7448 u28 28) u80 80) u104 104),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4494,Z7814,(R u65 Z28 65)⟩,⟨(R Z1124 u82 82),(R (R Z5281 u107 107) u117 117),(R Z1124 u82 82),(R Z1124 u82 82)⟩,⟨Z2136,(R Z5852 u127 127),Z2136,Z2136⟩,⟨Z3352,Z6757,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4917 u84 84) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1386,Z5488,Z1386,Z1386⟩,⟨(R u47 Z2406 47),Z6100,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3566,Z6911,Z3566,Z3566⟩⟩,⟨⟨(R u76 Z575 76),(R Z5047 u117 117),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5615,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6274 u104 104),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3780,Z7145,Z3780,Z3780⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5160 u84 84) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1839 u52 52),(R Z5762 u109 109),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6516 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4120 u127 127),Z7584,(R Z4120 u127 127),(R Z4120 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4590 u107 107) u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1193,Z5301,Z1193,Z1193⟩,⟨Z2187,Z5966,Z2187,Z2187⟩,⟨Z3412,Z6810,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z338 7),Z4959,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1464,Z5516,Z1464,Z1464⟩,⟨(R (R (R (R Z2504 u80 80) u104 104) u111 111) u128 128),Z6142,(R (R (R (R Z2504 u80 80) u104 104) u111 111) u128 128),(R (R (R (R Z2504 u80 80) u104 104) u111 111) u128 128)⟩,⟨Z3614,Z6959,Z3614,Z3614⟩⟩,⟨⟨Z606,(R Z5088 u84 84),Z606,Z606⟩,⟨(R u65 Z1695 65),Z5636,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2777 62),(R Z6322 u80 80),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3823,Z7265,Z3823,Z3823⟩⟩,⟨⟨(R u26 (R u18 Z884 18) 26),(R Z5181 u84 84),(R u26 (R u18 Z884 18) 26),(R u26 (R u18 Z884 18) 26)⟩,⟨Z1883,(R Z5784 u117 117),Z1883,Z1883⟩,⟨(R (R Z3069 u107 107) u127 127),Z6576,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,⟨(R Z4171 u84 84),Z7639,(R Z4171 u84 84),(R Z4171 u84 84)⟩⟩⟩,⟨⟨⟨Z141,(R Z4643 u109 109),Z141,Z141⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5434 u107 107),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2244,Z6004,Z2244,Z2244⟩,⟨Z3452,(R Z6841 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u1 Z402 1),(R Z4994 u109 109),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u126 Z1535 126),(R Z5552 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2560,Z6188,Z2560,Z2560⟩,⟨Z3668,(R Z6993 u28 28),Z3668,Z3668⟩⟩,⟨⟨Z654,(R (R Z5111 u84 84) u117 117),Z654,Z654⟩,⟨(R Z1759 u102 102),(R Z5674 u107 107),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6412 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z3864,(R (R Z7357 u28 28) u104 104),Z3864,Z3864⟩⟩,⟨⟨(R u18 Z973 18),Z5228,(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R (R u38 Z1950 38) u46 46),(R Z5805 u107 107),(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R Z6636 u104 104),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩,⟨Z4247,(R Z7723 u104 104),Z4247,Z4247⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4439 u109 109),Z7769,(R u1 Z14 1)⟩,⟨Z1080,(R Z5257 u127 127),Z1080,Z1080⟩,⟨Z2048,(R (R Z5833 u109 109) u117 117),Z2048,Z2048⟩,⟨Z3321,Z6731,Z3321,Z3321⟩⟩,⟨⟨Z287,(R (R Z4719 u117 117) u127 127),Z287,Z287⟩,⟨Z1368,(R Z5472 u127 127),Z1368,Z1368⟩,⟨(R u47 Z2306 47),Z6060,(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨Z3521,Z6889,Z3521,Z3521⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z5032 u109 109) u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1603 u127 127),Z5588,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u116 Z2645 116),Z6244,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3735,(R (R Z7072 u28 28) u80 80),Z3735,Z3735⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5137 u84 84) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1817 u107 107),(R Z5701 u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2954 121),Z6472,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4050 u84 84),(R Z7457 u80 80),(R Z4050 u84 84),(R Z4050 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4510 u127 127),Z7839,(R u65 Z33 65)⟩,⟨(R Z1128 u82 82),(R Z5286 u109 109),(R Z1128 u82 82),(R Z1128 u82 82)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5859 u117 117) u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3359,(R Z6769 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z326 71),Z4925,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1391,(R Z5495 u117 117),Z1391,Z1391⟩,⟨(R u47 Z2415 47),(R Z6110 u80 80),(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3574,Z6923,Z3574,Z3574⟩⟩,⟨⟨(R u76 Z582 76),(R Z5056 u127 127),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u1 Z1663 1),(R Z5619 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2723,Z6292,Z2723,Z2723⟩,⟨Z3786,(R Z7153 u104 104),Z3786,Z3786⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5166 u84 84) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1848,(R (R Z5767 u109 109) u127 127),Z1848,Z1848⟩,⟨(R u57 Z3020 57),(R Z6536 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4135 u84 84),(R Z7591 u28 28),(R Z4135 u84 84),(R Z4135 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4603 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1206 u23 23) u56 56),(R Z5306 u127 127),(R (R Z1206 u23 23) u56 56),(R (R Z1206 u23 23) u56 56)⟩,⟨(R u47 Z2196 47),Z5978,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3418,Z6814,Z3418,Z3418⟩⟩,⟨⟨(R u7 Z342 7),(R Z4965 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1472 u30 30),(R Z5523 u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u57 Z2509 57),(R Z6150 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3619,(R Z6966 u104 104),Z3619,Z3619⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z5094 u84 84) u109 109),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u65 Z1703 65),(R Z5642 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2790 62),(R (R Z6330 u80 80) u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3833,(R Z7283 u104 104),Z3833,Z3833⟩⟩,⟨⟨Z926,(R (R Z5188 u84 84) u117 117),Z926,Z926⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R Z5790 u107 107) u109 109),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6586,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨(R Z4183 u84 84),(R Z7668 u104 104),(R Z4183 u84 84),(R Z4183 u84 84)⟩⟩⟩,⟨⟨⟨Z164,Z4650,Z164,Z164⟩,⟨(R u121 Z1274 121),(R Z5439 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2250,(R Z6012 u104 104),Z2250,Z2250⟩,⟨Z3469,Z6848,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z418 65),(R Z4998 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1546 126),(R Z5559 u109 109),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2581 u52 52) u58 58),Z6198,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3677,Z7002,Z3677,Z3677⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5118 u84 84) u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1763 u102 102),(R (R Z5679 u107 107) u127 127),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u57 Z2938 57),Z6422,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3874,(R Z7378 u104 104),Z3874,Z3874⟩⟩,⟨⟨Z1032,(R Z5234 u127 127),Z1032,Z1032⟩,⟨(R u47 (R u7 Z1986 7) 47),(R (R Z5810 u107 107) u127 127),(R u47 (R u7 Z1986 7) 47),(R u47 (R u7 Z1986 7) 47)⟩,⟨(R u126 Z3204 126),(R Z6656 u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩,⟨(R Z4334 u107 107),(R (R Z7736 u28 28) u104 104),(R Z4334 u107 107),(R Z4334 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4453 u117 117),Z7793,(R u1 Z18 1)⟩,⟨Z1092,Z5271,Z1092,Z1092⟩,⟨(R u57 Z2089 57),(R Z5839 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3325,Z6741,Z3325,Z3325⟩⟩,⟨⟨(R Z296 u102 102),(R Z4907 u84 84),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1374,(R (R Z5477 u107 107) u117 117),Z1374,Z1374⟩,⟨(R Z2320 u46 46),Z6072,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3528,Z6893,Z3528,Z3528⟩⟩,⟨⟨(R Z517 u12 12),Z5037,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1614,Z5592,Z1614,Z1614⟩,⟨(R u116 Z2649 116),(R Z6254 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3756,(R Z7097 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R (R Z779 u12 12) u15 15),(R Z5151 u84 84),(R (R Z779 u12 12) u15 15),(R (R Z779 u12 12) u15 15)⟩,⟨Z1822,(R (R Z5753 u107 107) u109 109),Z1822,Z1822⟩,⟨(R u121 Z2958 121),Z6480,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4091 u109 109),(R Z7468 u80 80),(R Z4091 u109 109),(R Z4091 u109 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4559 u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1165 71),(R (R Z5291 u109 109) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2164,(R (R Z5871 u117 117) u127 127),Z2164,Z2164⟩,⟨Z3376,(R Z6780 u80 80),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z330 71),Z4931,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1427,(R Z5504 u117 117),Z1427,Z1427⟩,⟨Z2454,Z6122,Z2454,Z2454⟩,⟨Z3589,Z6928,Z3589,Z3589⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z5064 u84 84) u107 107),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u1 Z1674 1),(R Z5625 u109 109),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2735,(R Z6304 u80 80),Z2735,Z2735⟩,⟨Z3801,(R Z7183 u104 104),Z3801,Z3801⟩⟩,⟨⟨(R u26 (R u18 Z866 18) 26),(R (R (R Z5171 u84 84) u109 109) u127 127),(R u26 (R u18 Z866 18) 26),(R u26 (R u18 Z866 18) 26)⟩,⟨(R u116 Z1858 116),(R Z5773 u127 127),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u57 Z3030 57),(R Z6546 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R Z4150 u84 84),(R Z7607 u104 104),(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4619 u107 107) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u120 Z1217 120),Z5419,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2204,Z5986,Z2204,Z2204⟩,⟨Z3427,Z6825,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z363 71),(R Z4975 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1487,Z5527,Z1487,Z1487⟩,⟨(R u57 Z2521 57),Z6168,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3645,Z6976,Z3645,Z3645⟩⟩,⟨⟨Z631,(R (R Z5098 u84 84) u117 117),Z631,Z631⟩,⟨(R u38 Z1718 38),(R Z5663 u107 107),(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R u126 Z2816 126),(R Z6346 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3840,(R Z7300 u80 80),Z3840,Z3840⟩⟩,⟨⟨(R Z942 u23 23),Z5212,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u38 Z1928 38),(R (R (R Z5795 u107 107) u109 109) u127 127),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R Z3120 u128 128),Z6604,(R Z3120 u128 128),(R Z3120 u128 128)⟩,⟨Z4206,(R (R Z7692 u28 28) u104 104),Z4206,Z4206⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4665,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1282 u90 90),Z5448,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2259,Z6028,Z2259,Z2259⟩,⟨Z3473,Z6859,Z3473,Z3473⟩⟩,⟨⟨(R u65 Z430 65),(R Z5013 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1560,(R Z5564 u109 109),Z1560,Z1560⟩,⟨Z2613,Z6206,Z2613,Z2613⟩,⟨Z3692,Z7016,Z3692,Z3692⟩⟩,⟨⟨Z685,(R Z5122 u84 84),Z685,Z685⟩,⟨Z1768,(R Z5685 u109 109),Z1768,Z1768⟩,⟨(R u57 Z2942 57),(R Z6430 u104 104),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3878,(R (R Z7418 u80 80) u104 104),Z3878,Z3878⟩⟩,⟨⟨(R Z1049 u23 23),Z5241,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u7 Z1993 7),(R Z5817 u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3208 126),(R Z6676 u104 104),(R u126 Z3208 126),(R u126 Z3208 126)⟩,⟨Z4374,(R (R Z7743 u28 28) u104 104),Z4374,Z4374⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4478 u107 107),Z7802,(R u65 Z23 65)⟩,⟨Z1105,(R Z5276 u127 127),Z1105,Z1105⟩,⟨(R u57 Z2097 57),Z5845,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3337,(R Z6749 u80 80),Z3337,Z3337⟩⟩,⟨⟨(R (R (R u7 Z317 7) u15 15) u23 23),(R (R Z4912 u84 84) u107 107),(R (R (R u7 Z317 7) u15 15) u23 23),(R (R (R u7 Z317 7) u15 15) u23 23)⟩,⟨Z1378,(R Z5483 u109 109),Z1378,Z1378⟩,⟨(R (R Z2396 u102 102) u109 109),Z6080,(R (R Z2396 u102 102) u109 109),(R (R Z2396 u102 102) u109 109)⟩,⟨Z3548,Z6897,Z3548,Z3548⟩⟩,⟨⟨(R u76 Z522 76),Z5042,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1637,Z5610,Z1637,Z1637⟩,⟨(R u116 Z2694 116),Z6262,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3763,Z7114,Z3763,Z3763⟩⟩,⟨⟨(R (R Z783 u12 12) u15 15),(R (R Z5156 u84 84) u127 127),(R (R Z783 u12 12) u15 15),(R (R Z783 u12 12) u15 15)⟩,⟨Z1829,(R (R Z5757 u107 107) u117 117),Z1829,Z1829⟩,⟨(R u121 Z2962 121),Z6506,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4107 u117 117),(R Z7578 u28 28),(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z4575 u117 117),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u71 Z1172 71),Z5296,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2180,Z5958,Z2180,Z2180⟩,⟨Z3385,(R (R Z6788 u80 80) u104 104),Z3385,Z3385⟩⟩,⟨⟨Z334,Z4954,Z334,Z334⟩,⟨Z1447,(R Z5512 u107 107),Z1447,Z1447⟩,⟨Z2472,(R Z6132 u28 28),Z2472,Z2472⟩,⟨Z3596,(R Z6939 u80 80),Z3596,Z3596⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z5068 u84 84),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1680,(R Z5630 u109 109),Z1680,Z1680⟩,⟨Z2743,(R Z6314 u80 80),Z2743,Z2743⟩,⟨Z3808,(R Z7217 u28 28),Z3808,Z3808⟩⟩,⟨⟨(R u18 Z877 18),(R Z5176 u84 84),(R u18 Z877 18),(R u18 Z877 18)⟩,⟨(R Z1866 u104 104),(R Z5778 u127 127),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u57 Z3034 57),(R Z6554 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R Z4163 u84 84),Z7617,(R Z4163 u84 84),(R Z4163 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4631 u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u120 Z1228 120),Z5426,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2209,Z5996,Z2209,Z2209⟩,⟨Z3443,Z6833,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z392 1),Z4985,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1497,(R Z5547 u117 117),Z1497,Z1497⟩,⟨(R u121 Z2535 121),(R Z6176 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3653,Z6983,Z3653,Z3653⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z5106 u84 84) u107 107),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u38 Z1729 38),(R Z5668 u117 117),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2839,Z6406,Z2839,Z2839⟩,⟨Z3860,Z7339,Z3860,Z3860⟩⟩,⟨⟨(R Z966 u84 84),(R Z5218 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u38 Z1936 38),(R Z5800 u107 107),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6614,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,⟨Z4226,Z7708,Z4226,Z4226⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4671 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1352,(R Z5453 u127 127),Z1352,Z1352⟩,⟨Z2280,Z6034,Z2280,Z2280⟩,⟨Z3495,Z6865,Z3495,Z3495⟩⟩,⟨⟨(R u26 Z450 26),(R (R Z5021 u107 107) u109 109),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R (R Z1579 u15 15) u23 23),(R Z5571 u127 127),(R (R Z1579 u15 15) u23 23),(R (R Z1579 u15 15) u23 23)⟩,⟨(R Z2634 u52 52),(R Z6216 u104 104),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3708,Z7023,Z3708,Z3708⟩⟩,⟨⟨Z696,(R Z5128 u84 84),Z696,Z696⟩,⟨Z1787,(R Z5689 u117 117),Z1787,Z1787⟩,⟨(R u57 Z2946 57),Z6448,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3882,(R (R Z7439 u80 80) u104 104),Z3882,Z3882⟩⟩,⟨⟨Z1070,Z5248,Z1070,Z1070⟩,⟨(R u71 Z2016 71),(R (R Z5822 u109 109) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3229,Z6700,Z3229,Z3229⟩,⟨Z4396,(R (R Z7749 u28 28) u104 104),Z4396,Z4396⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33991 ok33991)
