import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s31020 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440993) (lf 8560226107782356140102) (lf 57349)) (node (lf 56628540137507) (lf 14227767324) (lf 56628540137507) (lf 56628540137507)) (node (lf 98531217785703672605851654) (lf 126458870415456) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076843046387410583718) (lf 6493992585651732906004) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1400971) (lf 125351036682251) (lf 1400971) (lf 1400971)) (node (lf 4228259887) (lf 981883680853508148) (lf 4228259887) (lf 4228259887)) (node (lf 5302214727) (lf 855766396733407240) (lf 5302214727) (lf 5302214727)) (node (lf 8121147495) (lf 6272631657866327261206) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161191059) (lf 102263641669690) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 119852807929910) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104422856248573974) (lf 1044939574134423560) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3383707) (lf 7674728324857902694426) (lf 3383707) (lf 3383707))) (node (node (lf 4228128799) (lf 1144037459110920203) (lf 4228128799) (lf 4228128799)) (node (lf 106115691421857) (lf 8412724209487914467392) (lf 106115691421857) (lf 106115691421857)) (node (lf 123710025212065) (lf 7010501415318493364236) (lf 123710025212065) (lf 123710025212065)) (node (lf 3424565) (lf 7453376409769309945894) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335429) (lf 3424627) (lf 1335429) (lf 1335429)) (node (lf 15637815461) (lf 16643981340) (lf 15637815461) (lf 15637815461)) (node (lf 44535120437257) (lf 134705073340424) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040878251) (lf 7453277320681902964756) (lf 16040878251) (lf 16040878251))) (node (node (lf 7527046280383705464964) (lf 94567328825388) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040452263) (lf 8412634130898297126964) (lf 16040452263) (lf 16040452263)) (node (lf 1712209) (lf 999883785980035080) (lf 1712209) (lf 1712209)) (node (lf 25233924214) (lf 936849887629803542) (lf 25233924214) (lf 25233924214))) (node (node (lf 116558232961156) (lf 112159246352456) (lf 116558232961156) (lf 116558232961156)) (node (lf 11584834533905444192282) (lf 1144040757645852726) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 122610379350171) (lf 1044949469739221000) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293455) (lf 7453340377673756033056) (lf 3293455) (lf 3293455))) (node (node (lf 6509830161) (lf 810742494416699420) (lf 6509830161) (lf 6509830161)) (node (lf 9445602264933595545760) (lf 14227767368) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1876195) (lf 882806691430170636) (lf 1876195) (lf 1876195)) (node (lf 3244351) (lf 8781559999676346351658) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630585349) (lf 3408255) (lf 4630585349) (lf 4630585349)) (node (lf 11745468587) (lf 7527109346167288709164) (lf 11745468587) (lf 11745468587)) (node (lf 14698520779) (lf 720652908340805640) (lf 14698520779) (lf 14698520779)) (node (lf 13503584176538181550126) (lf 7674728321559367811092) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1433735) (lf 98965106901044) (lf 1433735) (lf 1433735)) (node (lf 3691421747) (lf 9372062981116543303732) (lf 3691421747) (lf 3691421747)) (node (lf 6107603027) (lf 855774093314916360) (lf 6107603027) (lf 6107603027)) (node (lf 1720444884563640382) (lf 8560181045397803286550) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 2214780937) (lf 1026932874287022156) (lf 2214780937) (lf 2214780937)) (node (lf 12685107373) (lf 1116994970222919738) (lf 12685107373) (lf 12685107373)) (node (lf 1008927827197329612) (lf 8191020978444014092300) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3326235) (lf 8191291205416773091360) (lf 3326235) (lf 3326235))) (node (node (lf 11476967587) (lf 1144013269854748700) (lf 11476967587) (lf 11476967587)) (node (lf 13624729795) (lf 1144026463994560588) (lf 13624729795) (lf 13624729795)) (node (lf 128108474425541) (lf 7305586274501646270484) (lf 128108474425541) (lf 128108474425541)) (node (lf 3342663) (lf 936856486981271620) (lf 3342663) (lf 3342663)))) (node (node (node (lf 319495) (lf 102263909990428) (lf 319495) (lf 319495)) (node (lf 103915728511147) (lf 9150503889449974857772) (lf 103915728511147) (lf 103915728511147)) (node (lf 112713566560397) (lf 101165002031112) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007267) (lf 7453178242589612261398) (lf 2007267) (lf 2007267))) (node (node (lf 11879456909) (lf 9060401206) (lf 11879456909) (lf 11879456909)) (node (lf 103916265447603) (lf 1026926274868150326) (lf 103916265447603) (lf 103916265447603)) (node (lf 14295916693) (lf 101166881308680) (lf 14295916693) (lf 14295916693)) (node (lf 17249067201) (lf 7305631313796454940698) (lf 17249067201) (lf 17249067201))) (node (node (lf 119857170497674) (lf 123154631229526) (lf 119857170497674) (lf 119857170497674)) (node (lf 140200686117051) (lf 126456320278586) (lf 140200686117051) (lf 140200686117051)) (node (lf 123710025195727) (lf 6493947545257412608012) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211559) (lf 8191237164420267802660) (lf 3211559) (lf 3211559))) (node (node (lf 11611185315) (lf 105558888153116) (lf 11611185315) (lf 11611185315)) (node (lf 125907840311429) (lf 139652204838996) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407277777123) (lf 8191048004439824875540) (lf 131407277777123) (lf 131407277777123)) (node (lf 3490133) (lf 8191246185913173721150) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548869) (lf 3457383) (lf 8560226109981379395658) (lf 548869)) (node (lf 88859811120685952352403462) (lf 704540) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 113263053914246) (lf 136354743648356) (lf 113263053914246) (lf 113263053914246)) (node (lf 66527500755045) (lf 8191093040436098662420) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 42333143965709) (lf 229387) (lf 42333143965709) (lf 42333143965709)) (node (lf 7449468971) (lf 7084387492795500675124) (lf 7449468971) (lf 7449468971)) (node (lf 7449731143) (lf 936831191234035720) (lf 7449731143) (lf 7449731143)) (node (lf 8523800663) (lf 828753600967917590) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013756563) (lf 12482723851) (lf 12013756563) (lf 12013756563)) (node (lf 11437512780695877238806) (lf 139646433148982) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16644833492) (lf 999906875724562440) (lf 16644833492) (lf 16644833492)) (node (lf 3260681) (lf 828753601639006240) (lf 3260681) (lf 3260681))) (node (node (lf 6375596059) (lf 15301959780) (lf 6375596059) (lf 6375596059)) (node (lf 106115691323553) (lf 125357211287616) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025113761) (lf 8191093036038052151308) (lf 123710025113761) (lf 123710025113761)) (node (lf 3359031) (lf 7305703380186586021930) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597575) (lf 3375481) (lf 1597575) (lf 1597575)) (node (lf 1044936280432230564) (lf 7822230229749414133804) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 12101532526851584983048) (lf 1103509461987557396) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 15973761194) (lf 891813891221798932) (lf 15973761194) (lf 15973761194))) (node (node (lf 253969) (lf 1116987274648551468) (lf 253969) (lf 253969)) (node (lf 11215908654132681342992) (lf 9150539922645040398388) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12396644407632502292496) (lf 792721498568917000) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 17249018089) (lf 7305766419586253045782) (lf 17249018089) (lf 17249018089))) (node (node (lf 1237015) (lf 9328836680) (lf 1237015) (lf 1237015)) (node (lf 103916399583387) (lf 864793387868880954) (lf 103916399583387) (lf 103916399583387)) (node (lf 120410684874907) (lf 5682263784414951669772) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227927) (lf 7453367399271520305184) (lf 3227927) (lf 3227927))) (node (node (lf 12886220944) (lf 94562832187420) (lf 12886220944) (lf 12886220944)) (node (lf 1597507) (lf 15033172040) (lf 1597507) (lf 1597507)) (node (lf 15504007363) (lf 7674728317161321299980) (lf 15504007363) (lf 15504007363)) (node (lf 3375425) (lf 7305766433879904206896) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483200005) (lf 105562176487435) (lf 2483200005) (lf 2483200005)) (node (lf 12550758563) (lf 7527136367765052981292) (lf 12550758563) (lf 12550758563)) (node (lf 8043708269824413548682) (lf 792710503452475400) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17114718415) (lf 8191246162823429537812) (lf 17114718415) (lf 17114718415))) (node (node (lf 1187857) (lf 12080021511) (lf 1187857) (lf 1187857)) (node (lf 3959873587) (lf 102260353220662) (lf 3959873587) (lf 3959873587)) (node (lf 14295916739) (lf 1044925280483049480) (lf 14295916739) (lf 14295916739)) (node (lf 141304358887615) (lf 8560199059796312801302) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 153933775536136) (lf 116557561380948) (lf 153933775536136) (lf 153933775536136)) (node (lf 864795044787683500) (lf 9371864826031473524794) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 69825498701915) (lf 5903633720499123699724) (lf 69825498701915) (lf 69825498701915)) (node (lf 3490077) (lf 828755800930730020) (lf 3490077) (lf 3490077))) (node (node (lf 12013854883) (lf 116553870131228) (lf 12013854883) (lf 12013854883)) (node (lf 8338874188302428700867) (lf 9150611993433217990732) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1099005867797004452) (lf 8559964871516177481748) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3244363) (lf 1044943977549987910) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1630343) (lf 112155286536203) (lf 1630343) (lf 1630343)) (node (lf 103915460059277) (lf 1144008871808516140) (lf 103915460059277) (lf 103915460059277)) (node (lf 121509793800333) (lf 909808493555515400) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023635) (lf 6125039690877872898070) (lf 2023635) (lf 2023635))) (node (node (lf 14027202705) (lf 119856096297014) (lf 14027202705) (lf 14027202705)) (node (lf 103915996995733) (lf 1144019866924613686) (lf 103915996995733) (lf 103915996995733)) (node (lf 14295802005) (lf 107764488110088) (lf 14295802005) (lf 14295802005)) (node (lf 1157564758855778496) (lf 6493992588950267789338) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 18143888236565) (lf 704523) (lf 18143888236565) (lf 18143888236565)) (node (lf 139650863194298) (lf 9372062984415078187066) (lf 139650863194298) (lf 139650863194298)) (node (lf 123160269373646) (lf 7305604284502109274124) (lf 123160269373646) (lf 123160269373646)) (node (lf 3326247) (lf 828759099599880230) (lf 3326247) (lf 3326247))) (node (node (lf 125905692565667) (lf 12885426204) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026932878448541828) (lf 1144037459110920278) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 135805324288199) (lf 6272613642368306118676) (lf 135805324288199) (lf 135805324288199)) (node (lf 3424599) (lf 8191291221909447508030) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 548875) (lf 3162479) (lf 548875) (lf 548875)) (node (lf 1035923583015338118) (lf 14630469660) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1035941177349128326) (lf 139654620758136) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1621353597059760200) (lf 7305658332095684329492) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 81000833945388945089052676) (lf 136348770959388) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702699) (lf 8043645206227906461748) (lf 11879702699) (lf 11879702699)) (node (lf 14966989007) (lf 720660604922314760) (lf 14966989007) (lf 14966989007)) (node (lf 7986667575) (lf 7453250300183650320406) (lf 7986667575) (lf 7986667575))) (node (node (lf 3557007381) (lf 1144016569262653498) (lf 3557007381) (lf 3557007381)) (node (lf 16711688377) (lf 1117012562409111606) (lf 16711688377) (lf 16711688377)) (node (lf 1794139) (lf 999907975236206600) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 855785095008075808) (lf 3195149) (lf 3195149))) (node (node (lf 1318945) (lf 15436144742) (lf 1318945) (lf 1318945)) (node (lf 106115557171361) (lf 136352327729216) (lf 106115557171361) (lf 106115557171361)) (node (lf 17248821457) (lf 6494019602851450667020) (lf 17248821457) (lf 17248821457)) (node (lf 3522871) (lf 891813892698193962) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335443) (lf 3473785) (lf 1335443) (lf 1335443)) (node (lf 127555698294948) (lf 864785690750533676) (lf 127555698294948) (lf 127555698294948)) (node (lf 50033081294923) (lf 1103492970789290026) (lf 50033081294923) (lf 50033081294923)) (node (lf 827469) (lf 1044936278552674324) (lf 827469) (lf 827469))) (node (node (lf 647215) (lf 837768496066019380) (lf 647215) (lf 647215)) (node (lf 11879702701) (lf 1116991671688151092) (lf 11879702701) (lf 11879702701)) (node (lf 123159329751244) (lf 891800691847462920) (lf 123159329751244) (lf 123159329751244)) (node (lf 2105565) (lf 8560145016600784257046) (lf 2105565) (lf 2105565))) (node (node (lf 5838725143) (lf 126452897726536) (lf 5838725143) (lf 5838725143)) (node (lf 102816351084699) (lf 8265006138411358617658) (lf 102816351084699) (lf 102816351084699)) (node (lf 990912328639266970) (lf 6272559594774731063308) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3408153) (lf 7453376406470775062560) (lf 3408153) (lf 3408153))) (node (node (lf 123158188531856) (lf 11543085084) (lf 123158188531856) (lf 123158188531856)) (node (lf 5033746499) (lf 15435874376) (lf 5033746499) (lf 5033746499)) (node (lf 1876069) (lf 5903633724897170210836) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 7674755358550294872112) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 1105931) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131661) (lf 105564659515436) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921869) (lf 909804095508938760) (lf 44535388921869) (lf 44535388921869)) (node (lf 974947) (lf 8560226080294565445652) (lf 974947) (lf 974947))) (node (node (lf 5435957261) (lf 1116991672963498036) (lf 5435957261) (lf 5435957261)) (node (lf 12148170899) (lf 1035930175722176566) (lf 12148170899) (lf 12148170899)) (node (lf 981901281160872082) (lf 909818389160312840) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 140203773386943) (lf 8560289131788860375062) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 50031738724379) (lf 14227767307) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823350956087) (lf 12482953274) (lf 69823350956087) (lf 69823350956087)) (node (lf 52232909938767) (lf 7231799293808627335180) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244321) (lf 8560054952304818077732) (lf 3244321) (lf 3244321))) (node (node (lf 8338730055520019054755) (lf 136347495350300) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042054213) (lf 981901273039814740) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029942616135) (lf 6272586620770541846548) (lf 61029942616135) (lf 61029942616135)) (node (lf 3457357) (lf 1044949475108126800) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9740205138888510980100) (lf 9060401180) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 846773498580123812) (lf 125355869110316) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 990906280989769868) (lf 1071938082556772360) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1728691) (lf 7010483406417541988374) (lf 1728691) (lf 1728691))) (node (node (lf 1812111379) (lf 126452897726518) (lf 1812111379) (lf 1812111379)) (node (lf 101716973625493) (lf 1026932871938015286) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232641470487) (lf 122058139484168) (lf 52232641470487) (lf 52232641470487)) (node (lf 3227907) (lf 7010528444612839030810) (lf 3227907) (lf 3227907))) (node (node (lf 10477894764999764770828) (lf 139647037456470) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1581121) (lf 112163071557696) (lf 1581121) (lf 1581121)) (node (lf 139652943790286) (lf 6051252709085342334988) (lf 139652943790286) (lf 139652943790286)) (node (lf 3260715) (lf 909828290939273254) (lf 3260715) (lf 3260715))) (node (node (lf 12148056197) (lf 119852807815196) (lf 12148056197) (lf 12148056197)) (node (lf 47833655337027) (lf 16643981398) (lf 47833655337027) (lf 47833655337027)) (node (lf 127008828350631) (lf 7231844334202947633172) (lf 127008828350631) (lf 127008828350631)) (node (lf 3440987) (lf 8191246189211708604484) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342703) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416589991) (lf 1144037459110920220) (lf 12416589991) (lf 12416589991)) (node (lf 57729796874311) (lf 16443179016) (lf 57729796874311) (lf 57729796874311)) (node (lf 16712016103) (lf 7010528441314304147476) (lf 16712016103) (lf 16712016103))) (node (node (lf 112711552868493) (lf 837764092583575563) (lf 112711552868493) (lf 112711552868493)) (node (lf 11745452199) (lf 9371810779537410097204) (lf 11745452199) (lf 11745452199)) (node (lf 16040714443) (lf 882790193923571720) (lf 16040714443) (lf 16040714443)) (node (lf 139654621749478) (lf 855785094336987158) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 83418980840616371454885892) (lf 12886007872) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1414164371814629418) (lf 15301640246) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1558297154224209946) (lf 999910174259494920) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162383) (lf 936849888300892192) (lf 3162383) (lf 3162383))) (node (node (lf 6509830173) (lf 16643981323) (lf 6509830173) (lf 6509830173)) (node (lf 141300197695649) (lf 1026932871938015304) (lf 141300197695649) (lf 141300197695649)) (node (lf 9445746397716005126304) (lf 8560054939110678544396) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3506491) (lf 7453376411968333201450) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (node (lf 32438613270563) (lf 1116987273641377836) (lf 32438613270563) (lf 32438613270563)) (node (lf 12175256455500754599946) (lf 1103496271471706186) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 69826438291535) (lf 7674701299961603538964) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1433745) (lf 918833289358835764) (lf 1433745) (lf 1433745)) (node (lf 106114751766673) (lf 125356405981236) (lf 106114751766673) (lf 106114751766673)) (node (lf 123159329751184) (lf 1044923081459761160) (lf 123159329751184) (lf 123159329751184)) (node (lf 2089087) (lf 8560172038198548529174) (lf 2089087) (lf 2089087))) (node (node (lf 10134634630) (lf 139647037456456) (lf 10134634630) (lf 10134634630)) (node (lf 846779546229620890) (lf 9150449853951027707962) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14832853197) (lf 7231790286609372577804) (lf 14832853197) (lf 14832853197)) (node (lf 3195163) (lf 7674755349754201849888) (lf 3195163) (lf 3195163))) (node (node (lf 2886000675) (lf 1008905279020367900) (lf 2886000675) (lf 2886000675)) (node (lf 13356277955) (lf 116561923440716) (lf 13356277955) (lf 13356277955)) (node (lf 7047258149) (lf 6493929535256949604372) (lf 7047258149) (lf 7047258149)) (node (lf 3211591) (lf 909831590682116158) (lf 3211591) (lf 3211591)))) (node (node (node (lf 882795696851353733) (lf 98965375057948) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 3288703013) (lf 11543314476) (lf 3288703013) (lf 3288703013)) (node (lf 12248998395249496195084) (lf 738671705165299720) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 811059) (lf 6272586621870053474326) (lf 811059) (lf 811059))) (node (node (lf 3288604689) (lf 105562444922934) (lf 3288604689) (lf 3288604689)) (node (lf 1482805) (lf 954868679756480566) (lf 1482805) (lf 1482805)) (node (lf 1531270608053633044) (lf 101166478606344) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1153061708313116862) (lf 6493974574551758274586) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 85232590957989897477251082) (lf 119852807929867) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 96114251527134608856825886) (lf 123157785346106) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 105784551419033653416149022) (lf 5903651734897633214476) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195173) (lf 882806693040783396) (lf 3195173) (lf 3195173))) (node (node (lf 10773132750418740527108) (lf 12482723868) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125907840311491) (lf 123159530176596) (lf 125907840311491) (lf 125907840311491)) (node (lf 56631493189671) (lf 7231817312605183361044) (lf 56631493189671) (lf 56631493189671)) (node (lf 3375445) (lf 7674728344649111994430) (lf 3375445) (lf 3375445)))) (node (node (node (lf 352267) (lf 119856096296988) (lf 352267) (lf 352267)) (node (lf 846773498580074636) (lf 139649520484396) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436465227) (lf 747680004065902600) (lf 5436465227) (lf 5436465227)) (node (lf 2007253) (lf 7674566193072293806102) (lf 2007253) (lf 2007253))) (node (node (lf 5570224147) (lf 136347495350283) (lf 5570224147) (lf 5570224147)) (node (lf 9002839869819446395028) (lf 981901273039798326) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426780905495) (lf 891817184522125320) (lf 65426780905495) (lf 65426780905495)) (node (lf 3326211) (lf 936849887898239002) (lf 3326211) (lf 3326211))) (node (node (lf 1279038238836817932) (lf 1117012563684425818) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1441187619047604256) (lf 1116998268757917760) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1585320401457250336) (lf 7010483400919983849484) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3244337) (lf 1071957877524906022) (lf 3244337) (lf 3244337))) (node (node (lf 125906229502117) (lf 13690830876) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687899719) (lf 125358956118106) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805189808295) (lf 8191075026037589147668) (lf 135805189808295) (lf 135805189808295)) (node (lf 3277151) (lf 8191291225207982391364) (lf 3277151) (lf 3277151)))))) (node (node (node (node (node (lf 90117) (lf 3490145) (lf 8781587036667273412678) (lf 90117)) (node (lf 10846928735012479320070) (lf 1144030862041055260) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217821735768226848774) (lf 136354475212896) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870068535266164902) (lf 7010501419716539875348) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1663115) (lf 125353654517788) (lf 1663115) (lf 1663115)) (node (lf 7449485359) (lf 12080037940) (lf 7449485359) (lf 7449485359)) (node (lf 6375989323) (lf 882787994900283400) (lf 6375989323) (lf 6375989323)) (node (lf 8121147479) (lf 6493992586751244533782) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403111059) (lf 102263641784378) (lf 10403111059) (lf 10403111059)) (node (lf 65424633159703) (lf 126450683002934) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711950549) (lf 891820483057057800) (lf 16711950549) (lf 16711950549)) (node (lf 3178761) (lf 8560172040397571784730) (lf 3178761) (lf 3178761))) (node (node (lf 6375612447) (lf 1035953267681312868) (lf 6375612447) (lf 6375612447)) (node (lf 106115691389105) (lf 8486511185782886891584) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321425) (lf 7305649320498383061004) (lf 15101321425) (lf 15101321425)) (node (lf 3473717) (lf 7674755353052736733222) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597573) (lf 3506547) (lf 1597573) (lf 1597573)) (node (lf 15637880997) (lf 17046683676) (lf 15637880997) (lf 15637880997)) (node (lf 57729259970569) (lf 1103463281961631756) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040681643) (lf 7674638249566820237332) (lf 16040681643) (lf 16040681643))) (node (node (lf 918828891648401546) (lf 981879286095626284) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16040583343) (lf 112162266251316) (lf 16040583343) (lf 16040583343)) (node (lf 53331750395977) (lf 1044919782924828680) (lf 53331750395977) (lf 53331750395977)) (node (lf 25233924200) (lf 999900282413105174) (lf 25233924200) (lf 25233924200))) (node (node (lf 116560313360530) (lf 112159514787912) (lf 116560313360530) (lf 116560313360530)) (node (lf 105016045559987) (lf 16643981366) (lf 105016045559987) (lf 105016045559987)) (node (lf 122610245066955) (lf 1044957166320730120) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326223) (lf 8191210140623480274976) (lf 3326223) (lf 3326223))) (node (node (lf 6510092321) (lf 94561624227868) (lf 6510092321) (lf 6510092321)) (node (lf 9445602264933595480224) (lf 704584) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15369789635) (lf 891813890684928012) (lf 15369789635) (lf 15369789635)) (node (lf 3277119) (lf 882806693846089776) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1409392645) (lf 3441023) (lf 1409392645) (lf 1409392645)) (node (lf 11611234467) (lf 102266124582956) (lf 11611234467) (lf 11611234467)) (node (lf 13893198019) (lf 738667307118723080) (lf 13893198019) (lf 13893198019)) (node (lf 17114718439) (lf 8560172037099036901396) (lf 17114718439) (lf 17114718439))) (node (node (lf 1695879) (lf 98961818288139) (lf 1695879) (lf 1695879)) (node (lf 3959857203) (lf 864793387331960886) (lf 3959857203) (lf 3959857203)) (node (lf 6107619411) (lf 891802890870751240) (lf 6107619411) (lf 6107619411)) (node (lf 1720444884563509310) (lf 8781541974282720559126) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 2214764553) (lf 1026932874555457612) (lf 2214764553) (lf 2214764553)) (node (lf 12953559221) (lf 1144016568389795898) (lf 12953559221) (lf 12953559221)) (node (lf 1826911) (lf 8559955859918876213260) (lf 1826911) (lf 1826911)) (node (lf 3375389) (lf 8560226086891635212320) (lf 3375389) (lf 3375389))) (node (node (lf 12013838499) (lf 102258474139676) (lf 12013838499) (lf 12013838499)) (node (lf 14161600707) (lf 119860458373196) (lf 14161600707) (lf 14161600707)) (node (lf 128108474425509) (lf 7453160227091591118868) (lf 128108474425509) (lf 128108474425509)) (node (lf 3424585) (lf 1044942878038360132) (lf 3424585) (lf 3424585)))) (node (node (node (lf 581639) (lf 9060286492) (lf 581639) (lf 581639)) (node (lf 97318390292621) (lf 116559775957036) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301381) (lf 855765297221763080) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007251) (lf 7674539171474529533974) (lf 2007251) (lf 2007251))) (node (node (lf 14026940557) (lf 5771804683) (lf 14026940557) (lf 14026940557)) (node (lf 101716973740197) (lf 1035933474257109046) (lf 101716973740197) (lf 101716973740197)) (node (lf 117112149942421) (lf 891809487940616200) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249018081) (lf 7453205266386399789082) (lf 17249018081) (lf 17249018081))) (node (node (lf 119859250946186) (lf 125353386082390) (lf 119859250946186) (lf 119859250946186)) (node (lf 140200686117039) (lf 9371981919621785370682) (lf 140200686117039) (lf 140200686117039)) (node (lf 140202833862875) (lf 828747003226963980) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227943) (lf 8191246171619522560036) (lf 3227943) (lf 3227943))) (node (node (lf 12148056227) (lf 1008911876090232860) (lf 12148056227) (lf 12148056227)) (node (lf 125908377182341) (lf 9372062998708729348180) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805726957799) (lf 8559982885914686996500) (lf 135805726957799) (lf 135805726957799)) (node (lf 3539285) (lf 8560181067388035842110) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 286727) (lf 3539303) (lf 8560289163674697580624) (lf 286727)) (node (lf 11745419427) (lf 136347495612444) (lf 11745419427) (lf 11745419427)) (node (lf 1035941177349128326) (lf 139653278580836) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 57731273498697) (lf 6272640663966070390804) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 24740957888517) (lf 1138716) (lf 24740957888517) (lf 24740957888517)) (node (lf 4228243495) (lf 102266661453876) (lf 4228243495) (lf 4228243495)) (node (lf 7449862223) (lf 999881586956746760) (lf 7449862223) (lf 7449862223)) (node (lf 8523800631) (lf 7305658333195195957270) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161240211) (lf 12483387450) (lf 14161240211) (lf 14161240211)) (node (lf 12953526453) (lf 1008926169741606966) (lf 12953526453) (lf 12953526453)) (node (lf 2031828) (lf 1044942872669356040) (lf 2031828) (lf 2031828)) (node (lf 3293449) (lf 7453232291282698944544) (lf 3293449) (lf 3293449))) (node (node (lf 4228112407) (lf 1117018060974129252) (lf 4228112407) (lf 4228112407)) (node (lf 141300197744817) (lf 9371972915721065496640) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101305041) (lf 8560027917512914272268) (lf 15101305041) (lf 15101305041)) (node (lf 3408183) (lf 7453277332776530870314) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1204363) (lf 3408249) (lf 1204363) (lf 1204363)) (node (lf 127555161342116) (lf 98967589650476) (lf 127555161342116) (lf 127555161342116)) (node (lf 12101532530700077023240) (lf 1103489670912180246) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 15973564586) (lf 909828289731313684) (lf 15973564586) (lf 15973564586))) (node (node (lf 385041) (lf 1116987273641295883) (lf 385041) (lf 385041)) (node (lf 1369121227842879504) (lf 9371900851529957670964) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12396644407632502259728) (lf 101165807435784) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17249018041) (lf 7453340372176197894166) (lf 17249018041) (lf 17249018041))) (node (node (lf 3691175955) (lf 119855827861576) (lf 3691175955) (lf 3691175955)) (node (lf 105015911276715) (lf 7822284280641524072506) (lf 105015911276715) (lf 105015911276715)) (node (lf 999920078253867210) (lf 5903624713299868942348) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3277079) (lf 7674728328156437577760) (lf 3277079) (lf 3277079))) (node (node (lf 15033704592) (lf 954857684640038940) (lf 15033704592) (lf 15033704592)) (node (lf 4765294659) (lf 1035953265466703944) (lf 4765294659) (lf 4765294659)) (node (lf 15504007331) (lf 7674755338759085572108) (lf 15504007331) (lf 15504007331)) (node (lf 3408193) (lf 7453340386469849055280) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630814725) (lf 9060401163) (lf 4630814725) (lf 4630814725)) (node (lf 6862972516324592599178) (lf 864785692227010604) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1679437) (lf 101164465094664) (lf 1679437) (lf 1679437)) (node (lf 17114718383) (lf 8560181044298291658772) (lf 17114718383) (lf 17114718383))) (node (node (lf 1140957193) (lf 12080021515) (lf 1140957193) (lf 1140957193)) (node (lf 3691405347) (lf 981886979388424246) (lf 3691405347) (lf 3691405347)) (node (lf 14295916691) (lf 101166210138120) (lf 14295916691) (lf 14295916691)) (node (lf 140204310388959) (lf 8781559988681230073878) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1269787) (lf 981901276328181844) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 116560715481146) (lf 1564735) (lf 1564735)) (node (lf 53332690001999) (lf 6051207673089068548108) (lf 53332690001999) (lf 53332690001999)) (node (lf 3522845) (lf 7010528450110397169700) (lf 3522845) (lf 3522845))) (node (node (lf 15235080355) (lf 119852807667740) (lf 15235080355) (lf 15235080355)) (node (lf 1613893) (lf 126457528238156) (lf 1613893) (lf 1613893)) (node (lf 1099004218327990436) (lf 8781325800401094754324) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3260747) (lf 1071965575314260038) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1140924421) (lf 116557292929052) (lf 1140924421) (lf 1140924421)) (node (lf 97318390243469) (lf 119858310889516) (lf 97318390243469) (lf 97318390243469)) (node (lf 990906280989769924) (lf 936830091722391560) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2023603) (lf 6272613643467817746454) (lf 2023603) (lf 2023603))) (node (node (lf 936845490254913676) (lf 123154362794038) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 99517816152213) (lf 589878) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510330671253) (lf 108863999754248) (lf 121510330671253) (lf 121510330671253)) (node (lf 3162371) (lf 6272640667264605274138) (lf 3162371) (lf 3162371))) (node (node (lf 18143888236557) (lf 136348502523990) (lf 18143888236557) (lf 18143888236557)) (node (lf 1144019871287689390) (lf 12885491776) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 139653010940122) (lf 7453178237092054122508) (lf 139653010940122) (lf 139653010940122)) (node (lf 3162411) (lf 7453277330577507614758) (lf 3162411) (lf 3162411))) (node (node (lf 12148121765) (lf 1144019866924613660) (lf 12148121765) (lf 12148121765)) (node (lf 1026937276495052932) (lf 15301640278) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 128108608413863) (lf 6493974571253223391252) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490135) (lf 8560226103384309628990) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 286739) (lf 3244399) (lf 286739) (lf 286739)) (node (lf 11879637157) (lf 1026943867054456860) (lf 11879637157) (lf 11879637157)) (node (lf 44535120453701) (lf 134700106678280) (lf 44535120453701) (lf 44535120453701)) (node (lf 1621361843598311496) (lf 7453232284685629177876) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 81000834017446539126980612) (lf 139647037456412) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702695) (lf 8412580087702768582708) (lf 11879702695) (lf 11879702695)) (node (lf 16040730831) (lf 738675003700232200) (lf 16040730831) (lf 16040730831)) (node (lf 17114800375) (lf 8191120063133374562326) (lf 17114800375) (lf 17114800375))) (node (node (lf 5704491029) (lf 105562176553024) (lf 5704491029) (lf 5704491029)) (node (lf 136352328261812) (lf 1144034160575987766) (lf 136352328261812) (lf 136352328261812)) (node (lf 52232909840411) (lf 1044943972181000200) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244301) (lf 882806692772347936) (lf 3244301) (lf 3244301))) (node (node (lf 2214846493) (lf 15435874315) (lf 2214846493) (lf 2214846493)) (node (lf 106115557105825) (lf 139650862661696) (lf 106115557105825) (lf 106115557105825)) (node (lf 15101206689) (lf 828755799320117260) (lf 15101206689) (lf 15101206689)) (node (lf 3359035) (lf 909828291207708714) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597587) (lf 3506553) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 918828887084285996) (lf 1400875) (lf 1400875)) (node (lf 99739700883462732043010058) (lf 134703731900490) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 827437) (lf 1071957876316946452) (lf 827437) (lf 827437))) (node (node (lf 81605370723245044590002182) (lf 98965106786356) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953460911) (lf 8412697181293080428596) (lf 12953460911) (lf 12953460911)) (node (lf 1008921229322190992) (lf 909815090625380360) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2105533) (lf 7305793441184017317910) (lf 2105533) (lf 2105533))) (node (node (lf 5838921751) (lf 1105992) (lf 5838921751) (lf 5838921751)) (node (lf 855787295844221098) (lf 8412580091001303466042) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 999919527894007962) (lf 6493920523659648335884) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3490073) (lf 7674737335355692335136) (lf 3490073) (lf 3490073))) (node (node (lf 1335331) (lf 1116987273641295900) (lf 1335331) (lf 1335331)) (node (lf 5570617411) (lf 16643981384) (lf 5570617411) (lf 5570617411)) (node (lf 7047258211) (lf 6051207677487115059220) (lf 7047258211) (lf 7047258211)) (node (lf 3359043) (lf 8191264192615101841456) (lf 3359043) (lf 3359043)))) (node (node (node (lf 11074183301) (lf 94567328481308) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 9150449846254446313516) (lf 24741897609229) (lf 24741897609229)) (node (lf 42336231399437) (lf 675621309442588680) (lf 42336231399437) (lf 42336231399437)) (node (lf 974931) (lf 8560289130689348747284) (lf 974931) (lf 974931))) (node (node (lf 2214731785) (lf 102258474139659) (lf 2214731785) (lf 2214731785)) (node (lf 12550824099) (lf 12482723894) (lf 12550824099) (lf 12550824099)) (node (lf 1744981) (lf 936839987327189000) (lf 1744981) (lf 1744981)) (node (lf 1153061708850118878) (lf 6051252716781923729434) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 50031738740763) (lf 1117009263874179083) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823350956079) (lf 1116994970223034426) (lf 69823350956079) (lf 69823350956079)) (node (lf 69825364451415) (lf 7305586270103599759372) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277089) (lf 7010555471708161441828) (lf 3277089) (lf 3277089))) (node (node (lf 1351717) (lf 139646432886812) (lf 1351717) (lf 1351717)) (node (lf 55531042086981) (lf 14227783764) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029942616103) (lf 6493947549655459119124) (lf 61029942616103) (lf 61029942616103)) (node (lf 3178833) (lf 1044957171689521246) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1138699) (lf 5771591691) (lf 1138699) (lf 1138699)) (node (lf 792728653582860428) (lf 9150611975841031946284) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 990904631520952460) (lf 693636807732150280) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1108019663920054450) (lf 7231844335302459260950) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5570207763) (lf 1105974) (lf 5570207763) (lf 5570207763)) (node (lf 103915996881045) (lf 13690830902) (lf 103915996881045) (lf 103915996881045)) (node (lf 47834326425623) (lf 127555697704968) (lf 47834326425623) (lf 47834326425623)) (node (lf 3252619) (lf 7453250302382673575962) (lf 3252619) (lf 3252619))) (node (node (lf 10477894764999764770828) (lf 1008926169741606923) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 35738356162593) (lf 116561118134336) (lf 35738356162593) (lf 35738356162593)) (node (lf 1843297) (lf 6125039685380314759180) (lf 1843297) (lf 1843297)) (node (lf 3309867) (lf 936849888703545382) (lf 3309867) (lf 3309867))) (node (node (lf 15369412773) (lf 589852) (lf 15369412773) (lf 15369412773)) (node (lf 56629748359235) (lf 17046683734) (lf 56629748359235) (lf 56629748359235)) (node (lf 135805726941383) (lf 7305631310497920057364) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490139) (lf 8560181070686570725444) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 1106053) (lf 1106053)) (node (lf 15637815463) (lf 15301640220) (lf 15637815463) (lf 15637815463)) (node (lf 44535120453641) (lf 134703462531080) (lf 44535120453641) (lf 44535120453641)) (node (lf 16712016101) (lf 7453250299084138692628) (lf 16712016101) (lf 16712016101))) (node (node (lf 112711552835717) (lf 918828891312324652) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819226795) (lf 918833285130944564) (lf 12819226795) (lf 12819226795)) (node (lf 14966972615) (lf 891797393312530440) (lf 14966972615) (lf 14966972615)) (node (lf 2039929) (lf 882806692101259286) (lf 2039929) (lf 2039929))) (node (node (lf 117110136283283) (lf 12885426187) (lf 117110136283283) (lf 117110136283283)) (node (lf 1414164371814629402) (lf 1144039658134208566) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1558295504352788506) (lf 1044946171204288520) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211535) (lf 999900283084193824) (lf 3211535) (lf 3211535))) (node (node (lf 35736342732817) (lf 16644137080) (lf 35736342732817) (lf 35736342732817)) (node (lf 141300197630113) (lf 13690830920) (lf 141300197630113) (lf 141300197630113)) (node (lf 1859683) (lf 7305703363693911605260) (lf 1859683) (lf 1859683)) (node (lf 3522875) (lf 7674755355251759988778) (lf 3522875) (lf 3522875)))) (node (node (node (lf 872488965) (lf 3416479) (lf 872488965) (lf 872488965)) (node (lf 10994466657705893576714) (lf 1144008871808253996) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 120410416455883) (lf 666609712007053320) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826438291503) (lf 8191210134026410508308) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1695889) (lf 954862086109429812) (lf 1695889) (lf 1695889)) (node (lf 12953460881) (lf 126455917625396) (lf 12953460881) (lf 12953460881)) (node (lf 123159329734800) (lf 765702099425329160) (lf 123159329734800) (lf 123159329734800)) (node (lf 69826975096895) (lf 7453376400973216923670) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1237126) (lf 112159246434380) (lf 1237126) (lf 1237126)) (node (lf 855786745484361882) (lf 9371810782835944980538) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101305045) (lf 7305577262904345001996) (lf 15101305045) (lf 15101305045)) (node (lf 3244315) (lf 8191264183819008819232) (lf 3244315) (lf 3244315))) (node (node (lf 3422871587) (lf 1026919677798285340) (lf 3422871587) (lf 3422871587)) (node (lf 13624713411) (lf 9150539935839179931724) (lf 13624713411) (lf 13624713411)) (node (lf 57731139018789) (lf 828744804740546580) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227975) (lf 936853188446388286) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1105927) (lf 9060139036) (lf 1105927) (lf 1105927)) (node (lf 3288702989) (lf 1116987273641525292) (lf 3288702989) (lf 3288702989)) (node (lf 114912724082885) (lf 747678904554258440) (lf 114912724082885) (lf 114912724082885)) (node (lf 679987) (lf 828747003898052630) (lf 679987) (lf 679987))) (node (node (lf 5436088337) (lf 9060286518) (lf 5436088337) (lf 5436088337)) (node (lf 169328347856932) (lf 105558888153142) (lf 169328347856932) (lf 169328347856932)) (node (lf 186922681532436) (lf 909820588183601160) (lf 186922681532436) (lf 186922681532436)) (node (lf 1148553160883421374) (lf 828750302701420570) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 85232590957989897410068490) (lf 119856096297046) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 96114251527134608588390430) (lf 9371954898024021098554) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 105785658228184424664121374) (lf 6051225687487578062860) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3227941) (lf 891813892295540772) (lf 3227941) (lf 3227941))) (node (node (lf 10773348923200854310916) (lf 1116994970222805020) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377182403) (lf 125358553464916) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029808136231) (lf 7305604288900155785236) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391829) (lf 8191237178713918963774) (lf 3391829) (lf 3391829)))) (node (node (node (lf 614411) (lf 123154362794012) (lf 614411) (lf 614411)) (node (lf 1433647) (lf 837768490630168628) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 765694402843820040) (lf 5436465223) (lf 5436465223)) (node (lf 2007221) (lf 8191075027137100775446) (lf 2007221) (lf 2007221))) (node (node (lf 10134659219) (lf 136348770959414) (lf 10134659219) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 14227767350) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12618104422856248672326) (lf 909831583300042760) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3449251) (lf 999900282681540634) (lf 3449251) (lf 3449251))) (node (node (lf 1279039888305586188) (lf 15033491552) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 175926222913568) (lf 1144019866924793920) (lf 175926222913568) (lf 175926222913568)) (node (lf 193520556818464) (lf 7231844329804901122060) (lf 193520556818464) (lf 193520556818464)) (node (lf 3309873) (lf 7453340380972290916390) (lf 3309873) (lf 3309873))) (node (node (lf 125905692565637) (lf 1117004865827602460) (lf 125905692565637) (lf 125905692565637)) (node (lf 56630151012419) (lf 136354072559706) (lf 56630151012419) (lf 56630151012419)) (node (lf 9076870068535266394310) (lf 8560009907512451268628) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3318163) (lf 8560226106682844512324) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 8560289158177139441734) (lf 155653)) (node (lf 10847144907794593103878) (lf 123151745466396) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217821735768159698950) (lf 139653010145376) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870067985174806694) (lf 7305649324896429572116) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1155085) (lf 126452897726492) (lf 1155085) (lf 1155085)) (node (lf 3154468903) (lf 1116991671687888948) (lf 3154468903) (lf 3154468903)) (node (lf 7449731147) (lf 891795194289242120) (lf 7449731147) (lf 7449731147)) (node (lf 8121147447) (lf 7305649325995941199894) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013723795) (lf 981886982677020730) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578662) (lf 704566) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16644833492) (lf 909834881834975240) (lf 16644833492) (lf 16644833492)) (node (lf 3211529) (lf 8560226083593100328986) (lf 3211529) (lf 3211529))) (node (node (lf 2080595991) (lf 15301927012) (lf 2080595991) (lf 2080595991)) (node (lf 106115691389089) (lf 123158187999296) (lf 106115691389089) (lf 106115691389089)) (node (lf 17248821471) (lf 7453223273088327909388) (lf 17248821471) (lf 17248821471)) (node (lf 3506485) (lf 8191264187117543702566) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1204359) (lf 3539315) (lf 1204359) (lf 1204359)) (node (lf 15637881009) (lf 810742495758942252) (lf 15637881009) (lf 15637881009)) (node (lf 57729796874249) (lf 1103475377126588436) (lf 57729796874249) (lf 57729796874249)) (node (lf 15235375275) (lf 855785094202769428) (lf 15235375275) (lf 15235375275))) (node (node (lf 918828891447050372) (lf 1026915282369413164) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1450033) (lf 8412670159695316156468) (lf 1450033) (lf 1450033)) (node (lf 101553310987325458780586000) (lf 738678302235164680) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712130793) (lf 1044936278686892054) (lf 16712130793) (lf 16712130793))) (node (node (lf 954862087049461892) (lf 116557292929096) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105016045559979) (lf 17046683702) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610245066907) (lf 1071984262045827080) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277077) (lf 8560145022098342395936) (lf 3277077) (lf 3277077))) (node (node (lf 87046201075363972919820304) (lf 837764092583575580) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 9445602264933327044768) (lf 136347495612488) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15369789603) (lf 909828289194442764) (lf 15369789603) (lf 15369789603)) (node (lf 3309887) (lf 891813893100847152) (lf 3309887) (lf 3309887)))) (node (node (node (lf 2483134469) (lf 3506559) (lf 2483134469) (lf 2483134469)) (node (lf 12550774955) (lf 9150422824656682041388) (lf 12550774955) (lf 12550774955)) (node (lf 14698537163) (lf 747674506507681800) (lf 14698537163) (lf 14698537163)) (node (lf 16040911055) (lf 7453376399873705295892) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695919) (lf 981883680853491723) (lf 1695919) (lf 1695919)) (node (lf 3557187619) (lf 102259413696566) (lf 3557187619) (lf 3557187619)) (node (lf 5839151171) (lf 909817289648668680) (lf 5839151171) (lf 5839151171)) (node (lf 141304358953199) (lf 7674755344256643710998) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 153933775552532) (lf 13691314252) (lf 153933775552532) (lf 153933775552532)) (node (lf 12953559213) (lf 112162668904506) (lf 12953559213) (lf 12953559213)) (node (lf 53332690034775) (lf 8781316788803793485836) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391773) (lf 8560289137286418513952) (lf 3391773) (lf 3391773))) (node (node (lf 15235063971) (lf 105557411676188) (lf 15235063971) (lf 15235063971)) (node (lf 15235342531) (lf 123158993305676) (lf 15235342531) (lf 15235342531)) (node (lf 128108474179749) (lf 7674521155976508391444) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457353) (lf 936857586492899398) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1237127) (lf 4832067595) (lf 1237127) (lf 1237127)) (node (lf 103915460059301) (lf 11543429164) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724033677) (lf 882786895388639240) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007219) (lf 8191048005539336503318) (lf 2007219) (lf 2007219))) (node (node (lf 11879587985) (lf 119855827861558) (lf 11879587985) (lf 11879587985)) (node (lf 101716973740181) (lf 12885426230) (lf 101716973740181) (lf 101716973740181)) (node (lf 14832804037) (lf 909823886718533640) (lf 14832804037) (lf 14832804037)) (node (lf 17249018049) (lf 8560009910810986151962) (lf 17249018049) (lf 17249018049))) (node (node (lf 981886983751221386) (lf 126452897726550) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 140200551866543) (lf 136351925076026) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202833862863) (lf 7010456379322219577356) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260711) (lf 828755801064947750) (lf 3260711) (lf 3260711))) (node (node (lf 15369281699) (lf 1026926274868150300) (lf 15369281699) (lf 15369281699)) (node (lf 1026937276964839618) (lf 14630469718) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 131407277777095) (lf 6051252713483388846100) (lf 131407277777095) (lf 131407277777095)) (node (lf 3359063) (lf 7674755366246876266558) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 155659) (lf 3228009) (lf 155659) (lf 155659)) (node (lf 15503515811) (lf 1008926169741606940) (lf 15503515811) (lf 15503515811)) (node (lf 126457193447558) (lf 136354877866086) (lf 126457193447558) (lf 126457193447558)) (node (lf 66527500755017) (lf 6494001592850987663380) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 42334217805837) (lf 136348502523932) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468967) (lf 9150422829054728552500) (lf 7449468967) (lf 7449468967)) (node (lf 14027448523) (lf 1044917583901540360) (lf 14027448523) (lf 14027448523)) (node (lf 7986798679) (lf 7453232285785140805654) (lf 7986798679) (lf 7986798679))) (node (node (lf 7748434236364146507923) (lf 1116994970222805003) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184565) (lf 1026940568519524406) (lf 136902151184565) (lf 136902151184565)) (node (lf 2031840) (lf 909835981346619400) (lf 2031840) (lf 2031840)) (node (lf 3326217) (lf 7453250305681208459296) (lf 3326217) (lf 3326217))) (node (node (lf 6375596055) (lf 1117018059967332363) (lf 6375596055) (lf 6375596055)) (node (lf 141300197744801) (lf 126456722931776) (lf 141300197744801) (lf 141300197744801)) (node (lf 15101304993) (lf 828753600296828940) (lf 15101304993) (lf 15101304993)) (node (lf 3424567) (lf 8560081977201117233194) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335435) (lf 3424633) (lf 1335435) (lf 1335435)) (node (lf 127555698213028) (lf 9150395803058917769260) (lf 127555698213028) (lf 127555698213028)) (node (lf 12101532530700077006856) (lf 1103490771094913056) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15168258218) (lf 936849887495585812) (lf 15168258218) (lf 15168258218))) (node (node (lf 647185) (lf 1116987274916986924) (lf 647185) (lf 647185)) (node (lf 11215908654132681342992) (lf 1026919677798563892) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123709085573325) (lf 855771894291628040) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712016057) (lf 7674701301061115166742) (lf 16712016057) (lf 16712016057))) (node (node (lf 5838659603) (lf 123154362794056) (lf 5838659603) (lf 5838659603)) (node (lf 105015911276699) (lf 864793388808405050) (lf 105015911276699) (lf 105015911276699)) (node (lf 999920078253867162) (lf 6051198665889813790732) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293463) (lf 8191237162221244547104) (lf 3293463) (lf 3293463))) (node (node (lf 15033958561) (lf 94563771711516) (lf 15033958561) (lf 15033958561)) (node (lf 5033730115) (lf 15301640264) (lf 5033730115) (lf 5033730115)) (node (lf 1859779) (lf 8191264172823892541452) (lf 1859779) (lf 1859779)) (node (lf 3440961) (lf 7674728336952530599984) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000375941) (lf 119856096296967) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 8043645201829859950636) (lf 1417261) (lf 1417261)) (node (lf 44535388921925) (lf 855760899175186440) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203773452495) (lf 7674755343157132083220) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 2214731789) (lf 12080734260) (lf 2214731789) (lf 2214731789)) (node (lf 12550840499) (lf 1008908577555300406) (lf 12550840499) (lf 12550840499)) (node (lf 14698569923) (lf 882796790993436680) (lf 14698569923) (lf 14698569923)) (node (lf 140204310388927) (lf 8191291199919214952470) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 50029859676187) (lf 1035944471588290644) (lf 50029859676187) (lf 50029859676187)) (node (lf 35738356244535) (lf 9150539925943575281722) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825498701911) (lf 6272568601973985820684) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178785) (lf 7305676355290286866468) (lf 3178785) (lf 3178785))) (node (node (lf 12013887651) (lf 125351036895260) (lf 12013887651) (lf 12013887651)) (node (lf 46734143692867) (lf 136353133035596) (lf 46734143692867) (lf 46734143692867)) (node (lf 1099005867796758692) (lf 6051225691885624573972) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3342667) (lf 936859785516154954) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4899020805) (lf 116553869918219) (lf 4899020805) (lf 4899020805)) (node (lf 103915728511117) (lf 9150566939844758159404) (lf 103915728511117) (lf 103915728511117)) (node (lf 8117504253868195217548) (lf 999880487445102600) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859795) (lf 6493974572352735019030) (lf 1859795) (lf 1859795))) (node (node (lf 1204243) (lf 123151745204235) (lf 1204243) (lf 1204243)) (node (lf 103916265447589) (lf 136347495497782) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002017000365523092) (lf 111063023042568) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3187075) (lf 7453232287984164061210) (lf 3187075) (lf 3187075))) (node (node (lf 15944730714125) (lf 136347495612427) (lf 15944730714125) (lf 15944730714125)) (node (lf 139650863194286) (lf 1116998268757803072) (lf 139650863194286) (lf 139650863194286)) (node (lf 1144037465621479630) (lf 7674539165976971395084) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3195179) (lf 882806693175001126) (lf 3195179) (lf 3195179))) (node (node (lf 11611185285) (lf 112155286896668) (lf 11611185285) (lf 11611185285)) (node (lf 1026937276964839556) (lf 15435874390) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 131407143526599) (lf 828750302298767380) (lf 131407143526599) (lf 131407143526599)) (node (lf 3359067) (lf 8560289153779092930622) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548883) (lf 3285391) (lf 548883) (lf 548883)) (node (lf 12416508069) (lf 1035951066443415580) (lf 12416508069) (lf 12416508069)) (node (lf 57729259987013) (lf 134700240912392) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835916005) (lf 7674593213570546450452) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 81000834017453136398098442) (lf 810742500255236140) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12819243183) (lf 8486367063997741006900) (lf 12819243183) (lf 12819243183)) (node (lf 13893198023) (lf 765696601867108360) (lf 13893198023) (lf 13893198023)) (node (lf 16712130791) (lf 7305703369191469744150) (lf 16712130791) (lf 16712130791))) (node (node (lf 5704687637) (lf 105562176667712) (lf 5704687637) (lf 5704687637)) (node (lf 1531963) (lf 15033172022) (lf 1531963) (lf 1531963)) (node (lf 1558297154224275530) (lf 1071965570347876360) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293453) (lf 891813892027105312) (lf 3293453) (lf 3293453))) (node (node (lf 2214830097) (lf 15436177510) (lf 2214830097) (lf 2214830097)) (node (lf 106115288670369) (lf 9372062987713613070400) (lf 106115288670369) (lf 106115288670369)) (node (lf 17248821409) (lf 7305676342096147333132) (lf 17248821409) (lf 17248821409)) (node (lf 3391803) (lf 7453340383171314171946) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597603) (lf 3539321) (lf 1597603) (lf 1597603)) (node (lf 25841543503907) (lf 981879282806997036) (lf 25841543503907) (lf 25841543503907)) (node (lf 12175202411205714526218) (lf 1103490773510832196) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 630829) (lf 7305766418486741418004) (lf 630829) (lf 630829))) (node (node (lf 1187979) (lf 98960878764043) (lf 1187979) (lf 1187979)) (node (lf 12953460909) (lf 119858847760436) (lf 12953460909) (lf 12953460909)) (node (lf 114912791199888) (lf 936836688792256520) (lf 114912791199888) (lf 114912791199888)) (node (lf 1810621) (lf 7674728322658879438870) (lf 1810621) (lf 1810621))) (node (node (lf 84023517546408279781031942) (lf 1138760) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 855787295844221082) (lf 8486367067296275890234) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101305051) (lf 828743704692031500) (lf 15101305051) (lf 15101305051)) (node (lf 3522841) (lf 8191246169420499304480) (lf 3522841) (lf 3522841))) (node (node (lf 2617548835) (lf 98959670804508) (lf 2617548835) (lf 2617548835)) (node (lf 6644359235) (lf 17046683720) (lf 6644359235) (lf 6644359235)) (node (lf 6778806341) (lf 6124994653782087483412) (lf 6778806341) (lf 6778806341)) (node (lf 3342661) (lf 882809992917844030) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221666949) (lf 98965106622492) (lf 13221666949) (lf 13221666949)) (node (lf 3020251149) (lf 9371810775139363586092) (lf 3020251149) (lf 3020251149)) (node (lf 44535388872717) (lf 693635708220506120) (lf 44535388872717) (lf 44535388872717)) (node (lf 974899) (lf 5903651740395191353366) (lf 974899) (lf 974899))) (node (node (lf 3288473609) (lf 102263909990454) (lf 3288473609) (lf 3288473609)) (node (lf 12550824083) (lf 1116994970222805046) (lf 12550824083) (lf 12550824083)) (node (lf 186922681647172) (lf 1044926379994693640) (lf 186922681647172) (lf 186922681647172)) (node (lf 1153061708850118846) (lf 6125039693076896153626) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 85231410240267290920763402) (lf 1117009265149542484) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823216705591) (lf 1144016568389910586) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451407) (lf 7453160222693544607756) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326241) (lf 7305703376888051138596) (lf 3326241) (lf 3326241))) (node (node (lf 55528894275619) (lf 864793387331960860) (lf 55528894275619) (lf 55528894275619)) (node (lf 97926090784102505085681668) (lf 1117009263874195540) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731273252903) (lf 828747003763834900) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244369) (lf 1071984267011932264) (lf 3244369) (lf 3244369)))) (node (node (node (lf 106507) (lf 9328836636) (lf 106507) (lf 106507)) (node (lf 846773498580123788) (lf 126455380754476) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 990906280989720716) (lf 720658405899026440) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2040053) (lf 7305631311597431685142) (lf 2040053) (lf 2040053))) (node (node (lf 1812127763) (lf 442379) (lf 1812127763) (lf 1812127763)) (node (lf 9002857885867424759972) (lf 1117004865827602486) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65427317907527) (lf 130854232637448) (lf 65427317907527) (lf 65427317907527)) (node (lf 3293443) (lf 7453277323980437848090) (lf 3293443) (lf 3293443))) (node (node (lf 1279039888305635348) (lf 1008926172627337306) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 175926223028272) (lf 9371900858127027437632) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332689952801) (lf 6272613637970259607564) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178801) (lf 999900283486847014) (lf 3178801) (lf 3178801))) (node (node (lf 15369281669) (lf 136347495497756) (lf 15369281669) (lf 15369281669)) (node (lf 47834058006599) (lf 123159932829786) (lf 47834058006599) (lf 47834058006599)) (node (lf 135805726941351) (lf 7453205263087864905748) (lf 135805726941351) (lf 135805726941351)) (node (lf 3539291) (lf 7674755369545411149892) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1138821) (lf 3359091) (lf 1138821) (lf 1138821)) (node (lf 15637880999) (lf 1144039658134208540) (lf 15637880999) (lf 15637880999)) (node (lf 57729259986953) (lf 134703730999304) (lf 57729259986953) (lf 57729259986953)) (node (lf 136355080093924) (lf 7010555462912068419604) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 774698310208405636) (lf 954857688331354156) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040452267) (lf 12080185396) (lf 16040452267) (lf 16040452267)) (node (lf 16040714439) (lf 909811792090447880) (lf 16040714439) (lf 16040714439)) (node (lf 206716307161192) (lf 891813891356016662) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 117110136283269) (lf 1116998270033264704) (lf 117110136283269) (lf 117110136283269)) (node (lf 1414164371814563866) (lf 15435874358) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 12765570287405265141786) (lf 1071967769371164680) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3244303) (lf 1044936279357980704) (lf 3244303) (lf 3244303))) (node (node (lf 53330676293661) (lf 17046757502) (lf 53330676293661) (lf 53330676293661)) (node (lf 7121298999747529801888) (lf 1117004865827602504) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 6913040483) (lf 7453277316283856453644) (lf 6913040483) (lf 6913040483)) (node (lf 3162431) (lf 8191264189316566958122) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1409359877) (lf 3359103) (lf 1409359877) (lf 1409359877)) (node (lf 10994520702001000833034) (lf 7084387488397454164012) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 13893214411) (lf 675616911396012040) (lf 13893214411) (lf 13893214411)) (node (lf 1648378493358686254) (lf 8560145015501272629268) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1433739) (lf 954862082686615563) (lf 1433739) (lf 1433739)) (node (lf 864788446912544912) (lf 136351522422836) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728595) (lf 792723697592205320) (lf 1728595) (lf 1728595)) (node (lf 69826438225983) (lf 7674737329858134196246) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2214780949) (lf 112159514869836) (lf 2214780949) (lf 2214780949)) (node (lf 12953559227) (lf 918836583665827898) (lf 12953559227) (lf 12953559227)) (node (lf 15101305037) (lf 7453151215494289850380) (lf 15101305037) (lf 15101305037)) (node (lf 3277083) (lf 8560199065293870940192) (lf 3277083) (lf 3277083))) (node (node (lf 6644097059) (lf 12080021532) (lf 6644097059) (lf 6644097059)) (node (lf 14161584323) (lf 981896874993303628) (lf 14161584323) (lf 14161584323)) (node (lf 6778560549) (lf 7010438369321756573716) (lf 6778560549) (lf 6778560549)) (node (lf 3260743) (lf 999903583229689918) (lf 3260743) (lf 3260743)))) (node (node (node (lf 73735) (lf 3624108043) (lf 73735) (lf 73735)) (node (lf 3020201997) (lf 1144008871808401452) (lf 3020201997) (lf 3020201997)) (node (lf 121510062301387) (lf 765693303332175880) (lf 121510062301387) (lf 121510062301387)) (node (lf 1666396739890462770) (lf 7010456384819777716246) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5436219409) (lf 4832280587) (lf 5436219409) (lf 5436219409)) (node (lf 169328347856916) (lf 981890277923356726) (lf 169328347856916) (lf 169328347856916)) (node (lf 14832804051) (lf 999892582073188360) (lf 14832804051) (lf 14832804051)) (node (lf 17249067257) (lf 7010483408616565243930) (lf 17249067257) (lf 17249067257))) (node (node (lf 120409073868947) (lf 123154362794070) (lf 120409073868947) (lf 120409073868947)) (node (lf 96114251522628260181950494) (lf 125356808634426) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 105785658228184424395685918) (lf 6125012663782550487052) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3260709) (lf 909828290805055524) (lf 3260709) (lf 3260709))) (node (node (lf 10773348927598900822020) (lf 1144016568389681180) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125908377247941) (lf 126458065109076) (lf 125908377247941) (lf 125908377247941)) (node (lf 65427854647335) (lf 7453178241490100633620) (lf 65427854647335) (lf 65427854647335)) (node (lf 3424597) (lf 8560172060188781084734) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1155211) (lf 123151744991243) (lf 1155211) (lf 1155211)) (node (lf 3288719403) (lf 864790088797044788) (lf 3288719403) (lf 3288719403)) (node (lf 6376005711) (lf 792716001010696200) (lf 6376005711) (lf 6376005711)) (node (lf 2023543) (lf 8560009908611962896406) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 139647037456438) (lf 10403094675) (lf 10403094675)) (node (lf 9002857885867424645268) (lf 1117009263874179126) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12618104422856248672278) (lf 936853181466918920) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3514795) (lf 7453340374375221149722) (lf 3514795) (lf 3514795))) (node (node (lf 2214846491) (lf 15033171979) (lf 2214846491) (lf 2214846491)) (node (lf 106115691421881) (lf 8412697187890150195264) (lf 106115691421881) (lf 106115691421881)) (node (lf 193520556703776) (lf 7305631306099873546252) (lf 193520556703776) (lf 193520556703776)) (node (lf 3375413) (lf 7453367402570055188518) (lf 3375413) (lf 3375413))) (node (node (lf 8412526040113556504708) (lf 981901273039798300) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630687883331) (lf 139652607492186) (lf 56630687883331) (lf 56630687883331)) (node (lf 9076870068535266394278) (lf 6125057704176870785044) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342687) (lf 8560289157077627813956) (lf 3342687) (lf 3342687)))))) (node (node (node (node (node (lf 286725) (lf 3375461) (lf 8781695123058330501190) (lf 286725)) (node (lf 10847144912193109417990) (lf 125351037157404) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 127007486173379) (lf 126459138850916) (lf 127007486173379) (lf 127007486173379)) (node (lf 1908841) (lf 7674584206371291693076) (lf 1908841) (lf 1908841))) (node (node (lf 24740957921293) (lf 1105948) (lf 24740957921293) (lf 24740957921293)) (node (lf 4228243499) (lf 1144013269854765108) (lf 4228243499) (lf 4228243499)) (node (lf 6375989319) (lf 909809593067159560) (lf 6375989319) (lf 6375989319)) (node (lf 8523800679) (lf 7453223278585886048278) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161207443) (lf 1008908580441292858) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578646) (lf 136347495612470) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1835220) (lf 936856480001851400) (lf 1835220) (lf 1835220)) (node (lf 3227913) (lf 7453223284083444187168) (lf 3227913) (lf 3227913))) (node (node (lf 4228112411) (lf 15301640203) (lf 4228112411) (lf 4228112411)) (node (lf 141300197744825) (lf 9371954901322555981888) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101321377) (lf 7674584201973245181964) (lf 15101321377) (lf 15101321377)) (node (lf 3522869) (lf 828759099868315690) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 101166882275492) (lf 7527082324569524437036) (lf 101166882275492) (lf 101166882275492)) (node (lf 12101532530700077023300) (lf 134702523645972) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15973761226) (lf 882806691967041556) (lf 15973761226) (lf 15973761226))) (node (node (lf 139271) (lf 11543085067) (lf 139271) (lf 139271)) (node (lf 35737416605713) (lf 116560312827956) (lf 35737416605713) (lf 35737416605713)) (node (lf 12396576851988690042896) (lf 747685501624123400) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16712130745) (lf 1071957876451164182) (lf 16712130745) (lf 16712130745))) (node (node (lf 116560313360516) (lf 9060401224) (lf 116560313360516) (lf 116560313360516)) (node (lf 105016045559963) (lf 1144050653250650166) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610245001371) (lf 5534689831825006821388) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211543) (lf 7305793446681575456800) (lf 3211543) (lf 3211543))) (node (node (lf 123708011454609) (lf 864785690750451740) (lf 123708011454609) (lf 123708011454609)) (node (lf 9445602263833815416992) (lf 14630469704) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1892579) (lf 7453340366678639755276) (lf 1892579) (lf 1892579)) (node (lf 3350935) (lf 909828291610361904) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3539327) (lf 4630618117) (lf 4630618117)) (node (lf 11745452195) (lf 9371783753541599313964) (lf 11745452195) (lf 11745452195)) (node (lf 14698504387) (lf 765688905285599240) (lf 14698504387) (lf 14698504387)) (node (lf 16040911023) (lf 7674737328758622568468) (lf 16040911023) (lf 16040911023))) (node (node (lf 927837190414745734) (lf 981883684142137396) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 3557187603) (lf 954865381221548086) (lf 3557187603) (lf 3557187603)) (node (lf 14698586323) (lf 999889283538255880) (lf 14698586323) (lf 14698586323)) (node (lf 141304358953183) (lf 8191264178321450680342) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 153933775552520) (lf 1117004865827602443) (lf 153933775552520) (lf 153933775552520)) (node (lf 12685058221) (lf 9150503897146556252218) (lf 12685058221) (lf 12685058221)) (node (lf 53332690034767) (lf 5682272791614206427148) (lf 53332690034767) (lf 53332690034767)) (node (lf 3440925) (lf 7453232293481722200100) (lf 3440925) (lf 3440925))) (node (node (lf 11476983971) (lf 4832280604) (lf 11476983971) (lf 11476983971)) (node (lf 14161633475) (lf 125358016593996) (lf 14161633475) (lf 14161633475)) (node (lf 1099005867797004484) (lf 8191029990041315360788) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3195211) (lf 999907981276201030) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1368199) (lf 9328721948) (lf 1368199) (lf 1368199)) (node (lf 95119232770189) (lf 1116987273641639980) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301325) (lf 891794094777597960) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023651) (lf 6051252714582900473878) (lf 2023651) (lf 2023651))) (node (node (lf 14027071633) (lf 119852807667723) (lf 14027071633) (lf 14027071633)) (node (lf 103915996995749) (lf 1116998268757737526) (lf 103915996995749) (lf 103915996995749)) (node (lf 14832803989) (lf 104465953177608) (lf 14832803989) (lf 14832803989)) (node (lf 17248821441) (lf 6272631660065350516762) (lf 17248821441) (lf 17248821441))) (node (node (lf 981886983751221386) (lf 1106006) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105565935583406) (lf 139650460008506) (lf 105565935583406) (lf 105565935583406)) (node (lf 140202699612367) (lf 7231817308207136849932) (lf 140202699612367) (lf 140202699612367)) (node (lf 3309863) (lf 7453250308979743342630) (lf 3309863) (lf 3309863))) (node (node (lf 99517413499043) (lf 1035933474257109020) (lf 99517413499043) (lf 99517413499043)) (node (lf 954875284410613892) (lf 15033172054) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407277777063) (lf 6125039689778361270292) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408215) (lf 8191264200311683235902) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 286731) (lf 3309929) (lf 286731) (lf 286731)) (node (lf 15503581351) (lf 1035947767908483100) (lf 15503581351) (lf 15503581351)) (node (lf 126457663250566) (lf 139653412798566) (lf 126457663250566) (lf 126457663250566)) (node (lf 66527500738633) (lf 828753600833699860) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 80999653353768227677749252) (lf 136347495137291) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449600047) (lf 9371783757939645825076) (lf 7449600047) (lf 7449600047)) (node (lf 14027448519) (lf 1071939182068416520) (lf 14027448519) (lf 14027448519)) (node (lf 7986798647) (lf 6494019608349008805910) (lf 7986798647) (lf 7986798647))) (node (node (lf 1220629) (lf 1116994971498381370) (lf 1220629) (lf 1220629)) (node (lf 16711622837) (lf 14630469686) (lf 16711622837) (lf 16711622837)) (node (lf 16644833492) (lf 936857579513495560) (lf 16644833492) (lf 16644833492)) (node (lf 3178765) (lf 7453277327278972731424) (lf 3178765) (lf 3178765))) (node (node (lf 6375858207) (lf 15435874311) (lf 6375858207) (lf 6375858207)) (node (lf 106115557171377) (lf 9371981922920320254016) (lf 106115557171377) (lf 106115557171377)) (node (lf 123709890896033) (lf 7453232280287582666764) (lf 123709890896033) (lf 123709890896033)) (node (lf 3473719) (lf 882806693443436586) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 127555698294950) (lf 837764092583657516) (lf 127555698294950) (lf 127555698294950)) (node (lf 1663051) (lf 134702523793446) (lf 1663051) (lf 1663051)) (node (lf 130857051963562) (lf 999900282278887444) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 647199) (lf 98965375074356) (lf 647199) (lf 647199)) (node (lf 1369129474381430800) (lf 12080300084) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 123709085556881) (lf 882793492458504200) (lf 123709085556881) (lf 123709085556881)) (node (lf 9445854497302812360888) (lf 8191210135125922136086) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3691241495) (lf 125353386082376) (lf 3691241495) (lf 3691241495)) (node (lf 105015911211163) (lf 8043645209526441345082) (lf 105015911211163) (lf 105015911211163)) (node (lf 999920078253801626) (lf 6124985642184786214924) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326231) (lf 8560172043696106668064) (lf 3326231) (lf 3326231))) (node (node (lf 123158188531856) (lf 1008900880973791260) (lf 123158188531856) (lf 123158188531856)) (node (lf 5570601027) (lf 1117018059967332424) (lf 5570601027) (lf 5570601027)) (node (lf 1859747) (lf 5682272796012252938260) (lf 1859747) (lf 1859747)) (node (lf 3522881) (lf 7453376415266868084784) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074117765) (lf 126452897726475) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131685) (lf 8265006130714777223212) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436448843) (lf 891789696731021320) (lf 5436448843) (lf 5436448843)) (node (lf 1144045712428351662) (lf 8191291198819703324692) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 3288473613) (lf 1116991671687872523) (lf 3288473613) (lf 3288473613)) (node (lf 12148170915) (lf 1026922976333217846) (lf 12148170915) (lf 12148170915)) (node (lf 14698569875) (lf 891803990382395400) (lf 14698569875) (lf 14698569875)) (node (lf 140204310257855) (lf 8560226081394077073430) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 32437539397651) (lf 14228185172) (lf 32437539397651) (lf 32437539397651)) (node (lf 69823350956091) (lf 9371900854828492554298) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701855) (lf 6493929530858903093260) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211553) (lf 7453250307880231714852) (lf 3211553) (lf 3211553))) (node (node (lf 15235113123) (lf 442396) (lf 15235113123) (lf 15235113123)) (node (lf 46734412161093) (lf 139651667968076) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 6125012668180596998164) (lf 1892455) (lf 1892455)) (node (lf 3391821) (lf 999913478834339920) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4899086345) (lf 116557561364508) (lf 4899086345) (lf 4899086345)) (node (lf 103915460010125) (lf 123156845821996) (lf 103915460010125) (lf 103915460010125)) (node (lf 936861435992506508) (lf 1044916484389896200) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1859763) (lf 828750302432985110) (lf 1859763) (lf 1859763))) (node (node (lf 1543675923) (lf 125353654517814) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447573) (lf 139646433034294) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232641470535) (lf 114361557975048) (lf 52232641470535) (lf 52232641470535)) (node (lf 3195139) (lf 6494019610548032061466) (lf 3195139) (lf 3195139))) (node (node (lf 18143888187405) (lf 136348770959446) (lf 18143888187405) (lf 18143888187405)) (node (lf 139650796044462) (lf 1144019866924679232) (lf 139650796044462) (lf 139650796044462)) (node (lf 139653010940110) (lf 8191048000041778364428) (lf 139653010940110) (lf 139653010940110)) (node (lf 3244331) (lf 891813892429758502) (lf 3244331) (lf 3244331))) (node (node (lf 15369347237) (lf 5771952156) (lf 15369347237) (lf 15369347237)) (node (lf 1630279) (lf 1117019159478976598) (lf 1630279) (lf 1630279)) (node (lf 131407143526567) (lf 7010483405318030360596) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391835) (lf 7674737355146901635140) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548899) (lf 3309935) (lf 548899) (lf 548899)) (node (lf 15637733541) (lf 15033171996) (lf 15637733541) (lf 15637733541)) (node (lf 40136939708425) (lf 134701314785288) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257893) (lf 6494019607249497178132) (lf 15638257893) (lf 15638257893))) (node (node (lf 95117487743109) (lf 94567328563244) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040468655) (lf 105565196386356) (lf 16040468655) (lf 16040468655)) (node (lf 14966972619) (lf 101165404733448) (lf 14966972619) (lf 14966972619)) (node (lf 17114783975) (lf 7453277321781414592534) (lf 17114783975) (lf 17114783975))) (node (node (lf 46732801187861) (lf 12885426183) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638576050203) (lf 1144037459110920246) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297154224275482) (lf 936859778536783880) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326221) (lf 909828290536620064) (lf 3326221) (lf 3326221))) (node (node (lf 4362346525) (lf 1117019160485757030) (lf 4362346525) (lf 4362346525)) (node (lf 141300197695665) (lf 112155958018120) (lf 141300197695665) (lf 141300197695665)) (node (lf 141302345375905) (lf 7453250294686092181516) (lf 141302345375905) (lf 141302345375905)) (node (lf 3440955) (lf 7453367404769078444074) (lf 3440955) (lf 3440955)))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 32438747504683) (lf 11543167020) (lf 32438747504683) (lf 32438747504683)) (node (lf 12175256455500821782538) (lf 1103496271203270726) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1957999) (lf 7453340371076686266388) (lf 1957999) (lf 1957999))) (node (node (lf 1187975) (lf 918833285130780683) (lf 1187975) (lf 1187975)) (node (lf 11879686289) (lf 123157382692916) (lf 11879686289) (lf 11879686289)) (node (lf 1008921229322190992) (lf 999887084514967560) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 140753864720572) (lf 8191237156723686408214) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 10134634630) (lf 136348502523976) (lf 10134634630) (lf 10134634630)) (node (lf 855787295844155546) (lf 105565599039546) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14832853205) (lf 7010429357724455305228) (lf 14832853205) (lf 14832853205)) (node (lf 3162395) (lf 8560181050895361425440) (lf 3162395) (lf 3162395))) (node (node (lf 2885984291) (lf 864790088797028380) (lf 2885984291) (lf 2885984291)) (node (lf 97322144410151951708749891) (lf 1144050653250650184) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 7047258181) (lf 6272568606372032331796) (lf 7047258181) (lf 7047258181)) (node (lf 3162439) (lf 891817192172601406) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221798021) (lf 98959536390155) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 94563771940908) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436448781) (lf 720657306387382280) (lf 5436448781) (lf 5436448781)) (node (lf 811091) (lf 6051225692985136201750) (lf 811091) (lf 811091))) (node (node (lf 5435957257) (lf 105562176487478) (lf 5435957257) (lf 5435957257)) (node (lf 837768498751226002) (lf 105557948629046) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 186922681647124) (lf 792726996127137800) (lf 186922681647124) (lf 186922681647124)) (node (lf 1153061708849987774) (lf 6272613645666841002010) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 85232590831888008332066826) (lf 119855827861590) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 96111964126363120197550110) (lf 119859250413626) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 69825364418639) (lf 7674521151578461880332) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178789) (lf 8560081973902582349860) (lf 3178789) (lf 3178789))) (node (node (lf 55528894341157) (lf 1026922976333217820) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747289283) (lf 119860995244116) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029808365607) (lf 7010456383720266088468) (lf 61029808365607) (lf 61029808365607)) (node (lf 3342673) (lf 7305793463174249873470) (lf 3342673) (lf 3342673)))) (node (node (node (lf 221195) (lf 119852807454731) (lf 221195) (lf 221195)) (node (lf 846771849111306380) (lf 136350985551916) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1695823) (lf 738672804676943880) (lf 1695823) (lf 1695823)) (node (lf 2007269) (lf 7453205264187376533526) (lf 2007269) (lf 2007269))) (node (node (lf 3422740499) (lf 136348502523958) (lf 3422740499) (lf 3422740499)) (node (lf 9002857885867424759956) (lf 1144026463994478646) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232641372183) (lf 882809985133166600) (lf 52232641372183) (lf 52232641372183)) (node (lf 3318163) (lf 909828290133966874) (lf 3318163) (lf 3318163))) (node (node (lf 1279039888305635340) (lf 14630871130) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 175926223028256) (lf 12885606464) (lf 175926223028256) (lf 175926223028256)) (node (lf 193520556818512) (lf 828750301761896460) (lf 193520556818512) (lf 193520556818512)) (node (lf 3211569) (lf 1044936279760633894) (lf 3211569) (lf 3211569))) (node (node (lf 99517413499013) (lf 139646433034268) (lf 99517413499013) (lf 99517413499013)) (node (lf 56630151028807) (lf 8486529214475047567450) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407143297191) (lf 7674566191972782178324) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162463) (lf 8560199085085080240196) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 1204357) (lf 3391859) (lf 1204357) (lf 1204357)) (node (lf 12416589989) (lf 15435874332) (lf 12416589989) (lf 12416589989)) (node (lf 57729796874309) (lf 134704133701640) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040878283) (lf 7305703368091958116372) (lf 16040878283) (lf 16040878283))) (node (node (lf 918813498284261508) (lf 94567060389932) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12819226791) (lf 1116991671688036404) (lf 12819226791) (lf 12819226791)) (node (lf 16040845519) (lf 936833390257324040) (lf 16040845519) (lf 16040845519)) (node (lf 206716307161192) (lf 909828289865531414) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 98966046916740) (lf 1144019867797536832) (lf 98966046916740) (lf 98966046916740)) (node (lf 1414162721943142426) (lf 1117019159478976566) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610379350219) (lf 999913472794427400) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260687) (lf 1071957877122252832) (lf 3260687) (lf 3260687))) (node (node (lf 4362346513) (lf 17046683659) (lf 4362346513) (lf 4362346513)) (node (lf 9445602264933595545776) (lf 1144026463994478664) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15504023779) (lf 8560081960708442816524) (lf 15504023779) (lf 15504023779)) (node (lf 3211583) (lf 8560199070791429079082) (lf 3211583) (lf 3211583)))) (node (node (node (lf 2483101701) (lf 3383707) (lf 2483101701) (lf 2483101701)) (node (lf 10994520702000933650442) (lf 837764093523214380) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13758980291) (lf 693631310173929480) (lf 13758980291) (lf 13758980291)) (node (lf 1648386740299874350) (lf 7305793440084505690132) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1695883) (lf 954862086377865268) (lf 1695883) (lf 1695883)) (node (lf 1466419) (lf 139650057355316) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 101166075904008) (lf 5839167571) (lf 5839167571)) (node (lf 1720444884563640414) (lf 8191246163922941165590) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1543675913) (lf 981896878281670732) (lf 1543675913) (lf 1543675913)) (node (lf 12685107381) (lf 12482838586) (lf 12685107381) (lf 12685107381)) (node (lf 14832804045) (lf 7674512144379207122956) (lf 14832804045) (lf 14832804045)) (node (lf 3293467) (lf 8781559994178788212768) (lf 3293467) (lf 3293467))) (node (node (lf 11208532131) (lf 1116991671687872540) (lf 11208532131) (lf 11208532131)) (node (lf 15235326147) (lf 13690912844) (lf 15235326147) (lf 15235326147)) (node (lf 13134550210374361710628) (lf 7231799298206673846292) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3293511) (lf 891820490707484740) (lf 3293511) (lf 3293511)))) (node (node (node (lf 188423) (lf 9328574492) (lf 188423) (lf 188423)) (node (lf 97318390292645) (lf 112161729380396) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082829) (lf 792714901499052040) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023669) (lf 7231817313704694988822) (lf 2023669) (lf 2023669))) (node (node (lf 10805715085) (lf 116553870131211) (lf 10805715085) (lf 10805715085)) (node (lf 169328347742228) (lf 1008911876090232886) (lf 169328347742228) (lf 169328347742228)) (node (lf 14295916741) (lf 1044928579017981960) (lf 14295916741) (lf 14295916741)) (node (lf 17249067233) (lf 7231844337501482516506) (lf 17249067233) (lf 17249067233))) (node (node (lf 102264984453258) (lf 123151745466379) (lf 102264984453258) (lf 102264984453258)) (node (lf 106115691405487) (lf 9371972912422530613306) (lf 106115691405487) (lf 106115691405487)) (node (lf 105785658223678075989245982) (lf 6272586616372495335436) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3162407) (lf 7674728330355460833316) (lf 3162407) (lf 3162407))) (node (node (lf 10773348927599370608644) (lf 954868679756480540) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 117111747289221) (lf 136353669906516) (lf 117111747289221) (lf 117111747289221)) (node (lf 108203214755541699262988326) (lf 7674539170375017906196) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3473749) (lf 7674737351848366751806) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1269899) (lf 123154631229468) (lf 1269899) (lf 1269899)) (node (lf 3288719399) (lf 954862082686631988) (lf 3288719399) (lf 3288719399)) (node (lf 7449747535) (lf 101165136265224) (lf 7449747535) (lf 7449747535)) (node (lf 8523817079) (lf 8781370837496880168982) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013707411) (lf 139647305891894) (lf 12013707411) (lf 12013707411)) (node (lf 30239992635415) (lf 1144030862041055286) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104419007622332438) (lf 999903577189629960) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3547567) (lf 8191210137324945391642) (lf 3547567) (lf 3547567))) (node (node (lf 2214846487) (lf 1117015860944044043) (lf 2214846487) (lf 2214846487)) (node (lf 106115691421873) (lf 119859653066816) (lf 106115691421873) (lf 106115691421873)) (node (lf 15101321437) (lf 7453205258689818394636) (lf 15101321437) (lf 15101321437)) (node (lf 3391797) (lf 7674728331454972461094) (lf 3391797) (lf 3391797))) (node (node (lf 1368103) (lf 1026937269984591900) (lf 1368103) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 125359358771296) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8781695141208057757862) (lf 6272631656766815633428) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3408225) (lf 8191291226307494019142) (lf 3408225) (lf 3408225)))))))
set_option maxRecDepth 524288 in
private def p31020 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dc14583011d2e321c7488d5501aa0c5c0dc825121b608fa895cef71f7245e48958f70a2ff1fec3d2517d851601840c3913722fa4312895c28b00c2061c03b8f931d3e0c5c07a8767a18a056c8958766a2fb1d8c41387a0a2f714cc29786690d621b5a1d2c3a50a5e2b74589834f15960cec337862c874b1ad431683370cda14cc5658add069e2c4a1cec3a50d660e728bccf7122ef0c0474f47cd8f4e1f3239bc8370e6d1bd600c86f50ecd45d603f916ca1fb43f411f50bfa17e02ca8b9c257019e430a102c061040945c606e847d01651c7e38f80b2a2df03a424780c6a2db03a48b5c491018d2ef627b8bbc8def1bdc04949c393860d444ea4725902a1c9209cc069027145a603c90d4a2cf1edc38151658e721ee28b1c0b30f8e1c6a8b0c3b10871434686880b2a2bf0a14862515d81d245628adc7b90f8f20e43e3515981020a44063515780ba02cc38c88370e0601c4003913aa2a703940d547bb872a06a238ec0b30e321c7441b88270e061eec8a983fea2ab019c14980c6a2a3061c03b9150a2a70024038515181ea453e18090d4a29b00ec049514b81aa1204379514788f201741d89146a29301748a3c41b080145163e984a68e471c8c05951438d7a0d728a0c0b30e3220dc3818070a27f1c1c3ea46f3883a0174379513d8e3202ca85fd0bf055d44ee8638204a26744cc059481f9076207c32e51398b2612e2825c053209544de18b8356a26b0dcc15750d1a1a2081a899c71f0f4720543d147cb803202cc3e586eea2631fec3b9512f818a12e207dc0fb21fd1f063d387c0a25b1e94895c7fb0e7d1bde37b80b2a2531c6c059416580fe03b40b25127a2320dea892c4c30a8a145a891c34f06e91e5641d8794a24320543b8511f8fae1e9c38b511d8ee61fec38a511b80fa038413590f0a23320b43d646f58ff61bd285cc4c121711bf637e87e0a22f12ec2bd508f8cfe1a7a3f7c83b0fdd1e4e8478792905b20bc41651158e4202ca3f5c7eb100a21123edc83b0fb5444e16182dca1df06e487790c4a2230dd484bd0970f25443e85382daa21b1a242a686c2a2170b0c16d51098f0e1ec441a901aa20f1e1c3d888350d4144161648355063542ae06f90bc907b20fc41e90aaa207124c0635101893e15b287fc065026d43de16190f6a1fb02cc3e5876c8ed720dc3b550fb8372176c10450f9904e1d8a383c8270e0d435602f80b321aa04d287bc2db210a0c6a87ac83f0f2543ce853869ea1b71db486d82aaa15342a434f471190721c42860d0c1055543c6027809ca1cf01e403081b921ce43be11d90ed8ec2434e41c876ca1a3434c3b1475f80c2439a37bc719106e1c3a376c75f0ece1bb437b87030f7e4342875c71d01651bce05987190e3a1bb437987030f7643468688070a1d3209c3dd50e783720812872c3b109ee1012871c0e721c3164c0d850df8b0e15b286ec08f05521c4486dc8390eed4366041848d018d435e4138728a1ab1ca4869c8270e391dee37b877aa1a3002420050bd80fa42f2867c8150e79432e865875ea19b20dc3af473990721ce23dbc8370f6d1f2e41c871a8ecb1cf440a87ca82c701fc0b1472b8e5620543b250cb906e1c0a864c6f70ecd431e3b380b30dee1c82862c1b90405430e15490c1816642fe3ba88370e3142f6026809ca17702e41b75025a0461a720b3c07f02cd1e4633f90248dff1bfc3c85085a10a1e4a0e4c1c9039619ca85cc4d7216f1f8435086fd8dfa20ca380c701212542d633f90ab0e031c0441e50b3833215ea858c31b0cb6145a857c15102e942b63f082c30dfa1e1416e50ab8cfe1b0a854c2dd214f20ac3bfc83b0efd1bee41686fb0f5a0dd23f2c7e50e031c0441486a0a14b0a941ba50a3897e135a850c68d07f213ea84fc10f05b9427632d82dca13719fc3505099833a15ea84bc7010f5142562bd84bf10021f7426b50938d161b0a848c1a306ed423e38087a906ed42363d48789907e1e22845c7db10761ffa844c4c30a2d1e063c083770df61eb2843c83d210b20fc3be508385820b72840c5390d6d41fe09983069043208432e507d8e8e1f7641787dca0f71a4c36a47338dfa1cca3f6c83f0fd941e637d878d060d41de3ec9075907e1f92839c74720e320bc3c0506f8d2204cc27e506d8536092a835c53f07ba11aa834c539088211aa25dc82d105e2002258c4b1017612ea2e3c6770b8d419e36e86aea0cb1a2c1a88304a0c712fc26a5061803e00cc1f3426583820994125505f86c20cd282ec2eb01fe047a2cbc3c10b2d416e1a08338a0b31b8482bc3450d6d415605d81aa881301a420450538f7a414640a872aa09f0cfc16682f4838b02fc06180368387070c0e28672a09b01a424a8408a0970bc408f50498d5a143a823c49f018d411608084d0a08714f4238504185e2049a3fbc8370fed40fe29e8474a07b02dc0d745898b1240ee24884b8a073039415e50378d261a5c30e5035852e193a2cbc083092a11222c7c5970b1e1ada819c083077640ca205c0690772102a819c45b091a1122818c48f081140be0e3824aa05b198c815c53d0d6d40a62fb9014a04f19fc30086050c0e18dc812c69f0d82408e4149021907e20f280fc6830d4140760858160a0371a1435050198992132c01b501785920d3418c5015838e0a6410850138a8a40462618514a01f128c806c3f9084d) (ReplayFast.packedGroup 6 0x1f3e41d87ce8e8b20ec3a246f1904e1bc2406c82710191d6e413875a900b20dc89e46eb906e1baa3d8c83710211ebe3d887ae8f371ec43cd47878f621e1a3a5c7b10e951cd63d887349007201440147f3900a1fca3f0c8050fc11d2640287489013206c40447d190361f423e2c81b0f891be641f86f8876f20fc1db47a78f4e20623fec7a70ff91f5e3d387d68f6b1e9c3da47fb8ff6205a407c7fb101d1fe640a87f88ea720543a946ef90721bba3acc8390eb11976412865c8f67208c32e46f9903a19721dbc7b3076d006637c80188de31bc400c46ef8dde0062375c6eb00313d3e18b8187050e0d5a77ec06122bd1d8e0be87629ddb02048364e378cea419a6d3c05320b909960408264962701a4818458981ce1622224c0830891029603e80a4814301f405045c98cee172217cc67b05f10bee33d82fa9623019c814421180ce0842125c08104952b0e040902e813f01f404f409d80fa0272051c07d0145173633b85cc8b9719dc2e544ed8cf213b217bc67b05ed0bf633d82fc85eb19ec17a46af8cea1aba3cec07f2039058603f816082bf01fc0af440d80d21032207c069081d1dde33d904e8ee70f04826476d80ce40523b3c6df0d6d02ce059813b80ca04ea3b1c07701e205a40aa47298b5a00da09bc065026e007c394473d81be01f404e81a90e420d14138472981be01f404f809d035606a4373853d068a1adc330862c8e43037c03e809f013a06ac0d4826f0dce40aa38dc3990d6d1c6638c816b02d234f238ccd7f02da37d21fdc079062e08fc3b987fb0e2a0e94002808e855308ec3b688390eee1d9c15443a580f2061c18b879d02a902ce1fd80b31ef63eac77e8f9519f63aac030827f00ee06e406a8185028204fc7908e3701be0e922aac5c507d10e9685e867d049a3f9c11d876d10721c6c3bb917105521ca47f2423d80ee2b0a059c3fb01663dac7b38cd11dda3a3403c8317030e03d41d2815b0aaa01e414080df047a1c6433e8f848e331db441c879f0e362c4211ec07900fa08fc11e81b7049a43c47a343a5862e01e414083a48aab050478545518aa2435409a85550e5a45fc1ae45518aa61544899835c874b1cf440a8771047a050409f824d1e1642ac70940b387f6018414583a522f20c047308e97190e3a4403b818701aa0c5c0dc823f0ede1db43b9882710721fec3ad871b0eee1e7c39f80b308ee1c6428887211d8e1d8c89a8e768ec7061c06f87630ecf0dc40d4476385160d6435c90de8e430354059847722e21554762835901c60dcc89c8e768e3301dc0ad80ed000a03c46e1804d023e0b641788e87049e07621d2c28b00c20e9464e8ef31cc201e40dc8141218a3b8c3b1813f104e37743b790ab049a08ea1d2c28b00c201dc38c807d1f163a4466d8c310282035478680df1f2604fc70d804d013e19f41d28721035a16342c985950d6e11ac17784e9024d19f62c381aa874b19f40d683a50dbe151e36b86670c590fee6d3876707f6151c7b58f6719a23bb46c7828100f20c5c06a81870076094411e876d0ee620e43fd871b0eee1e7c38a808f02d63c2c5888f8516260dc48c34b1385020ab2588c0d500ba0a0405991710aaa3e0c1ac872986e2438a2a3c301230239821fdcda71622369c3b38077030e0fec7b58f6719a23a346c78281062e017407a8251047a1dbc3b6882710721ca43cf8135226e0d740a0855306e23c2c8c38f8487f7061c03b80610516151c6728f8b1d2e367418b81b901ea032c01d823f0ede1db441388390de21d8c38d8019041202cc1d483fb0b9e11dc3d2cfaf082301a420845478516018403b85470e330c5c0dc823f0ede209c3b190c48a8f0a2c0c380770a223a4466d8d970282035478687210f4a061c145813f1c363e4c0a08f0d0076018403b8f9d0a8e06b42ca85930dae3e6c349917106261c6416c82f1106e3d3c3ab81b504ae076247ec0e70971151e06a90ed030e0a2c0a08f0d00c201dc2a388fd0b263e6c8b8847d0e324544868883709ee173c3818f9900e2108420683b91f2d1c86145818700ee14441b887211f3a1e962c38b130ad11e8686b87a08e4303d41458061030e01dc876835b0f421e9441387fb0e521c8409a8551016543b614585550aa645422a3c28b21da45442aa8547162d43b62a98545162d369e7bd8fab1dfa3e5467d8da704fe01dc0dc80d504a2436c11d4767a30a1d9c588ceed1dea35ac7798061051601d412890ee8ecf46148958077030e460c0c3807705161d9c7c58e97062e06e407a8ac382b61e76890823e8ecf0a2c0c3876706e22b0c06a917d21da0504786813f0cfa2c4435c835b0f3a20dc3ba82ae9f431ab42864b1380c211dc24d849f21a23e642ed8fa09623161c35dd0550add19f61c883371c360e647ce912d15960c2c1888a811622444c3c387b1106a1aec58986d70cfa1a8235dc6bb0d4144b6299852f099e131c2c68123061a1422561c18700ee336c6438317226e03d4896815a8ecf45ec3b38ac322fa43b40a091889587336c628831704a22b0c5188341066d1d9e1b990ed01ea1d9c8c4cf0d230f161c0d64767851601840c38077062e1d9a876c28b00c201dc7488d55062e431412890ed047945ee1d2917b161d46168c28eed060239828c2c077030e46048c1cf6b1ece3a346c78281062e03d4128815b047a4486890873ca303)) (q (ReplayFast.packedGroup 6 0x282672c27f0ba618f240ac2a3208d1e962d0862c8e7b169c30042a9812a3bdc154809519da050c0a08e2b01f63a7a1d4c3b90167126c20440a18da2447204ac0b3014202547b583a91e1e1cf4672446d84a6363a1d4cf8b1dea01dc6ce838519ca032c01d846d1c4203ec74b818501ea06e41428061035a06a42c98587017202ec7d88fb3229211f438190eb107201c437885cf07e60ea43d2446d827e04ec74b4095814211b46cb809501b23bcc0dc827f1ad609448334095812a20547f24da785860c6240ac27f0372369c01d88149b4f050c69e80fb0282355204accdb1c36369c70d80390372036413f813d18a231a4128816b1b1e011c11d8cc51a0a44c417884e90e2a049404a803308960f9a70dc1b904fe20546284da798a2321c02180fb18d1205606c816b04a220526cbc46d0142365c7798d6b037244b26cbc46d04fe018405080b30552365c78680cf19b6369c1c28077030a04fc70d90e31b2e00ec1c28f9b1cc2201438180710842109420d8f971f3e3e6402a83b909d2412482183e69cc33e740d64da782763a42236c46d1ecd028605980a119ca40c439e8f0e98630b6c3bf87ab06e91cf60a181411c4203ec74b40a1816602846188cdb1b4e386c07d8e910e7a05047864da7a062050c786426f84de1ada233c0e308ce027a050c0a101c6453473080a101c6453406c846d1b4e454402680e31eb90e1e1c386b68143028406f91611cc2028406f916108da369c06481b922a203ec0a090c51d0e43b41268f82a2e30ee41f3516f806a0fa28b0c2a91dc502868a680a11cc3398464e40a1a29a11b40598da70142007c02690ff028605046e140a181b206e4050915101f6050486282231d0d43c6356850a9d9300241ff40a1a2a203ec05081411d91028607d817d01b206e4030827d00f201f40a08ec5084a436c12680a10896451423b847b08fe3aec8788ecaa2bf19d435b51518286050409d8dc2a29b02cc15491351dc5452e27b8134a28b20148a2511d8546193a868c03103f936b62c184b89b4f0aa423680b31b5a369c05c80e31a2e013406c817d0372018413e807921a24454898823b049a093c7c18cc4a1a311f423f8d191a3a1b441b7836d067a0ce416682d5023d369e059846d055236b406c8c1d21a2369c66250fb88ee11ec23f8d0d1a3a43c60348f84a097160c2b48409078614c26d6cc69027a43ea390d0f106cd0aa623681b92096035439082a9223a35fa154c721209611b405982a90172039c06a81b91b5a44746d24dada29603540dc827d070a03ec88e81b900c236ac6aa81851e8e01e411f90d3225211f48c38daca29706e48a58d3d027e04ec6aa514b81aa44728a4c1b90ed6448611f8f47862a0d9a154c46d0372412c05982a90e4244d46d242a981aa09f403c825105511c8682580d508da1c847a38df51e2e43b4126824f1f063c1a7bec24d01393d760dc827d013a09348334f47827e04ec73b415582aa448411f4da785e2013c7be809f1b4e049c13783390a7e3d1c35b4c339e7211fc23e8f3f0da23cea390d04b08da02cc81880d5186643443908f5ca27b070c0fe513b8e0e01c289bc49d081544d61c281a8a267165435b512b8df21df2825c46d209644aa896c251019e436a895d12b019e3142895c1b918a2447612890daa09732cc059904b01ba345c67680df070a4382878c2a30da5412e06f80b308da4344662804f21da09340508ced0896412c60e80df070a06c42c78d1721e243ee09d8c86a1e315cc030827d00f206142c38d1908fa43be40287d3095143b60dc90daa1cf123c20850e5818a0d9a86fc2a321bb127406350db84fa419a868c1b9218b09f41279066a097013c06f826f0139410636882a306d93e1615180c69d1b17141f5446d88da3c2c6688e138286384c07d81411d193e0e1788f7c9f03038c23280a09efb0134093811f013a029401880e320d607f27a3c38706261b741b44d8f808a06dc40ac08f223a08ea236c0b3208211b47098cd1027e04ec746446d9ee2363c8628f47070a03ec74681a90176039c7c18cd11b1e412c40a81ad006614ec27485871efa11b42048f85084211547c084f7172d4316067825120db09f40db9067a1b608ea82ec7af06ed413e1df83bd0ce541068208f70a09b0a8c364836ca08302cc818c38501be06a2817c7890ef940a63ad876ea03b05b47ca501584fe20fe067804504ae20fa7f3cf0d1fcb050c70d814101f63a427d7c0e301391c8602787209f3b161c2c98f9d08fa3e6a39ec04d0e791e7e11f90d30f3d3eae7718e61828605046ee80fb1cc13e5607883a49ef743e41014551831e15421fdc28707f520fe03a90dc907701d48b946f780ea1bda41cc061227520de03090d0905f01ec8a546ed80c61bb21d2c2870749209e03d9160904b0a2c8a8482380c643ea410c48321c92076034916e903711ec8a4481980ea453240bc28521cd2056029904080e30174038415580ee0552101c0610405024e03a8092847701e411d415780ee055a0adc07702b510060318400811f01d4047443580f610d21ffc06307fd101603184048807018c201415980ee0562104c0610411081e0308206826b017c09a443380f610ca21bc07b086d024603a8090812b01d404a423f80f208fa21cc07b0871204641788208fd320bc3f447c3905e1f0a3c6c82f0f19) (ReplayFast.packedGroup 6 0x39763ed854d1c571ffc2bb4e1b8b4a00da709c1eb05f536b66d682dc9beb16942d180369b5b19543504dab898e14aa6d2c6690a5535fe33b86b69aab0d0435b4d1da2320dda67dc82d203533b608b817899a307cc17a4cc5a1ea1d0a628c2450c5130e62d085c8986709141994c1d85860c7a4f1c2b5073d205e0ce81768f7720b435047a38982146a3cfc29b065e0dba3b8c0610f7e43a486490eb001e08123b7c5390a611c561dc84088deb014404f45ed8dea06142f646f58dea39740c68efe8deb062c0c3818f1cc917b60c481871d5d16ee1d8841d0b1f10048b380708a4b039c8b5446d80be13dc41090530269119e0b7808e874b169c313435785020dcc88a917f06ad0d6603f85650ac6031c136c02502c109ae292879c8343174431e415981fa057a0aac15f02c6042c2954095849e41b2035c09500d6336c7f390c51f2504de37a820480d7025466881590192055406980d700d6032c09b8f391afe3c5c14281b9034201341428225043e3cf4783809d013e09342328e870b763ca20d0cee31c2637d40d08f2121fe3e2c00f810520b602720d0c0f1062e0e9411f81110ede446c3ad8f0703b2093404e801f21fd04de09b90ed1dee43b40d08da51c5642ac026826d04d606b473086790b1d06868768ef31f72347487041379b563f3461c8395026e3b1409f8e4d215609b40d681958b1a44ca0aacc9d06b20564668809508da055467680c9196603340cf819503423144814804d08ce30747ca8cfb0706278c04e859121f5055614281b902a911b60ac846d01b6345a236ccb306b3056404a835919d90fee24e83c886b303243dd415988da1e7c7d5879f08da334404a8f9902b20d641fd80fb1ed60a5407482850bda050474f8ec7070645247b3870f08ee121c75d881d057a12d403e824d089620646aa45ed9ed60a540748285037201e478b8383044a3d9c70d8477103a00bc208881705790fee07d8491052a3dac2f681411d3e160c1c18f6707f61b4476584890e2a3aea2f6c5ed0b0612442b786d11e7e12247988715a096139c2834359812a3344236879f02b23e643b880fb1e1e03a414281b900c20d6418b9067047e11dc89887150f460504763848b090e3b2c75d8297103a01f425a8d55089600ec0b580908f470c5c14281b900c201e473b8f0b1e751dc63cf809519a211b40ac80e90e5312446d645518b5e1ca21fdc58304ab12442b7415982b23e6412a80fb052a3dac2a881411d3e33141fd4551852a3d742a842559f3203ec0ac8295050a06e47b582550bda05041fd8e9e8bdb0a542a8cf1707f70e0c7b34255852a09540a08e9f1f360e0c368836c84ab11dc7b582951cee30cc07a8f1707060dac2b88315219505660ac8f98847b17b42f9867282b303ec78782850372018403c8359062e419c0ac8cc501ea0504180823d0aa23cea0acc1b906b23c3c030906708ee05641b887710282065c7628f9b08f60a5c75d83fb01c209546aa43fb80d2031c03e83fb1aa91dc60dc8285062e08fc3b887a308ee39dc07a8301047a0d7428886b90ae10d6679081411d55056614281b900c20c5c833823f08ee1dc486787a31e9e0d6418086b91cee15c42b785110afe056c0ac853101da05ac2638121009a3552865c51104793e6609d8e129ebb3ce423e8f3a9c27384c73b81431b85384e09f81411be91e7e04a879f1eba3eca1fdcf9907f51e7e04a8cd11c26039477980e50f3e06a27cdcec508fe3b2a3cfc28503720e543cf8fb89c570e4c1ca80e521560134135809f1cc214fc33c839a9a3b06e468e8e2a9c27039477990c503723ee471590c51f7203940d48d1d83720a1418b823f0ee21e8c0c3837106ae04dc8bb4cc59d8a11f4763446d99a20a140dc80951c263274659815519da3274662828508da05f48658cfb1f360a541c184671ece307423b91211a3a122c2448d1920963432890c29501d2388415e86c921f709b435b4cc599da345c8658cfb050a33140708f9a998b0a140be8cc51f373e6c6284cc587060a140dc806100f201f487d9129222a434c864823b049a08947ce82051a36174c68e446d809a014c628846d1989432e7ca902981f6321a7cac1b9050a0c5c11f87710f4603d418083a5032e3d3a0aaccb302fa31a4814813d02aa3e5270dcf3d1e623cec2ea81891c3511b60b5846c9e1b0a5415e4f0b81ea0c042a8823c8f3f0c5c3cf8f0c9c2702548628cec99a333448658e131e1543f61e283c30ce5432e8658f70a1db0e5487150cb812a43161ca8fb2a0cf01e4143831721f9411e8658204902f09342e78816a063413c1f3439b87360e4c35b4f9599f63e54634502998d205a4659501d898214527f2c08f0c6a02427d9c0e503513ec633386ae96270ee45894fa781c242f27cfc38f0d6d38ae7158da49f3b0a5c15e4e2ba03a38aa0aacc8719da03ec7c58c69062a03c40aa4f9b82d611b410f8cc49f33093415e4f978b42171a7c5c2951f070e0c1b34f6b82fa061473b4f67850a06e403c8061222a44c48904f5d872a3bda12ac25507f53c3e0c3817d1e413c361b883951e9e03ec8bc4ef58a7e1ada779c38903513a5e14a916c9d0f06dc11d902903b53986090812701fe0bd2710c64f0553169c3164095812a0aa47d34e1b890e20e26cec7a70ed1365e0198408855302541548f929b1f413c1f540a1893e))) (q (q (ReplayFast.packedGroup 6 0x228c42689750a9606647358d491cee39d411b8239010e022c1d887ca92df04cc751491f82a23bea46ac0bd005a18641084895923e250c44a88d5128702fc05a808300fa465248fc539112a14e446a48b1810602043d2807d005e007445847b38f661f8426a48d58c6a250a44bc91f112d226e04180810f49225e44b88d5113a0b24342889a91d337b46ea816b1a69229629a8d749137020c04086a11056229444d88e9103e23fe2cd862c91d3020c03f84bd09821dbc45148d5912e14cc8c891a3114601fc42981511cb604cc45048c78356066476d48bf905622b63bf9112912b229444d4533862222b4299890b1dae225c185889505921c6c42948b187d611ca452c08301022292457d10705b9229631887a51149218647f8def062e37a242fc1ef04e52166160811105b914ce18888ad0a66235418588b10582218438dc11122120b72299c30b232202d4015801d023e14cc1ca8385072206ac42c885f115e466445f86790a761c6a457c02b003a047c03e8151062e231c69b82511c39217e05a81ab07220e141ca802b003a047c040807f10be22bc0888c251ba2054447485350e35217e015801d023e01f4040807f10be05446c888c71a62095c4b748c7917e468c08888c692df25bc70c8dff06020854705485f9abe39647778ef10602095c77582151dcd216603e808100fe217c42c82c91b02358418f8d5f1dde1e5c12b9071221535861268083003a02040168d61234e3ba26c0c083010221d40998e91062e3602748c0b50356020c040807f1d2219f42c6852f1d26144c43c4d818f4a2164126807d003a020401681fd1106075c6c08f4a8a67020c040919d061614ca76ccde502d634b2299c02b003a047c47f9191017a020c03e808100fe3b6418b8151120a18ac316836f0da219b429989769db300ac00e811f11fe01f403f91991db2351c09e8d589db30944129816f1db2087c769519980fa01fc694825104a6374c10f8dcc9ea70d543c84d659a8e35741808d649bd301f403f91991bdd364603e80811b2205b470b4d6180fa01fc129824f1ac136066c082511ea535d6041807f0ac614ba47fc08111fe35d40b5816d1bd135d647f807d010234c40b48d749287020c0408633128546be26084d6a347020c03f8537234525be4b791a1070a36f245fd1af0226044445f51af90b2045443751a19b5e349c0b58db092df36dc18b8dae92ab1a4483f48ad921e23ec456889102a225e48d7853712aa4684164811705ba1e143f090a312dd46be48788ad112205444bc88fb010601fc297853112de150c25e84c712aa41de3488133022613f483b84d6a35b135c8d5c2dd23531e1c3f148ad915a2242774c07d010201fc6ad8ee704a23ba28d3c7a503f9469603e808104e9468e2638530a33f01f40408276915b22b48cf807d00560074040807f0616047c46881111a5237341298dd0a33f01f4015801d010201fc10f830b023e23440888d291ba609446e848ad915a01f4040919f115a0d1403e8081043e09d28ccd199060236bc72a816f1a8d468618588d0a33f0ad413945e18bc219ca83cc34720f1466603e807f1daa373c0b78d5c9daf0d1403e80812331247e04180810f4a18cc4c448ff80fa020403f8d5f1dae05bc6e848d9923e23fc1a788d8923f0d341aa891e8b7712042dd519d8f4a18cc44148ef91de225a4a1c7a51285466615a8274a0f307ac13b4def80fa01fc6ebc9051bad35e63429198920b24146f7816d1af13b7683c88429baf375c76e5197a32e0c1a8cdc07d00fe3b6c6b1816f1ba9466618386a1232f1bfc41a4ecb8cf63b2a477c083010218cc4775195897211c2477c7a511dd464e31b862aa32300ac87f518f9022210a7b5c3451ed5463635a83a69baf375c0b78d64920b05a40b58d368caf152448246518ca2195c27d518b8efe097416f5189839a073c339518580f209f488a515b89020ec4202915b0871460e2c3856e896f03a425b46eb80c206d43755181890a0ec42ed8404a2fb01ec2418804a2f70a2c0c790eaa2f3033c06c8c40a2ef06d40ec5173865e057a8b6d0330a5a13942c5850ea2d7039406351679c5a10847135161893a103a8a8c29104be45360e0824aa2930a541c4836687fb03d40c2805f225243ac86a86ef21f20ff4104513f8c1e2ec2896c60d0c122eb241ec83d105125063b6822a925f015c6c74921a0da031c03f833887a70f4c49083d112810f4e1e983cf125d4486228844d1a7143ee68e901aa1c3039c06f8d3e9d873b0476185d31d15432e37186b6a18b44fc253506d81020a6c06350678212059a825c057006d40a636f86d284770ae41a2809904e906de13e81b7049e08ea7f3c4890ba210027dcc10321fd3eae24d840e87db12541f64f9b865e3e6614d83669f2b0cbc7764f93a0e21eb2380c3550e013e2e2bd8845900621127b5c2b5074d3d760f582f4824f14ec35b4123824e007c0914f3f897e05e483e84d69e771d143ff4f3985360db2794c29d04c90fb61e0841087cb0f9401183ec9e4301442308f1787760f9a787c66f0b953c2e2a4857a9e0f0b3419c451d8aa6147277fc4c709d93bde0fc82fa9de70b041a883069dc719b42e485c700ae0ef41f34ecb86861ada763c34305ed3b161ee85ca9d771e5c83891129d57091482d4e9f8a8614b2743c5a10c4d399629c84410a55) (ReplayFast.packedGroup 6 0x1bb66c888d710c602dc0d883d31cb6035c061806900ce019473d8e7d1cea39a42b7847b0baa1bb42c78e1d0409163e00b80070b1d3876146828b1cfe1b447384d9191ae218c05b81b100ca364472d8c749b23235c8238863016e06c4061806900ce387465b8cb9194e32c46c8856f0baa397c4784e1d91ae218c72d48d790c602dc0d883d31e5239dc70e91430266235a8a1c06900ca323420c8c849e5301a4032842508363b040a08f369cef01a465c8419196138de3498e36930b364c674494f80d2253c20d84211c7d253e0348c6708263192479c0651e51218e73b86ad07a6253c47988630836108403480651d3a3efc09f84e91c51218e73b86ad11b6249c099892d016e01940d58863033239ba479ce7712ce23cc09986ad00ca31fa4a7ce77228600a400d861b07d61ab4499894f130a0f44674514387a639dc30d86ad0052006c1f59143126504ae097812b0f95450e0349077883610847df4e778dca41dc18883d30d5e364473b910988361064691507791b6411c03288950622364475150478266249a618c2c11861364606186930add0f4e06183d30ade3642794cefb1e5231840328f4b827a31fa794c0651df632aa78bc0250036048277dcefb0282050c6dd4efb9bda04fc7374eef84121cac09a4e91991204f46354de9827e3a826c8c0b71b223b5c7488d911dde1aac35686751bd23ba4778c4e70d6d3bbe356802500363b9c6f48ee91da30bbc08f4de99bd20c447684de980d205047a28f35083a37a2775c1411e353b9e05b81aa9d233644012801b0d5a3b9c74881211dd13a46188802500363b447488df89da301a40328ed11d7e39ec20e8e5a9bf304fc0a08df89dd30194749cc8b1d2632da773c0b71daf0c440d84e93827a31b2748c30f024939de0348fc69c330d44849895d86ea24663d7884687a739dc70c83d30d261ab444a88d71232068c06180b700ca257409984b9191124661e986930d5a225448c48d791d6068c46b4e779c3202dc34983d30d5a22540d880c31cd712e465a4e638efe0b7272fc6430c05396e49681a3122539660a081431b89386605b869307a61ab444a80c30972386270ec95d0346245270cc0b70362019470e8e19125a244c46d8927034604cc73c4e1d80ca3b3c0a08f429c3302dc0d8806900ca107475e8e0b82823cca6f7c33f0d6d0f4e1e980c3016e01a403284b91d423f14677813f1c5a13a47e084171bd3249c6e8c13311b524c603480651d3a33ac0a08f148af307e478782f487a71a4c71b80c3016e00a400d86190c3612e41f58dd10322030c05b84b900d2019c0328ea11f8a3dcc6778fc107a6105c492892d11b624c449585790d1e0bfc2ec84c1102220026e8c0651d4233bc0a08f189b8701a40338da98b3e18026c9c61b07d50f4e67780691f8a3f0420b89250c3641a41e94d919f9e360606180b7097135d608a90a29ac309fc41c4d518dda0812612d08d06ed2a961a0833493ff0a3410249bb893a10424bbc5a70c5d25d605d81b092df19142d385fa92c311844adc3bb0891252e078816d02ad2526289815a851f063c1479142927f061407a8134927b017c0c691149253037c04e4923850a082248fc3e300a6172a485cd1d0d4523be3ee87ac91ab2f2c31a8a74918f069c257859891771a0c3428b048fe71fcc3cc486b90d6044408a89fe90d726ec0898aa490ab22ec42a811510d522ee089811111751fce3f9851691470cf435b48a18d2e1b4a44ec6810d39225e37390568ca7194c32a91ac912b0c44426488b8b421e94794862691071104239487f8b92171c02b8f1690df0b4408d82fa90cf0d441bb486180a20292154c08301020aa2429c695109b1b94357414f829e01aa299c07d010207e413b414f80fa020415a81eb04e5022e0f582fc810f411c038406b80d6242a039d07509f901ae8c888ef00e6213403588a110a6020c03e802b003a01fc2818121113a12fc089813320ee36bc6e191a10a86144c2c6852f114501ae299919100d621d4041802f003a02043d288830a0621bc43383eb02660f4474d406b8a661b9c0439191011614440a8807f00fa358c046802b003a140c090919b0b1a164c2c38efb003a020c017808100fe1e94458806b07d624f4099814e811714cc37380870106020403f806b0a06020c04087a5232201f4017801d07d6218429e85350b16256c49f813301152186458919100fa00ac00e812110c2256c4a5893f011a044c0998d2690c3464405e808300fe35d4297836f0b0e218243cc1132145213644b899a80e7225c039899a8a970d0c17a445384ae364a039c45300e614cc2a591a3109a21d22a5c88b00e614cc05a802b003a152c0d58121233605444bb484d817e01fc4ad8569123d152e299807d005e007445089491252152c49e808d079e0f9c6d0454b8a72250a229c073017e02d4041807d005e007403f854308a6468c29788a112c221d44a4853907ce12cc49e8929011a0f3c2518da888a701cc299895b0dca021c041807f010201ac28980b500fe2584463887484731b948af414f80fa01fc045893f1246144c6398e630842397a045c08b1aae11346a8408b88a2114c75a4087817a00b410888d50d2a1aba039c0bf112a15a44778533232202d4017807f081206ac4b781331cb601cc43f854510f101ce0c4808300fa01cc0408151029e)) (q (ReplayFast.packedGroup 6 0x112c78b91a6872f0e5c7cf4f17819600ec0338e1500b60fdc8d64eb7818602dc8d84e5f818602dc8df4e458362106c70fc01500ca314c279c4f712cd06c66dd801500d2397c46b8e47036215cc2ba84f29c23139435b41b180d2319c2128e4b1c3e1ab40328dc1031a11f406b80671c22016c0d88eb721d61d6c87c8e450c3a173c1118205036a3812722c5b10b8a381401f81b503ba050410182d91be60c0418983851c6906c60348c6700ca37040d8851100d2319c2128e4b1c3e1ab40328dc1031a11f406b80f7016e016c72290eb0e4643e43fe85590a1a165478b8f2da0563cae1c881a89e2f01a463384251c9601946e080671c2200a400d8555026638140da82029c8b02dc034801b00ea01ec69d8e4508c2027a70fc06700d2384413f82251c3d3ade061806900ea01ec69d89611c89397e6c088d700d2164c0328c6703623702724c7e30f0e0b7a6ddcdbb1cbe3c5a6ddce49018602dc6dd4e5f9c92030c05b84e91b7736ec89c8dec9b7701946dd814118c139260348e4909d2393e6308e29083638b2724ce4911ae38b2724ce4f08363922727c06911ae38a2724cf1718c130de0ce857c9843030437386df06d9307e111804518b1267661b8421186925c6012801b068e047a481c1b910711d7e142875e91ef08cc80b484984fe05fc02d830106e6080c42490c6907b20f484748e58a7a0f9a470c34102bd0fde13f81b504ae0fda37bc0b7003602721fbc6f701260fdc3898807a1f2081207cc0c1004e093412580f91886093c62346cf8d0a1316879908281f3094412b8cba81ef00a400d86790cee0faa00ad195002a201c07b85830b1616446788c21060503de403801501ee03e468f841311ae342207cc015232a201c07b857f0b0a03e42098df911ae33a2181c6b705ff009400d8ed081f346542c2857f002a201c012801b183e31c467740f7900e00540348d0f01ee107c46b8d0281ef03e407b880700d233ac68986ad00ca321417f86830d3a20a483a84fb098604cc47242ff826623da07cc80700d233ac68986ad12d603dc403806919d6344c35691951a22161c65880db002a019c6678065190a030c02d88e106060bfc180869d19f220ac418877f0f8a10a42b8884b1cbe1b443678d1508fe03e440f83af098a0bc4661804b036a04aa262c8c10626444c1b0890281f301a4033859b0bae18144b240f7900e01a46758d130d5a465468885871962036c0328c8502fe019c667805b0ac6393c262896b12e219fc847882b1052408436186bf05160c0423f90d521d6004c07b80f921f2207c2eb8208898b201c0348065190a33ac68986ad026623dc4038069002a33ac8ca8d110b0e32c468986ad0a1613a468186830d3a20a4810907509f613140348d1300ce333c675899d04fe0894671499d80d20194642812d1a2246542b18015133a01a46888e4f01b61afc23f8e489c9f01a403d80771a1a149c64d4e4980d20194642817f00ce333c675805b21d638e41788cc3009606d43784e39804a006c08f4807a32a01a403288070842105c71c8fff1d7a161c7054e3980d201942c185931d7e050479a4807802a201c8ca4df9804a006c78b867918e33b4435b498ba20e444a475cf2708363caa46bc4e91e2d201e012801b100e13a4090480780d20194403841b1fe23acc2c3915e900f201c7fc8eb50b0e050479548078b06164c75b81411e5917766c08eb5028246d227cc5a10b950ed6415877f210500561da801500d2319c0328dc1028213ce7738df2876b00540348c671c9201946e08587036305046f94015802a46f41da8d81083602dc03380651b8a38b470a81411bee06c41c28e39060223aa1dac015083601941da85830b0e39646fb43b580ca393c6e385931bf106ee06180b709690056636919500ce316c0328c5318c2030c2c38c5702fe160c635894f11ae11ec20c841301b61ab400a83f909e613e40dd85bf076a01d403d8077187631a462a852712c116fe0338c5b04fe089462f41bb98c21ab40338c5b036a06f40dd8c59100e20a42e285bf0d3a262a1dac17f107106ee0de81bb0df100560338c5b00ca314c02d884b12d60ecc1da828b060243ac86a90e9002a03dc07c84050bba17648e143b5a38231c21d9c5db051a43ac8748405002a0ed41d990d506060bfc8e1c69d0df220a28e0cc630f221b444b851bf897231aa8dec573232946ee20a8d06a373167c2e449838c1a183c4c151b784fe016c88a90c90256080a8dac0b703563caa8d9c7c70ec146c625c8e508c071dfc16f45ff8c06199c2ff51ad8446381a8d3c2251c45468674d81411e2546767e2919b882e3f02746c02900363a328ccc011080935f68cc8ee102da35f28ccc16f02d235a232ac65b0caa13ea8cac3d30a19457e0a08f26a08f01a40328e75027e37ca794c67f0d7d39fe22086269cbf019c0348ccf051a0a2c68a86d119f1221e0cc88869cb70e140d84d93836a35824c2d163086524c6060837d06d922fe45f86a290c71bb462b8c3b02d63152376c6ed188205b464846ed82de05a461f43d3816e0f4c43186ed0d5a24cc4c281b11262106c2098ce909d223ca498c6ad126126160348029003626146758d9320ed2616014801b0836104c4c24e1da0ee33aa6e8c781222536460348ceb083233ca46bc06918de106463346ed91ae1bb46e888d7124d) (ReplayFast.packedGroup 6 0x119404f4395918203dc00a80f9182e0e540348065186a26743568223027e01bc75e8e951d0a313c754883f192e354a41fc06500d2019c09f8e8b007a02dc02d807504ae20fc088867d22ee3afc3ad847d22f520fe12b827f107e315c1b887130eb645dc16c8312992f02dc00d81a9035602742c6889698af095c0474c4f816e44d24cec13f00d2019475e84251d81230660b80b7035603e40348c17186a26744604c35818602dc89c4c2d985a10842119000985b3fbc2128ff29843087c2e44395872a02dc0d44c17802a305c087904701f1306e36e86b6982f00540a180f88fcb1a0c3f284fa92e3221c4b848e1816e009400d88e1013925c60b7887a929f162c60b4945827a321248ac16f019a0242475c32702bd2396014801b0a76239207cc06901f200540328c8519d6306c09e8cb111831634424c5950f7302dc79586b68607171c0ddc66d09d903e6034801519d601a40328c85016e143409e8ed71961005606180b7002a12e407c41b18baa09fc06c8771080a004400b8d6081f306ec0d8806901f233ac674841319dd03e60d881bb01f200547d0412b80d232bc65a8413196103e603480db1a06343c20f8d1281b7258c68584131a41012e03a805b04fe033c07c90c2802b06ec0d8801500d21ee406d812b118224540258cb1186a319a025c9151182012c6328c35195d012e20a83030b2632e40258717844a32a2025c0650606164c63a84f718ae105465c8591090e2454460827f0d6e088c4b888eb22f2012a181c413122a23044a78c3519690bfe03a827f019e1c8a095c0db037606c40348ceb19d232ac209859319dd036e3dc8573037606c400a80690306036c60c8c6119d633a42438413075633bc2c5812b05fe312c4b88c1685ff1c5c06180b700b6009403a80cd008e1c8c1458285096a339c66c844b012205ac8b98c96825701a4675806518fe13dc24380c301821f043fe84050aba173c2ed86b90c9e33d206dc7b9037606c400a8069118224540958d0318ce0c0c68982ff01b6305c0348c4f1a06343c22a84751289036e0348065190a06442a18971182e166468786e708fa036c11182251986338c0da8849184233e260bc5910d6d25c64b886f6860701a420f8d0f0b220c0a095c1b10376245409545bf84fe16fa48ac0250036162c29d8121129d04ae00a81b103761ee409588c10d6e164460984f71229304e0328c83082632224b1c419237524560d881bb118200543dc812b0d6e1b9c48a494f929e31aa48ac915032e21c2460c025003619ec33c8125182516fe1428cd68257019409585bf05fe314a095c415025516fe2df82ed044638e463745bf89ee150c0c886b50d66166424380b70036230460b8225013e117c4b182ff0306016c2df8c5f18d2036403d90c092c702dc00d8f7c918331bc66485cd05de25c444f88c103ae258a60bcc17044a0bfc62f4c1781b209fc475804b02570bfc632404b80b600941d5889f06820d1c71c815f18b230ec62a81b5009601d409583fc91d703e419f8e3918b2095c61d47b9837606c40348067004a006c6678ccb18b633342098cd30b1616447688067182e1ada0ddc1bb00d201943dc88eb0b16164c2c88c2d1b6a050474e4db58b22162c03480651bf231c60a08dc0985b01a4012801b1be63c546168c7091d736043dcc7b9084610840dd81b100d23f14723899d20021ab4475850d00ca01a475e8e0b186b0bfc89948eb804a006c27381209097095c04947b9837606c40348fbf1c7e30d43dc884b11d63c9c17f819491d701a403281411d65212e03480651d663b9c0a088ea8f73030c05b84b900d206c40dd80651d66164c8af45dd8b3e171a0ddc1b100d2019420b841b0bba06ec8ce8dc51d3506ee037841d0836105c00a84870362019c03281bb1d6a3dfc7fd818d09ee212c11182251b6906ee2ee8417036201942c981bb1b7e05046f841bb8bba16440dd853d1bf1177620d8417036201942ee41bb8362105c20d80c3016e01940dd84b51d6906ee03787b91b76106c20b8015090e06c4033818d09ee212c111822503763dfc6dacf5f1f5a06d46da4dc58282164c7894dbb883606c406180b700d212d48ce4db5a18e0fcc6b047b9883a106c20b81b1018602dc25a8ffa836300a400d87b907ce13a400a81b1018602dc0328db5083612d42798dc49b6b006c01487b907ce13a470f81b0909f09fc2ed884f1071235e0328183031a31d23dcc8d7002a06c46dd8e451cbe36d470a87b9083a39442c981411bf51ee6225848700ce016c6358c5b18de116c2ea8c6910420ec43dc87c70869385600a81b11b76391472f8db509ee0f2c30386ad1c2a10b43e288311c471a8c4b54e159b7600540d88e451cbe36d427b818d090e019c1128f17220e11942308e151c46393403d83b1218d441e69f85931fe305046954f17889636d40c682251e2e164c1118ff1019600ec0a0806700b6379c1fb8de49fe305046f54f179e2e388a6dac44b00ca314c6e2841d08ca164c6e48d271b62060c6da82251b7136d60328c53019600ec20e8dc900ce36d402d83f71d6f088c6d94e5f9c8a06c400a80651cbe13dc6c08dc49cbf391400a81b1090e36ec03380651cbe107475b8d811b8a38540c68ff11a7e118472683b1044a388c03d90c784fe035402d90eb00da43a48db84050026080486a4ff19b02)))) (q (q (q (ReplayFast.packedGroup 6 0x4440ec41b18256160c2c98065003203e400a8c1518ea322c46b894f04d2305c0d88c3c84d3121c03280b7003620fc04f88e11906112c22f8c730756321c07881690a2610cc3b281568363019400c812b182a03e4025894f0b26160c64588d7090e31d42c58573002a009402180cd02de09a46468415190606c41268341068e119c42a815f0e1e137c2818c730e6e45b44a581bd8a26321a0d8c01900ca019c63c80f90baa121c60a804b018202dc0d88c771b2631f41cb82bc83630064032806718f203e42ea84870096016c10f8c7d036209fc6b084f509de1c7c41b82cb037a19743a986ff034a0dcc183426980ca019c63c805b044a31f413f91290e22315c1118c768257019400c812b1912012c07c80ef01ee23948a186ad044a31f40338c79044631dc0da82ff0d6e09a444b8347062509a600c812b01f203bc07b88e500ca322420c804b22861ab400a822518fa019c63c822318ee06d417f86b704d2012406e847b00b61bdc61e8257115209b444f43f38e261d6c0ed426981820194013807900ea01dc63d8c3d18e609a4194824a85ff037423d806500ce31e42ca86df0b0a322c46b82ff0b9e21446b042ff80ca019c63c80c30182193c4278c8e84db09fc1fc83f10d063584102869d0ec220a441986ef20ea1ccc0798147030613f2095c0f9003203bc032804b002a043c20d812b026f396473c412b91ca1ee2077c0651826105c20d8eb481b714fc2764019802a04fc00c801501de012c07c810f027a04dc06d850b0cf214ec27684c704da2124095426d818600a42c98583196e23cc27b8ca912ae09b464885131966112422f8c4122f20bfa09bc50d01b71ab406d84a1186a0fcc20a8cae803304dc02583f7002a03e400c84f3002a04fc02583f7186a1ab43038019079603e421687c510623b9c2c38d1f09ee388a2e2c4c109a913ce07b80ef021e030c05b806700b604fc6538cb5107e08946208ca9008645e417f84b30896333a17fc067194e09fc03a805b0ae6253c2c18ee9031a121c27b82ff21aa1ff4180855d195a1ae449843f78032012c07c8015021e030c05b8067026e04fc1f984f307ee17143768ca7196a17544cb898307ba12cc2c1896509ee3ba2376c067186a334c2ea89908b8b04fc37680c3016e17141cc8e6a8ddb04fc27983f709ca03dc05b80670052009400d86b70e2e0fa42cf8dc30b921a5c176893106260e4419e8ca7195a027c0af83010dda216a38bc0f7027e13cc27286b707ee03bc087806900ce1cf42e780b70d2e14344988f2b00ce329c65a8cad08b6160c0c58301196611b477444f38052006c1f584f31b861a9c28545c58b22165465a44f380ce0fcc27985d519a630d465344f3929a044c44243f78a0613cc1e943f39a4230d465c43b38fb61ffc2be4395872a20ca09bc13d0029006600a813d01f2106c02580191dce3e8473b4019876603e4025801511ca1ee420d80b70036310404f841b1cee00640248c188033106c620846119660ec40338ca71cee1ab425080ef026e41ac00c413780f6019c6538225195209fc0338ca700b618742e78223026e32921d9c0f90836128400a80ef0096021402180d119920ecc1f9883d1cee32cc228904300ce329c02d802900360fa42e28ca507ee1c5a41ec0290036161c41e83e9111a185c4b383f91321223620c841b1a36442422884f7127520f604284a120850ff61cc86b687e71394014801b07e6021425084708767005407c804b0086106c1d983fd08963b9c73b82251952106c73b8067194e034402d8cce87fb0ecc014801501f2012c02180ef00360fce1f983e887330e6481e43f38b6201d420d80671dce329c73b85c5044a329465481b504fe095c0ed8757219a1bac1f98204876703e40258cc901a201d420c847b083603dc061806700b600a42b9850307fa39dc66a85872212063427b896b0766349466684490a22188c2ac8cdf0ff20a1438f43fd81f2012c66484e507fa1ee62ca80f70f710ff600a80f90096332428180290186139420d801b19c60fa422485c5194a0ff42c284f3196d0ff607c841b00ce329c0da80d1002a010c0428075083211ec250804b0b3208942a185270ac632a43768c9104fe2234449901507fa0d4441e4ce38836019c65380d10086016c22582251952333e1118ca507ef06d413f884b07ee1c4c0978f7a999343c46644ccd816e3332664c0f7083600a400d83e7199202dc73b8ccd8b2a3cb2664c50f0d5a3b9c73b40198052006c1f3844b08f603bc02d8cb31cee01ec1d88e8d194a01240da80190f9a10d209bc1b5026d330e2c18c978a2215a2610c2251841313e29381609833088c6524265864a099260bc07700ea01e40128c17187e311c194815e982f01dc03d80b70036238404f845f1939267633b889691e732bc20a8225197123062688672872b200c2be404b802a043c47980f900ca012c63f841b186a37a2025c015027e012c00a810f11e603e46748413186a33ba025c015021e23cc05b81a9072a0dc400a813f021e23cc60c8c3519de230407c847b00ce332c47285950b0e33c464b818d18960e6c451804b19c1230600a810f11e602dc0d48015027e36442e28e8d09ca005409f8c19021e23cc1ca801b004e165444b8ecb03f90e5600a810f1dce23ca07cc01500ca01a41ca8e9d027e03e241fc0b70036) (ReplayFast.packedGroup 6 0x1b9c76550f1852a0db286ed08505e9432e1a883748953447c25450c7861a0e8285cc9190d81329e1a88ca712f5387e2618e1ea16f02ec2b850a7885e146a852c4c109862f52735c3651cd60cca84fc4af095a031a2d4c4c91ca907662d481d8a13b0f5c27647eb8d1204cc3dc84fd8fd613f2039c073105142560998e6ea10b078c0f88036a0f70db4151829f0bfd387e3488e1e9dd33ba43be4e1f8266387a837c4c31c3f387c28b4e2385ba388c27e506b8dba220c7df8568a0bf0b0408a82dc9f173e2c36148538622214a82ec5490a9a2f92824c7b9210e338a823c311074140f61e885c4a04b42447c9cf9305b940563bf87309f7f1b7439b849f1105387e70f84fc9f5b01a486e4fa1806a13427bfc5450af53df687e84109ef704548d54f5f822a36fa79fc0bb0add3cee8b184349e73031414e86e10ad21b62796c10721fd3cae34b86d49e2f387c8094933802a24ca774c7ed0a2d397672e90629dcf130c2a2906e99a70afc6694ed786723ce419a4ed18c3622526a8c1151aa115de25085430aed3afe08a91ae8fbf150c36b47d18fa21f7a75ec685216e171275ac021006a0f9a759c3d90b953aa624b856e9d3739ec1994e958cfe1a143408b209d1b16940f285ca958744942a28ac29d170cd419b80811cf53a1603f8081066d39ee16982d5006d33366668e689cef0d841d04e7388e6038c25c4e6b853a1b52310c6210ce539a637083610dad399e11085ca9c8b12f432d8e449cbf154c79449318b3e24c272ac6010bfa393624e840892bb25ec1a8895c9c8b427c2764e3f8c321aba429c61910a50dee3d5837a9c7309646714e2b8a9a42ca711c77f0fcd387e3f487f09a4b1b746924c7598ea0b7a70dc19902e929361a8910c902f04440cb88169497293c52690131495385633783328ddf0b0408886ef02f1382e2d281e50b91364e06c8d929bf314dc2638de980ae014c27646fb8df61a7a6e2c36d066530c61a88c309b87045426b4a69947604cc5344dbfa356136a6ddc2c10d1e1be26dac5cd0b920f8470d4da7869642926c8cce304b20dd2294c5290ce536060eb8c839906406a6b0c08502f535468d58d749a4b1a4c3694ce385820b6a66fc33d04713356334852c9277045c49d4963809e027a44ec609113924ee3298962902f0d4449d43798e961ebc0ce834120b60ccc0a5834b102e0de404282a504e9334e0e982da999f133c0ae852c999b19ac39e4cc98a9a4252653d05d108d32960f782708ddb1bb436b4c8f82c2416a496c0151259320e160910e98f3331437e4c77822e3cfa472c34511c9180e30186a098eb429c3514c578c1e2a72620c1331af130f60cc89e4986b065c6094c2b868a08e260cc0fd023d305e1a690fa982b1b744414937802a24da609c35121f52eae5da8c0f0c16302a561c7ef1c5527fe01980230249265e0188166932319d48654983a24e1a824bdc68b06a21b024b8c6e10da525ae8428da692cf1a5c3024965858244ac84149638d42255e415894d8efe1f6c42d49498cb6135a49dc781210524c630b85c68bbb18542ee49238d5a32aa301c6031055245606e914491e7044c85c44bb89761a8a475cc1d210a442a472c2b504f10ece08b819d0766428a470c6170b910ed61da901a91af067487d48b387c222c60fd85ca91531e5480b489f802a22ca449c1ef0b91223672484da910f06740ba4885833a15f479d817491071a4c36b487b83220d2c1d1485ba13a135a42ac67f0d0a2a1a380c68b0e01155602b855490a301848bd446d831a11b20d0c48903410e66250839890970114425484f883a258a424c189129120fe29c8882907b182489f4827852a45aa28ec4c30a39208e240882685130a24411482180c6208202dc0e100b5206602189148f9714f445847b986a2424a3b2c0e3013d1d4e06588188e7b0cf482f44f3859a13ca132c29b04c914ce1a385328e6f1b7483d471785322b0a387c5db08651bf603b807918391bde24f829d018d1bbe83982dc8ddb19ac19946bf8dfa407a2c7c7ed0a3513d630d84f48af3186471b44f5862238da279c33f066513be3378600896703542194467859a0cfc19a446381c6028a219c58f1aa10ff60dc892287ef1b7c36b4399883630b217fcbaf225a2eaa165c1b50516080a136c53504d3131c29641d98b5600da0d8c67f204a1afa09bc36f06da0cf419c412b8bca26ea07cc4970a4e15b207bc3470af103d62d6843f0c4d03be0df821081870914138405b84c6012e028809c807b01dc07a81850f9500a60d588970351006e30491c28033176c4ff401580ca006402580f9007a005407b801b182a31d461a839901de32248a18e112091006e03280c3016e00a400d84170836016c09584b301de39e41f383991c2104ae06180b70972105c20d812b00b601941fe8e78825702dc032812b035639e2095c065186a118c73940f7807a221c4bd4015807a3b9c032801901f2005407b8c750032019400a8887025630f44708c7302d221ea095c971002903de7738065021e106c6c08136807b006402580f9002a04ac0d88417007a253c02dc06501ee30aa01ec5830b2600f40a18065004a39ec0c4818f1caa23ac738403d883a105c01e85830b260194033805b028639cc7348e7d1cf620fc11284871a9239b403a80cb04fe44a438887590446399c0da825718ae)) (q (ReplayFast.packedGroup 6 0x123425a41658a7619e41cb86e7032214742b98193071e13a458986f91f7205bc1b883a3068a0cf447f898511d60604066807500c628946298c6d18be121c140880502ca1dd438b8c5d04a20ab2512c41d131705046e4498598c638d420e8e3c91ff3ee458984e90ae6087447f8c63028236f247fc8eb11b623fc243919518d923fe14080630302033403a816510763ada0b2c06303021c7c3fc814118da316c27b83010ab24354288816491d731c463346f982d605bc042819106e2378462a8dd71bb6060c243805d083a378c37c82251ba620ec1118dcc8df30a041128dd28a3b160c0c9438f832605bc0b586e70a7619e426f85030b06228c44b8ecb071e0f7422d852b17662e8c52c8b3f153a2eb45d3868322260b0c0eb84c30efa23ac37c823311fd0e3e0b7851d071e261459e898b153526160468a3f1316289228ecb97011a295a0c9c53b0cf2140c274851d03250e3e52d808d1739064e0b781910dce16641d4816b019a01d445186b7112e3b2c52e8ab31f72058c288852703262a845cf838f06fa319c6358c6918be318c031847b07621144140898494bb05bc0b58a9f1682296c5509113071e1df487a8c1d04a242fa28ec1910dce14ec2748599075219e428e88a30d6e225c6ea816f010a06447dc8163239e149c2388a5d1bbe29a46294ddf82de2e7e72c841b18e1297652e808d173d37560b7816b019a021403a81911bb6377c62a8dd5156611ec01d838f06fa374c6eb8281030224da918c15f245f007c9174ab39bb6377c20d8c5486370b2418d451d8cfe05bc373853b02d619e4350882b0efe1fbc45188971d962acc8c5851c956728ac8898a429543357c7dc8dd48a3b021404686330a3a0f74551451d955a2a848218441085e147455950bf9ba63ee446dc8db18fa317a6d7cdaf028231526afc1911df52f0603c80771abd2bde14190be94d329a40468af702662f02917c03307d148b601a803305ae413a0e7c1cf0c55430e03c827d049e430a915c45b0969285650a81a313cd48a62cf86150b91489e0089225802e20e24f0c1a30332278250cca19170e06644f54a198346065c50c522380be018418452218a6a158c2964e63822a398a90fd073215d1afe35f9062a43b074c64144a788f2129a90dc05703f93ec618781f324360bd43598fb10b91486e33785c8a4330cfc17d52178226136a8c7d18f0d85485624b8448a42712e421e8472a4230ad406148e18b422382907c4470a55483606e847d2185452e02b91baa05f1a2c81751418bb6174c7e444b384fe12ca76ec68b1dba424a49cc0dd094d24de02e9140925b17ac205492b81020a64063492789020ec41ff492581e205f40ab41cf8496073c31341038206313a489c45f08c6027c02780c2871b0e341c086b6920306348a548db828605046dc489f8b4218a21e9d2030f5509a629b8268802b249c46d89390a1a227c09986dd126e0f4c2a186d7069624b42a28691002a0b04183878b0f1a1e543ed87ad1aea24944958537098e14b40a591fb120239a484889128fbf0d2c3ef520b81aa01c288bd117203d236e00a88da93171a0c4c552098b4e31428cac1411b8d24e649689392329481e3448edd22193bae7518eeb19e124de49b92058d361432901c79523f5480634d85088edf11043b751ff822e420a8fec2c1115d47ee161831a924f005449344fb897e13ea039c073203d47e620b8ffa9273005449c4937925a005449b83d30d2624e6493854d127147de08b84daa3eb04fc09e8cb8a3e714dc35b51f185920d3418251ef8cf219cc27082fa98670d0461951ed848a13ca8f5c1bb0b9546f662882451c2939de3708e7681870d04061484b819e212a441c6dd11050dee19f91bc86af06041ab425b84b6462c1bd51cf8dbe14d48e74f7b9aea0b0c7bd51e980aa418409048838d261b4c15188829ebb0d1c7ae51e7822e444a8f2c3470d6d478e02a83e6a3c3039c88151dfa15e47768399112a3b7069c8e84d1d9a3a1a7a8ecc2c3115f044445741278dbe049a8ebc4c10226135c83e90aea3ab0e7c8e9c29722d547461b180c6a39f158c2cc4e77867a39da7c9cf9322f547362a49092a39718a438b8604a39301f40418472a38f0fb4873846aa38b19a4335810c9e970f742e34c7d828604f463e45f58bea19ca5cac05502492da65b48b949df73bec6558f4b18c13e1e07580c69e930f6c26484ec88a73e1c2298f48932f265c12551bb810646ea517c351069e28ba543c34d150d470614882970c5146fe148824aa37b0b3417b51bb877600da8cbc0c504950f1e1e384489f1f3e3c66c84171f211e063c082da9d533aa42984ef38d163bca5b4cb69069a2c9a8bdc34f06ed40be671902f1de5426e33f919721352ce68bd8b38958b0d3c56251b7820e19ca8dac419084a33aa8d8c2cf05a200da7c0c0511f0146b6150821096732ce41aa8ae6a357128c2be51a790de0bec1678036a33b150c0d84ac9869e0d445644b2b8d3219ca56ccb2b06aa2b628bdc351069e2b52885c78d10852cbe5978553165903fe07f81010ce5332608a8cc892d7442c1a7896aa2f30b0c1608acca2ef29f41aa8a88a2c72a8c2518a9ca2bf1b34339514386be031a89fc67f0d0a2c9289ac609157544b630e822aa25702e41b6512787721032892c60b1819447e74a869ca21f130425f8be4a20f) (ReplayFast.packedGroup 6 0x26540a74977810602044bb4c5d8cd619bc2fd4c5b9e22050474c4c55827e3892629c2c31f2530b6303841d1859312676c8dcc988f35c4769816d1bc9310e0b68d72846b35f411a49899312311c621824f1891311e1288253197924d644d8934983f02f4035836689df19ac2774b9f8ade14d42984b9d855202f405f864f010602043154b978e821f3421c4b8f810602043164b4189d20faa59ec08100fe0cf419b4995810201fc19f8f06904320848b288489313311c65d825719ad1fde34b85a70fed24d61548995126a182c4c44b35806a00cc16b41bb8a7e0f740dd8ec495ef0a540634ae3806e05747454ab38b4200cc12282d518a21e9482d849902ba1122458c3e311612a86122834101862a7e13b8a9b81c2027a534c5a503d23b1252ec34703d609c251fc34f217245ea512c499223927de33a86790a1527c689a8ab893df127c31349e38d0a43cc67142ad88be038c15649c797fe18c45e249858422089a4a5c1c1229524963428d1c91ff037457b48eb8b4e18a245fc53f047121c61b08fbf0e6e0cf4370887090eb0c444f14871a3aa39da425c5a70c8618a241dc10f117d20661b0839e8fef190c2fd479f804245ba3b1c49f23a51d563218d248ea31a5c32185fc8e9f017402f806319091d3633c91f28e23349474b87368e1f152479444fd8d1213f436145598a6a05822aac35505920c62294c529067114761228337066619bc08481a5989e18b20c9c51d03260692080c0fd020214b228ec16f034912a60b781691ab912965c78b3506aa2b8a228c4890e1d032e06580708863123c20743f5a02e0d3488843078f1a1fa4183865b09fd0fce48c8866846f08dc0b681691af508de6b3816f1dbd08d611a8d3a837b06f469742359be605ac6ed41bd9b9e05ac6f341a59aee05a46b1419382da3b6a0bec04504ae0fcc425404389d2010a0b2c0311dd9055e018811e819b00bc1f4409181fe047a047c647048e18a2039d1890495010e0398165027a055c33c808f0b060ea409d80cd03221b9c1b885731912321477d847b008606040be8c8118e60df40488c8708a212a440c4091a056125c293895a8087010c06681a50e9e1ce4388809108961144643849712b61444293894b18e5023e26f8073019a0594021857306e204f40ab8503032201d4373853b0cf2166458981931916321477d818300c6121c0d2874f0e9a1ce438887f7100a023c0de8c73046a08dc63d828719020a047cf88da850f0cbc0aa4237850e0944640838311b508d60c190331f3e144463e855b0502094435c8c810f3e31ea0decc8b029624948b681bc83271b9c0c8853b0b322c4c26f8073019a0594021857306e2055c28180751f7245b40c9817d034a1d3c3a687390e2224943b18091011e08dc1fa8063046a20121facd110a26343211bc4311a32121c6864235849a0c5413d8237046a33742898cda846b092c01890fe832703347dc807302ae010c0b280750dce0dc429d85730cf2328464d8c9d0306018c1d881a50ea21d3c3a6871122fa023c13d824d03261bc40d98235192a228c125419381da43fa0abc14300e7059429d81930a0601cc0ab86e7032216641d4813b173d0e3e728841b1c95055e33c853b019a05940c881930dce140c03985990752021403a83710ae631ac633806308f61064637813b18a605fc0ab81a510e221d43a68d5f100a09ec1c7845118d2125c1cb8f8682af14ec0b2819103261b9c28180730b3215cc1b880cd02fe06943a78739025231ac1d48c67083231bc0968d5f071e112c2288c69092e256c288852702ae2aca1c7c74f0e22307c04840738dce06442cc854306e215cc4f789f500e631ac1c78c530266271a1c7c3a918ce11ec0668fb921fe3154076817d034a1d3c3aa87390fae055c252851108961144634826d892e256a039c0cd0ae600ec0a0838f0d0606440c090b513ee473c4f884c300e5064e2c1819302fa060c28e8fb91bc1064e0668165032609b401d83710ae60e3e0d2913b0ea109b62c18c6d0a06137c58989ef18ce13dc6298fb918aa09b48b68a3f13e1064e25080cd02ca1b9c1b883cb0a7615cc33c883b1f72140c26f858311d614740d281930ea21d346298c6d21d21fdc24384f70aba282c2ac867f0a221a84819883118d21f14410860d0859064e475841d0076018c7dc80cd00ea0dc40d2874f0e9a1c44047824d032605046e3848711fe26144024193883a018c7dc8b13019a01d41fa8193100a261427b838f0aaa38ea4c2cdbd0aaa3722475cfb9162623aa41dcb13019a05941b88573107605f40d2874f0e2228944c28c66944b0dc406681650ae620ec0be81a50e9e1f1c512858304da31b4819848718d2295e1d88513087128961b880cd02ca15cc512883a947f144c6344a2582fa06943a78711130b00ec7f2455583220a041458287130a08941d18e0d0aaa385a4c2c191073a086c707483b827636ba2aac33d0e2d14760c1817f1b8d064e7dc8b13019a05040c9438f9ca613dc725419380ba0dc46e0841d1b92064c295845b07760e3c2aa8db91b6620ec861851c91ff3ee402e80cd00ea05046e381930a2214ac2ac87f9071e1c7c6dc827d0a3b0a0c6db86231b95064e451816282cb064c274816502d605bc33c851d15411be628881608a3b0df44a7438f86fe1ada0b2c4e902ca05bc0b58aa0855b))) (q (q (ReplayFast.packedGroup 6 0x42c083425f8276349c019825f031a02cc6a0425f806600ac09d8d271ba60c0469b80091baa173c6f18de51a6a201c6998383103a34fc06b89031a623e6c6948077107206d4696825f0811201e403849d1b2d201e00480d51bc637542e789031a6204ec6938dd3060234dc6a28b31100e01dc1b88b62900f035459882af001e201c3bc4de5852a0a6c6998d3101aa240a6f1c4771b2d378669b906d1a61377e09d8d27004a00ac74b80e91a6e45541808d2e9bb700243b68d3100f224da6eac0330819374e019840d1b2e126c6a0813b1a4e11dc0c6848f1a7e035c0768009092a34f403d90d500be1c8c3eb91150ff6432424e8d450b9e30ec6e98d430bd6081c6974dd3884a12ac2a68640925b24b46a14b97972e01c264ed20b172f001c1014087810e20da395c72b07f9295e6bb8d2e904f1cec87c81b90e5f0c04101420980820822384cb8b08a230ea2f8c477093a127c24c8d3b1a82295c69e4401804a00ac06480d7018e124c69f427ba44a1012083c5f10bf219ca055c2171a5900260188c2304f6209c5cb8d45042200246938105020e17ba004c02b04f600945cb8d450062209c1088645018e179c6a186430b9e327469d80b101da00240558c3b083a04cc0a084031a6a34ac3e082150e1a325469640ab920235042b785871b390026015827b004a2e5c6a28031104e084432280c70bce350c2e78c9d1a7602c4055872f20a21f043848d7d083210040048071187535f68708d9c993b209c64e8b971a8932760198c9c972f2e5c4134c9d8bee26ea5cbc2831af921264248d3c8beb04d482989268bdf17bc2fa48279a5e0a14698828b1a6e32741978b97051a35144138d41173f1b445cf84cf0ae1209e69782851a620a346a286231a7a0a2c69b8c9d065e34a418a8b97004a209c69f80b101da144c42487410f9a10e421b83b1101a448264ecd2f04fe34cc015827b172e0a2c69b8025018e0a1469880311dda0ae41b34b979a5e0a2c69b827b193a0dbc1468d45093234f424e8d3b0762127c6a082851a620a2c69b80b101da0c541978d290a262e5c4244c9d851a19246a24827851a35142498c9c8c431b3431047a78da6199c313454f8ba60a3410287690fae1e9c2a740278062322c2e78027041a34ba013c827005a009c6e9807900f634c469e8291092a35766ae80c69ba70a3423f80d7036620e2413c02d004e06340bf818b1a8234ac69b849b104d24fe14684f70bb624fa40dc5cf0bee206c69d4dcf852e440a6e5cd3100f2093c8604dc9a1920ff206bc0d71875371e03c807b1b6e34c26dec4f7104936e60a091391a5536de3118d3c81ab035461d480d8e2a34ea242c489090a203469d4daf89ee100a6cecd1d1a5535f66bb8d329af729546a14d77843234d26b9c1411a4d339638a8d38802701a449a80c720da09ec14f82951a6234bc69981b9002608143b487a719c9153e14684770936123c24a86411a8234fc69e842501ae1dd42a784aa88f311e41d684349ae3089469a4d678846082620883b91a71004e49a85d50ba634ec86f8d44801b062c02f8301001a43ac86a90f900260822006c00d001e3bba6b1c29f167234ba49fc2090e5624fa6afc105236d357661d8d4f81ca3fc268ec141187534661c190409a1b05046454cdd89ee322a66dc7b716221db469d85cf0bce100c20e8d42973f1b443118b9f0ae1335e7c18d34997b34d410a8d2c9977173c3274ca18836160c69f40ad815a02bc23d847908fa11fc69d8d3d1a82351404183ed0ec6204c6994c9d84fe0a14699915d1a61326e827904a91d306340c488e91a4d32568708c3b171600fc6434c8ba1fe349a644c67d1a81321e06b80709717106c61d4b69849e0aaa12fc0bb0536097c15e490380f2240a5b1cf9b1a512ce661d8b3381ba0a3420d84508c23174c13f8b31001e1842598c27f00c244543fd863c96431dcc69d40878006003c04348138b9e01a42fb85e51a5e350c13f89350c8e149469f8c3b084a1dd4406c7731a791dd603d847922ad061e36891828207028469b8187031634a40818d268c2318f46ce820483430a0c2e8847b0342204c31e41a1850603740d082ab0ba2106440686330c21068614181a10ee92b46699828301ba106c2288d2f15a22c6e10a8d3495a334cc5688d4308360a0c06e8d2d007e01c438181a18f620682568c28301ba106c2288d2f14ab087469a48e99f7234a21d5c5db0756122420245e39d7647ea2f0c5e30bc121ae3ae863310d5064e0c988e8947b28bc51e8633148d12962528b63069a2c82523cb1b17160d345af4a3d8c6628ee51d8ae106aa2cca51dc351069e2b3a518c4a506a20d3c5684a2f945e28c451e835514a928be5178a3b069a291a077c0ef0461298659c8b6894532b7c1aa8b30935726ac129824f1a9d26ae6a582511d0526863188a608ebb1d744d5811513411d76088811314511c968d08ce8894f1c943ae444d889a129a4e0c11502262702642c673065618b25bac1d301852b361a7835115992d56084815e958b0d445624b4f95fe2d3c1a68b7496132d54584834d16f5320620d84131a1531f643f83e498f7347c20e8ffe98e707cc470433b8106020403f833706761ad4338853098e301f4040907898db14fc1ee91c887e70fcc3dc4c69a34600ac00e812098c710942118e4098bf094c1288e00829f) (ReplayFast.packedGroup 6 0x81e09d8d27026611b469b82891a82081c2028d451b8e127c3688cbb087111b612f8d3b0276349c1b98d2f00be002418084051a8a371c875870721f210e41fc8b97187510e60048373106e34ba202c20706e634bc12f8d3b0012176c41b825f1a760dcc69785db0c6e0a246a081371a520094015807900f6264c6988d3d092e149c06390b70c4a259a103c3731a5e0a246a081371a52097c69d80c5040e01e403d8d311a7a0a742938d450ae218942ed89671325081e1b98d2f0276349c02f800921d643e41038d45053a3bf4698420784be34ec00485db040d0dce09d8d2706e63672200c1371a52097c69d85110a4e208c69e437386e602e41448c8886e704dc694810b021200c46118373080235121b9c3731876097c69d8d7715a110062f78210830f127c0c343738512350409d8d27004a00ac69f85251b390a3e012802b0192035c06384911a7d0a261448d2f0276349c0c6825f1a7613dc0048d771a6634d406a8215051e30ec696803f00e21c346ed89370f82173c8cc428f843a350c20e8c3a85130a241ab8d2a85130a24699825f1a760dcc6a285db080a04ec693828f080211b41808cd71a6d101612f8d3b0276349c0768291052a34c469b83010e562402147c3731a8a0a24699825f1a7604ec69380ed062a101414a8d3706020a3c3d08900880b0a2469980e504be34ec1b98d450bb604ec693840108da0c0469b8d35070606a2200c25f1a760dcc6a285db0276349c0c684f7001209ea1b9c2891a6604ec693818d04be34ec27b800901da0a5c2008dc721aa0d5c1808d2b1a6e0e247d94357827634746934289851230ea18bc5db04f50a2606a813b1a4e063412f8d3b09ee002413d85db0baa35146a18dc70276349c004818d1a6a097c69d84f7026e34a408480ed21aa05041808d2b0d5a34dc1c2831305460d9c111921884f71dc49138404826f097c69d813b1a4e017c0048077030a18f469784391a6604dc06a85cf0512350427b84870e461f0413d4289805610e46998317004a03541b980c70276097c69d8d27051211ec6be4289851235141ab8d370da200ac21c8d33062e009406a8373018e04ec693818500ee017c00480ed22521ce41b7831502b6144485b4357887234cc31e8d2f0276349c180835688730a246a2813b1a4e00940158297080235741b9c2891a8a04ec693818500ee097c69d805f001211dc24c849f09261c8c69e8d411a7e1f041b941378512351409d8d27030a01dc12f8d3b00be002469980d508721c8c3e081370932127c2498d3d1a8234fc1b9c3b109ee2e2c1ff41379a66035409d8d27030a002403b805f08721c8c3fe912921a618f469783731a6a0c0469b8317051235140a58033003e009401585f11a821bcc69881370c7a34bc0dc825f1a7604ec69384f7051235140c280090066308c35c86c90abe157428885131a7a112411f831506ce0e141be8d2b0d6e15d422e8d3e8de7097c69d813b1a4e052c1448d451a660c5c1b9863d1a5e0c0469b8d350be2350427b80d5030a002403b805f08721c8c3fe91290e7203b437986b90abe144c6db46f386de188c18a88488be300ac0128033003e1b44820836f06fa39ec5cf8338887304ec693863d1a5e0dcc1808d371a660c5c1448d450296097c69d8033003e009401584870902350469e86d10c4604de1b78e7b026d0dce699831704be34ec09d8d27004a00ac41c8d3306ae34dc06a82891a8a04ec693818500ee097c69d800901da435427b835b814235021abc31701aa0a246a2863d1a5e04ec693818500ee097c69d805f0012009401586f32252445441283570f8e45fc27b8d311a8217c406386231a7a0ec421c8511216e15a435c858706b60dcc69546f384be34ec09d8d27004a00ac41c431781aa0a246a2863d1a5e04ec693818504be34ec00480ed05460a7469b8d3106020c5c413835702b6121c23d85111a8234fc325858322010a2631e8d2f0276349c0c2825f1a7600242ed848910420a2469980d50de60c046f28d3685132084062825f1a7618f4697813b1a4e06140768291052a34c469b81b9062e0c0449f82890de635043b080d70e7234fc661815a9043097c69d863d1a5e176c09d8d2701da00940158c5d0192035c06a846d018e34fc69983010922123469b8d351a8234f41c18f471041317612f8d3b091218f469785db0276349c0c2807700be002488a872321921f043798019002e04cc20246f384be34ec244813b1a4e061400480770c7a34bc2ed883688db097c69d813b1a4e03b4012802b0192035c0638d3f092212346a0846d1a7918f6018863d0de60354699880785260842379c8070276349c0c2807704be34ec0048c5d1a8a34d410e8d43187617443794c5d8c7a00c48d6480784be34ec09d8d27004a00ac244847b1a8a34fc15091e11b3918f631e8d7a86af097c69d813b1a4e01dc0c280ed0012435427b8d4100be44548bf83171e9e0d5c1b891871a5518f60a5825f1a7604ec69380250056181c31e82a1100e20e623b847b1afa031a403c13b04be052c303863d054210042e7813b1a4e061403b825f1a7600243798c3a8c7b471462e85fb0cda043212fc13b1a4e017c6f18c231baa097c69788071a5206140048077107244543fd85f71a8a173c31e48399baa097c697820f004a00ac06480d7018e123c69f48078212)) (q (ReplayFast.packedGroup 6 0x2a60328d3b001204e2032c00900ca02bc05540658012322c06b80a91a6e30ec00a80191a5e09fc0328d3f01820354219818d02fe35046958d351942396a081c009025e322a07cc48d245503b600481311915035e00480aba1fe02aa060c5db018102ae0328d3f015603060818d448157005400c8d2f1a4e019469f827f01aa122418b84f70e523502032c3ef002a0064697827f187603545998289083611ec6a284330b9e02ac6988081053a031c0328d27018206bc02e90eb126e1c7487c80070266080a060c18b01ae34da055c0191a5e30ec00a827f08f6035420d84330b9e2ccc6a28009015634dc0608c8b01af06341ad40c1803234bc0dc807908f630ec20d801504fe035402e800921d61c7487c82030266322a055c0191a5e06e403c847b1876005413f80d500ba002405490eb21f20a3c10140a98316097a043cad11a75006600c82991a62005406a8b1b012a34b200cc067003234fc86c8d3d0152021c69d40a9803234fc033848f018e00bc49a8d430bd6439a043c0191a7e019c0438d410922031c49a81031a8a350c2488015187612e465081b70155021e00c8d3f002a00240818d45010e0ec4240828301aa01ec61d805d0e461f3400480170b2612c42258434810f0634645401980ce00541528a551a8624d40638019038d001627b85f5124e00143e0870d004d006661d8d43002a035400480a91a7617dc24d84951a8a350469e820d21fe021c00c40a9802a06843228d44810f06346934015802a34ca013c41b190d005600a80f8802f3434695401594ae005449a85d30baa351469d82971f59005661d802700ca019c0348d27015234bc69d841d002a23c41808d371a6a087c69681b5007e01c438187b7219a005c1028d45016234646d78d40802b34d4013808700d2019c30384ef0bfe30ec69d841d00ca349c06080091a320e0c6a0836706da121c6d78cdd031a1ae43de82bd0ff2087c1a0855d05f615cc00a40879876019c69780691a7602a40048d3705160ff423d8d0d1a6a34fc8768d2a804f0eac6a289350c0e30ec10480271a5e17fc146818922b2031c69880ed052a01e43af8d3721f2035c0698d2703160c04242808681af30ec2118d39075212144288d40804f08241d58d45126a30ec8aa80271a76084c69680a907fd009e23b8293126a002440e84071a7e035c01c80270389035e61d8293126a207469f842501ae321c385870d101e1f5c30984ab0d3615cc28642098412295a1ffcc3b083a00fc23b80090b7601c469e8703092e1edc6a08cdd080508261d58d4518760a340c491591a6203b43af90cd0e06082469d848907f9082661d8d67187608240384189851a24d461d80c508ee03b41fe8d3b103a126c24a8d3f1a8234f421287750a9e06240c781b91a5234dc698832f22a206d469643fd883a10ca1d5c9351876003414b8d3f018e035c23b849d0932127c69d8d3d1a82451c03d90e90b7600fc69682131a5e192461d800910a234dc686836d071234aa1b9c3b9078234e469e841f08990a3e1808c8a851334ec697827f00c6035c23b80091672351424c849f1a7a350403d83b1171623a487590e919ba0ffa12fc0d31a4d071e69980d5042206fc0e38d2d012a34c200cc42500ba01ec1418477122a24dc89080390772071200bd0cd0f6e006400b8fe6840f0fb431341b7807e0a0c06a845100e234bc38180670ed60a0c0db84511a6224ac69741af8c4601ec69e41039876040c69580d31ae504de69891731a51040e0738493227103e66b88d4281db02a461d40d3801243fa054c0d31a56035469980d71a7e43b469a402582ce34a2006c0e91b9d0026611825f1a7604dc6948109021600242448487090211ec6a28d411a7a34fc30f86730d96160c07c40098276349c012802b0512350400680a91a8a127c0638d7d0276349c6ce800d015235146e382891a820a3c0d783731a5e097c69d813b1a4e017c004802500561d8c5c58c3b1a661c7407687bf0f824324386812f193903b612f8d3b06e634bc5c5802b004a02a46a282891a821d8c6998c3b0966173c09d8d270012017c0d7800d051e371c38e8927020634f2054c00d0512350401281371a5202a469991751a7e097c69d83731a5e0a3c00487088153097c69d83731a5e176c1448d41001a0a3c0d7813b1a4e0024012802b04f605fc695852518762ccc69f400d835e0dcc697825f1a7604ec6938009040e02a41fe8d450bb6003469b8295053634cc6988d630ebe34fc3b487c123020eac69e90331a7102a606281af06e634bc1448d4104be34ec09d8d2701da02a406b80d51a7e34cc6ef8297052204d46a28d310e5a176c6e443fd835e0dcc697813b1a4e002407682a3053a34dc698818b060245a2103c1af06e634bc1448d41026e34a409d8d27001203b42938d3d00f6081c1fe8d45054634dc0c5914e87fb04dc69482891a82149c69e8511035e0dcc697825f1a76176c8ad4207818a06bc1448d410276349c07680a901ae035469f8d331bbe04d439387c7080106be1b98d2f0512350412f8d3b035e035c06a828f1a7e34cc06285831bbe0a5c14885691a8a34c42ed83fd236610020d7c25f1a7604ec69383731a5e0a246a080250056081c0bf818b1a5634dc2c38187187635140d785251a7e2ccc699916b071225d20d7c587017203148c18363035d) (ReplayFast.packedGroup 6 0x1544ff83ea862f02144d58e8104ae3a3a18ad0fd08110c06010803102410bfe05c81a8859701546c742af8dce228a14cc7210dad0a4e14f8366851f0d341aa8b6e851b09145598c8e851337d40fc85ca850b0d1c0fc91a6813f013404f427d8222051480a908284f743f4206426b83f2030635a80c11e1e0bea12fcac915b508fe316827709322582008c011047e183c3068c06847f4494604421f806a092c14e80f4841309141a08276840b15643b34203869a065c49241c799c6421c4bd41b9868e46c417d41b787be036a0dac197121506be35181450e6620ca0d0c3471ded06260198023023d061e0c38113022a26f20c3ca0102222a9a0c2c083092e031a009c0131b3e362c1278d98830328840888abc82a73a84716813f19dd04e65e1863117f104de2a28bf282072fd482e8bfc81db0cf41d040eb8d6a0e8206bc5a70b42187206ac2851205034e08b90ad09b503061ed83e309d6469a05bc539016319ec8f240ad86aa0b24099909a8157091431640a9907e0f5c01b85af0492021e220862c80e307dc08e82fa80d30274071906880cb1ac42358faf08e501064cb801906f500e60f788e0804b048c77d401981fa058200bc5131779004e0098f8d04a63d5a009c25704a23d42008c2ff107a2eca007c64f093218b2004c43d0749000e0698d2718763fc4001801301ca34cc1408d3704fa34c41418d4504fe34bc05880d31a4e30ec0048d3b001e1c0c66d84f7030e3502007c01301ca34cc0048d3b000609fc6978c9519790026001827d1a620a0c6a2827f162234ba001c0d31a4e004c61d8d4f000600942508013016e02b407540078bee4582001c0071a5e000c0698d270026032405c8c3b00ba050469a8d2b042a0e140728d2d22560d9c6998009001e350400a83130022349469d8c9509ee1c0c66d8dca802b0b3490c4011801e000c0038d2f0012004c0698d271876050469580e51a6634d41c2912b042a34b4064805d062634945888dca801f000c0698d27187605046958d35070a461a004cc3b01a6349c69a801301720504695838506ce03948708185031a34a46a0832d208200240438d448013034c693818d1a8206146948c231f5609ac083400781a6349c0038d2d036a002438190cd040634d40018013019230ec02e8141020634ac4028385001d00260038d2d187600fc0698d27002602ec0a08d2b21c202bc013880d1a71001e0698d27002602dc61d8009028234ac87080110e0602bc69c80070ed243e486487c1002a01e403d8d31129634f200acc3b0026034c69381411a5643840578d3901920174875893d01da35041d48d3b08363b2401340078026034c6938c3b028234ac87080110e0602bc69c8057000e1f4c0728d331a6a032410282030b9e040c0998223002a350c69d861106e626ec6a24007987602bc69c8013016e02d400481b3000e00dc01383b91a7500460018c3b01a6349c69a81411a560e1400980c900ba0024866800f100a040c0c28efd026d003e03c807716c634c2001c0d31a4e004c61d80410026032461d805d01a6349c69b818b000643ac87c88050e0602ec0088d39001e34bc1808837193a00942e7806d004e102c69d400f81a6349c69b818b1876017400980c90006201438180111a72003c01c803f1a5a06fc00980b9016e02d461d80090422173c01b91bb077234f410b8d3b105e350a007c0d31a4e34dc0c58c3b00ba004c0648003100a1c0c0088d39001234346958d3521c2085400c8d2c800734dc0698d27002602dc004807900f6003c6988d3d000634b40e0914b1a72004438190cd0e5e2c6c6974011802630ec00480af21c2005a001c07b1a7a034c6938d3700260d5c69580031a5e0c0416590cd0e063254590400380260d5c69590e1187601e46988011000603243b685cf1a6a08746a1842500e21c0c38587b70f621dec407881b055e184c6a28641182623d200ccc3b0026032405d8071192a0062020cd4f1a6500960698d271afa004a00ccd3b084a24b200ac013019230ec02e827b018234fc20d871d0006009a009c0651a760104009849b11d23502009c0651a76005400c8d2f008202a4693818b1a6e02ac0c28d2900fe01a40c68d41102a35140098d4320da34c413f80d5004a1c2c3bd8b691a6a088c6964025804a34fc0328d3b187602bc6724041804a34fc05580651a7601a400a80191a5e09fc61d80d50012035c69881391a72010421080af126e1c0c03d800f219a34f4101849520da0a3c69b413980ca34ec1dc80651a76102405580651a76005400c8d2f01aa127424a8d451a7a01ec20685cf1661035e0128d3f0156019469d8015003234bc13f8c3b01aa017403c81b91206461487585cf22621fec38380af1a720ee44dd84111a8a031447f823f0c7e0dc41a78f671a6d02be0208421190d00960328d3b030202bc69e80651a76123c034813901ae41b469880191a5e06e4055801504fe00243af876121a61f1c11f8315096a112c21b851102a6009209cc0af1a7a01ec0328d3b091e02ac0348015003234bc13f80d50312240c09c8de08313019469d81818b9e10c209cc0ab002a0064697827f01aa0024147883681af34dc0c781811a82162469540af80ca2c82055c0a91a4e11dc61d80ab1a8211f46dc8d3e815712146a280a91a4e02bc0328d3b002a03546ce881322c1))))) (q (q (q (q (ReplayFast.packedGroup 6 0x472a00dcba10a4e006c62d8bad174e2cfc3f98675068a0dca3e9c2330c51149e5d0801b18b62cfc5d387d316d62a744f981970a4d1f4e3e98813975a1fce3198a588fa72e9c33a834706e716244f988931751006e5d0801b1916004449a8b3f175a2e9c1b987d310262e9a1b9c9330d2e1b841a1830b15d60dcc1a589f30fe6150c4504c8b97662eb459f8ba715d61a145d8c4c10d3a20ac3ed88a9880616d42e2401b97422e9c5d68b3f17662dac00d85b71d7a2baa00dcbb309822bac00d868517621a7c32188eb105608cc454401b8d021674164801a991348543134c8780623e82640c7f70b2e125a62fc5a70c8618ba62ecffd1fee144c7814c5b973631563188bac98a719bc82086289893091470a80aa923f0f8c48f84ec815324cc05483df107d0cbe0528861009e13e2050c0a1065e1dba050c441010e18ac2d380a0988f399433685390882021c143852e899b24cc266920f006d30ee29a85630cda199c295861f179115464998550984707cc61c4c138c8648225e4c56320512f1e49990dc840b39a432f833d199a057410248a18c8622825e0c933127a0914006862a977b357c87f4b9f83f209e25cbc53d220d2e2e373853b1d952dbe5a082fa8ebf40843af412f825e063c6bc4b698cf2049a5b1c1330582388a5afc2cd126d2d2629b8efe9687430431a9144968319c42764b3985823542599c6df1e552cc633d894e964319c417b4b1b894241a256dce7f0cda3992568c4c71cc90ce612483389523131c3ce4a7194e218d45e346518fd219421ccc3991a4247e480047518c4e18b414e807287330e643a88d128b932cfc2518b4486070f7429f8302837f16940df85c882df05bc6244a8f80fe031a0b7cc4702de05a46ad48ff88fe23fa543c36712e20dba1b5c99506d529f61a0833294f740642764a7386aa2cda526ca4d0ad1297e33984cd899e133401b4a5796462e441a68b6494ab065c6d84a4d8ae21b7c36a438981ca0e2415e4a478b4228ee411848893bf02ac24c8c5093bb06045b28b91157a1f0460849c38172158c4e0c3670db126ae1fc823493432dac4f9819d1751265e3b3850c92eb16bc121862892cf1db431449618b0612c24a5c18d241924fe62a8ce6927b0d04122827481170d1c045481d899e043237bc0810ded0cb61968b548f9b20743e689dc8aef41a42bb8e64927319e477a493786c20cf4199492da036408c4bd492b9faa45047bb4561888a1582493cc5f0005158629a85610a5d246609d8152922b1b543b186d6922703a425c4903848a227a2fec66b0cde17f2025c471009611aa480c901179218d453949018c662682478c6330c62297a474c24303a1102e2058376918f46a48d748938332475a43fc1510f2521d654889b702a22a223c9c34d0f261f5a428c34d2049204e08a8812909310bc3d24845958a2d0a066c01d019920f621782330f4920de3ff87ab034620dc84848398b3e172a41bc7df0af50f4e1e98376905f1e9444f8499089120b61bb9119211d209e4e08a0302222aaa412c63116e1149e0a881170a4d208e32383a49043054477491128fe7054426087f3063520763e689c283c307840f680368f9b1f344f583551389206e5af8631169120668898197243d20561bb87ab0f5a1dfc4168dac902742b48d7480f86a20d3c53d480d950e2a3a3fdca89220a29f20cdc48b0506060c0cd90c08ff304443e047d7869a0c6a3e9cc5715791f361a7834d13a51f1e6fd91f51cf91f060cb8c528f7f186c43f4527a3ba149a3dec5a10c36224a3dbcb4b13b2045c54547b19c4a3c4409e8e988f431bd4139477b8eda0844150889e8eeb05a48bd47719476291a3b5c14b1d3d1da61a791fa8ec3057c298475f86aa424a397c28b0e5d1d4620c8c808a3b0d0428e4739868a21d2396c0e312251cae23f89388d93198436444b381d212ca038c34700e11ca60748f9c8b5714fc84e40cb8b4e1d42047c5ab011d00ee01d80ca80cf019c495471d8a7a1c721c1c6df07051c9e29b8daa8e4701d45e047218c363ec201ec05f00790d8e1b18f388e3b1b9c463470b87720f0c27647098ee62c4c23840ef81de08ba381c0df0de91bce02883bb08c20fa21c5c37f07161ada368ce1d1f891b26333866f04f512ee25d90b28cbb0d342f846418f1a0c1231fc54d149a211484c463d869625520d7c133035d0dce37083728c2304cc30846258d2a46e410a8da88c273d0c3568f188c230d5416492068beb06741f945f1859225522ddc689069e448c48c86c28b1314f43b3455f8a7a35522aec34d063605a487d4559854208ba2a7c345056a3292293c11702e9149662d8ce689d73c7c753814119e912ce24984b88957031c2b3864912e1125e32183a4891318b4313829d0c9d0d5e2748356890f01545a04317862e26ac6a64485966a43f20ffc1ff054a08a223bc133061111b60cc8451826609f2226c24903a110e602a84e920c2049221bcf091d1205046654435844e0a7e14f8210886705440cb834d215e331418d437386e61b5a205d08d06091016370833d1031100e164881e8803021c1ffc66d0edd0ff602f805d028d0fbe15d83a68757044408a89de87431674346865c80d3168404384f9107e013c1338068870b1b941a190c687071a5c2b2864d0da50dce37083a1073e1d8c36a435b90821e543f790b086af) (ReplayFast.packedGroup 6 0x48a11fc23f0c51001620d800495ef01f457b43078d220c1a312c6150c490a16299828495c71a148fe40a9a34602a219dc33b15c509ae299826a851314cc1444cc59d0a33126e7c6171af9284e4f281a3142526e60d189b89b970d046e24dc980aa39826e3c0fb21fe0b447634db9841e0ac41134db7929e11d26dacfe31a02105c7ee48938ce20b944494d8b8ce2362c9104db18ce6413c27191e29b5f19c426584c9191e0be21b5c0bd06d536b60f8805505f936ae33888938b56224a6d4cd29191e0bf2449c2cf1a5206dc650436586ca224a6d2c6df0ac60a625e3c30b068619c426584c9178d367e15a82309b3b2d843048b5c9b3328048518a08981f302c3048c0e9ac32e243048b8c81bb1a1406e4c438d42260c41582a50e8a358413c4b7b97fe18246004b3b943e182450d4b039632182458e4a3194622bea574d10f09a928c649d89ce89530b0456944a5946212920dec1bd0952310c76a46838d021a0a43ac8750ff517c65748b7b0be22cea233c2cf08cd1a0e34186851605365e1608d968b9b17341384d97822e36fa0f6c69b03d9362e2b1832d07ed35f62cf8f4a9af70f6c1678d28985b038c13a484f985a213c681841f1a1d35de8da8cef083a3f126b9c5350ec135c664780149acf083c1174d63926614ec2864d5f8d36142a6aec0bb0579356e44f87a51a9f19242244d4d81fe04826a2c6071f2d350e31a8aa29a83125438a8da89a7f07d40f280369a7b168c2d28d28870f0df41c34c55883a10646354b43832e28524f6c19d235526a64d4863513d917364b182748afb0f642e3418f8b9a0f6462a40dd8d4220d43d788331006068c859857d13060ddc23e80dd031e0a045a14d3b9e7e012a69cc5350d6d34de5a4923104d134d626385370ec203f42984d338cf2131c3394d29823a34a2698cea1028233ba3bcc05704550aae3bc82aa9a5f18cc53a4d2d8c6626c2695c63314f134a608d80369a4f052c90148458d3600422bbc3cb0aed1fce38b884a86bf0d048de41ed95ae2ca419e835f126a004462d8813056a07b21f7c1a707dd13ce07e812080cb10fc032435f90262bac00d88450fe620ac3bf8b2915ae316c1af8d2715390d7e122823b067a0b34279834b06be224c3c8843d232507b612280c32412169c316823b03da191421f8ca51989349e16082db186b074c9084b2996d621145758c3513e50d6e1aa91cd0a9205441ad4aefa17606aa021c175008605e2454c4c111512b5e3808bb286370d5481090f50636424a4d0c133240d0c6e2a189a106352b1609985531db926860a5826892df14ec44b470195d62cfc00d8bb5015a2e8a06ac355059219fc496901b182e20ac41488350e02060c3ca87890f5e122c2aa83052246036406a48ad8a7a02c2422c01b17691fce34f908f0d0a2bba3d9c6450c8e031a238c3e507d60eec821428f88e22b5c238828f16511256322896f092a0e92238c845069a2b14577440588e20e920fbc19704f9006e5d681f70fe60d1400d40418082101200dc1f70dc2006c49c8c5a83ef2dac00d81f7175a1ecc36e87f30b6e0d0449c47b3975a07dc45681ad176626843f98c130022187478e8aeb0f660c4a456cbad03ee006c33c86df0a7635543f941f796d6006c0fb8bad0a061a4c36e89f3167e2ea43f985b712720d1c4568a9c9a1b065c84a48ad906e044445641f796d62cfc57582c9069a07da620c6431a1907de5d98c411745079e1a384ed16de132c26481f703ce00da68ec2b11a330adc0634d0d81ea10243fb4cc38a0606b2612c6970c861b6a5b1c0bb03512d7e1a38e128def1bdc36a4b3d8aa218ba59acc1f198529ee3488b6290e30d340d18c250be1214616188508bef17dc1154735966a0c522acc2970ab1006e00d873506c22cf4285831110e1119e18082fa880b0c2c2028e77057606aa020c041040b158c102404186c2119c5af82cd061610147ae82b3008111460cb8450926724cc53d46f792661bda547c933151d297e4998a5e922b24cc48a41e192660782438c93310e112ae49984aa850b24cc142426b926609aa0dcc93303710a264998288830b24cc0c241d992660762060c9330181339649990d8993724cc64d4cdd9266452a006c9330019336e4998f8495ef24cc57b4ae392662b8a66bc9331be91c464998710998b24cc74d4cc39266474265ec93323b51d8e4998762997724cc8dd4ca59266450a650c93323613276499909e992b24cc8d34c8f92664212645c9331cf531564998db4975f24cc8ac4921926641b2449c9331241031e49980c6806f24cc01b48019266406239acba10e6a2daa3ddce491ae91cd64f98ba30226065c85187e30e6a05140998aea8f6743ec1a591ed0fe516ce7bf85b3100116de3188b9a8b671a0c3dd44718ee61812201cda51791006e00d8ba0816f065c0888dd08037006c62d8539080602dc6158812816f316c20186dd003616cc5d68ba913421fcc5b589f30a7202dc54e81171746428c1d987e309421d2c0bd8441010a11c22d9c01b050e316a0aac1550a5d100e5d98893167e2e845d18aeb0d0612fc16484030b6616dc3d944038d0612fc34e882b0fb6100c2da906288031f5c80b814b04661002449c01b11261414143c5630a72110461d8e650a5e021c334828707ed2e660708470912731545cc4527975e18cc52d43738b4e)) (q (ReplayFast.packedGroup 6 0x40c7754b3d881e465c54345fd8f66186474d85fc95df187410bc217045929c604681511a8d262e32486d89297111c69a493f8cde23c465049198b5a0e9c0e2864e91e310fc31648bf8b5a18ba411cea90a590e7e2d38823073d221e5ed91af17f1213e5e6863118112136237880791e229c23e3ca770c6630223a7c24b001d1c8e0f68bb28bf324fc74c45eb887e1e922f3c9430aa116fe11885eb044d15a630e81368a970e64221c4e923d10fbe2898d1a86873d0c20d8f36846f1f1c0a1898a808308dc020841708423f7a11bcfd919ee106c7eb406b80d632320b5c23510c6105c11b8003068605ac6ec43c992b612221a1cdf1082e37ca185c46b07da0e6214ec03307d509fe0608886842f201c11840078616001a0a7d1f5191903360998316815b2d746058b19015a2faa035cecf08423ae2020ccf9082633f2003c29d0686001c10b814f00d60d0c14e800703c60334020822f1b5a09fc33d8bc70baa16b41f78d67073e0b342f783a4873f453431640cd9b5a020c1dd85d48083084c0f18343000e36b4066806b053a19ec0a785d500660ee41cf83c9059a010434c8c9a879307cc066829d00d6001c15982bb029e0d0c0f18dad0baa0ee41eb803315ae454459e8136873f0d0c27784e905ed001e035827f019a0a741a18f97073e152c3bb82fd046208b40a78671059e2b5c08e82b30576175410880070ee6110c21f84b507310e7e035834303c60e7c1e483ef845e213c077829f0dce379a1e4c06b073e08bc0f181f11f2e09fc14e83431ace053c5e385d5000e1dcc221843f07de3a82003c5a70cf60f2408385f9000e0b34039862e873f078c0f8829d06860acc15d839f01063a5c2ea439f83c607c4035827f019a0a741a1867b029e2f1c2ea85ad07920e7c54391bf059a0104595439f8b5a0f2433d83a50c5a396c16691be84ff07ac6cf40cd80d60a741a1867b0dca213435b406b853a01ac066827e86df179c113430d8bc20e9213fc50d09ca441a066c06b053a0d0c066821789d20bf2066c34300d636b4390829d117e48bc0668bc70f3e32ec42991270dca0dc40f5821704420294186839f1b8e1d3c917867b0a0613a427286a5096238d482a837b00e6057c3b0836f0e4615a400d89191c3a09fc20d8cf119c2312c63f8cd90b7e252a13fcfa51f8e3a747c88da304fe252a035c06b053a2e2c286406b853a0d0c035823905f92a1e3b98e8a80d70a741a188bf0e42214c37281eb03e2078c110806b10020c341cf85d50b5a19ec28186a509624154339840f059a2bba426c343150e2132729c77322c23a1a70ece831995385609f8e9c80d72654035494b84a2252a577caef0da2006a6f3ce3507392c863b98398950f19ac27382f68bab328470a4467964213b21c2c53f08e50a761c2830b06863a9c14e84671b9208c470e84f90c390a7618581f303e2078c0f5829d150e204a1f7c4b107de12d214ec3e507d60eec07a80330b5a18b414e85d4950f3a9c74281e3070a0c2c1a1867b0a161b94747839f0d4a2a1c729840d059a43f2543c30b0da11756125812106f50e16185834305760ad415985d508ce37242a5877709f219ac33791bf1d4e0844116861d0a0e2a1c1c2800e950f379c59a86490aca2a1a753c8530a151756753850a8ba317442e985d51f9517467b785d11ef13a9e42981f106860c2c110884d0cd60bdc0908033081a07cc2838b9707ca0ad47428ea18732204a742c3430cf63a126f3d1bf1bce44743144e1d8dca214c70e4e9f89f232ec3d24e9b8f66083c1d28e978886031a747c6e510a6213a59ec4b50926339405f8b3c9d1745843174e85929e141a741cf6f08363dca72dce5b22c1003e00786289d031dcc2f28e869cfb0a7412543a78c5218ac0418550861b0d0c18686e5074d39ee02a83ea9cb739342f990fc9ca7384c6f3840e9c833e947d1841719c138fe0198023024138ee73082fc9c6b02e40d54e238bd243f40e28314909f08bc14f839e8733213c1cc4e1d886a0e7a6fac2f109da1c2c334866d081a33a610a8e54850b0a146fa8425083e33a26faccf308423f0a6bbcbf117f6154c60843ef8dce0fba09bcd77026d1b463688df5233633ba33ec3dd096104de6798fd108363f22081c137020508e62738238870b1b941868343070a30541cf80e50cf9385669482f69c273eac8b08d249c1b128c5e6410397ce30142a98102826f417409b81029beb41dc2098ce89bcf03141b7448780aa121c019812091fb415447e42859fa233bc2118fc081ef0a1407b4dc99b920bf26f2c695061e38fa491c92319711dd63b487752225378e15086d48a6714cc8f548a98fb622a23b3c5350ecd29a60dd83dd14d214ce0fd893283f307e417d85330cde3aca299c1f90a660bec0dc866f116537867cd86d8910f3d245b783e319291dae84c876b110d0a262618dba84d7312433941a184d614cc0fc828903423d241f18ca09bbf07a42e54a4f8332293a6edc197170137561ed8ca09ba743fc77d4d8b8cd20fda621c197188526e60cb89b89a7b3b146368d3d037506be08781ae987b281c4f2865d13ad2e064f481a3142d0a261a3886f0512172c3378070850b0f6c1f184e90509284e5098197187a2e0259ac361166931263358d8a8e730d046244389852a0e222d1c6e50e7115f62d1857c8b5713242d54dd189ce) (ReplayFast.packedGroup 6 0x8a6114850a89c72a7c73d4229811e19ec11480d70c3a2e3c1f183db19420be42718b2a8453023c114822d89d20be20e7c22d011e00641a3833f000e2b1c30e801104520be41d381cf006a2b9a114c019068e0cfc003866f059e1d3c05c91c115da259c11443a786d2043c3748db4845b006435a8475023604740478347000e2b1c30e822d0eda15641d3447596820be21ebc5930a490e7e2c9816a81ab34b44f48a1d13ae03544e6408f98e6023c0818ad90a150dbe3e680bd02261ba2047c10300320aa40038ad9067e0da41a386b50d6619ec56b808f1b5e13b41b781e305ce28f41cf8cdd0ee648bc21e844108b612948a683d708e9129617f856c88eb169c31485e1127d0dbe00c808f055236bc003833f0b4e0d1c33d82f90cd60b443a890ff0ee60dcc1b7864720723bea047c0190d6a0d1c17482f3000e19ec19f811d08ea023c10684a506d2172c2ea85ee894b001c27484a48bdf1e7c7da45d580320cfc1a386568b970064179811d0cf60cfc1a382e908ea083404780070d6a0f2c40384a58b96089a23ac5a70552200423a86290e2e46fc11344758bde178411641039612006425282e703e207cc0f182f3068e0cfc003867b0baa040c23a8d8f107f0fac333821e88eb204c51e8ae706d201047d78475107e039c0b1816b162f34b450d410380320cfc1a384a503c62c2435a81f103e6001c07b8a3d162e15ac1b481031f792c5e2208e6504aa34ea2eac1e3067e0d1c3598de50b4e175422085050ad61dcc003833f03e62b5c35a894303e2078c1798369068e24cc22d8a3d02062462584c019094a07cc5774ae7839e16b459e49ef81ee13b24d5c3e9245e32ec2d689ee894b26ac17c82cf0cde00641a3833f000e1294573874f0c52470463f44a58032129435a894313560be46d586b31bca143a4d5c507135600642528007068e047408d86b512861544584822709d247042e54b098eda1ad42f383a70542003a4d5c0190d66379428644758d6a484c23a45cb9f4e0af40748474894b00641a385cb16110a3e3e6828f04be26ac25249858082103c20680c5017600d44c2408181021542584cb0905f20b3c3378019067e0d1c4038c390c2e1dec3a791c1044d2c2600c82e90cf62c2461c86170b4213e434c8db096130064577c347100d071687e81c51ef92bb67ce91ad04512b9e4dd8aec819b2b9c52980cd16f12bb67ce89850542089a56cc6e31bc90db6062836c959303d44034ac783e613e254fc5ad043f087c47849f596b62e1c1a68b1693df1224062874e937702e405d864e8ab315643278d5d01dd097e12f8b088c831a2c36086411085097e12f835515922cb2496cd770c1e2c644968b88929731ec21291091a2124fe6808feb08363f8a48cccff1fc2106c7f443fb8cde19c431183fb0c9d0dbe1b78230922318c45e64839953e09c2374c77114c202f430783d109b61f84419913f0d3902f65a78ad9069e0d445634081810202f448c4657800e28f22eac62d1cfa189a2dfc5d509f1119e8d18b8b1b510dae29a8cce850b2fe45ed88f3143506566078c1081ef19b45c78800805b2c8c0998bf0803300b4166800706f61ddc0f8836b0032140c09080fd1dad02d67ae88068033142c0038019225606a4016837b01f61ddc0f98007016a2ca45b68ba513ea34345764019805a0b341bd80fb0eee07c40f981e306d6001c19a80190a4a02d407b401986f6046c29d89950b0e133400c40f796522db45768351176d02d601682cd06f613a41b58777132a078c694867b016a160c3688fab050a43f205ac37b09d219ec32b837b023626543bb81e31a520b3400383c10e4e326a016c36b000e03dc00e802b016a06a437481210a0603dc638800701ee02d40d486e9003a00ac09084e9017a00b40ca81f3107226120cac0f7005e02fc00e802b000e02d40d486e902421024274808300fa2b5c3688385096903de07b836b0cf6119c0ca808b03d639840118dc9000e0dac33d850b0dc6379407d840d0cae16fa483c77111b318c4317caf3179e0d545a244678cf60dac23386e32056119c2e5c721100d16fe1b489ba88cf03dc28542f78c622bca07bc2f71eba0b3c1b581eb0a0603dc56b8aef03d636e404584e91eba0b3c694867b129e1b442df84071a310bf66bd8cd085ef0dac29d867b0b960bf417b846703c607c4338866b0cde0b442eaccbb0ea1172e274811d023617540f98cd70b950a162f482848bab046c2ea8c8f05d6078c1b5850315ae13a4270811d0cf6154433986990cae19cc1e085f3020e388c3179151045d17562ea82f48caf253c36845d5823a24fc403456d8ae216621b5c007035a17544ca836b0dd231a48c880bf035a15b42928eeb11b2241c32b89108dd3464477d46a9817208422fec0c51ab91756283894b1eba0b3c045811d0baa07ac00384e701621ba4354822d04620b3c15882b70bfa08424a5c94b0a0d26ee1478524927f0b34650821f127d073e20889bb07da03140e743d79f6e10647dd406587ae019449c494b978e078c0f885d5000e252c16680330b5a323429b8447099a27bc2b74c8d8066326a4a5c1f3000e252c6464b8b806614dc2238760929700cc87f81ad12962e2a64dc1611dad32362d58806978f2f1c2834985857a261263fc717044d2f1e17a82fd0eee0b3c694894b000e06b407d8b8b8ad6))) (q (q (ReplayFast.packedGroup 6 0x253c49f420f86de1dc46d588d8840f0fb489b86268257001c00c830f00820354391808f026e04ac0f88207003204dc1768b30840f449c09582e305da1c8c008861d041e081c4948ed71f72053a107c369147a24fa103c61d002219ec23882ed05c61a6482783e91dea16540f1c13b029d04ae39180110c3a00541b48a3d1a0238f4893893f0b2608f2047c1e300fa035400c830f0082004430e8137000e081c0f58347002a0bec1b4866f03ce0dbc047812b07da123c24441e78a76079a103c1e301aa006418780410c3a04dc003820708c63ebc15684ad004607c42448411002a19b41b480db06de023a103c61d100e14f418541e380320c3c39180d500320c3c020861d026e001c33d81e303d60d1c02c82fb18e209e413b81b90cde0ac44a783fb040e0e620f1c67b03c6083c19f83d6841f18741b48431011e162c2c9836f0f9a13b45a4816b0996059a0f1c61d07320fb4426412b9a023f742108fea81ab006417782e505e20c3c020861d026e001c06a82190eda04ac0268a5d0e4602740528faf137614f418586f30c5504ae3b680110c3a19ec13a80130e4604ac3b6839f038a152c11b8333145e023a0e2c76d0d922a1a06ac01905ca0bc418780410022187409b80070456035403e8fa7009a098c1588a9b1b96003c29e8ad70b5a16bc6948487238e0e9a06ac019061e010430e82f104560bbc1728137000e035409582770486082456b861d0cf6253c1cc850b10de047434c81c481ab187433d872301aa04ae274848681ab0e7c06a894f0a95035606a80bb081d03561f68f9d057a031414888bf082102b61a38278808304dc33d804102560d1c4a7404181aa169c09b84e30a7602b40208019061e001c09581eb068e02c40ec886f06d22b5c53084e905f6137c2c2866b041e17ec3008919043235dc52e86231ae5073e18b813f1311035609b84e30a76010400c830f0cf6073c56b81e305ca0bbc06a41cf826e19ec19f81d9129e073a0ecc9950b4e07ac0618c51056e1eca0e7c4e3015a010409b8019061e149c00c82cd067e169c29d83991bea1dcc8f785f30c4d04ae00c830f0f8e02b60038019026e04ac271913f16520764056869f10621f14020853b03c6073c25083cb06d216442c9842d045202c451e423d82863c920e7c53b003219ec0e782d105c243fc899814e841f0ee424a8408839f137c0038369039e24fc5af8a3c839f19ec0e741e38b4e0c3c5a484ed0cd2132472a820d042a083c5b783470552125438b8d63081218a471080590732117c1e341d9826e04ac27180071652010433d8995067e0b3400a81e303e220040e7894f0032005410a85ff0c6e14ec09d82cd067e001c187867b20f60ccc31186b70b2a1614393814f0c1e252c4968c0a815b183c056412b89c613a409541cf8ee608f41d2412b80320b9400384e305de2ca402081370cf603564a785a70cf60e642708773047a189a020c0190446073c1878041026e138c29d80d5109e16ac1ef82a903721f1a06ac1d916dd010609b81cf09c6001c00c8223002a01043b880d511b200542d583df055206e451e40d5802a14ec5b783471479010600c8007061e181c35188290f1220ac3ca84e30446073c00a8ad7043a04dc33d804109be04ac2d583df01aa0aa4650845b061904ae57780190c0e1a8c41587950b4e088c00a821d044a0bec15f866b0256409c4038a5d04660c6440d412b8b4e179420240d58b4e14ec00a86070b9e19ec2d583df055232540dc8dab0d6619cc2f085e9074a18a473f8461087a08cc252824b0062059c09580d4863b30f44e6412b86d2375c0c88571121624642f88b2f063a15540a88adc8083169c29d801506d213b45b7866909920d1c4038405055204ac3238c9d0081138e00c830f0a1507661a387c6839f00641118137000e0c3c17282ef0a16073c270867b0b4e17848f785e915ae169c4bb81d906d213a433d894f120e01020ecc36909d219ec07a8629129e34a41218a3d0081073e00c830f044a088c10e850b09c2046c08e82e50cf626542f081d90032046c17280c3089a2b240e743d7900e0e7e29e8db6846f44ac1b684b4829f08dc0a78c6e84533c940a18e3c839f26546948d70826f0064187850c811f023c6da41039c16085a047c08f19ee10747eb408f8846105467c40818c6629ba00cc0190206023c0e7808109c61c841a3833f000e19ec28183e504520be40f8813684530d1c19f86b50d6619ec338866b0cde0b3c2ea4081839e006419f808115ae07cc11441cf803202041a381cf0e42204a0e7c019067e02045638ad68103001c00c833f06d2073c1a381e3011e2b9c33d81f303e20b9c040813702060bcc51e80411f5e0f5c5738fb9073e2c5a09bcd8f107e0f92040c1030032073c179808f000e1ad419f834703c607c44f7912705ce07cc359867b135603dc28186990baa020430e813b021a058c7328583026d15b665d9042839f006419f8007068e023c0e787210206172c17c86710a0619ec35986b50ada19ac33782cf07ca17563a8874f08b610f422084a48b97040c0e7856d0032138e3908347067e140c27183e48adb073c390808f000e006419f8369068e15b417c866f059e0b4451e874f017243fc0d487b08adb040c0e78721011e001c00c833f068e0da451e89850b2603ec29241cf8452073a2acc3e31ba9) (ReplayFast.packedGroup 6 0x2240a78b3b02de16e4142408996c6248448a406591b637ac654813f1cd901560028c7100aa079c9024055800a1a6c1a380410cf613944cb4045800a07ac4a08a5c807f00146388041068e07ac33d8ac71872168401f81f91a7a0f641f08ca11eba08945cf846908c201146a6403f800a2b1c1a381eb007e019402a8c7105fa38ea032c00503d630e45638c71044a29741218026808b3a1c3628d7e807f00140d08d5e800b01946398004807b34f4285400580ca07cc0028d3d1abd001603281f30b4230e4563889b000a0b343bb8015043a1134013d1e907b634a200bcc490a1d00160328ac708860194563869b0a16137c34d8041000e01940f9823d158e168461c821d0a16226c13f86b301260f8c2ac81b505fe0f6c01b82470cf619cc18589c1000e01940f98ac70d3616841038c390c0e08f4112821d065e142c1f1889b0ab2024c0da8041018209fc35982ff0d4620cc39988290f1220c43e283db0cf619cc1858167006e06cc87f84d3079616c416c86210c46192434d850d000a005c0c88599096a0324013816f0405009e0228003009205a407881dd094e046200bc69b0a1a080c00b84b50b26032438c8905046a06f4431816f008a120414583b1007e00f46a440178406009c00b816d1c0a38047048dfd1b66381c701847b019e36f200bcd851b12361c6a58d83089e005a013c089000601240ee87570eb243343828147027e009c6ab4147988a051c3978c4c804f04fc0138d52800b1a6c28680050322166425a80c902ee01146e68143192505de6a38141187d001634d850d02ee35642c9800482ef02246e68e57027e324a044c25d008a05dc04481de800b17b46b28d6d1ad6351c6b78c3f000a35a217fc4c70a1a057c910409380ca001c44d81f30d362b1c2d08c39047a0894197850b04fe1acc1ed8559079601042d8867b05b200c4265867301260c2c6ad8eed049605d632586d88127181c35188290f1220c43e2882b0f9e1d1434d850d006204ec2b1881d0e4e052c217844505fe128425a80c91386188c0ba8333066a024c18e433598b205046d94093812604f46a54333808a000c22c81cf1492065c18e42ff82761a8c414878910621f1441587450d3614348e7819105fe092c0ba431d839e05da18cc9271bfd05d60ba820382ee07c631a89f882ef269c0f889a482eb05d40bb8093839e0c640ef4045808a024a0efca331482080c524409384ba077c3ad871301260c6622b8a7514ca403452c430da09e2302136c6df0ce219ac3a88c4904da0a6211ec06503e62b1c44d823d0ab208b2185c6cb19110a46224826d131508f603281f3158e010475a9061047a0be402a8e9f1976092c3258e86847b001c03281f3158e3ad483085a100821a6c33d86710cd61d442df83bb1b5a1acc14c92151b4a143210fc551043e00da097c1a3052103768d1812e80cb0374032880681bb001c06e42378d2e190c2d38b330fe618141b387730536317a107cb5d0c66290a032c0410d3619ec19f858900c9037602082290d06037410786a110521e2418e8b5d032e305c58c42298d2e190c1d2877306e507c64d1865d135903761078d2d0c66065c5218c17146d02062b1853506d61332032c081047a1ddc0f882cd067e0d2c19a837b066609242798807067e265408e80651a510206166833f047a0d2c19a8fb9000e06b402082370616020400a82230452053c304860f16062cec5bd8993131e0372040c2cd067e0d2c19a814b021e34b404086331c3628dc67d874686170b3419f83351f72001c0d6814b0082284c58c8bff1436406c41588330e8a200c0ba857b021e150c00a8c25044600440a742f1832e05d2176c6c501e908f6003823d046d0a460cb89ae847b08f43198a371a5a235c040423d942643ec58c4237800e083a114c223042a032a107c22914a1074626091c2833f27d45668a28826f0e3c637412f8aa234ca020c041000e00641878c73026e04bc6068b91164630445b28687033e065c51041b58b42074474f419fa2f628fc3d586370f2a23dc44f412f800e04dc1b4804103e630e43038c731d2a1a7c41588350f2a1ebc0978b6717262c941a68925202e0b241ba819f1af202540a08cc0825f001c00c804118e63a540f98c390c0e1a7c4158795026e0da456385a1040e08941e5812f041e1e4431b889f0466083c4168237202e06d44e7412f8d3e20a43c4902110621f145b58b8d15ca2cdc48b891b1ea60d5484982c9025e0c142ed842711fe3ea209bc041158e16840f9800700320c3c19f82cd002a04dc11e8b91164630441488a2085c718d45e6429180aa043c1e5819710ce329c3d586370fb63a1c65d811b09b62f7a11ec04103e60054003833f0b420b3409b8c390c0e226c5638c731d2a1a7c41587db047a0b8c02a8a23052206d2171c0070032010456381f3067e16841668137061e31cc00a8055059a0cfc61c860711360b8c00a80550b4219ec31b8e8719761a6407f423d80aa226c11e810f0796046c26d8b7285c71e44148c34b066a03f411ec03707b638fa11bc19713b108a63198b88841f0d3c1a88ad28417150c31b8ada826f1134124820b1b8904ae0cb89b281ab112431640bd817a097c35f8a60811f05047584041800e0064187804101aa1c8c008861d026e19ec047812b03d60d1c00a82fb18e20da43378207041e)) (q (ReplayFast.packedGroup 6 0x20c6d585070dba1a4c05a40a38d6a00f400a8721014600748e489430a060faa051c6b5007a010434980150cf6028c28380c10236047427085e70ce5030601e830f000e06b405640a38d6a00f402086930dba005418787210cf6140c14380c105e60b2c1809045014603543398473207e089c30f87108183010401e86dd0d26001c18780b5819a02b609d8efa814b3274821403d808219ec00a803d067e1624286403d807a0102049c3f91d3900f601e867b068e00542c480070125028e7d3804d044e1aa404e4093800a024a01ec005007a07cc3e3403d807a027e00287c681173c3436c403d807a0052013c569003500661cc801a802b00641668015016a1dda00cc015004e0062044c74f018a0f2201fc4990da5009e01f8027011600fc013808905d219ec04f85411836142204fc03f01120bac16880270242013404f80ad056e0ac417482770cd6001c36f80a2813f02240138e3f01490226013803f0112022e624850681130054045803f059e19ac0448807158e01566ad83bb0f49009e01f82d1059e19c400a802708ce14dc8d1834705ce0ba423a8559100d009e01f867b004e1b7402a82e91de1015600a80270e42022c4034027807e0b3c0028007013e043c02a80270181027e002803f059e19ac00a808b0112240404f8d5a807f00547ae803f100e07cc56391e905f100fe01f80151eba001407880d70236047406e8693120103c600a81f3045a2b1a01fc03f01ae38fc00a8f5d014b0294403403f81ae047408d80151eba19ec01f869309c2140c3398551183e41aa01fc005002a3d7448080d7002a3d740878007000a1c8401f40d7802a0be405ac1f30169019e72c8e90802b019c0f58015061e001461c884e81ab084414f8de2819f1b2c39340cd8b0e0a62033c30f000a24046118015800a00541a38225234a29741218067004e0c3c42740c98cce1b1431340c1800a213a033c30f000a019c42740a386ce1bdc14c4067802a0c3c0d0850a804f009c5634015814600542218ac6802b088c00a82fb0cd60c3c033861c814b478c56340a3800a0c3c480409f87b62b1a049cb6517222c8c5f88871180502261258eed018a192c52686da80cf005433d8ac70b42019c1728db080cf088c44d830f04fe142a02ac891121e23ec48e843312f100fe1718a53148a28e44d9843314d9005601f8015067e010418786b30042015436a8eed113e187202ac03f002a007c19f8007008219ec002830f0d661ad402a802105c2192c12580670cda18b4291829880cf19cc30f8760807f005419f80210cce001c002830f00821ad400f86b300aa019c314824b0172028c01f40678cd21b2c0af852c80ab008c010805500ce1b4c36a92151dda18aa033c089005901560118667061600b402a8628805b008c010864b0c92092c06a401580ce0b841878015005a035c699402d85c20c3c016861c802b019c19f86b30082001c00a86d506ce031414d86290c5616b4224401582760052044c5a1120100b633d9031158d005619f806702c602941128223061e00140038089019a00b400a4089861e0014480833f0082192c12580310cf601cc01a84d109be2b1a038c6b50d6637842964067814a00fe02086670cd20bbc19f86b50d660894111830f000a001c81b850b1e92143401f92210ac614ac09d814b00ce378431440678c460334033802d805a04aa033c02d148a1e4c51c402d805a0c5a01fc6670616356c01f80559f321b6201fc64b0d9a092c01890ff02ce00540c88a2114ae375a00ac01514a6291451c89b310fe29b200acbcd14422fec0168a7116c9001600281eb007e010400a869718e20154065849504620adc8aa4055808200542d386970c86015410d840480ab00140f58007002a2384638804116520d1c01f82f50116125c13c82ad0de6013465083c10da100fe0028041002a190c4ba85a70d2e31c41a381eb0cf6015407a803f0196086413c809b037203fc01b403f808200fc00a4055800a010400a84970d2e31c40f5803f01961fdc24a8c810782015410c80ac80ab190c4ba85a70d2e19ec02a82e5009a297a02ac64311d606e404b8066807f169c34b8643043a101200ac005068e07ac01f867b000a01041a380150b121a6c284800500820d1c00a8c7103d621bc44980710aa2022410c88e900a90226002801518e2224c038804103d629741218055868e24e443788930aa200dc17691ee802b00140f58347002a00fe17a82cf00aa085a00ac00503d6005401f804595420134104403f807e0224900403f800a1a0c33d8007068e010436f8d3901120054087803f03d6032402282a5056e027c13b823301260302064c007007e022400286830cf60d1c02086df1a72005408781eb0c0e0306351882b0fb6221c6cc8c431049022633d8005068e010400a8c7103d6047441c82431a5221bc2a882e5100219cc1208055008a0adc04484e7016102263628e970c4d015634d803f0c39005602a800503d60d1c17d82d1002a00fc0038c7100821a6c0608045056e14243378c49011220e431686290046353a044c2630111030602a869b0a12001c002834703d600fc30382fb00aa0afc00a804118921a0c351882b10521f6c3c480c1050a04e42da863103a22ee2060cae917a62dcc57d865d1695024e6ce8d6107ea2c0a044d0ff0d0619ac36f8c4902ce) (ReplayFast.packedGroup 6 0x11642e484a3058622bc4f940bd962a2d6418d8c04811326f45518ab7153a1a8c251819907290206272905880e719dc4b7407195c627e2016c4f91872185c34d802d0d3201cc03885050b42226c33b83db07c6131c29b8d3301022d544114071805a1a6c0398c3909f2141434d86170d32168444d867707b60f8c0388081991603da038c69b00e101ce00a86e71872185c34d802d0d3213e42d080050cee01cc75a90610ef602040a38535067a1d3c16b80b9018a0acc33984b5148e148c11383910b31020627c83cb00e630e430b868302561a7441587db019d01ce61c86170d061a6c00a84f9005a01cc33b853b055e04ac044869c80e719dc29d82af0b4201c603980c8805b357c0168c390c2e1a6c28680150dc21d3419e869b0ac601c444f86d902ca0bfa038c68302561a7441887c5098e48840a580150dc21d3419e813b09f202041e5832f1136188c06991cf0942003405e868302561a74415877f0e8a005400280430342073c0888a26805b005437084f90cee01c401690611146150406e858102c2333206ec361067a1b842d08e7718420e8a038c4f90cee005437080711c21035e0a88ab480e3005419e84f91872185c02a876d0d060f2c197800502561a7441887c500e2035c1b1824b0062059c06e811909d2064a08cc9a9142e02f425189f881bb0e4c11340d78d6a13e41ed867701ae0e2c11340d780aa1b841488e870c92034c1ce82bb175d034e0d3811880e3185c19e83e307b6015437085a1040e0cbc1be839105223a1c325824b0062047c0b38070817b282450f900d13e501c6341869d10561dfc0d9863513f208d45e58bbf07f22e6a00bc341048a08fa00ac01509f20f746af401589f20054020869b000a034c75a906105ae005c1b483cb0b4204ac33b88e1040e1a643518673017a20ac25e87db09aa01c40b68fb681a7034c29b84c709f2168400a869b000a005c44d88e10d3234cc06b803102121dec41185610626347411340d78a6e131c02082d70ec2090c4ba8445137640d43d040d3802e13e400a80410d36001461c85a10cee034c75a906105ae185c0b440d389f20f6c417869b000a005412185a1116213e41ed889b062600dc00b804109f213a41b485a10cee238410383c9019202ec5b19067020a1bd4147852480832a840288208802f357c00a801700824812040c537098e1684040853116aa34ca020c4c70b4222c427c889b0cee1d9c2b187270082111431180d31a3a09ca069c7650e06473a00bcc390c2e005c9024071800a047200bc01509f20f6c6ad80050eda19dc34d81270626098411340159872185c00284f9079616840958071002a005c0de81b8802f0054095911f10561f6c00284f9079601c40da401580e200543358671000a13e41e585a1113604ac33b801707b20f84645875108821a8c41587950fb6034c06b8b7281a7136c2e287b71422034c55a40d795f62a9c5008b4b0aba0ed200bc07109f200541e5812b0d361a8c41587db002e033e06e85c502dd01c600a84f90b42226c0958ec507b60f8c645807100e61a8c044c82901ae02d418d8bcf0c6a29e2039c3c9011203140e6800e80e319dc00a86710b4213e41f1889b07b6322c762812b00e201cc29b86a3105620cc3a287951006035c05a80cf178a27e45b8855d0ed501ce33b86710cd616843a88d5b0892031403941bd8a72012a0dcd11f10561f6c0dc85c5142247dc55a41b9a23e20ac3bf8e9517c2298c57d8aa716e60d4467182590df5012e2208e7f091226ec249804a836b03740c384da82df2f0c31a8a6a82db2f745e983f91741005600a8d5e823b1a6c189402d89f2168475a9061023a192c016824b1d3d00562d084f9002a05ba07bc6731a6603dc1e48249018a003a086c42f02d9005600a9204819f18d44d88a6f14a227b452c4081819e3a1a00ac677024e168400a869b187213e4762886107c60f6c44d80050256137c274831302761a8c415877f021a356c040844d043606cc22981cf124d06ce51589b110b228da0d0c0b50c6a28ac42c89b0821b0924194810d006d00562d084f9002a05be34d86770193137c59540158256001427c85a11d8a19dc1a485a107b60f2c26f84e50ce61adc06486c50d8e10bc44f82330cee0d2409386830d3a20c43e2882b0fde1e540b78d5b046600520b7c269029605bc0bbcc1d063e0b24541416f968a2d645a88b61201e2cfa00ac0d7002a02d431a9017149505b631b8e8682d31a6418641478dce34e2095c6071871047644f8e87049603144ad40d781ae290a08dcc870391046644d80f081eb169c20240f18c96192406340dd977218d453140d78c6a2d12066cb590976276205aca370c6a2bca051c0a3160e1a3458f40a38d1e1a445f7409f8a763d22038c66f04da13e2020c071113d00f61718a76802b2f145e19013177d001600a8041000a0c3c2bc4005802a00f40ec8004807b028c04f4005802a00146f286dd00810016286803d002a010436f88ad000a31cc3e3403d802a001401e80b48183190c4758b3304820d9a05ac007002a08dc02040a398e6005201ec039109d005601e80a300821b7419f80150cf602d2051c015007a010436e80a3068e24e44568506814700f402086dd002a19ec05180b58b123bd428340a3802a2a7c01e830f00821a4c003867b014619c433782e90ea2)))) (q (q (q (ReplayFast.packedGroup 6 0xfa016c005011201c40168099010202a490e807c8153020404c8d8115c626c2040cc570101026604080890b6200b45818633182628da016c0810b6200b40448609126a01c434d913f013202a406682c101ae0d0412280e10326074c671877d0f12488c06e819503c20b540f540dd849a0b041a88c31205e071c824878102fe18dc141848b01b248244c990c081af34ac40b8d2c819b00b40408089126a01c489a8633012a28aa054c0810b6200b4044893500e22c0c3198095146d026604080890c1224d40168071171a18cc52880958682091407081eb0326035a044c0810c1e16c4380408180e2020404c80950112278c0e9807d0d0a06cc34f4099811202640668094813302540448685005a1a7c31989e3105607543ca868513d2276480b834d124a1bec06c90da812b0224342802d0d3e20d40408071012a26f404c8633119a2a5c515824500fa064c0548ab706f2035e16a81e0815318cc5158341156a2da44798aa6813318cc0288a2a812b00b40448071137a1a1434f882b0f2a2a5c545840101ae1f5a044ca8301020254044407d86820914104809b0132064c03e8c8b198a0d94078843d0c5502560168633139e2b9451b8c13163a227441588350efe1ebc04a4089950622ec4e781dd022242a2040c02d00e20224054808101ba278c0e980e11a550376016808901520204342802d0d3e20a43c482c1244618cc41a87af204201c44f181d301c234b452888a701b903861a08245018608240c9809b198a0db40704081937a2afc342869f106a1ebc41490210102093454b88cb119203763dc90cb12f6066c43340a9964a00b40448a83139e2b94847882b106a1dfc3d7822d012b044416e82df057e074c0ec4089811202a404a80cd8d0a1a7c415877f10b1025601686850d3e20d43d7882b0f2a278c3e689e906ee0dd406c89d9012a405a054c0890152273c5698b2503be423a054c02d15c90226016807110aa1a7c4158795150602240548a8b0fae035c4de408995322a243fd80890406052c1ff40a988022a2a050c97b04161ee2044c875153101ce1228dc4805b00b430785b103d900b600280730cf20284038853f20b200b455f808901ba2c92044c02d014201cc33c80710a7e416455f8a23227e07744574073814202a41a280890dc2034c0398685146101ce0c3807281130334016808901bb30d44f140cd805a2f8489f8a23022e01ca044c9d301122bfa054c0a1068a033437080a901a70d8409340a9819a1b84054834500e22a9c5418ab715161a1434f882b10661f6c4548803156a420455786630aee418a066c02d157d02a6038853d0f96225c3328661009601c40168abf050e2a9c54188bb15162ec455a40a1814202040168d2b0c6601c437086790a7e228c69681dd0e3628da02dc6e7067a14f435b865f0cca0d8439e89371cd639a436a83590c4632740d380a508d6016c1d140a1810218cc5318089136102063198a2a80a3110405587390cda0282025c2451866277c11d8ca4805b0014025802d03f2423c414902110561e540f9834500a2278c0e982b5018609c4119855501ba2d62028c9bd156a2adc1ad870f239a034c545404b805a07e458789cf162a152425d402d83f201c48478829204220ac3ca867f0882012c01684c70e4e1dbc2a1814b0d8606c41a5863706be18ac1198177019900b6025805100e21104847882b0fb61dfc040866d0156080c54587b7005902068478829204220ac3ca867f0ede39940a58543220a1b0c0d8834b0c6e0d7c4ec8a8b12762d2a028c9cf1506022457d404b80e2012c2d38225098e0202025c0710a72423c41490210cfe1ae4025866d0b3616b42d7876f1cca150c361834b010208b48478829063614e4415877f0b6218cc697820f145636ec19e815d067602a40288e44810308b4847882b0efe18cc0408a2a845b18cc51b41f980e207e429e88970cc21b9c1a2902d044a03dc5cb908f10561f6c33f85b1056a048c0c38c271852088c06181ed00e62ad481e8aa6844b39fc73286372339080e847882b0f2a3d4c2aa86370fa507e60388b9703e7423c0d9c1b3105501c62d8807083d7091490486471b8901c600280710369079e02990d1023d077616184a88373001400a81b903ba06d45718b1883bf20ac41a877f0f2a1ebc3ba41dd8372005450d41d99866369c06141d18cf2131c61d826a839b14442cb40c1982603020dec78b0efe16e467141b9837201c6318807105ed06e60028015036b033c55c41b38efe18cc0d941a1822a1eea0c9c5ad11e105be002913c82db0dc45a141698656314a050c0a1188d03860708af682cb09a40ac8d36828f33544b84127848a1474376411d8c862cca08ccaa10082011400f80231692046433781611d55046605589df089103de33c896e81bb2d5c2a480cc81a70d2c31b835e819f18c455140c9997e105c7ad40bd9a8628aa044c1170ca6255c34e408194c647fc4d84073a15213141618ad2802b1a6c03980150a1d00b684182dd12922bea00ac005005a00e400a854f056a23940398677068a051c37385a109f2091402886f50e063c841f380bb07463a1c91686cd079101ce00a802d11ca00e42a7807304660214002812b0cee168427c82450dea02ec04483cb0d4620ac41487950f9e020489f83c9091210bc05e80c9179e2bcc2aa8b448193) (ReplayFast.packedGroup 6 0x407c41587db030e428a034c069017a033c55c80690599033e0678069839e0f746a2810d156e1a8c557883310060f740348ab5137a06647bf410d87ba01a455a84f91a8a26f429f8679021a2abc45d86e71146130c34f86b7151620ac44581510fde429a086ca97029a2afc45d8aaf07ba1a7c414902110561fbc0348ab50aa6130c72f810d0a2905364de8197029a2abc3348667150600b455c83dd1e96036c30381ae829b0b4455b8aaf117626f4167844b1192232c3508983105620d43f787af06ee0d2c14086d70a86158c55a84c32022145c3f28481076205440a6893915160d0451582a71e750b464de819d155e16cc88b8ab50a862b42167c2cf0dbe2a9c3708a97156e26f41688aaf203e1afc41983cb10062c6c61b42d1956a26f45538a830d0a23ca167c6e1005a2ae454b86df156e0f744de8069033a2ad42d98aae809b013460c42858b3e171c38a862483fb00d401181fc83c327c455e41ab8d2a177491481e10c4a015c8b8408f9a02023c79241258ac62f2415183f682431a04142409d803e0b54755809c81a3128c05040af8a2240ca023c005023d00ae091812100a61dda014c2cf1e120b440148f730b2606aa014c029059e3c24168858d035500a601582cf1e12332c01490ab1252383c00f813f21fe3a22014cc2f05a20b3c0148f0880771094050402b80563db409d8e89199604fc70784e905cd00ae1718d8d08aa011c1e584a105c200ec05780831ee211bc1d683d5000a134c015801d1172049408a8e0e815f332c22a80d1059e3c2417490c5015d00ee6658d8d0f6a00ea170cccb1ed2363417084550e261f243ea87530e5609447bc8f650c4611e47b842e988fe11f47bc87631ee90b3e0c882ce85cf0014091403b8e1a00ea172c13313890b3e78482cf19950b4616880a085c31c1c01d42d185c202ec16887151ed90b461688f7305c7108466542e19c3a0b4666580e71e120b3e21b814301f6383a166c1ef0029063e2be8d3f031d0b2e019922f16921122158c6950a150ab60f78c390b4207bc762861b0a150a968f3877d0fda43d43d1883d18390a7e260811712c90a6e8e085cc83b306640ec4185822221640cc8184852708cc424851a851f116c258850307c90a163478687164d0a0e2748b94811b0a0c0028abd000a0a1455c808d0c162aea145c4df07d50a1610a821d18710a0e0028215043a30e40e7c02d1571000e0e780030631055e010815684f309e4141841d083232d2141cf33084a32c20ffcb23005a2c620eec5110ad502de37386b507021662058c1d303fd02864f98283011a2ecc05081b9173618c431a8bad03de2962050c0a101622baa050c0a1175a0f746a2808d176602845d683dd09f2074c0888c7481632e8408b808d076a2eca025c5a111660d041228c51015617ac6628c8b144a012c0f540a1811a00b45d9408d81622ea40468b6b05160a3c1428bb4811b0a4c050853f1856023440940a185260a3c5da80b1175202345d089f30332044c0ec8ba70142077440940a196d627cc57580b1175206740468bad051e2ed42fa88670a921ea43188ba7204202845cd40b181622dac0038a9d15d60b042818ba11aa22e8a058c9f30dc60a2c04686750536204c6aa80b1167e02dc54e429b811a2eb429e85b68527023462d428b811a204c1478bb515d60d4414940418d2a078200bc5a1048a13e400b8087008102360468282850b42443d49021221a2e8a046c08d17520a2c57540ed8d160c148859092811b023459f86e30a062e8414d8ba3051e2ed45758115058204cc73187310f1605144aa8ef303220d2c0768b6a811b0a140468506853b068c664429b97460a3c5da8aeb000a2a74099861b06222dac817829583a630e2149c34b0b462daa148c59f0c2a1a54674428f85060a3c5d08aeb05821a4c36e905f022a1df43c48ba312aa12fc3ef8a7a851f2bac2818ba905172e8c23689f2811b0a145d4828b14b227cc0cc811123be444c5d38785098e1d2470d817b029602343b78b9a85170a145d489f3033204448ef9113174e1e143a48803098e14dc4f98c2b0ed62daa142cba3050a140c5d04285800a3dec54e4283800a2a7213fcccf1a7d09e61a18cb882db28540b68199170509ce5c081991bb62e12125c24b082a108c65841c1838200140fe40d386821b84069426d9d5619bc055426b8ee610c4893846a80a30d0433b80510b42240c12288b30326331464582a31d5601cc3ce915e84c71cd4204426181720d9a12ec5e522c1070e64381c284a7117435b40f58c8603d2126c2930e6d092e793841d195d091e00f829c84870a5439b423f9bee32d409f8e78847b368c62584171b4108ee093840c846f38a463084171c4d08d62598710846303ec775422d9f564584369422582863c6a064c0c91eb1083e249864e841706ec00a42038d6246320fcccf31d4a04fc71841f393ee1ada0f6ce2d1c4e104c71441e18c2a1aba0efc5a51bbd077629c8c2a83b33c2c84591ae83ab3eac1f6840d078614aa007c5a1001d06ce1e58f968363094c7c4419b8d92449c2e34195832e28120c2d07302f505de90984b08007000c49382571c2d049e0c4870a81d704444d940dd82a247ea06bc1890b5503360278fae81531dcc384847281331ac40754089980638345d94081892a3102038c01d005e0fac8e4403f830a)) (q (ReplayFast.packedGroup 6 0x6c03bc08b051901d603c88f50d0a1a8403a8079005a261a03ac00510561dfc3a2807900ee01d446588f52106043c67181d304162544676888881a7091402580d280f301e448d82b9111201dc03a8197022205c43a3907110b223d20b9d097224504960888884822f04545ec407b87da0b3203cc0791332001c281807700ea01ec45e886d0dde237a03dc00700f6215c003807b022e1f8c3c3905f10b9045e08a90a310e501ee03d874720e21f74092811710b5049643c88c280f701dc03a811302f101e6002817300f201ec4678075111e061447c407b800a0a5c465807b024a404c03a82cb10e5049603b87f10fea1fa43a5812510a6264c439807b0986151417690a111b90a5e4ac88c511ce11b443b417380f225fc4b9895f098601dc03d80050a362adc3fa879b0dfa2d640b988ed0d2639a42a18e1e82e72604476895f00ee154c70f40798536266403c800500ee01d41508cdf0a720a5c1688199022605cc3a390710fba485c26b865b05ba22d41e788b685a301ec03a885710ca21a408a84a3079e136c3e884588597061447142a180f20cf437282a10e9a2f62150c079000a0cf4372874d00ea22f446f818510d901e64cf897d121223d403b807905920d54190879b108e44344b4429b80ee01d4002829b0542233c165890d0dfa1e643a4888f19da05e44a9810f16920b4433c853720b222aa168c633131a18d41ee894685971b84002833d12da223c467807700ea1d3463b89528543001415088ca8573001446542a18d26001403b807b05420b4415c82cb0246234c7348cdf034a148428f8ddc859719d437085371146234a15cc2a1059601dc15c42d1859601d40c242cb8d2618cc76888808543222403b82a10a6e30ac66f8899057331e409242a180ee01d415c817905421d1a15cc11712a10a863ee907121060b7432d84d711bd0a6e002829780ee01d455b887d0dde23b2145c2450e724134315424384862ada11fc067047d0a1e05c912e850b18c458c41a5834a272408a89b4824f049c204427f8c160282125c00502c9090e8898b588443001455b4211852e090a0acc9e103320b92015c0fd00560562097c12f149e269a069c5a10c52003c4dd829a80a30014189404b8096034c02842058b423d2a0efc1331ce9076612582f883ab231c84141d180123102045c89b0115069e08981d882eb0ef4145401b98da006a051c683014505960348abc80131914004415f93ba28820aac1df0a65051e217858f0ef904960888e1a823f268432d87ea8203168417540e783a6043c10540e5927a08841044073868201ca071c13b1d39033e3568695092a0a12045c0cf002d01ae035813f007f39442108e4280431ab4716401b8a7e29a200ac041052246e2001c6df0ac6228404585350cea1b7c35b808b0ac6000c60a80150d261b7c1938298802b022c2b18015239e00fc29a852f0042229444180c701c6488464e8c3b0cea1a4c5de8e130a06006c3568efa80370b4463e801b02d6053c06fca1f0c16286a045c00500060c4c00a8021015900fe2b18535091a124c20140218ac614d4080802105ce057c13440218042131c17340219876312401086750d2619ca010c6df0a6a00fc2b182a1002a473c452800d0c9630ec08082830a16047c1718021123e0844896403f8ac6000c61d86df17921b6433492211f3618a2013ce4909b1005601f80150ac61b7c36c88a501e1005601f856307ee19a429a852b07da305400280150006039c1898026807f00540458003007e037c1308287127a201a045c0031f6500fe00181a8802b000c2b186df0a6a0054072808b1afe0d048a486d9052e2d8c01f408b9f3a022a00ac6770006158c36f8535002a14bc29586690dae0a641938d38802b158c00a80030dbe1b645e4866924423e6c44f40158932188c32582870b42111c01f80df002a140c3df40eb875626da00ac5350cee1b7c35b828701d600540f78003000a22942b1853504fe0d22075c28710be00f201fc8a50ac62a3c66d8d8b2441000e45285630dbe00fc0018cbd034e05d40634003807e04942b182050dbe14d40018d251792051c36c8669166a14ac0af81590e3a00c47ca889f0596142a001c5630dbe228429a91cf05de08140ea856302aa188c00380e30e3a0ae4092813b02ca142c13481d102b21b341ce82fb029e088c0dc8003181a28b45338a3914b603ac1fc81331b810bee01e88d505eb1834050416589ea158c29a820505de001c38e813b02ca048c2858675182a0e1c77d41658ac60592177c287007e12d48e742b9a39e00fc0748287096900fe2b182050a6a00fc8e7848d02a900fe36f80bb018a158c102853502aa126401f86d90cbe0e32092c563040a14d417782f50a56111429a85630dbe081417782f50a5622941a286b70cbe1b5c0928bc9095632f431182b9185a473a17ccf371e5e105c65c42f5899e057a177c6df0a6a4884331905684b7096c0bd42ed9e2e3b9a136c14b04d90bae762801485d3112c0dc42e3898e14b45a48df918310b86349850a85a3131c77142cf928a32c2152c15105490b362e8892a854319ec6f741fb81f63cb406d41e99c6a03ba0e7c0051505072e3d99208835f107c63241a58226044453f414d8eda0a84108803103960692086c1ef002d033e2d080ab03d207ec5598447006d01a65578069154e) (ReplayFast.packedGroup 6 0x934356861904f7046c113424d8a06000c34986e30456046c321824c84df00142818123029d09ae281818684cb000c02e411b93ee046a131c9f70909094e4fb9056849327dc12941c393ee070a120c9f704c508764fb892e843727dc13d416f93ee05ba0ffc9f7177907964fb858883c327dc1c541c993ee0c520dfc9f7055d041e4fb8106837727dc31041b993ee32120d9c9f70a5106764fb903081ff27dc07f418b93ee35520bec9f7072d05c64fb889682b727dc451414993ee07220a2c9f704dd04e64fb839a826b27dc82c413193ee19ca096c69108ed04ae144877c81e33abc791814119fd039e2178384813f03ec87f84cb09d900b60168d5e8123062404f402d81ce00b40f7809101e2039a094c48f024d02460738005005a1a6c06b853f07ba31b40508f97044607d40f28dcf1266471c36880910a19040604886d081eb3a0472940e7805a168417540598a720172016c02d00b103864fb8de902dd016607080591631038600381fe812b06fc3bd4093822a06ca043c6d1014101b604a89df18a20904327406b822a12fc176406987a2028202ec0a100d201745fd40699422024c0888069117600b403581970c0620544c186a115c6476445781d3050220ac4148833058a0b1c174874520ea1ccc1fe8149028a05f4036806f031605c40ad873b0e7e433c86b82cd22fe0b8c09a83f106ba155c32a406b9176021c5be860303a60402034c50b00bb01740f081971421017604980690a06039c0028123010e0384356805d17a209943988145029204a458082c11b7e0f2c2118dfb21c601aa02ec08700d2140c04980e70ae604ac02e806d00de03d439887ab0fce0514099812d02622b7457c89cb1ef635d46a88653097e1f643f18659058a1d2c178815b0e761d0486782cd0ffa0fc41e683b709f6120c2ad82e306a60dda095c0690a06024c07381490e6203d6073877f21061f6c6ba8af881c337b45b190e318c2459c38a8e4e81b303641654069810e00140348bf516fe2ad45088b57033a03845fd893b17ae04e40e981b901ea04ac41d81ba82730b0c3c0834d161d03860028ab516ae021c5bf8a110ff20a6a034cbf5000a2ad4034829b161e2844034808701c2186c5bf82c1033a0d4414a878081c32c3c508808701c2205c5be40e183c21ae458782c11422021c0ce83510f0218cc09c81d301c229aa0f0c08716fd01a60028a11161e2fec571806882c327dc2af40e7822204544fe4087810e039c5fd80f5805a2fe2073c08717f6024c5878a1101ce487409540e781ce0a32049c0051569021e0028ab517ca021c59c8b0e810f021c2818bd6810f2f94043813b17fa0a5c34980931da22c32049cbfd052e1a4c05086e50266214c1888ed117ee08b404940878d7215ac00280f50a9a021c0b08a80810f03d42a686b90ad6021c08889cb02c304cc188813b1d45021e2a68689014205844e5813321061df483a850107f2021a0b0c54d0d1206642368e2b1f161ffc1a587450efe386c0bd82dd2226052c8c582bf15962a9451a40f58dca001455b8a0d16160b0442c81330efa09f43c48191061225545ac834b067a411a043c853141d01660028059005a27945718a92810316bc018824905a6021c0b0405980b21a6c2e7861d00b2020417a8d5f000a07840168aad0a7e173c34d80a104d603d20f0c02d17d6020402c82f51abe1b3c08785ab0b9e1a6c050840d01eb0fe4045c0511f9102060dc81d3000a016404089e3036902060e985cf0d36078202cc02d062e302c02c8607108a125c3b987f680b300b417f8c0713c6074c0dc86cf021e1a14016869f10561e543bf83191abe212c119901705f227dc42586970552169c04582490ce6200426f84970d2e02843b9808101ea087410d80590e5a1b4218cc02d18160c5e002802d0d36286c40b8164862703640c182ca861f106c05041e199060782186c41d01410c2e21180a084eb105c05042418482470413a43098d120d5483f4301832e21e4477886685e7458c55b40e793c6039c36742eb85d6357a09bc13718aa0bca071c13301c50b4e169833881e3074c00280f101790476192811c80e314f40384289a0ea1e24160828902660c242ec84fe85ff0014034411b82360352150c2a1073101ee03d8e8685fb399c7cb42fb8dae127c36a41ff805a1a6c03481ff15c6286a17ccacf10b2275a142c28515e103d634b80f485e7391c63384251c950bbe1418dd285db0b048418a7b0efa150c3c4863d07ed09e611f814f04f2109420c894518cd01d603a8d9285cf01d487742e580ea1baa171c0750e3d0b4603a8804859b01d437842cb80ea430207cc9bb041e124c07c8a3a852743d43f681510526307215cca7317250a8635686d0801b0034388429b85362c3c0028ab50a062f9459c8bd685372c3c5fe8005156a1b743498bf505362dfc41b877f10b2284214dc29717f213d45fe4297800a2ad458782c101420a5c5eb83d11ebd0a5e5f28b0f0a06001455a8bf508da2842146c93b17ad06ce0d982951119099608a894c8417094412b8f4c830b196c27e40f1990602d2048c53d0b06164428181850cee12bc4a782050b86373c0298c6d0cee024410580f10d31082e31482650db21a620c2c6771a7a0bcc35b407d80fa0382045c671057e0b7408785ab036e322a03cc01703a60b7c16d810f057e))) (q (q (ReplayFast.packedGroup 6 0xd426185530fd5003606f828502ea19f4258853f126a181c349800d0dba438c26f813b01aa0a84011818b04e60a6481d8261026639c206fc1750cfa0aa4142828f000a12c429f84a1126a181c1a58351069a2eac349800d0dba305417d84df01aa325c011825b0316052c06f8b59024a2a2a154cb8d04fe2e22150cbed04fe2faa14fd12b06da12e2142c1750cfa2c6413f8b1c83670bdc14241758a0600440ba8051053d05d61ee81b301ee18d40ba429f8b2613a4056429b861e3f4214bc50b0dc6142c15886ae851b124464b428180e200d2111c649044607d43d340a18852028213ec42b014109ee20980a084f31064050426f88420282037c06f014109ae20f80a084d31054050426787f202820b3c51102cd0176297805c84b714c402e425788760172127c44100b9088e222805c8417111c02e41f58ace01720aec15d00b907ae29b805c839714d402e416f982605ba0d8c2a9039505ee2d082fc82df0d040f5404b9136012a018c03102ae374a04ec09d02de36541278d9a82df082c0d8410187ba3a340508c6d03ea088c0808932826f05bc0bd8355026d09463568f1483b3076405041498d1e0a7a06ac14901a9046616182c1028902767a68d8304a23d5204dc963023100fe1a080810106026c2308037007e03f404e423d8c6200b60168c08846f00b46064089805a022201ec02d007908b6016884e843f00b43e3421d805a24420afc02d02bd06060168180843300b48524211805a23420ffc02d133507f60168bd483db00b45f841d5805a2d4a0e1c02d156107060168b90837700b45dd41b9805a2bd20d9c02d179906be01689fa835700b451041a1805a2a320cec02d1509066e0168aa882f700b457e4175805a29da0b9c02d180505c60168c1082df00b45f1416b805a2d1a0b1c02d16c905160168ad4826f00b45a64135805a2b0208dc02d1645033601689da819700b44df40c9805a282a063c02d13a102de0168bde814b04444d84071898e0172035c53d037d019609889df01560f1c1a080ab048a06ca02acb4900b900fe29f91c9126500d6295805c805f09a402e401f879e028200ec1970222096a00cc1730ed1005629e81708007028400e80150542005400180b3078a01c42e38055000600647d58565016600143b981fd035e317a00cc003002a007405082a11f56006471b82190195006630d80710d5a005400e80a10a060154002812310d607b200ac0030a0600541d4801d07ca006405040158a06007402a8015003e1ab40388005024602844358e4e803f0014281801d000615fc050801f164211aa00fc1230752007a00ac003003a028428180150752006630d80050246007a00ac003003a02842ee8fab0541000e00c861b0006349400e80a10a0600141508e4d13fe061c01f40038032186c09d801d0142140c00286e3000614f42c681ab0872384c13c40038032186c71b86931da20fdc00e850300aa000c371859907120a6400a802f042a238408d402f8ef2067419181f2802b028400283d9024600540cd801f830e04da00cc01f0d260fdc00e850300aa000c371801907ca14f42cc838900461d5408d40238ef208ac0ba816e80331a4c37180190eaa08b200cc01f003a006200fcd25003a028428180050dc61ab412e801f0b3214f41f2827c803f000c35686e30a061a4c30c811b1a4a09741fb801d0142015400283890542089c0e1921a803b140c002812300aa1a4c2c183f71a4a007c2c985030006001400e813b004601940c3802f112a00d40358bd315f61144500406b80ba13046e181d505021f8c58281970e96068412b817a806b2ddc572806b16e500be44a8a83152e2abc4de813314a9008e00280550a06298c5328a2b167228da00ec5830d26164c69280550d5a0fdc00f801d0b5a02dc77d401f892603a459a8728803b160c3498d25000a015428186ad04ba007430c861b11060fdc05080030dc6390411b875d0046007c268827b019a08f41288f8f229a0cac0dd40239f5e08f412882571f1e0704064401d8d26160c1fb850300aa000c8198023000640cc02a8f810b06220c281861b07ca0fac00e80a480471a4c01a802f0066008c1de83bf0c360f940dc821e80e3186470940579932144c682405580e207bc02a858300e2140c2c9858b0dc605143498003038604d402b80c6826b162c0028247043a062c16b40c78316058c0b540578eaa384a02ac0551c260e0c609824c80ab01c428180a10dc6015c0a282670a7a01541f282a080ab028400180550541015e03880030d26140c0e180a1018e0a841f28057048e15b2063c1ef00e102de34981fe80e304d415b813500e215fc69285030a7a16342c580b7093a031c30d828c818f001409180a1027609e205bc6b5233e031a038c0710d261b8c05f856505f600344c88599016e2d8a038c0a10a06031c00e802f081201c41f384b5054101c61568070818f0844063416b800a140c091813b014205ac3aa80df04de1ab4135823681bf037c050428d8a060f9415080a0850326f45048b39139d09f6091818703d906be3498e13049a072430c832b04562c4439b4135814204d42bf8d250b1614f429d81af07ca0a8470985e50bed06be00186930dc6186c01c811b045500fe01f8c63035e31aa01fc03f18dd09363498005048104d6371818b026a140c00186930dc6) (ReplayFast.packedGroup 6 0x6e1188e2e801300242b7801a806b003c286401b849e005e0388034802b0054132850c802b005c3c287e1002a02dc0028ebf02c9005e00a80b705c200f4116800502ca06ac00b82a502c50056116803d000a059400a801b02c605440d5401b8b4202ac1a08079085e2da43be87ed023d00560f684c3045a168401e800502ca0054055814700f100560b181ed098608b4002816503560054002816502c60b0c0f6803d045a0b74087801b02e60224561404b992e0bec0ee4037861e3854714403180620c3413c8cee80630a6c679402d80da012c8958031007e09145ce802d068201cc06185cd009e02040c98c8b006e3aac0b780fd02ba08dc2ce805106f605940d5811b029202da039c06d0062446c03e822c80db012c878893c80971ce41af849900e62e74025824514fa0b541af873909320d0419b81b10df240d412785cc8097091453e82d506820cdc0428738807f09145ce8341009619bc16a862d00da0cdc041803f010b025c37c820b1915020e122866f0c52277c039c93d206a0adc0d8406d848a012c337862913be18b45ce834122560cb40b4911d005e00fc104893d042601b407281cd09dd00fe01f809a809709141a08073186602e487882a30b9a24f4315803f887e00fa018c24b05b205c40ff81650682091402580d311d600c40e0863703a6071c08d407785821a2c205406b9f6a09d47db40659e22339c292814301f63892029cf052016144c804404780a6011a02dcd170a26347a021cfc119de09d47e2401b803607fc29d809102aa0f8c0218c8b00ed010e29d899d038205940d5816302be09940c08818802f16840328cd3002d00c627c827704e20adc37a40298106096a010c1051f99007e07e86f8801f00140108165005214f437381f3067a003c010801f024a00c408c877d0f12046c02d8043046e07b46a88955026e373c10f404383da04843c481191aa2255409b8043049e0a0202dc021003e00a408d81250a7a1b9c0f9833d00621df413288a1046e028c0f6804389860a22014c00f00510056149877c801f003c01081aa801f00140108165001e0494373805b0086444c841801502c206e200ac01502d5010e0028165068a0494373877d0f0a43d43a48253002a072c1168043021a05aa02dc021000a0594092805b0efa420c08d405b8042003c0028165024a1b9c035805b0396094a035c2df16ea00c202dd0f5068a1e143a4804302c6043411e404381ba21ec857401f804200140b2802100b6010c2a181250dce046c00f81af21061df43f680f704a606ec0e584c1203a208428b842f04da05aa00fc021001e016c08d82c1068a049437380f704a616041d1834b21061df43c287890fc2255400f81fc80b7008401e80438042046c06380210a86001403580430422032c0e18691026641bc0a8805b0341010e29e86e702b604940548043010a0752054c0c9010b130c53d4043824a420c3c287490efa1fb4410815104321bbc28c8043010a039a035c0050042150c092806b0151031e1328543000a0084092806b023602a605481350342070c1648355050902a608d80310efa05c43af81628063046416e400f80420ad4007803c803f007c26d400f8042003c15a821f1b9e142a007c00f056a00a6010803c801f00840078265046e0014092806b0052032c06480cd0d1a130c889812b018d00a601081ed001e14f40f0817d00d600140108265046e04943738029034205440ce8133059200c43a187d902f2428c042819b008602a413381fb1d3900c60d084c30fda43d4844851b063e150c21782330a8d00a613284c3046e1a340358125005205140959082805309942618237024a444c161877d0f0e0e84149802c801f0a4415982b5000a00a429d800f02fa04e40df8031237d00a61488021046e0acc00281250b4205ec007812318421db4014820718c238a418785db1c5a083c719429180420ad410f40218a06214c1888005024a008430d8123048f0a4471840218a06214c1888005024a048c1488e31048e389c1548021086238a413a8c60855309bc63042478a0600140918311024a214c1488e31224e38a4123802105430c3c63042478a06091c18880050b260bba148c2911c4e449c714830d18c10a4613582691c5a10c47144125800a04940c3428582663b720c2c1851db9098669183ef194508361068f331e860c3465a420d841a0c3c13c8cb8841b32c401d8f3682eb00ec13c82ce824b140c0028180820b3f3c2898ef8815f24d426f859f0d2a0f6c1f1860710a606b46a0820d006e04c407f810523720a4477d40398072140c33e800c813b2624186809c801b00e427284df001a1244281828f192e049412d400d962600e428188fd015e00e400686950c0e225401c850304e502be092802f015e05d4130830d1e62144c77042619922144c65941258072003434a8a91024a1be4084821d8b4e04c20baccb7061a3cd2092c607007200342818a9109620a3c01a81d104a900e609283dd001a00e401e4125805a143400689350b72087410f845b08ca169c316849717820054119817102c6092c4b581c0823f05cc80981ec806b07ac01a40f98cda16a2006c00d02ea19f400840df8a9a0d4408f400d82ea19f41478607001a2254333869301f2189a006c1750cfa0aa4006828502ea19f45d584b10a7e0a3c26f82550542)) (q (ReplayFast.packedGroup 6 0x47400480690316003477d811d021a0014270808880d3009401f8083000a00ac01b802111fa0474086803500d213a477d4037955e04745f38beb01a218cc5df8a650a7e062c504811100e500ae041800902a201fc13381250c0e00ac01285071d3a04cc01b80a503462c5201bc09919d6008404384e9006d020e03f802b0012009460281a317e62c9413381331d3a39bc82a840e80ff002403f8005157501fe0128c0117da2c742368a1e805700ac07d4069804a010e2588059023a093c03f402b81a600140048025026600ac0a88e9d04ce040406f846d01fd00ae00280c101ba11b407e400d81d2038a004c009022e00b406586b1024a00940028083001a00ac0218069012239745578a091b2e2c12048ca2301862afc1d98bf2801b0084002812911fa051c78e8f15001a09a47894083816e051c78e803b195500ae01580e4807f0094283402b94362c645f5863f18150026012802d024a30140158005156e271c58a8be702160b045628008805700940028083000a02dc09181471bd90096015803f000a02bc0918003004a17e409a8162807f00140578123000600fc630809b000a000c057803f0246024401085931df500fe41381a506a200fc08980f6805702bc015406b80d6339a098c24f02bd042e0628351162904260858109026100f601e880d01b903d650b80d113f1028e05180f480f315142a98c0480e703ec5828b5110a22f9a02bc07300f2015a039cd071ff60c347f74007800e01ca036c00700d900d6003803481d7001c14f403f800e03aa008c007007d000e001801082d309340084167800e05b20b2c0070571058e00381a882bf001c1454159800e0562067c0cf002104be003812e82b70a3c0084041808200420abc00706d90556003819e82a7001c12f41519c2600420a4c0071425051e0038272828b1ef40084143800e1f3209cc007143104de00389e0826b001c895412b9a4a0042092ce37002104860038f9c823f1cdc008411d8dba004208dc6e3002104663538010822f1a54008410d8d260042082c007138904060038b8281ff001c4f340fd800e27aa07dc00716ed03de0038b7281eb001c4db40e7800e0da2072c0071711038e00382bc81bf001c54a40dd800e2a6206ac00715c1034e0038ae4819b1ab400840cb8d5e0042064c00714a1031e0038ade818b001c5c240c3800e2e4a060c007170d02f635580108173001c4ea409f800e17f2021c09f140100f6003880f22ed00ae0088619052d00860028cef0276054c010877300860a0c1ab803d00221a942e080fe8043004400280b91e3204ec0a98dd1017a140c2c3802b0042017205ec007017206b478c40b999de050c69880fb1c5902de00381ac810b02ec0628491010902ae00881d90c0e1ab4128892304ea3c4a028c3a900a1028e05180ab157d02be2818010815b00440038cc28157001c00880a9032e000c0d680ab015a02bc00884b105e6184a057c0110c320742056c0110006181c02581d1036902ae00881971c262abc55d8267039e04ec0ef40a58022384c13380a48153001c54b40a584a23cda051c0110a06001c55b86b900d9027e2838bd3013e0044001800515562bfc003845116e5027e002800716e62a9c40b8afa8137449c2188e2704de38b204cc59311f901fe111807e812f186c008401b80360894678400f81fa01340b3825708dd001e003800f0a0d020e08b8ab6800f00441888006810300e447e814e800f004404084e518560044040800709d2140c47e80ac800f001c0418097014a28aa04bc0110102214c89384e91c5a02461508e2881070044429808109d2001c041861b07ba091c05e811103e1020e00880070102214c8938503010602440e78abb155e099c07140918c662c6450d846d17d5020e3198bfe8103004404086ad0a06020c04888fd096214fc04f8efa8123004404086190d5a021c3b9825d0d92189a045c235002102260f380d5044d020e00880810c32001c0c4840d0d5a140c04188fd010d020e00880070dca02043568f6b0c36079c30c8189081a139c0ab850301060aec7d38177010d02166728016810710d41ce40818022001c1888853112a19a4333808101060224101808481130044041831102763bec008808906fe08e2044c0110106020444a86670cd2214c18880070132021627685c702ae079c10b40838022140c8a980110a0638d4429831101dd020600888530622140c37282b503d23daa03fce73096101e618582691a1d016e02d803b04d609e4681405b80f2342c13d8d1280af400413a8d2080a7014c03e805700fe0c2c02d8c9e80ff3fd42898f0080af00ec135805680fb01f401d826b1a1101f668f830b1ff1014e1308c5d04de014a03cc26f061e3fca018c03119d600f6018803d1f9101ce1a0812e80db2abc54b8abf01be2a0a025c011015e177201ec03b1f8900d614c804b21ca325a016c619002100565ac8ab7140a1fe45f44011800a00d400886b9007a00b40af4011802200f40b882ad002900a603f8028807b00f428680110a16081407a83dd09f214fc08040518ee6005a008c0350022087c016800502bd013e34486c30a86154c01740198b7600642a18553029600ba008c011009e00d411480c10a19013e00a80111096143408e81e48023001400a850b0a7e08dc30e8011047607b401a82670115) (q (ReplayFast.packedGroup 6 0x7740068129004e00640ec8149004209fc0c5807902ce04bc07c8059005a075c4dc80a2801b01c402b80af007e077426e84cb09be00ac3b986f9001900fe01f86690ce2054401881c8807f015c05784df007b051c0ec402d9ec2331c13a8f62803713a4005c0150072053a001c00b000600b43fb800b006205a2001c00b00ae04ec0a88003003613a404080b7006f051c106401b80160544015800b00060434025801a804f0c0c258401983ba07640108079200a3ff413a8d22801f1dcc00b849b0add002e007800b0ae602da007c00f00ae0064274803903c5006600780190016068c0cc80fb017203f430881048033016c00280370155003e02d800f001615cc0ee80270276015c01584e90031009e00282630165006603881eb09da014400a400f80ae002c073800f09be138479680710082054c2a2807d029d003e02b80050016039c007853f09ce1394020803d028618bc0cc811101a237da007c0570016003c00c820d0332050a00ac015008608fa00cc0570016039c00c820c801f015c00580e70276003c01384e9047e023c078803b0aea32b2013c0570081003e02d80050ee6090409d801700ae002c0a98545004e0344317803f09da003c029403f80ae13a40a7803b1d25009e7a08ecd0346056200cc0190aea3fb401f8fe080333f7c7f5830d19f90056106806702ea053a005c00b015e0552005c0af001603ec00280148017002c0578b5901ce00146028ab700ae016c00c8027021e01540ee80791fb63fb41348fe1006f123c12040278bc6444c0a5877d2042013a00ccb1300723f8c12a8fed09ee04ec758400b815e002c00286bb00322ada005c0af044202bc0058019a2f22d640738057180a1a240248019004e1a242618079231e3fb47f486c304f219444214027980a0b6402b8b59005e052c01b83d323f61e5c3cd878d108e1b04361848b004e060c03a91f1162901260638ac512aa00bc693878a8017150c8bc800b01820a14063400b83ba01c40f5854305b2039c60286890d862104423877f0f5e090c1bb810f027a13b402b813b07523ac40ba8eac8003009c00080970015009e0248001039e18dc0a28e8718723e5c0e983cb016a0f741278afb0982045401340498002002e0088b188003001400580010151002e00080050d720d442e7863700da2abc55b813304ce046c0c283070a86154c3d681cb06ee06442cc8057027610c4760805d1d85000602f800b0d7218dc024805f00020b043c580628003017c00080650dfe211c03080f7015e03ec88680c480c30b04343859d00c2207a032c05f0582018e4aa80fa80c312fc07d405f80be176c2e980610016000431c863b0d0e0d440328ef300d21eac3d6877f0f86338c84185bd027e028202fc00b00020b0431c863b00be41940de806280bf000413f800b0b3a0b0434386b90c6e03ec13385df10161bfc1828049869603241af8164801718cc000c00101ca025c000863700161df43c48e87058203ec2e78133025a0fb42e985db02763b02005cce303a6025c61c40018002025c00582c10efa41c43c4805f20c9002e14a8ce28003000416086870092175c0058ef300be20440358e1909e2205c503406b8002012402f90711c71017e31d8639000201840058ef30bb6174c1a882c10f5a210c1bb83750f72060c153863504b20b6c3c187c502824244173827c80170d44005404986a20b04832800b8f161e343bf87ad1b21000600080e5028a0322000c2c10c761a1c1a8804900be000400580a7244640bc3c681db0f5a1d6c155837480930d4416086390c761a1c03290651de6175c10085d30bb601ac0c680690f561eb43bf881f0f860b7467180f30092076c3ab82d105ca01bc1d780a080d30ddc034837480d70fcc70c806982fe0362032c6ff0f1a211c3d686c306ee0c4c1ba40638b3a0b041a8868700ee0c1407681830f1e1e3440487ad0bbe0dd403180d88013033c004405d811a002202dc1190011016610a800880af0334004404b817a0022021c04304f200ec633404398de0c3c72540418082010c135826f1a01010e67e830b1fd501067ec8cf700763f7201fc279061a347a009c09d002500de55b815521ee2d62018c64d093604aa008c6330b62001451b8a83006a06cc0188b1501a61ae44e781110f822b4c0088131034e2bea01ac1b300622c5406986b9139e04443e08ad30022062c57d81a700b100c6069811b02c22b4c3fc89ce80570024066805b00ad00960018506804303ec09b8194803700d4021400d80a60172004c13b0012025c012800d0b3e171c00d867d0a0d006e0048097001a01042cf85c70d62045c010801b024a009401583a90ee61c5420380bf1a7e042402e80790a0e012c7e9402b8012025c018400d801200840f78097004a00ac0188287001900ae004802103de025c0e2840f013e08ba010c009012e2384081401b803603ea006c00d01dd006e00480970036167c2e38025007e012c27481f880372fb40048097024a2fcc0048097000a2c14557801b0c6e025403d401b85820d444ae81c701621902004c025016e001401586b900123bec1ab872500360084043826f1f56103c8b08cf119ea055c35e80648037002421880051df60d5c01586b9004a0a1c075820f04aa01ac27586bd003500ae01f8025010600140158037004212c429f88fd050e) (ReplayFast.packedGroup 5 0x15c0028001030e00040038003000a2afc5538aaf01522a0c18089bc800f000400580f70012001c008809301a9002e003800d162a046c0058009000e2c1400781450069003e51b89cf10f241f400e400b800e002a006c00700160024003829d1609002e0008afa8013001c0018b24800f000400380f70582354407d40078002000c0038bd30002420c3be878902663bcc0fb8a02800f420c3c287e11aea000c5f988171411000e01280018002015c00580af015a00da000c00d000e002406d8001022e015c6be8003009614fc0c581b7000a035c38a80bf013e322c08380228013001c0008117001a015c001800f09da002438a83b9017e004c6a083e31916041a009c00d000e003c27680090e2a02ec37a8051001602b491790ff0df208fc0038057015e02b407a814f0076218a004c01300120002009c00d000e003c276800b00ae02b491790ff0029003e00584e5005600043b983a500ae002c272802b0ee607ac0578e4d093a00cc64b86f900a5002e0038001022e02bc002800d000612c429f80d7036e250c645821c800f012c02b8005015e02b4006800309ce13a40038c19009a37a4005802b03b2003c00f801904aa004c00b401980ae000400587f6801f001c274800b0056007c042400b800e00140c487730166007c00b400780ae000400284e70016049c274800f1262000c05780ad03b205243198006801713a400780030682139c05780bb217a05dc005400f8096139c0f9400b8002001402b818909d202bc0158773006202cc029800e800302bc02b80030002016c005821b08621dcc893840d22c23eac0298331117d002e09d8057001600ac27480ad0029002e258853f000202b402b800b003213a401e4019896214fc000828d015a003402b802709da056c01c81470031002e056800d00ae3ee400f800b09d900667a28f3d0a263b92000c001002e0fb4001802f02ba07ac05680570096001400d8019004200a40ec8047009a004e016818b049204bc1948913002500b601080050052013402b80ad03b2000c02584b7008a07cc0978329002500a622d84b08043003402b84ed004e056a00cc001002e0fb401780ad00ae006200dc001002e0fb401780ad00ae021400cc02b09d23ee400a4001815a015c00c849b010a07d424f820d004204e40b382670002401c801803b1a2900660f5800d0032096c09d824f003500660018019068200340f5802900ae05741938c4f0ade047c0a6810d21fe006c0c780e10456022c5cc812080373eac056805712c2006c015401983d6012c0f9400d815e02dc02580570cd213742708005015e01c426f8003007e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31020 : (runProg 6 (evenMask 217) (s31020,get4 s31020 0) p31020).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h56 h64 h68 h76 h78 h79 h84 h91 h100 h107 h108 h117 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s31020 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3760,Z7825,(R u1 Z3 1)⟩,⟨Z932,(R (R (R Z5018 u56 56) u78 78) u120 120),Z932,Z932⟩,⟨Z1788,(R (R Z5844 u56 56) u120 120),Z1788,Z1788⟩,⟨Z2663,Z7084,Z2663,Z2663⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4099 u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5319 u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1990 7),(R Z6755 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3020 57),Z7203,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4374 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,(R (R Z5473 u91 91) u107 107),Z1358,Z1358⟩,⟨(R Z2214 u44 44),(R Z6854 u68 68),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3341,Z7372,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z713 7),Z4671,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1635,Z5632,Z1635,Z1635⟩,⟨Z2484,Z6950,Z2484,Z2484⟩,⟨Z3566,Z7612,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3837,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1009 84),(R (R (R Z5054 u56 56) u78 78) u120 120),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1831,(R Z6018 u68 68),Z1831,Z1831⟩,⟨(R u117 Z2758 117),Z7122,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z296,(R Z4220 u107 107),Z296,Z296⟩,⟨(R u71 Z1174 71),Z5367,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2030,(R Z6776 u68 68),Z2030,Z2030⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7252 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z4470 u100 100),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R Z1473 u61 61),(R Z5502 u91 91),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2325,(R Z6876 u68 68),Z2325,Z2325⟩,⟨Z3388,Z7455,Z3388,Z3388⟩⟩,⟨⟨(R u12 Z776 12),(R Z4921 u78 78),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1655,(R (R (R Z5669 u56 56) u100 100) u120 120),Z1655,Z1655⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6993 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3609,Z7677,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3882,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u117 Z1053 117),Z5224,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1905 117),(R Z6716 u68 68),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2850 u56 56),Z7147,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4278 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1239 57),Z5417,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2089 57),(R Z6797 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7276,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z551 12),Z4530,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u126 Z1535 126),(R Z5530 u100 100),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2396 u78 78),Z6898,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3449,Z7480,Z3449,Z3449⟩⟩,⟨⟨(R u65 Z843 65),(R Z4951 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1698 65),(R Z5724 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2589,Z7046,Z2589,Z2589⟩,⟨Z3651,(R Z7743 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4068 u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1104,Z5266,Z1104,Z1104⟩,⟨Z1957,(R (R Z6738 u28 28) u68 68),Z1957,Z1957⟩,⟨(R u121 Z2951 121),Z7182,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4334 u91 91) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1315,(R Z5437 u91 91),Z1315,Z1315⟩,⟨(R u108 Z2166 108),(R (R Z6829 u28 28) u68 68),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u126 Z3294 126),Z7300,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4596 u107 107),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1583,(R (R Z5578 u56 56) u120 120),Z1583,Z1583⟩,⟨Z2429,Z6921,Z2429,Z2429⟩,⟨Z3500,Z7543,Z3500,Z3500⟩⟩,⟨⟨(R u84 Z891 84),(R (R Z4982 u78 78) u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1757,(R (R Z5787 u56 56) u120 120),Z1757,Z1757⟩,⟨Z2640,Z7065,Z2640,Z2640⟩,⟨Z3713,Z7779,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3789,Z7835,(R u1 Z7 1)⟩,⟨Z943,(R (R (R (R Z5026 u56 56) u78 78) u107 107) u120 120),Z943,Z943⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5860 u56 56) u120 120),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2668,Z7092,Z2668,Z2668⟩⟩,⟨⟨Z262,(R (R (R Z4111 u56 56) u78 78) u120 120),Z262,Z262⟩,⟨(R u7 Z1145 7),Z5327,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1996 7),(R Z6759 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3030 57),(R Z7217 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4411 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1365 u28 28),(R (R Z5480 u91 91) u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),(R Z6860 u68 68),(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,⟨Z3355,(R Z7413 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4684 u56 56) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1640,(R (R Z5640 u56 56) u120 120),Z1640,Z1640⟩,⟨Z2489,Z6956,Z2489,Z2489⟩,⟨Z3572,Z7636,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3858,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1018 84),Z5198,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1842 u44 44),Z6162,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7130 u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),Z4246,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1203 u20 20),Z5380,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2054 u56 56),(R Z6782 u68 68),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u108 Z3114 108),Z7258,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z493,(R (R Z4480 u100 100) u107 107),Z493,Z493⟩,⟨Z1481,(R Z5509 u100 100),Z1481,Z1481⟩,⟨Z2339,Z6885,Z2339,Z2339⟩,⟨Z3425,Z7462,Z3425,Z3425⟩⟩,⟨⟨(R (R (R Z805 u76 76) u78 78) u79 79),(R (R Z4925 u78 78) u100 100),(R (R (R Z805 u76 76) u78 78) u79 79),(R (R (R Z805 u76 76) u78 78) u79 79)⟩,⟨Z1659,(R (R (R Z5690 u56 56) u100 100) u120 120),Z1659,Z1659⟩,⟨(R u121 Z2547 121),Z7011,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3614,Z7698,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3923,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u117 Z1067 117),Z5236,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1919,(R Z6720 u68 68),Z1919,Z1919⟩,⟨(R u117 Z2865 117),Z7155,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z334,(R (R Z4301 u56 56) u120 120),Z334,Z334⟩,⟨(R u57 Z1248 57),(R (R Z5422 u91 91) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2117 121),(R Z6804 u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3246,Z7281,Z3246,Z3246⟩⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),(R Z4556 u107 107),(R (R (R u12 Z572 12) u28 28) u44 44),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨(R Z1547 u78 78),Z5541,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2404,Z6902,Z2404,Z2404⟩,⟨Z3456,(R Z7502 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4956 u78 78) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1706,Z5741,Z1706,Z1706⟩,⟨(R Z2608 u118 118),Z7051,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3665,(R Z7752 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4079 u78 78),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1110,(R Z5284 u107 107),Z1110,Z1110⟩,⟨Z1968,(R Z6742 u68 68),Z1968,Z1968⟩,⟨(R u121 Z2956 121),Z7189,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4340 u91 91),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1320,(R Z5442 u91 91),Z1320,Z1320⟩,⟨(R u108 Z2177 108),(R (R Z6840 u28 28) u68 68),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3315 u120 120),Z7309,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z653,(R (R (R Z4611 u56 56) u107 107) u120 120),Z653,Z653⟩,⟨(R (R Z1602 u79 79) u91 91),Z5586,(R (R Z1602 u79 79) u91 91),(R (R Z1602 u79 79) u91 91)⟩,⟨(R (R Z2449 u79 79) u107 107),Z6925,(R (R Z2449 u79 79) u107 107),(R (R Z2449 u79 79) u107 107)⟩,⟨Z3506,(R Z7578 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z897,(R (R (R Z4988 u56 56) u78 78) u120 120),Z897,Z897⟩,⟨(R Z1761 u100 100),(R Z5801 u107 107),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2647,Z7070,Z2647,Z2647⟩,⟨Z3719,Z7788,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3818,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z969 u91 91),(R (R (R Z5033 u56 56) u78 78) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1817 u107 107),(R (R Z5872 u56 56) u120 120),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2689 u20 20) u56 56),Z7100,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨Z269,(R Z4116 u78 78),Z269,Z269⟩,⟨(R u71 Z1158 71),Z5344,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2012 71),(R Z6764 u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3034 57),Z7232,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u12 Z452 12),Z4420,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u84 Z1438 84),(R Z5486 u91 91),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2295,(R Z6866 u68 68),Z2295,Z2295⟩,⟨Z3373,(R Z7444 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z758,(R (R Z4698 u56 56) u120 120),Z758,Z758⟩,⟨Z1644,(R (R Z5650 u56 56) u120 120),Z1644,Z1644⟩,⟨(R u108 Z2497 108),Z6971,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3579,(R Z7645 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3862,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 (R Z1022 u68 68) 84),(R Z5209 u91 91),(R u84 (R Z1022 u68 68) 84),(R u84 (R Z1022 u68 68) 84)⟩,⟨Z1873,Z6470,Z1873,Z1873⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z7135 u28 28),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u7 Z316 7),Z4260,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1209 84),(R Z5388 u107 107),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z6786 u68 68),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u126 Z3202 126),Z7263,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4494 u100 100),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1490,Z5514,Z1490,Z1490⟩,⟨(R Z2346 u125 125),Z6889,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3433,Z7468,Z3433,Z3433⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R (R (R Z4934 u56 56) u78 78) u120 120),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨(R u1 Z1672 1),(R (R (R Z5699 u56 56) u100 100) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2560,Z7038,Z2560,Z2560⟩,⟨Z3620,Z7718,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3963 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1079,(R (R Z5244 u56 56) u120 120),Z1079,Z1079⟩,⟨Z1928,(R Z6725 u68 68),Z1928,Z1928⟩,⟨(R u57 Z2939 57),Z7165,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4308,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1271 121),(R Z5426 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2131 u107 107),(R Z6812 u68 68),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3257,Z7290,Z3257,Z3257⟩⟩,⟨⟨Z609,(R (R Z4579 u56 56) u120 120),Z609,Z609⟩,⟨Z1560,(R (R (R Z5556 u56 56) u107 107) u120 120),Z1560,Z1560⟩,⟨Z2412,Z6909,Z2412,Z2412⟩,⟨Z3471,Z7510,Z3471,Z3471⟩⟩,⟨⟨Z859,(R (R Z4964 u78 78) u91 91),Z859,Z859⟩,⟨Z1726,(R Z5753 u107 107),Z1726,Z1726⟩,⟨Z2619,Z7056,Z2619,Z2619⟩,⟨Z3675,(R Z7761 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4086 u78 78) u107 107),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1124 u118 118),(R (R Z5300 u56 56) u120 120),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z1974 u118 118),(R Z6747 u68 68),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2963 121),Z7193,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4350 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1328,(R Z5458 u91 91),Z1328,Z1328⟩,⟨Z2202,(R (R Z6845 u28 28) u68 68),Z2202,Z2202⟩,⟨Z3321,Z7334,Z3321,Z3321⟩⟩,⟨⟨(R Z673 u30 30),(R Z4618 u107 107),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1606,(R (R Z5605 u56 56) u120 120),Z1606,Z1606⟩,⟨(R (R Z2453 u79 79) u107 107),Z6932,(R (R Z2453 u79 79) u107 107),(R (R Z2453 u79 79) u107 107)⟩,⟨Z3522,(R Z7591 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u84 Z904 84),(R (R Z4994 u78 78) u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1767,(R (R (R Z5814 u56 56) u107 107) u120 120),Z1767,Z1767⟩,⟨Z2655,Z7074,Z2655,Z2655⟩,⟨Z3737,Z7800,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3825,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1001 84),(R Z5041 u78 78),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1824,(R (R Z5990 u28 28) u68 68),Z1824,Z1824⟩,⟨(R u84 Z2701 84),Z7109,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z289,Z4199,Z289,Z289⟩,⟨(R u71 Z1167 71),Z5351,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2019 71),(R Z6771 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3069 u91 91) u107 107),(R Z7248 u28 28),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨Z465,(R (R Z4458 u56 56) u120 120),Z465,Z465⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5496 u56 56) u91 91) u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6871 u68 68),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3382,(R Z7448 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z4723 u56 56) u120 120),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1651,(R Z5657 u100 100),Z1651,Z1651⟩,⟨Z2504,Z6980,Z2504,Z2504⟩,⟨Z3595,Z7667,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z35,Z3868,Z35,Z35⟩,⟨Z1028,(R Z5220 u91 91),Z1028,Z1028⟩,⟨(R Z1897 u53 53),Z6654,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2842,Z7140,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z321 71),Z4272,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1222,(R (R Z5405 u56 56) u120 120),Z1222,Z1222⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z6791 u68 68),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3211,Z7270,Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R Z4510 u100 100),(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨(R Z1498 u125 125),Z5519,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 Z2382 126),Z6893,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3443,Z7474,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z823 1),(R Z4945 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1689 65),(R (R Z5714 u56 56) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u54 Z2573 54),Z7042,(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3644,(R Z7735 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4060 u78 78),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u54 Z1089 54),(R (R (R Z5255 u56 56) u100 100) u120 120),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R Z1946 u46 46),(R Z6734 u68 68),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z2946 57),Z7176,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4320 u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1288,(R Z5433 u91 91),Z1288,Z1288⟩,⟨(R (R Z2160 u44 44) u58 58),(R (R Z6819 u28 28) u68 68),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R Z3261 u125 125),Z7296,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z623,(R Z4591 u107 107),Z623,Z623⟩,⟨Z1577,(R (R Z5569 u56 56) u120 120),Z1577,Z1577⟩,⟨Z2423,Z6917,Z2423,Z2423⟩,⟨Z3489,(R Z7523 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R Z885 u20 20),(R (R (R Z4976 u56 56) u78 78) u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1744,(R (R Z5771 u56 56) u120 120),Z1744,Z1744⟩,⟨Z2629,Z7060,Z2629,Z2629⟩,⟨Z3707,Z7771,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4092 u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1128 u118 118),(R (R Z5311 u56 56) u120 120),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1981 7),(R Z6751 u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7197,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4363 u91 91),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1338,(R Z5465 u91 91),Z1338,Z1338⟩,⟨Z2209,(R Z6849 u68 68),Z2209,Z2209⟩,⟨Z3327,(R Z7357 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4644,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5623 u107 107),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2476 u44 44) u46 46),Z6937,(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,⟨Z3547,(R Z7596 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z908,(R (R (R Z5009 u56 56) u78 78) u120 120),Z908,Z908⟩,⟨Z1773,(R (R Z5825 u56 56) u120 120),Z1773,Z1773⟩,⟨Z2659,Z7079,Z2659,Z2659⟩,⟨Z3754,Z7809,Z3754,Z3754⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3762,Z7826,(R u1 Z4 1)⟩,⟨(R Z938 u20 20),(R Z5020 u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1790,(R (R Z5850 u56 56) u120 120),Z1790,Z1790⟩,⟨Z2664,Z7086,Z2664,Z2664⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4100 u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5324 u56 56) u91 91) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1992 7),(R Z6756 u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3021 57),Z7204,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4386 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1361,(R (R Z5476 u91 91) u107 107),Z1361,Z1361⟩,⟨(R u108 Z2280 108),(R Z6856 u68 68),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3351,Z7375,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z714 7),Z4674,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1637,Z5633,Z1637,Z1637⟩,⟨(R u108 Z2485 108),Z6952,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3568,Z7618,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3840,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1011 84),(R (R (R Z5055 u56 56) u78 78) u120 120),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1834,Z6030,Z1834,Z1834⟩,⟨(R u117 Z2761 117),Z7123,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R Z297 u78 78),Z4224,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u71 Z1175 71),(R (R Z5370 u56 56) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2041,(R Z6777 u68 68),Z2041,Z2041⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z7254 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z489 u76 76) u78 78),(R Z4472 u100 100),(R (R Z489 u76 76) u78 78),(R (R Z489 u76 76) u78 78)⟩,⟨Z1474,(R (R (R Z5506 u56 56) u91 91) u120 120),Z1474,Z1474⟩,⟨Z2332,(R Z6881 u68 68),Z2332,Z2332⟩,⟨Z3390,Z7458,Z3390,Z3390⟩⟩,⟨⟨(R u12 Z777 12),(R (R Z4922 u78 78) u91 91),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1656,(R (R (R (R Z5677 u56 56) u100 100) u107 107) u120 120),Z1656,Z1656⟩,⟨(R u121 Z2541 121),(R Z6994 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3610,(R Z7689 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3883,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u117 Z1056 117),(R (R Z5232 u56 56) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1909 117),(R Z6717 u68 68),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2862 117),Z7150,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4279 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1242 57),(R Z5418 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2095 57),(R Z6799 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7277,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z557 12),Z4532,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u126 Z1539 126),(R Z5531 u100 100),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2401,Z6899,Z2401,Z2401⟩,⟨Z3451,Z7481,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4952 u78 78) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1700 65),(R (R Z5729 u56 56) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2590,Z7047,Z2590,Z2590⟩,⟨Z3654,(R Z7746 u28 28),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4074 u78 78) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1105,(R (R Z5274 u56 56) u120 120),Z1105,Z1105⟩,⟨Z1961,(R Z6739 u68 68),Z1961,Z1961⟩,⟨(R u121 Z2952 121),Z7183,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4335 u91 91) u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1316,(R Z5438 u91 91),Z1316,Z1316⟩,⟨Z2171,(R Z6832 u68 68),Z2171,Z2171⟩,⟨(R u126 Z3302 126),Z7301,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4598 u107 107),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1588,Z5580,Z1588,Z1588⟩,⟨Z2430,(R Z6922 u28 28),Z2430,Z2430⟩,⟨Z3501,Z7549,Z3501,Z3501⟩⟩,⟨⟨(R u84 Z892 84),(R Z4984 u78 78),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1758,Z5788,Z1758,Z1758⟩,⟨Z2644,Z7066,Z2644,Z2644⟩,⟨Z3715,Z7780,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3792,Z7846,(R u1 Z10 1)⟩,⟨(R u84 Z944 84),(R (R Z5027 u78 78) u107 107),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1814 u100 100),(R (R Z5861 u56 56) u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2669,Z7095,Z2669,Z2669⟩⟩,⟨⟨Z264,(R (R (R Z4112 u56 56) u78 78) u120 120),Z264,Z264⟩,⟨(R u7 Z1146 7),(R (R Z5337 u56 56) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1997 7),(R Z6761 u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3031 57),Z7220,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4412 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1431 84),(R Z5481 u91 91),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108),(R Z6861 u68 68),(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108)⟩,⟨Z3357,Z7417,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z722 7),Z4686,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1641,Z5642,Z1641,Z1641⟩,⟨(R u108 Z2491 108),Z6957,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3574,Z7637,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3859,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 (R Z1019 u68 68) 84),(R (R Z5205 u56 56) u120 120),(R u84 (R Z1019 u68 68) 84),(R u84 (R Z1019 u68 68) 84)⟩,⟨(R Z1843 u44 44),Z6202,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7131 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z305 7),Z4247,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5381,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R Z2055 u56 56),(R (R Z6783 u28 28) u68 68),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u108 Z3116 108),Z7259,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u12 Z496 12),(R Z4482 u100 100),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1484,Z5511,Z1484,Z1484⟩,⟨(R Z2342 u125 125),Z6886,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3427,Z7463,Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u79 79),(R Z4927 u78 78),(R (R (R Z806 u76 76) u78 78) u79 79),(R (R (R Z806 u76 76) u78 78) u79 79)⟩,⟨(R u1 Z1663 1),(R Z5693 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2548 121),Z7022,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3615,Z7699,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3939 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1070,(R Z5238 u107 107),Z1070,Z1070⟩,⟨Z1924,(R (R Z6721 u28 28) u68 68),Z1924,Z1924⟩,⟨(R u117 Z2866 117),Z7156,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4303 u56 56) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1250 57),(R Z5423 u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2119 121),(R (R Z6808 u28 28) u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3254,Z7282,Z3254,Z3254⟩⟩,⟨⟨Z599,Z4560,Z599,Z599⟩,⟨Z1553,(R (R Z5548 u56 56) u120 120),Z1553,Z1553⟩,⟨Z2406,Z6903,Z2406,Z2406⟩,⟨Z3458,Z7503,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4958 u78 78) u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1712,(R (R Z5744 u56 56) u120 120),Z1712,Z1712⟩,⟨(R Z2611 u118 118),Z7052,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3666,(R Z7753 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z4082 u78 78),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1114,(R (R Z5289 u56 56) u120 120),Z1114,Z1114⟩,⟨(R Z1971 u118 118),(R Z6743 u68 68),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2957 121),Z7190,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z386 u68 68),(R Z4342 u91 91),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1322,(R (R (R (R Z5451 u56 56) u91 91) u100 100) u120 120),Z1322,Z1322⟩,⟨Z2180,(R (R Z6841 u28 28) u68 68),Z2180,Z2180⟩,⟨Z3317,Z7320,Z3317,Z3317⟩⟩,⟨⟨Z654,(R Z4614 u107 107),Z654,Z654⟩,⟨(R Z1603 u79 79),(R (R (R Z5595 u56 56) u100 100) u120 120),(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨(R (R Z2450 u79 79) u107 107),Z6926,(R (R Z2450 u79 79) u107 107),(R (R Z2450 u79 79) u107 107)⟩,⟨Z3517,Z7582,Z3517,Z3517⟩⟩,⟨⟨(R u84 Z901 84),(R Z4990 u78 78),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1762 u100 100),(R (R (R Z5804 u56 56) u107 107) u120 120),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2649,Z7071,Z2649,Z2649⟩,⟨Z3722,Z7789,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3821,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z997 84),(R Z5036 u78 78),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1819,(R Z5958 u68 68),Z1819,Z1819⟩,⟨(R (R Z2691 u20 20) u56 56),Z7101,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨Z270,(R Z4118 u78 78),Z270,Z270⟩,⟨(R u71 Z1161 71),Z5346,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2013 71),(R Z6765 u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3045 121),Z7235,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4422 u100 100),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R Z1443 u76 76) u91 91),(R Z5487 u91 91),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨Z2310,(R Z6867 u68 68),Z2310,Z2310⟩,⟨Z3375,(R Z7445 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u12 Z759 12),(R (R Z4699 u56 56) u120 120),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1646,(R (R Z5651 u56 56) u120 120),Z1646,Z1646⟩,⟨(R u108 Z2498 108),(R Z6972 u28 28),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3589,(R Z7646 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3863,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R Z5211 u91 91),Z1023,Z1023⟩,⟨Z1893,(R Z6546 u28 28),Z1893,Z1893⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z7136 u28 28),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4266 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1213 84),Z5391,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2078 u100 100),(R Z6787 u68 68),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u126 Z3203 126),Z7265,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u12 Z503 12),(R (R (R Z4502 u56 56) u100 100) u120 120),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R Z1495 u125 125),Z5515,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2347 u125 125),Z6890,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3437,Z7469,Z3437,Z3437⟩⟩,⟨⟨Z811,(R Z4935 u78 78),Z811,Z811⟩,⟨(R u1 Z1674 1),(R (R (R Z5705 u56 56) u100 100) u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u54 Z2561 54),Z7039,(R u54 Z2561 54),(R u54 Z2561 54)⟩,⟨Z3621,Z7720,Z3621,Z3621⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4056 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1082,Z5245,Z1082,Z1082⟩,⟨Z1931,(R Z6731 u68 68),Z1931,Z1931⟩,⟨(R u57 Z2940 57),Z7170,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4315 u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1279 121),(R (R (R Z5428 u56 56) u91 91) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2136,(R Z6813 u68 68),Z2136,Z2136⟩,⟨(R Z3258 u125 125),Z7293,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z615,Z4583,Z615,Z615⟩,⟨Z1562,(R Z5557 u107 107),Z1562,Z1562⟩,⟨Z2413,Z6910,Z2413,Z2413⟩,⟨Z3472,Z7513,Z3472,Z3472⟩⟩,⟨⟨Z864,(R (R Z4965 u78 78) u91 91),Z864,Z864⟩,⟨Z1729,(R (R (R Z5758 u56 56) u107 107) u120 120),Z1729,Z1729⟩,⟨Z2620,Z7057,Z2620,Z2620⟩,⟨Z3689,(R Z7766 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4087 u78 78) u107 107),Z194,Z194⟩,⟨(R Z1125 u118 118),Z5301,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z1975 u118 118),(R Z6748 u68 68),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7194,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4358 u56 56) u91 91) u120 120),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1331,(R (R (R Z5461 u56 56) u91 91) u120 120),Z1331,Z1331⟩,⟨Z2204,(R (R Z6846 u28 28) u68 68),Z2204,Z2204⟩,⟨Z3322,Z7337,Z3322,Z3322⟩⟩,⟨⟨(R Z674 u46 46),Z4623,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1614,(R (R Z5614 u56 56) u120 120),Z1614,Z1614⟩,⟨Z2454,Z6933,Z2454,Z2454⟩,⟨Z3524,(R Z7592 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u84 Z905 84),(R (R (R (R Z4999 u56 56) u78 78) u100 100) u120 120),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1768,(R (R (R Z5815 u56 56) u107 107) u120 120),Z1768,Z1768⟩,⟨Z2656,Z7075,Z2656,Z2656⟩,⟨Z3739,Z7801,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1003 84),(R (R (R Z5044 u56 56) u78 78) u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1825,(R Z6002 u68 68),Z1825,Z1825⟩,⟨(R u84 Z2707 84),Z7112,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z292,Z4212,Z292,Z292⟩,⟨(R u71 Z1169 71),(R Z5352 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2021 71),(R Z6772 u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3071,(R Z7249 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z476,(R (R Z4459 u56 56) u120 120),Z476,Z476⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5498 u91 91),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6872 u68 68),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3384,(R Z7450 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z772,(R (R Z4724 u56 56) u120 120),Z772,Z772⟩,⟨Z1652,(R (R (R Z5660 u56 56) u100 100) u120 120),Z1652,Z1652⟩,⟨Z2507,Z6985,Z2507,Z2507⟩,⟨Z3596,Z7673,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1046 u53 53),(R Z5221 u91 91),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1899,(R Z6713 u68 68),Z1899,Z1899⟩,⟨Z2843,Z7142,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z322 71),Z4274,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1225 84),(R (R Z5409 u56 56) u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z6794 u68 68),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3230,Z7272,Z3230,Z3230⟩⟩,⟨⟨(R (R (R (R Z544 u76 76) u79 79) u91 91) u107 107),(R Z4518 u107 107),(R (R (R (R Z544 u76 76) u79 79) u91 91) u107 107),(R (R (R (R Z544 u76 76) u79 79) u91 91) u107 107)⟩,⟨(R Z1499 u125 125),Z5520,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2386 126),Z6894,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3445,Z7476,Z3445,Z3445⟩⟩,⟨⟨(R u1 Z825 1),(R Z4946 u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1692 65),Z5715,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2576,(R Z7043 u28 28),Z2576,Z2576⟩,⟨Z3645,(R Z7736 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4062 u78 78) u91 91),Z88,Z88⟩,⟨(R u54 Z1092 54),(R Z5256 u100 100),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1951,(R Z6735 u68 68),Z1951,Z1951⟩,⟨(R u57 Z2947 57),(R Z7178 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4322 u91 91) u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5434 u91 91) u107 107),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6823 u68 68),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R Z3263 u125 125),(R Z7297 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z625,(R Z4592 u107 107),Z625,Z625⟩,⟨Z1578,Z5571,Z1578,Z1578⟩,⟨Z2425,Z6918,Z2425,Z2425⟩,⟨Z3491,(R Z7524 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R Z887 u20 20),(R Z4977 u78 78),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1746,(R (R Z5776 u56 56) u120 120),Z1746,Z1746⟩,⟨Z2632,Z7061,Z2632,Z2632⟩,⟨Z3708,Z7773,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4094 u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,(R Z5313 u91 91),Z1129,Z1129⟩,⟨(R u7 Z1984 7),(R Z6752 u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7199,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4364 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1339,(R (R (R Z5470 u56 56) u91 91) u120 120),Z1339,Z1339⟩,⟨(R Z2210 u44 44),(R Z6850 u68 68),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3333,(R Z7359 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4662 u56 56) u120 120),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5624 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6938,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3550,Z7599,Z3550,Z3550⟩⟩,⟨⟨Z909,(R Z5010 u78 78),Z909,Z909⟩,⟨Z1777,(R (R Z5835 u56 56) u120 120),Z1777,Z1777⟩,⟨Z2660,Z7080,Z2660,Z2660⟩,⟨Z3756,Z7810,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,Z7830,(R u1 Z5 1)⟩,⟨(R Z940 u20 20),(R (R Z5022 u78 78) u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1791,(R (R Z5851 u56 56) u120 120),Z1791,Z1791⟩,⟨Z2665,Z7088,Z2665,Z2665⟩⟩,⟨⟨Z247,(R Z4102 u78 78),Z247,Z247⟩,⟨(R u7 Z1141 7),(R Z5325 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1993 7),(R Z6757 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3022 57),Z7208,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4392,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1363 u28 28),(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R (R Z2289 u100 100) u107 107) 108),(R Z6857 u68 68),(R u108 (R (R Z2289 u100 100) u107 107) 108),(R u108 (R (R Z2289 u100 100) u107 107) 108)⟩,⟨Z3352,Z7390,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4682 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1638,(R (R Z5635 u56 56) u120 120),Z1638,Z1638⟩,⟨(R u108 Z2486 108),Z6953,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3569,Z7620,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3841,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1014 84),(R Z5196 u100 100),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1837,Z6122,Z1837,Z1837⟩,⟨(R u117 Z2764 117),(R Z7128 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R Z298 u78 78),Z4232,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1182,Z5376,Z1182,Z1182⟩,⟨Z2052,(R Z6779 u68 68),Z2052,Z2052⟩,⟨(R u108 Z3105 108),(R Z7255 u28 28),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4474 u100 100),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1475,(R (R (R Z5507 u56 56) u91 91) u120 120),Z1475,Z1475⟩,⟨Z2334,(R Z6883 u68 68),Z2334,Z2334⟩,⟨Z3417,Z7459,Z3417,Z3417⟩⟩,⟨⟨Z782,(R Z4923 u78 78),Z782,Z782⟩,⟨Z1657,(R (R Z5678 u100 100) u107 107),Z1657,Z1657⟩,⟨(R u121 Z2542 121),(R Z6995 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3611,(R Z7690 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3885,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u117 Z1058 117),Z5233,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1911 117),(R Z6718 u68 68),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2863 117),Z7152,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z332 71),Z4283,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1244 57),(R (R Z5419 u91 91) u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2097 57),(R Z6800 u68 68),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3242,Z7278,Z3242,Z3242⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),(R (R Z4542 u56 56) u120 120),(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨(R u126 Z1541 126),(R (R Z5539 u56 56) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2402,Z6900,Z2402,Z2402⟩,⟨Z3452,Z7486,Z3452,Z3452⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4953 u78 78) u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1701 65),(R (R Z5735 u56 56) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2602,Z7048,Z2602,Z2602⟩,⟨Z3656,(R Z7749 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4075 u78 78) u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1107,(R (R (R Z5282 u56 56) u107 107) u120 120),Z1107,Z1107⟩,⟨Z1963,(R Z6740 u68 68),Z1963,Z1963⟩,⟨(R u121 Z2953 121),Z7185,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4338 u91 91),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1317,(R (R (R Z5440 u56 56) u91 91) u120 120),Z1317,Z1317⟩,⟨(R u108 Z2173 108),(R Z6833 u68 68),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u126 Z3303 126),Z7305,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4602 u107 107),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1594,(R (R Z5584 u56 56) u120 120),Z1594,Z1594⟩,⟨Z2435,Z6923,Z2435,Z2435⟩,⟨Z3503,(R Z7568 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u84 Z894 84),(R Z4985 u78 78),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1759 u100 100),(R (R (R Z5793 u56 56) u107 107) u120 120),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2645,Z7068,Z2645,Z2645⟩,⟨Z3716,Z7782,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3795,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z947 84),(R Z5029 u78 78),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5866 u56 56) u120 120),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2674,Z7096,Z2674,Z2674⟩⟩,⟨⟨Z267,(R Z4114 u78 78),Z267,Z267⟩,⟨(R u7 Z1148 7),Z5338,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2007 71),(R Z6762 u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3032 57),Z7221,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z436,Z4415,Z436,Z436⟩,⟨Z1433,(R Z5482 u91 91),Z1433,Z1433⟩,⟨(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108),(R Z6863 u68 68),(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108)⟩,⟨Z3359,Z7428,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z723 7),Z4687,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1642,(R (R Z5644 u56 56) u120 120),Z1642,Z1642⟩,⟨(R u108 Z2493 108),(R Z6961 u28 28),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3575,Z7641,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3860,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 (R Z1020 u68 68) 84),Z5206,(R u84 (R Z1020 u68 68) 84),(R u84 (R Z1020 u68 68) 84)⟩,⟨(R Z1844 u44 44),Z6322,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7132 u28 28),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z306 7),Z4248,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1206 u56 56),(R Z5384 u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2058,(R Z6784 u68 68),Z2058,Z2058⟩,⟨(R u108 Z3117 108),Z7260,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u12 Z497 12),(R Z4486 u100 100),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1485,(R Z5512 u107 107),Z1485,Z1485⟩,⟨(R Z2344 u125 125),Z6887,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3428,Z7465,Z3428,Z3428⟩⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u79 79),(R (R Z4928 u78 78) u107 107),(R (R (R Z807 u76 76) u78 78) u79 79),(R (R (R Z807 u76 76) u78 78) u79 79)⟩,⟨(R u1 Z1666 1),(R (R (R Z5695 u56 56) u100 100) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7024,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3616,Z7707,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3942,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1076,Z5239,Z1076,Z1076⟩,⟨Z1925,(R Z6722 u68 68),Z1925,Z1925⟩,⟨Z2868,Z7158,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4304 u56 56) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1268 121),(R Z5424 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2126 121),(R Z6810 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3255,Z7284,Z3255,Z3255⟩⟩,⟨⟨Z603,Z4570,Z603,Z603⟩,⟨Z1554,Z5549,Z1554,Z1554⟩,⟨Z2407,Z6905,Z2407,Z2407⟩,⟨Z3469,Z7505,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4960 u78 78) u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1714,(R (R Z5750 u56 56) u120 120),Z1714,Z1714⟩,⟨(R Z2612 u118 118),Z7054,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3670,(R Z7754 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4083 u78 78),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1116,Z5290,Z1116,Z1116⟩,⟨Z1972,(R Z6745 u68 68),Z1972,Z1972⟩,⟨(R u121 Z2961 121),Z7191,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z387,(R Z4343 u91 91),Z387,Z387⟩,⟨Z1325,(R (R Z5452 u91 91) u100 100),Z1325,Z1325⟩,⟨Z2187,(R (R Z6842 u28 28) u68 68),Z2187,Z2187⟩,⟨Z3318,Z7326,Z3318,Z3318⟩⟩,⟨⟨Z657,(R Z4615 u107 107),Z657,Z657⟩,⟨(R (R Z1604 u79 79) u91 91),(R Z5596 u100 100),(R (R Z1604 u79 79) u91 91),(R (R Z1604 u79 79) u91 91)⟩,⟨(R Z2451 u79 79),Z6927,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3519,(R Z7589 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u84 Z902 84),(R (R Z4991 u78 78) u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1764 u100 100),(R (R (R Z5808 u56 56) u107 107) u120 120),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2651,(R Z7072 u28 28),Z2651,Z2651⟩,⟨Z3733,Z7794,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3823,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z998 84),(R Z5037 u78 78),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1821,(R Z5962 u68 68),Z1821,Z1821⟩,⟨Z2694,Z7102,Z2694,Z2694⟩⟩,⟨⟨Z271,Z4192,Z271,Z271⟩,⟨(R u71 Z1163 71),Z5347,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2016 71),(R Z6767 u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3046 121),Z7241,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u12 Z456 12),(R Z4434 u107 107),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1447,(R (R (R Z5491 u56 56) u91 91) u120 120),Z1447,Z1447⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6868 u68 68),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3378,(R Z7446 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u12 Z769 12),(R (R Z4700 u56 56) u120 120),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1649,Z5652,Z1649,Z1649⟩,⟨(R u108 Z2499 108),Z6975,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3591,Z7654,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3864,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1024,(R Z5214 u91 91),Z1024,Z1024⟩,⟨(R Z1894 u53 53),Z6602,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7138,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4267 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1219 84),(R (R Z5394 u56 56) u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z6788 u68 68),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u126 Z3209 126),Z7267,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z519,(R (R (R Z4504 u56 56) u100 100) u120 120),Z519,Z519⟩,⟨(R Z1496 u125 125),Z5516,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u126 Z2377 126),(R Z6891 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3439,Z7471,Z3439,Z3439⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4937 u78 78) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1675 1),(R (R (R Z5706 u56 56) u100 100) u120 120),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u54 Z2566 54),Z7040,(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3641,(R Z7733 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4058 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u54 Z1086 54),Z5246,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z1937,(R Z6732 u68 68),Z1937,Z1937⟩,⟨(R u57 Z2941 57),Z7173,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4316 u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1280 121),(R Z5429 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6816 u68 68),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R Z3259 u125 125),Z7294,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z620,Z4584,Z620,Z620⟩,⟨Z1566,(R Z5558 u107 107),Z1566,Z1566⟩,⟨Z2415,Z6911,Z2415,Z2415⟩,⟨Z3475,Z7515,Z3475,Z3475⟩⟩,⟨⟨Z873,(R Z4966 u78 78),Z873,Z873⟩,⟨Z1734,(R Z5759 u107 107),Z1734,Z1734⟩,⟨Z2623,(R Z7058 u28 28),Z2623,Z2623⟩,⟨Z3691,(R Z7768 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4088 u78 78) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1126 u118 118),(R (R Z5304 u56 56) u120 120),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z1976 u118 118),(R Z6749 u68 68),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7195,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4359 u56 56) u91 91) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1336,(R Z5462 u91 91),Z1336,Z1336⟩,⟨Z2206,(R (R Z6847 u28 28) u68 68),Z2206,Z2206⟩,⟨Z3325,Z7347,Z3325,Z3325⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4624,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5616,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2463,Z6934,Z2463,Z2463⟩,⟨Z3545,(R Z7594 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u84 Z906 84),(R (R Z5000 u78 78) u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1770,(R (R Z5820 u56 56) u120 120),Z1770,Z1770⟩,⟨Z2657,Z7076,Z2657,Z2657⟩,⟨Z3741,Z7803,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3833,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1005 84),(R Z5046 u78 78),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1828,(R Z6006 u68 68),Z1828,Z1828⟩,⟨(R (R Z2713 u100 100) u120 120),Z7119,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R Z294 u78 78),Z4216,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u71 Z1171 71),(R (R (R Z5360 u56 56) u100 100) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2022 71),(R Z6773 u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z7250 u28 28),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z486,Z4464,Z486,Z486⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R (R Z5500 u56 56) u91 91) u120 120),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2321 u61 61),(R Z6873 u68 68),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3385,(R Z7451 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z774,(R (R Z4726 u56 56) u120 120),Z774,Z774⟩,⟨Z1653,(R Z5661 u100 100),Z1653,Z1653⟩,⟨(R u57 Z2509 57),Z6986,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3606,Z7675,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3880,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1047 u53 53),Z5222,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u117 Z1900 117),(R Z6714 u68 68),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R Z2848 u53 53) u56 56),Z7143,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z325 71),Z4275,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1232 u120 120),(R (R Z5415 u56 56) u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2083,(R Z6795 u68 68),Z2083,Z2083⟩,⟨Z3231,Z7273,Z3231,Z3231⟩⟩,⟨⟨(R u12 Z547 12),(R Z4520 u107 107),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u126 Z1530 126),(R Z5521 u100 100),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2388 126),Z6895,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3446,Z7477,Z3446,Z3446⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4949 u56 56) u78 78) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1694 65),(R Z5717 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u54 Z2579 54),Z7044,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3647,(R Z7738 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4063 u78 78) u91 91),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u54 Z1095 54),(R Z5257 u100 100),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1952,(R Z6736 u68 68),Z1952,Z1952⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7179,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4323 u91 91) u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5435 u91 91),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2163 108),(R Z6826 u68 68),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u126 Z3291 126),Z7298,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z644,(R Z4594 u107 107),Z644,Z644⟩,⟨Z1579,(R (R Z5574 u56 56) u120 120),Z1579,Z1579⟩,⟨Z2426,Z6919,Z2426,Z2426⟩,⟨Z3493,(R Z7525 u28 28),Z3493,Z3493⟩⟩,⟨⟨(R Z888 u20 20),(R Z4978 u78 78),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1755,(R (R Z5780 u56 56) u120 120),Z1755,Z1755⟩,⟨Z2633,Z7062,Z2633,Z2633⟩,⟨Z3710,Z7774,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4095 u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5314 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1986 7),(R Z6753 u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3018,Z7200,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z418 65),(R Z4366 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1340,(R Z5471 u91 91),Z1340,Z1340⟩,⟨(R Z2212 u44 44),(R Z6851 u68 68),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3337,Z7364,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4663 u56 56) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1633,Z5626,Z1633,Z1633⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6939,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3563,Z7606,Z3563,Z3563⟩⟩,⟨⟨Z915,(R Z5013 u78 78),Z915,Z915⟩,⟨Z1779,(R (R Z5836 u56 56) u120 120),Z1779,Z1779⟩,⟨Z2661,Z7082,Z2661,Z2661⟩,⟨Z3757,Z7815,Z3757,Z3757⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3775,Z7832,(R u1 Z6 1)⟩,⟨(R Z942 u20 20),(R (R Z5023 u78 78) u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1803,(R (R Z5854 u56 56) u120 120),Z1803,Z1803⟩,⟨Z2666,Z7090,Z2666,Z2666⟩⟩,⟨⟨Z261,(R (R (R Z4110 u56 56) u78 78) u120 120),Z261,Z261⟩,⟨(R u7 Z1143 7),(R Z5326 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1995 7),(R Z6758 u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3029 57),Z7209,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4396,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1364 u28 28),(R (R Z5479 u91 91) u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),(R Z6858 u68 68),(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108)⟩,⟨Z3353,Z7405,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4683 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1639,Z5637,Z1639,Z1639⟩,⟨(R u108 Z2487 108),Z6954,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3570,(R Z7633 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 (R Z1017 u68 68) 84),Z5197,(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨(R Z1839 u44 44),(R Z6130 u28 28),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7129 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4243 u56 56) u120 120),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1196,(R (R Z5379 u56 56) u120 120),Z1196,Z1196⟩,⟨(R Z2053 u56 56),(R Z6780 u68 68),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u108 Z3107 108),(R Z7256 u28 28),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R (R Z492 u76 76) u78 78),(R (R Z4478 u100 100) u107 107),(R (R Z492 u76 76) u78 78),(R (R Z492 u76 76) u78 78)⟩,⟨Z1476,(R Z5508 u91 91),Z1476,Z1476⟩,⟨Z2336,Z6884,Z2336,Z2336⟩,⟨Z3424,Z7461,Z3424,Z3424⟩⟩,⟨⟨Z804,(R Z4924 u78 78),Z804,Z804⟩,⟨Z1658,(R (R (R Z5684 u56 56) u100 100) u120 120),Z1658,Z1658⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7003,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3613,(R Z7691 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3886,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u117 Z1062 117),Z5234,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1914 117),(R Z6719 u68 68),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2864 117),Z7153,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4284,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u57 Z1245 57),(R Z5421 u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2115 121),(R Z6803 u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3243,Z7280,Z3243,Z3243⟩⟩,⟨⟨(R (R (R u12 Z571 12) u28 28) u44 44),Z4547,(R (R (R u12 Z571 12) u28 28) u44 44),(R (R (R u12 Z571 12) u28 28) u44 44)⟩,⟨(R u126 Z1544 126),Z5540,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2403,Z6901,Z2403,Z2403⟩,⟨Z3454,Z7495,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4954 u78 78) u91 91) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1703 65),(R (R Z5740 u56 56) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2607 u118 118),Z7050,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3663,(R Z7751 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4076 u78 78) u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1108,(R Z5283 u107 107),Z1108,Z1108⟩,⟨Z1965,(R Z6741 u68 68),Z1965,Z1965⟩,⟨(R u121 Z2955 121),Z7188,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4339 u91 91),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1319,(R Z5441 u91 91),Z1319,Z1319⟩,⟨(R u108 Z2175 108),(R (R Z6839 u28 28) u68 68),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u126 Z3306 126),Z7308,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z651 u79 79),(R (R (R Z4610 u56 56) u107 107) u120 120),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R Z1600 u79 79) u91 91),(R (R Z5585 u56 56) u120 120),(R (R Z1600 u79 79) u91 91),(R (R Z1600 u79 79) u91 91)⟩,⟨Z2441,Z6924,Z2441,Z2441⟩,⟨Z3505,Z7572,Z3505,Z3505⟩⟩,⟨⟨Z895,(R Z4986 u78 78),Z895,Z895⟩,⟨(R Z1760 u100 100),(R (R (R Z5799 u56 56) u107 107) u120 120),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2646,Z7069,Z2646,Z2646⟩,⟨Z3718,Z7784,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3799,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z950 84),(R Z5031 u78 78),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z5867 u56 56) u120 120),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2680,(R Z7097 u28 28),Z2680,Z2680⟩⟩,⟨⟨Z268,(R Z4115 u78 78),Z268,Z268⟩,⟨(R u7 Z1149 7),Z5339,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2010 71),(R Z6763 u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3033 57),Z7227,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z440,Z4416,Z440,Z440⟩,⟨(R u84 Z1435 84),(R (R (R Z5485 u56 56) u91 91) u120 120),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z6864 u68 68),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3372,Z7438,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4697 u56 56) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1643,Z5646,Z1643,Z1643⟩,⟨Z2495,Z6965,Z2495,Z2495⟩,⟨Z3577,(R Z7644 u28 28),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 (R Z1021 u68 68) 84),(R Z5208 u91 91),(R u84 (R Z1021 u68 68) 84),(R u84 (R Z1021 u68 68) 84)⟩,⟨Z1871,(R Z6410 u28 28),Z1871,Z1871⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7134 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4256 u91 91),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R (R Z5387 u56 56) u107 107) u120 120),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2071,(R Z6785 u68 68),Z2071,Z2071⟩,⟨Z3119,Z7262,Z3119,Z3119⟩⟩,⟨⟨(R u12 Z499 12),(R Z4490 u100 100),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1487,Z5513,Z1487,Z1487⟩,⟨(R Z2345 u125 125),Z6888,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3430,Z7466,Z3430,Z3430⟩⟩,⟨⟨(R (R Z808 u78 78) u79 79),(R Z4930 u78 78),(R (R Z808 u78 78) u79 79),(R (R Z808 u78 78) u79 79)⟩,⟨(R u1 Z1668 1),(R Z5696 u100 100),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7037,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3619,Z7712,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3955,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1077,Z5240,Z1077,Z1077⟩,⟨(R u54 Z1927 54),(R Z6724 u68 68),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R Z2876 u120 120),Z7164,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u7 Z337 7),Z4307,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1270 121),(R Z5425 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2128 121),(R Z6811 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3256,Z7285,Z3256,Z3256⟩⟩,⟨⟨Z605,(R (R Z4578 u56 56) u120 120),Z605,Z605⟩,⟨Z1557,Z5550,Z1557,Z1557⟩,⟨Z2411,Z6906,Z2411,Z2411⟩,⟨Z3470,Z7506,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R (R Z4963 u56 56) u78 78) u91 91) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1723,(R (R Z5751 u56 56) u120 120),Z1723,Z1723⟩,⟨Z2613,Z7055,Z2613,Z2613⟩,⟨Z3672,(R Z7760 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4084 u78 78),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1119,(R (R Z5295 u56 56) u120 120),Z1119,Z1119⟩,⟨(R Z1973 u118 118),(R Z6746 u68 68),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2962 121),(R Z7192 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4348 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1326,(R (R Z5453 u91 91) u100 100),Z1326,Z1326⟩,⟨Z2200,(R (R Z6843 u28 28) u68 68),Z2200,Z2200⟩,⟨Z3319,Z7332,Z3319,Z3319⟩⟩,⟨⟨Z663,(R Z4616 u107 107),Z663,Z663⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5597 u100 100),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R (R Z2452 u79 79) u107 107),Z6929,(R (R Z2452 u79 79) u107 107),(R (R Z2452 u79 79) u107 107)⟩,⟨Z3521,(R Z7590 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u84 Z903 84),(R (R (R Z4993 u78 78) u100 100) u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1765,(R Z5809 u107 107),Z1765,Z1765⟩,⟨Z2652,Z7073,Z2652,Z2652⟩,⟨Z3735,Z7798,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3824,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1000 84),(R (R (R Z5039 u56 56) u78 78) u120 120),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1822,(R Z5978 u68 68),Z1822,Z1822⟩,⟨(R u84 Z2696 84),Z7107,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z285,(R Z4196 u91 91),Z285,Z285⟩,⟨(R u71 Z1165 71),(R (R Z5349 u56 56) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2018 71),(R (R Z6769 u28 28) u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3055 121),Z7242,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z459,(R (R Z4457 u56 56) u120 120),Z459,Z459⟩,⟨Z1461,(R Z5493 u91 91),Z1461,Z1461⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6869 u68 68),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3380,(R Z7447 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u12 Z770 12),Z4702,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1650,(R (R Z5654 u100 100) u107 107),Z1650,Z1650⟩,⟨Z2500,Z6976,Z2500,Z2500⟩,⟨Z3593,Z7661,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1025,(R (R (R Z5219 u56 56) u91 91) u120 120),Z1025,Z1025⟩,⟨(R Z1895 u53 53),Z6634,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2825,Z7139,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z319 71),Z4271,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1220 84),(R (R Z5400 u56 56) u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2080 u120 120),(R Z6790 u68 68),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z7269,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R (R (R Z540 u76 76) u79 79) u91 91),(R Z4506 u100 100),(R (R (R Z540 u76 76) u79 79) u91 91),(R (R (R Z540 u76 76) u79 79) u91 91)⟩,⟨(R Z1497 u125 125),(R (R Z5518 u56 56) u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u126 Z2380 126),Z6892,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3441,Z7472,Z3441,Z3441⟩⟩,⟨⟨(R u1 Z817 1),(R Z4939 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1680,(R Z5707 u100 100),Z1680,Z1680⟩,⟨(R u54 Z2572 54),Z7041,(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3642,(R Z7734 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4059 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1088,(R (R Z5249 u100 100) u107 107),Z1088,Z1088⟩,⟨(R u54 Z1940 54),(R Z6733 u68 68),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u57 Z2945 57),Z7174,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4318 u91 91),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1282 u91 91),(R (R Z5431 u91 91) u100 100),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6818 u68 68),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R Z3260 u125 125),Z7295,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z621,(R Z4590 u107 107),Z621,Z621⟩,⟨Z1574,(R (R Z5563 u56 56) u120 120),Z1574,Z1574⟩,⟨Z2418,Z6912,Z2418,Z2418⟩,⟨Z3488,Z7520,Z3488,Z3488⟩⟩,⟨⟨Z882,(R Z4973 u78 78),Z882,Z882⟩,⟨Z1743,(R (R Z5765 u56 56) u120 120),Z1743,Z1743⟩,⟨Z2626,Z7059,Z2626,Z2626⟩,⟨Z3696,Z7769,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4091 u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1127 u118 118),(R (R Z5310 u56 56) u120 120),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1977,(R Z6750 u68 68),Z1977,Z1977⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7196,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4362 u91 91),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1337,(R Z5463 u91 91),Z1337,Z1337⟩,⟨Z2207,(R Z6848 u68 68),Z2207,Z2207⟩,⟨Z3326,(R Z7356 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4640 u56 56) u120 120),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5622 u56 56) u107 107) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6936 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3546,(R Z7595 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z907,(R (R Z5001 u78 78) u100 100),Z907,Z907⟩,⟨Z1771,Z5823,Z1771,Z1771⟩,⟨Z2658,Z7077,Z2658,Z2658⟩,⟨Z3750,Z7806,Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3835,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1007 84),(R (R (R Z5048 u56 56) u78 78) u120 120),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1830,(R Z6010 u68 68),Z1830,Z1830⟩,⟨(R u117 Z2757 117),Z7121,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4218 u107 107),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u71 Z1172 71),(R Z5361 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2023 71),(R Z6774 u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7251 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z487 u76 76) u78 78),Z4468,(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5501 u91 91),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2323,(R Z6875 u68 68),Z2323,Z2323⟩,⟨Z3386,(R Z7452 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u12 Z775 12),(R (R Z4727 u56 56) u120 120),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1654,(R Z5662 u100 100),Z1654,Z1654⟩,⟨(R u121 Z2535 121),Z6990,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3608,Z7676,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1049 u53 53),(R Z5223 u100 100),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u117 Z1903 117),(R Z6715 u68 68),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R Z2849 u53 53) u56 56),Z7145,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z326 71),Z4276,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1235,(R (R Z5416 u56 56) u120 120),Z1235,Z1235⟩,⟨(R u57 Z2086 57),(R (R Z6796 u28 28) u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7275,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z548 12),Z4524,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u126 Z1533 126),(R (R (R Z5529 u56 56) u100 100) u120 120),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2391 126),Z6896,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3447,Z7478,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z840 65),(R Z4950 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1695 65),(R (R (R Z5722 u56 56) u107 107) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2584 u58 58),Z7045,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3649,(R Z7741 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4064 u78 78) u91 91),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1103,(R (R Z5265 u56 56) u120 120),Z1103,Z1103⟩,⟨Z1954,(R Z6737 u68 68),Z1954,Z1954⟩,⟨(R u121 Z2949 121),Z7180,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4331 u91 91),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5436 u91 91),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2164 108),(R Z6827 u68 68),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 Z3293 126),Z7299,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4595 u107 107),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1581,Z5576,Z1581,Z1581⟩,⟨Z2427,Z6920,Z2427,Z2427⟩,⟨Z3498,Z7541,Z3498,Z3498⟩⟩,⟨⟨(R Z890 u20 20),(R Z4981 u78 78),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1756,(R (R Z5786 u56 56) u120 120),Z1756,Z1756⟩,⟨Z2637,Z7063,Z2637,Z2637⟩,⟨Z3712,Z7777,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4096 u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5317 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1987 7),(R (R Z6754 u28 28) u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3019 57),Z7201,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4368 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1355,(R Z5472 u91 91),Z1355,Z1355⟩,⟨(R Z2213 u44 44),(R Z6853 u68 68),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3339,Z7367,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z710 7),Z4667,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1634,(R (R Z5629 u56 56) u120 120),Z1634,Z1634⟩,⟨(R u108 Z2481 108),Z6940,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3564,Z7607,Z3564,Z3564⟩⟩,⟨⟨Z917,(R Z5015 u78 78),Z917,Z917⟩,⟨Z1787,(R (R Z5840 u56 56) u120 120),Z1787,Z1787⟩,⟨Z2662,Z7083,Z2662,Z2662⟩,⟨Z3759,Z7824,Z3759,Z3759⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31020 ok31020)
