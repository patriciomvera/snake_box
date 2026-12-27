import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s25654 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12885426187) (lf 57349) (lf 57349)) (node (lf 15637733541) (lf 1035926877858742324) (lf 15637733541) (lf 15637733541)) (node (lf 1712265) (lf 7453250294686092181516) (lf 1712265) (lf 1712265)) (lf 16040911023)) (node (node (lf 1138699) (lf 954865381221548043) (lf 1138699) (lf 1138699)) (node (lf 11879702695) (lf 8412697198885266473044) (lf 11879702695) (lf 11879702695)) (node (lf 15101206735) (lf 8560199061995336056858) (lf 15101206735) (lf 15101206735)) (lf 2007229)) (node (node (lf 1812127763) (lf 11543642156) (lf 1812127763) (lf 1812127763)) (node (lf 1414164371814629402) (lf 1103463281961631756) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 69825498701911) (lf 8191291221909447508030) (lf 69825498701911) (lf 69825498701911)) (lf 3162395)) (node (node (lf 2080595991) (lf 7527109346167288709164) (lf 2080595991) (lf 2080595991)) (node (lf 1597507) (lf 1103509464806129726) (lf 1597507) (lf 1597507)) (lf 61029942616103) (lf 3293521))) (node (node (node (lf 1138823) (lf 15436177510) (lf 1138823) (lf 1138823)) (node (lf 15637880969) (lf 8486529196882861523002) (lf 15637880969) (lf 15637880969)) (node (lf 14698504387) (lf 8781541968785162420236) (lf 14698504387) (lf 14698504387)) (lf 1666396739890462770)) (node (node (lf 112711552868493) (lf 954875276826345483) (lf 112711552868493) (lf 112711552868493)) (node (lf 91882494649641645491191824) (lf 1026943867054456918) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 981901281160872082) (lf 8560054952304818077732) (lf 981901281160872082) (lf 981901281160872082)) (lf 1153061708850118846)) (node (node (lf 1243039678052057092) (lf 12885819456) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12953559221) (lf 1103486372243030036) (lf 12953559221) (lf 12953559221)) (lf 139652943790286) (lf 3326247)) (node (node (lf 123158188531856) (lf 8265096202707324796972) (lf 123158188531856) (lf 123158188531856)) (node (lf 1613893) (lf 828744803935240200) (lf 1613893) (lf 1613893)) (lf 9076870068535266394310) (lf 3318163))) (node (node (node (lf 1409392645) (lf 918828891312324652) (lf 1409392645) (lf 1409392645)) (node (lf 12550758563) (lf 105560633163840) (lf 12550758563) (lf 12550758563)) (node (lf 990906280989769868) (lf 6494019608349008805910) (lf 990906280989769868) (lf 990906280989769868)) (lf 2023543)) (node (node (lf 1695889) (lf 1026937272601968724) (lf 1695889) (lf 1695889)) (node (lf 12148170915) (lf 9371981937213971415130) (lf 12148170915) (lf 12148170915)) (node (lf 16644833492) (lf 8191210143922015158310) (lf 16644833492) (lf 16644833492)) (lf 3260675)) (node (node (lf 10404368998033136959498) (lf 15435874390) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 140200551866543) (lf 1103489671851704356) (lf 140200551866543) (lf 140200551866543)) (lf 15101206689) (lf 3424567)) (node (node (lf 8338730055520019054755) (lf 1026915280557473836) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15369674949) (lf 6124985642184786214924) (lf 15369674949) (lf 15369674949)) (lf 16712016103) (lf 3309935))) (node (node (node (lf 73735) (lf 1144008871808172043) (lf 73735) (lf 73735)) (node (lf 792728653582860428) (lf 1026932871938097228) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966989007) (lf 828755800259641370) (lf 14966989007) (lf 14966989007)) (lf 206716307161192)) (node (node (lf 5436088337) (lf 125353654616164) (lf 5436088337) (lf 5436088337)) (node (lf 9002857885867424759956) (lf 1144040757645934694) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 999920078253801626) (lf 909831590682116158) (lf 999920078253801626) (lf 999920078253801626)) (lf 3260685)) (node (node (lf 10805747853) (lf 136354743648356) (lf 10805747853) (lf 10805747853)) (node (lf 106115691389089) (lf 1103509463463952426) (lf 106115691389089) (lf 106115691389089)) (lf 1859747) (lf 3227973)) (node (node (lf 15369281669) (lf 8043735278220454035508) (lf 15369281669) (lf 15369281669)) (node (lf 1035941177349128326) (lf 6051225687487578062860) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 925741) (lf 3416479)))) (node (node (node (node (lf 548869) (lf 14227767307) (lf 548869) (lf 548869)) (node (lf 12416508041) (lf 8412580091001303466042) (lf 12416508041) (lf 12416508041)) (node (lf 1663051) (lf 828759097855049740) (lf 1663051) (lf 1663051)) (lf 1144045712428351662)) (node (node (lf 614411) (lf 102262098051079) (lf 614411) (lf 614411)) (node (lf 12819226795) (lf 8486529211176512684116) (lf 12819226795) (lf 12819226795)) (node (lf 15101206673) (lf 7674593220167616217120) (lf 15101206673) (lf 15101206673)) (lf 69826438225983)) (node (node (lf 12013707411) (lf 125356405981236) (lf 12013707411) (lf 12013707411)) (node (lf 105015911276699) (lf 1103475376589717516) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825364418591) (lf 8781650082664010203198) (lf 69825364418591) (lf 69825364418591)) (lf 3326235)) (node (node (lf 6375596055) (lf 8412553061706957799468) (lf 6375596055) (lf 6375596055)) (node (lf 6644359235) (lf 1103509465343000646) (lf 6644359235) (lf 6644359235)) (lf 61029808136231) (lf 3424597))) (node (node (node (lf 1204363) (lf 16644104312) (lf 1204363) (lf 1204363)) (node (lf 1044936279761125512) (lf 1035930176393625658) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 44535388921869) (lf 8781650055176219508748) (lf 44535388921869) (lf 44535388921869)) (lf 2007219)) (node (node (lf 13758734477) (lf 1026932871938015239) (lf 13758734477) (lf 13758734477)) (node (lf 106114751783085) (lf 125351842578518) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916693) (lf 8191210142822503530532) (lf 14295916693) (lf 14295916693)) (lf 17249067257)) (node (node (lf 12147925125) (lf 125358016593996) (lf 12147925125) (lf 12147925125)) (node (lf 1548469) (lf 1103509462121775126) (lf 1548469) (lf 1548469)) (lf 193520556818464) (lf 3309867)) (node (node (lf 6644080675) (lf 9371900847131911159852) (lf 6644080675) (lf 6644080675)) (node (lf 11953940561512599404548) (lf 855785093397463048) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 9076870068535266164902) (lf 3440993))) (node (node (node (lf 4630683653) (lf 94567328825388) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131661) (lf 8486529200181396406336) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 1044936278686892054) (lf 5436465227) (lf 5436465227)) (lf 991351)) (node (node (lf 1695879) (lf 125353386082390) (lf 1695879) (lf 1695879)) (node (lf 837768498751226002) (lf 1026943867859796064) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1558297154224275482) (lf 7010555475006696325162) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3514795)) (node (node (lf 14698373275) (lf 123159932829786) (lf 14698373275) (lf 14698373275)) (node (lf 139650863194286) (lf 1103512761596231716) (lf 139650863194286) (lf 139650863194286)) (lf 1859683) (lf 3391803)) (node (node (lf 10773348923200854310916) (lf 9150620983040286703660) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111747289221) (lf 7010429357724455305228) (lf 117111747289221) (lf 117111747289221)) (lf 1908965) (lf 3391859))) (node (node (node (lf 1122439) (lf 954862082686615563) (lf 1122439) (lf 1122439)) (node (lf 1433647) (lf 9371927886321861476428) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 7674611231267590848538) (lf 16040714443) (lf 16040714443)) (lf 141303956300009)) (node (node (lf 11879456909) (lf 1144039658134208523) (lf 11879456909) (lf 11879456909)) (node (lf 1396149972701069334) (lf 1103472077786349576) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 14832853197) (lf 1071961177267748926) (lf 14832853197) (lf 14832853197)) (lf 3211535)) (node (node (lf 12684796045) (lf 139653412798566) (lf 12684796045) (lf 12684796045)) (node (lf 141300197744801) (lf 1103490772168654896) (lf 141300197744801) (lf 141300197744801)) (lf 7047258181) (lf 3227975)) (node (node (lf 8412526040113556504708) (lf 981883680853770292) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13356277897) (lf 7453178237092054122508) (lf 13356277897) (lf 13356277897)) (lf 1957999) (lf 3441023)))) (node (node (node (node (lf 548883) (lf 14630871130) (lf 548883) (lf 548883)) (node (lf 11879620745) (lf 8043699252721969889338) (lf 11879620745) (lf 11879620745)) (node (lf 12175256455500754599946) (lf 936849886958714892) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 62129856716849)) (node (node (lf 1663115) (lf 918839882200645639) (lf 1663115) (lf 1663115)) (node (lf 16040583343) (lf 1035944470044786772) (lf 16040583343) (lf 16040583343)) (node (lf 6107603027) (lf 8560181050895361425440) (lf 6107603027) (lf 6107603027)) (lf 141304358887647)) (node (node (lf 14161207443) (lf 116560715481146) (lf 14161207443) (lf 14161207443)) (node (lf 855787295844221082) (lf 1103496267310956556) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123710025195727) (lf 8560289163674697580624) (lf 123710025195727) (lf 123710025195727)) (lf 3277089)) (node (node (lf 1297071879269629968) (lf 864785692227010604) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 14161584323) (lf 1103509465611436106) (lf 14161584323) (lf 14161584323)) (lf 128108608413863) (lf 3424599))) (node (node (node (lf 1597587) (lf 17046683659) (lf 1597587) (lf 1597587)) (node (lf 90067113590792198824411146) (lf 9372062984415078187066) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388872717) (lf 7674701299961603538964) (lf 44535388872717) (lf 44535388872717)) (lf 1859795)) (node (node (lf 647185) (lf 112159246647372) (lf 647185) (lf 647185)) (node (lf 106114751766673) (lf 139646433362006) (lf 106114751766673) (lf 106114751766673)) (node (lf 47834326425623) (lf 855785095410728998) (lf 47834326425623) (lf 47834326425623)) (lf 17249018049)) (node (node (lf 5838659603) (lf 139651667968076) (lf 5838659603) (lf 5838659603)) (node (lf 69823350956091) (lf 1103478676466827296) (lf 69823350956091) (lf 69823350956091)) (lf 15101321425) (lf 3309873)) (node (node (lf 11208532131) (lf 8265123224305089069100) (lf 11208532131) (lf 11208532131)) (node (lf 14295802051) (lf 7305766411889671651336) (lf 14295802051) (lf 14295802051)) (lf 66527500755045) (lf 3457383))) (node (node (node (lf 10000375941) (lf 1026915279751708683) (lf 10000375941) (lf 10000375941)) (node (lf 26941055082509) (lf 1035933474928508992) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214727) (lf 7453205266386399789082) (lf 5302214727) (lf 5302214727)) (lf 7986798679)) (node (node (lf 1140957193) (lf 139646433148939) (lf 1140957193) (lf 1140957193)) (node (lf 1387137825643986964) (lf 9372063005305799114848) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610379350219) (lf 8560226092389193351210) (lf 122610379350219) (lf 122610379350219)) (lf 3211529)) (node (node (lf 10805797005) (lf 136354072559706) (lf 10805797005) (lf 10805797005)) (node (lf 175926223028272) (lf 1103489671985922086) (lf 175926223028272) (lf 175926223028272)) (lf 15504023779) (lf 3350935)) (node (node (lf 99517413499043) (lf 8412553066105004310580) (lf 99517413499043) (lf 99517413499043)) (node (lf 1630279) (lf 7674512144379207122956) (lf 1630279) (lf 1630279)) (lf 16040681643) (lf 3375481))) (node (node (node (lf 1122313) (lf 1026919677798285323) (lf 1122313) (lf 1122313)) (node (lf 7449485359) (lf 1026932872743518284) (lf 7449485359) (lf 7449485359)) (node (lf 1712209) (lf 7674638252865355120666) (lf 1712209) (lf 1712209)) (lf 141303956185273)) (node (node (lf 14026940553) (lf 139646433361931) (lf 14026940553) (lf 14026940553)) (node (lf 12953526453) (lf 134702523547656) (lf 12953526453) (lf 12953526453)) (node (lf 1843421) (lf 1044943977549987910) (lf 1843421) (lf 1843421)) (lf 3326223)) (node (node (lf 990895282853200020) (lf 7527082324569524437036) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 141300197695649) (lf 1103509463866605616) (lf 141300197695649) (lf 141300197695649)) (lf 128108474179749) (lf 3162443)) (node (node (lf 10847144907794593103878) (lf 8412697181293080428596) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1630345) (lf 7010501415318493364236) (lf 1630345) (lf 1630345)) (lf 69826438291535) (lf 11543830572)))) (node (node (node (node (lf 1138821) (lf 15301927012) (lf 1138821) (lf 1138821)) (node (lf 15637717129) (lf 954865383100809274) (lf 15637717129) (lf 15637717129)) (node (lf 13758980291) (lf 8191210129628363997196) (lf 13758980291) (lf 13758980291)) (lf 62129454063665)) (node (node (lf 81000834017446539126980612) (lf 1026926274868150283) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737416605713) (lf 1026940568519524438) (lf 35737416605713) (lf 35737416605713)) (node (lf 14295916739) (lf 6494019616045590200356) (lf 14295916739) (lf 14295916739)) (lf 140204310388927)) (node (node (lf 1220629) (lf 139650460008506) (lf 1220629) (lf 1220629)) (node (lf 12953559227) (lf 1103472078591655956) (lf 12953559227) (lf 12953559227)) (lf 123160269373646) (lf 3162407)) (node (node (lf 12953329809) (lf 7822338316140471222316) (lf 12953329809) (lf 12953329809)) (node (lf 15235342531) (lf 1103512766159634536) (lf 15235342531) (lf 15235342531)) (lf 135805726941383) (lf 3490139))) (node (node (node (lf 872488965) (lf 837764092583575563) (lf 872488965) (lf 872488965)) (node (lf 11611234467) (lf 8412670166292385923136) (lf 11611234467) (lf 11611234467)) (node (lf 112713566560397) (lf 828747003898052630) (lf 112713566560397) (lf 112713566560397)) (lf 2040053)) (node (node (lf 81605370723245044590002182) (lf 1144026463994478603) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 434227) (lf 1008926170815397978) (lf 434227) (lf 434227)) (node (lf 1843413) (lf 936849888703545382) (lf 1843413) (lf 1843413)) (lf 3187075)) (node (node (lf 10134634630) (lf 139652204838996) (lf 10134634630) (lf 10134634630)) (node (lf 8523341883) (lf 1103473179177041956) (lf 8523341883) (lf 8523341883)) (lf 123710025113761) (lf 3424565)) (node (node (lf 11476983971) (lf 8412724198492798189612) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182403) (lf 5534689831825006821388) (lf 125908377182403) (lf 125908377182403)) (lf 1621361844068098150) (lf 3342697))) (node (node (node (lf 13221666949) (lf 94565516541963) (lf 13221666949) (lf 13221666949)) (node (lf 95119232770189) (lf 9372062987713613070400) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731143) (lf 6272640667264605274138) (lf 7449731143) (lf 7449731143)) (lf 16712130791)) (node (node (lf 2214731785) (lf 123152819290123) (lf 2214731785) (lf 2214731785)) (node (lf 99517816152213) (lf 1117018059967430756) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610245001371) (lf 1044936280431722544) (lf 122610245001371) (lf 122610245001371)) (lf 3326217)) (node (node (lf 12684845205) (lf 15033303136) (lf 12684845205) (lf 12684845205)) (node (lf 106115691421881) (lf 1103509463195516966) (lf 106115691421881) (lf 106115691421881)) (lf 1892579) (lf 3522881)) (node (node (lf 11611185285) (lf 8265060178308352278580) (lf 11611185285) (lf 11611185285)) (node (lf 98531217821735768159698950) (lf 6272568601973985820684) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 15973564586) (lf 3506553))) (node (node (node (lf 145136138895364) (lf 1144013269854748683) (lf 145136138895364) (lf 145136138895364)) (node (lf 4228243495) (lf 1117004865827897420) (lf 4228243495) (lf 4228243495)) (node (lf 12396716465226540220432) (lf 7453340374375221149722) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 2105589)) (node (node (lf 7674638256168252833928) (lf 11543429164) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 136352328261812) (lf 1103496267042521096) (lf 136352328261812) (lf 136352328261812)) (node (lf 1826911) (lf 8191237178713918963774) (lf 1826911) (lf 1826911)) (lf 3211543)) (node (node (lf 2214846491) (lf 8412526040109193527340) (lf 2214846491) (lf 2214846491)) (node (lf 9445602264933595545760) (lf 134704134553680) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1099004218327990436) (lf 3178833)) (node (node (lf 1035923583015338118) (lf 9371954894725486215220) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1908933) (lf 8191102043237306908684) (lf 1908933) (lf 1908933)) (lf 13503584177088541343790) (lf 12483354682))))) (node (node (node (node (node (lf 90117) (lf 13691314252) (lf 90117) (lf 90117)) (node (lf 12416589991) (lf 1116991671688364084) (lf 12416589991) (lf 12416589991)) (node (lf 15638077577) (lf 8191120057635816423436) (lf 15638077577) (lf 15638077577)) (lf 17114718415)) (node (node (lf 106507) (lf 102260353220619) (lf 106507) (lf 106507)) (node (lf 12819243183) (lf 9150566961834990714964) (lf 12819243183) (lf 12819243183)) (node (lf 15101206733) (lf 8560226083593100328986) (lf 15101206733) (lf 15101206733)) (lf 1810621)) (node (node (lf 5570224147) (lf 136350985551916) (lf 5570224147) (lf 5570224147)) (node (lf 1414164371814563866) (lf 1103464381473275916) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 69825498701855) (lf 8560226103384309628990) (lf 69825498701855) (lf 69825498701855)) (lf 3195163)) (node (node (lf 4228112411) (lf 7822257251347178405932) (lf 4228112411) (lf 4228112411)) (node (lf 4765294659) (lf 1103509465208782916) (lf 4765294659) (lf 4765294659)) (lf 57731273252903) (lf 3342673))) (node (node (node (lf 1204359) (lf 1106032) (lf 1204359) (lf 1204359)) (node (lf 828759099600830600) (lf 1026922977138868282) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8043708269824413548682) (lf 8191264172823892541452) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2023669)) (node (node (lf 11610988677) (lf 112155958018059) (lf 11610988677) (lf 11610988677)) (node (lf 11216124835161333678096) (lf 1035951066443415638) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1744981) (lf 8781415881189735350308) (lf 1744981) (lf 1744981)) (lf 1153061708849987774)) (node (node (lf 12147925139) (lf 139650862661696) (lf 12147925139) (lf 12147925139)) (node (lf 12953559213) (lf 1103509461987557396) (lf 12953559213) (lf 12953559213)) (lf 1843297) (lf 3162411)) (node (node (lf 1335331) (lf 8412670155297269645356) (lf 1335331) (lf 1335331)) (node (lf 55531042086981) (lf 6272631650169745866760) (lf 55531042086981) (lf 55531042086981)) (lf 9076870068535266394278) (lf 3342687))) (node (node (node (lf 2483134469) (lf 954857684640038923) (lf 2483134469) (lf 2483134469)) (node (lf 6862972516324592599178) (lf 1144019866924793920) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 990904631520952460) (lf 855785094336987158) (lf 990904631520952460) (lf 990904631520952460)) (lf 8523817079)) (node (node (lf 1433739) (lf 116555749425163) (lf 1433739) (lf 1433739)) (node (lf 12148170899) (lf 1117012562409291866) (lf 12148170899) (lf 12148170899)) (node (lf 1794139) (lf 8191246172719034187814) (lf 1794139) (lf 1794139)) (lf 3318163)) (node (node (lf 85232590957989897410068490) (lf 917590) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105565935583406) (lf 1103490771363348516) (lf 105565935583406) (lf 105565935583406)) (lf 17248821409) (lf 3473719)) (node (node (lf 1351717) (lf 9150611975841031946284) (lf 1351717) (lf 1351717)) (node (lf 14295801989) (lf 6272559594774731063308) (lf 14295801989) (lf 14295801989)) (lf 1908967) (lf 3342703))) (node (node (node (lf 188423) (lf 837768490630152203) (lf 188423) (lf 188423)) (node (lf 846773498580123788) (lf 112157702930508) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 16040730831) (lf 7010528444612839030810) (lf 16040730831) (lf 16040730831)) (lf 206716307161192)) (node (node (lf 5436219409) (lf 1117018060974129252) (lf 5436219409) (lf 5436219409)) (node (lf 9002857884217955877012) (lf 9372063008604333998182) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 990912328639266970) (lf 936853188446388286) (lf 990912328639266970) (lf 990912328639266970)) (lf 3293453)) (node (node (lf 14832378005) (lf 139653278580836) (lf 14832378005) (lf 14832378005)) (node (lf 141300197744825) (lf 134702523875376) (lf 141300197744825) (lf 141300197744825)) (lf 1876069) (lf 3342661)) (node (node (lf 99517413499013) (lf 8412670159695316156468) (lf 99517413499013) (lf 99517413499013)) (node (lf 14027382981) (lf 6272586616372495335436) (lf 14027382981) (lf 14027382981)) (lf 827469) (lf 3359103)))) (node (node (node (node (lf 286731) (lf 1106006) (lf 286731) (lf 286731)) (node (lf 15637880999) (lf 8486367067296275890234) (lf 15637880999) (lf 15637880999)) (node (lf 99739700883462732043010058) (lf 7010555458514021908492) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7584210993)) (node (node (lf 1155211) (lf 102262098051083) (lf 1155211) (lf 1155211)) (node (lf 16040452267) (lf 1026937270790029396) (lf 16040452267) (lf 16040452267)) (node (lf 1008921229322190992) (lf 8560036935707285307424) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1720444884563640414)) (node (node (lf 14161191059) (lf 12080513076) (lf 14161191059) (lf 14161191059)) (node (lf 105015911211163) (lf 1103478675124649996) (lf 105015911211163) (lf 105015911211163)) (node (lf 105785658228184424664121374) (lf 8781695118660283990078) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3178785)) (node (node (lf 6375858207) (lf 837764096207568940) (lf 6375858207) (lf 6375858207)) (node (lf 6644392003) (lf 1103512763877933126) (lf 6644392003) (lf 6644392003)) (lf 108203214755541699262988326) (lf 3490133))) (node (node (node (lf 1335435) (lf 16643981323) (lf 1335435) (lf 1335435)) (node (lf 1044936280432230536) (lf 9371981919621785370682) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 5167996997) (lf 828753600833699860) (lf 5167996997) (lf 5167996997)) (lf 2023651)) (node (node (lf 7527046280383705464964) (lf 1026932874287022156) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12953460911) (lf 1144039658134208598) (lf 12953460911) (lf 12953460911)) (node (lf 14295802005) (lf 6494019617145101828134) (lf 14295802005) (lf 14295802005)) (lf 17249067233)) (node (node (lf 14295408773) (lf 126457528238156) (lf 14295408773) (lf 14295408773)) (node (lf 1548461) (lf 1103478676064174106) (lf 1548461) (lf 1548461)) (lf 1585320401457250336) (lf 3178801)) (node (node (lf 2886000675) (lf 981879282807259180) (lf 2886000675) (lf 2886000675)) (node (lf 11953940565910645915652) (lf 891813890416492552) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 9076870067985174806694) (lf 3490145))) (node (node (node (lf 4630814725) (lf 981879282806915083) (lf 4630814725) (lf 4630814725)) (node (lf 3288703019) (lf 1026926275673751616) (lf 3288703019) (lf 3288703019)) (node (lf 5436465223) (lf 8560145016600784257046) (lf 5436465223) (lf 5436465223)) (lf 8523800679)) (node (node (lf 1695919) (lf 125351037157387) (lf 1695919) (lf 1695919)) (node (lf 1482805) (lf 9371972933313251541088) (lf 1482805) (lf 1482805)) (node (lf 1558297154224209946) (lf 7305703380186586021930) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3547567)) (node (node (lf 120409073868947) (lf 125358956118106) (lf 120409073868947) (lf 120409073868947)) (node (lf 139650796044462) (lf 1103478676869480486) (lf 139650796044462) (lf 139650796044462)) (lf 6913040483) (lf 3440955)) (node (node (lf 11611185315) (lf 1116987273641852972) (lf 11611185315) (lf 11611185315)) (node (lf 125907840311429) (lf 7231790286609372577804) (lf 125907840311429) (lf 125907840311429)) (lf 2040041) (lf 3424627))) (node (node (node (lf 1237127) (lf 98961818288139) (lf 1237127) (lf 1237127)) (node (lf 3288719403) (lf 8412724216084984234060) (lf 3288719403) (lf 3288719403)) (node (lf 14966972615) (lf 8560054946807259938842) (lf 14966972615) (lf 14966972615)) (lf 141303956299961)) (node (node (lf 14026940557) (lf 136348502524016) (lf 14026940557) (lf 14026940557)) (node (lf 1396180759832051750) (lf 1103473177297993736) (lf 1396180759832051750) (lf 1396180759832051750)) (node (lf 1810651) (lf 999906881764573252) (lf 1810651) (lf 1810651)) (lf 3244303)) (node (node (lf 14832279693) (lf 16643981424) (lf 14832279693) (lf 14832279693)) (node (lf 106115557171361) (lf 1103492971191943216) (lf 106115557171361) (lf 106115557171361)) (lf 7047258149) (lf 3260743)) (node (node (lf 1368103) (lf 1008905279020646452) (lf 1368103) (lf 1368103)) (node (lf 1712327) (lf 8191048000041778364428) (lf 1712327) (lf 1712327)) (lf 69826572574823) (lf 3506559)))) (node (node (node (node (lf 548899) (lf 15033491552) (lf 548899) (lf 548899)) (node (lf 15637815461) (lf 8412634134196832010298) (lf 15637815461) (lf 15637815461)) (node (lf 120410416455883) (lf 1044936278015803404) (lf 120410416455883) (lf 120410416455883)) (lf 7584161873)) (node (node (lf 1155085) (lf 918839882200645643) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 9150621005030519259220) (lf 1450033) (lf 1450033)) (node (lf 5704933443) (lf 8781695102167609573408) (lf 5704933443) (lf 5704933443)) (lf 141304358887615)) (node (node (lf 12013756563) (lf 119859250413626) (lf 12013756563) (lf 12013756563)) (node (lf 855787295844155546) (lf 1103509461450686476) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 140202833862875) (lf 8781695136252470034526) (lf 140202833862875) (lf 140202833862875)) (lf 3326241)) (node (node (lf 1297089471455674384) (lf 8412580083304722071596) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 15235326147) (lf 1103509466014089296) (lf 15235326147) (lf 15235326147)) (lf 131407143526599) (lf 3359067))) (node (node (node (lf 1597603) (lf 17046790270) (lf 1597603) (lf 1597603)) (node (lf 10994466657705893576714) (lf 8043699256020504772672) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5436448781) (lf 8781505944386189901844) (lf 5436448781) (lf 5436448781)) (lf 1859763)) (node (node (lf 385055) (lf 112157702848523) (lf 385055) (lf 385055)) (node (lf 12953460881) (lf 1144050653250650198) (lf 12953460881) (lf 12953460881)) (node (lf 52232641372183) (lf 882806693175001126) (lf 52232641372183) (lf 52232641372183)) (lf 17248821441)) (node (node (lf 5838725143) (lf 125358553464916) (lf 5838725143) (lf 5838725143)) (node (lf 4362592303) (lf 134702523744288) (lf 4362592303) (lf 4362592303)) (lf 17248821471) (lf 3326257)) (node (node (lf 11476967587) (lf 8412697176895033917484) (lf 11476967587) (lf 11476967587)) (node (lf 15369543875) (lf 8781505937789120135176) (lf 15369543875) (lf 15369543875)) (lf 66528037642343) (lf 3178857))) (node (node (node (lf 11074117765) (lf 1026915282369413164) (lf 11074117765) (lf 11074117765)) (node (lf 3288703013) (lf 9371981922920320254016) (lf 3288703013) (lf 3288703013)) (node (lf 6375989323) (lf 6272631660065350516762) (lf 6375989323) (lf 6375989323)) (lf 974951)) (node (node (lf 2214731789) (lf 1026940568519524363) (lf 2214731789) (lf 2214731789)) (node (lf 169328347742228) (lf 1035953266137808996) (lf 169328347742228) (lf 169328347742228)) (node (lf 121510733373595) (lf 855785096081817648) (lf 121510733373595) (lf 121510733373595)) (lf 3227913)) (node (node (lf 12684894363) (lf 139652607492186) (lf 12684894363) (lf 12684894363)) (node (lf 175926223028256) (lf 1103490771497566246) (lf 175926223028256) (lf 175926223028256)) (lf 1876195) (lf 3375425)) (node (node (lf 125905692565667) (lf 8412580087702768582708) (lf 125905692565667) (lf 125905692565667)) (node (lf 12027664488512300269574) (lf 8191020978444014092300) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 15235375275) (lf 3408249))) (node (node (node (lf 1188959098322862084) (lf 1026919680415924276) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3154468903) (lf 9150611993433217990732) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192783) (lf 909828290133966874) (lf 62128917192783) (lf 62128917192783)) (lf 17249018041)) (node (node (lf 11879587985) (lf 105564659515436) (lf 11879587985) (lf 11879587985)) (node (lf 136902151184565) (lf 1103489669972656136) (lf 136902151184565) (lf 136902151184565)) (node (lf 14832804045) (lf 1071965575314260038) (lf 14832804045) (lf 14832804045)) (lf 3195157)) (node (node (lf 990895282853200012) (lf 7822230229749414133804) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 141300197630113) (lf 134703329247300) (lf 141300197630113) (lf 141300197630113)) (lf 1099005867797004484) (lf 3195211)) (node (node (lf 11745419427) (lf 9371927873127721943092) (lf 11745419427) (lf 11745419427)) (node (lf 1712325) (lf 6272640659568023879692) (lf 1712325) (lf 1712325)) (lf 69826438291503) (lf 11543085067)))) (node (node (node (node (lf 1204357) (lf 15301959780) (lf 1204357) (lf 1204357)) (node (lf 12416589961) (lf 9371900854828492554298) (lf 12416589961) (lf 12416589961)) (node (lf 14698520779) (lf 8560145011103226118156) (lf 14698520779) (lf 14698520779)) (lf 974931)) (node (node (lf 9887797121270329483274) (lf 105560632983563) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 62126769446957) (lf 1035947767908483158) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916691) (lf 7010528450110397169700) (lf 14295916691) (lf 14295916691)) (lf 140204310257855)) (node (node (lf 46732801122323) (lf 112163071557696) (lf 46732801122323) (lf 46732801122323)) (node (lf 12685107381) (lf 1103473178103300116) (lf 12685107381) (lf 12685107381)) (lf 139653010940122) (lf 3227943)) (node (node (lf 15100813457) (lf 8412634126500250615852) (lf 15100813457) (lf 15100813457)) (node (lf 14161633475) (lf 5460866824533992112136) (lf 14161633475) (lf 14161633475)) (lf 135805726941351) (lf 3539291))) (node (node (node (lf 1409359877) (lf 837764098019508268) (lf 1409359877) (lf 1409359877)) (node (lf 12550774955) (lf 954868681635692608) (lf 12550774955) (lf 12550774955)) (node (lf 121509793849485) (lf 6125039690877872898070) (lf 121509793849485) (lf 121509793849485)) (lf 2007269)) (node (node (lf 1187979) (lf 116557292945492) (lf 1187979) (lf 1187979)) (node (lf 3959857203) (lf 9150593986731289870426) (lf 3959857203) (lf 3959857203)) (node (lf 16711950549) (lf 999900283486847014) (lf 16711950549) (lf 16711950549)) (lf 3195139)) (node (node (lf 1237126) (lf 14630469718) (lf 1237126) (lf 1237126)) (node (lf 106115691405487) (lf 1103475378200330276) (lf 106115691405487) (lf 106115691405487)) (lf 15101305041) (lf 3522869)) (node (node (lf 12013854883) (lf 8486511174787770613804) (lf 12013854883) (lf 12013854883)) (node (lf 14295867589) (lf 5682263784414951669772) (lf 14295867589) (lf 14295867589)) (lf 136904835916005) (lf 3162479))) (node (node (node (lf 13221798021) (lf 1116987274648551468) (lf 13221798021) (lf 13221798021)) (node (lf 97318390243469) (lf 8265096220299510841420) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 828753601236353050) (lf 7449862223) (lf 7449862223)) (lf 17114783975)) (node (node (lf 3288473609) (lf 1144037459110920203) (lf 3288473609) (lf 3288473609)) (node (lf 103916265447573) (lf 1144039658134306916) (lf 103916265447573) (lf 103916265447573)) (node (lf 120410684874907) (lf 8191291214212866113584) (lf 120410684874907) (lf 120410684874907)) (lf 3178765)) (node (node (lf 14832328853) (lf 139653010145376) (lf 14832328853) (lf 14832328853)) (node (lf 106115691421873) (lf 1103512761730449446) (lf 106115691421873) (lf 106115691421873)) (lf 15504007363) (lf 3547567)) (node (node (lf 15369347237) (lf 8412634130898297126964) (lf 15369347237) (lf 15369347237)) (node (lf 13893165251) (lf 7010438364923710062604) (lf 13893165251) (lf 13893165251)) (lf 15168258218) (lf 3539321))) (node (node (node (lf 145136608681990) (lf 864793387331960843) (lf 145136608681990) (lf 145136608681990)) (node (lf 7449468967) (lf 1144026463994773580) (lf 7449468967) (lf 7449468967)) (node (lf 12396716473473078771728) (lf 7674701303260138422298) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 2105565)) (node (node (lf 1204243) (lf 119858310889516) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 1103503963624030216) (lf 1531963) (lf 1531963)) (node (lf 53332690034775) (lf 8560172060188781084734) (lf 53332690034775) (lf 53332690034775)) (lf 3227927)) (node (node (lf 2214846487) (lf 810742498443296812) (lf 2214846487) (lf 2214846487)) (node (lf 9445602264933595480224) (lf 134705074077790) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1099005867796758692) (lf 3211601)) (node (node (lf 11879637157) (lf 8486529193584326639668) (lf 11879637157) (lf 11879637157)) (node (lf 1613961) (lf 6494019602851450667020) (lf 1613961) (lf 1613961)) (lf 110621361578709332299202606) (lf 12482723851))))) (node (node (node (node (node (lf 155653) (lf 13690830859) (lf 155653) (lf 155653)) (node (lf 11879637129) (lf 7822284280641524072506) (lf 11879637129) (lf 11879637129)) (node (lf 1908873) (lf 8560054939110678544396) (lf 1908873) (lf 1908873)) (lf 17114718383)) (node (node (lf 221195) (lf 1026922976333217803) (lf 221195) (lf 221195)) (node (lf 16040468655) (lf 8412724220483030745172) (lf 16040468655) (lf 16040468655)) (node (lf 14027432081) (lf 8781587012478017601562) (lf 14027432081) (lf 14027432081)) (lf 140753864720572)) (node (node (lf 10134659219) (lf 139649520484396) (lf 10134659219) (lf 10134659219)) (node (lf 1414162721943142426) (lf 1103472078054785036) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825364451415) (lf 8781587032269226901566) (lf 69825364451415) (lf 69825364451415)) (lf 3244315)) (node (node (lf 6375596059) (lf 8043618180232095678508) (lf 6375596059) (lf 6375596059)) (node (lf 5033730115) (lf 1103496271203270726) (lf 5033730115) (lf 5033730115)) (lf 61029808365607) (lf 3375445))) (node (node (node (lf 1335431) (lf 917515) (lf 1335431) (lf 1335431)) (node (lf 1044936280432230564) (lf 9150611983537613340730) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1679437) (lf 8560199054298754662412) (lf 1679437) (lf 1679437)) (lf 2007267)) (node (node (lf 13758472325) (lf 981896874993221643) (lf 13758472325) (lf 13758472325)) (node (lf 11216124835161333661712) (lf 123152819290198) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 186922681647172) (lf 7010555471708161441828) (lf 186922681647172) (lf 186922681647172)) (lf 1153061708313116862)) (node (node (lf 14295408787) (lf 13690912844) (lf 14295408787) (lf 14295408787)) (node (lf 1581245) (lf 1103478675795738646) (lf 1581245) (lf 1581245)) (lf 53332689952801) (lf 3195179)) (node (node (lf 2617548835) (lf 954857686519414828) (lf 2617548835) (lf 2617548835)) (node (lf 46734412128261) (lf 828753600028393480) (lf 46734412128261) (lf 46734412128261)) (lf 8781695141208057757862) (lf 3375457))) (node (node (node (lf 4630618117) (lf 954857688331354156) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 8412697187890150195264) (lf 1417261) (lf 1417261)) (node (lf 990906280989720716) (lf 891813891356016662) (lf 990906280989720716) (lf 990906280989720716)) (lf 8121147495)) (node (node (lf 1695883) (lf 119852807929867) (lf 1695883) (lf 1695883)) (node (lf 12550824099) (lf 1144034160576168026) (lf 12550824099) (lf 12550824099)) (node (lf 52232909840411) (lf 8560289140584953397286) (lf 52232909840411) (lf 52232909840411)) (lf 3326211)) (node (node (lf 12550627475) (lf 16643981398) (lf 12550627475) (lf 12550627475)) (node (lf 139650863194298) (lf 1103496268921569316) (lf 139650863194298) (lf 139650863194298)) (lf 141302345375905) (lf 3522871)) (node (node (lf 29140078338053) (lf 9371972904725949218860) (lf 29140078338053) (lf 29140078338053)) (node (lf 15369543813) (lf 6493920523659648335884) (lf 15369543813) (lf 15369543813)) (lf 16712016101) (lf 3482023))) (node (node (node (lf 319495) (lf 864790088797028363) (lf 319495) (lf 319495)) (node (lf 846771849111306380) (lf 8412697194487219961932) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13893198023) (lf 7305676349792728727578) (lf 13893198023) (lf 13893198023)) (lf 25233924214)) (node (node (lf 9731940489) (lf 1117018059967332363) (lf 9731940489) (lf 9731940489)) (node (lf 9002857885867424645268) (lf 1144050653250650224) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101305051) (lf 999903583229689918) (lf 15101305051) (lf 15101305051)) (lf 3326221)) (node (node (lf 12684894349) (lf 15435956326) (lf 12684894349) (lf 12684894349)) (node (lf 106115691323553) (lf 1103486374122078256) (lf 106115691323553) (lf 106115691323553)) (lf 6778806341) (lf 3162439)) (node (node (lf 125905692565637) (lf 8486457135990288580660) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630405) (lf 6493947545257412608012) (lf 1630405) (lf 1630405)) (lf 827437) (lf 3383707)))) (node (node (node (node (lf 548875) (lf 14630838362) (lf 548875) (lf 548875)) (node (lf 15637733513) (lf 864793390553235514) (lf 15637733513) (lf 15637733513)) (node (lf 12175202411205714526218) (lf 855785093665898508) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 62129856913489)) (node (node (lf 1269899) (lf 102263910432826) (lf 1269899) (lf 1269899)) (node (lf 12819226791) (lf 9150611997831264501844) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 855785095008075808) (lf 1728595) (lf 1728595)) (lf 1720444884563640382)) (node (node (lf 10403111059) (lf 105565599039546) (lf 10403111059) (lf 10403111059)) (node (lf 102816351084699) (lf 134702523580428) (lf 102816351084699) (lf 102816351084699)) (node (lf 105785658228184424395685918) (lf 8560289158177139441734) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3211553)) (node (node (lf 1318945) (lf 9150422824656682041388) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 1103496271471706186) (lf 13356277955) (lf 13356277955)) (lf 131407277777095) (lf 3539285))) (node (node (node (lf 1597579) (lf 16644137080) (lf 1597579) (lf 1597579)) (node (lf 1044936280432214152) (lf 1116994970223247418) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 42336231399437) (lf 855785094202769428) (lf 42336231399437) (lf 42336231399437)) (lf 2023635)) (node (node (lf 253969) (lf 1026932871938015243) (lf 253969) (lf 253969)) (node (lf 12953460909) (lf 1144040757645852758) (lf 12953460909) (lf 12953460909)) (node (lf 9003002017000365523092) (lf 828755801064947750) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17249067201)) (node (node (lf 14295670933) (lf 13691125836) (lf 14295670933) (lf 14295670933)) (node (lf 1564735) (lf 1103472079396962336) (lf 1564735) (lf 1564735)) (lf 15101321437) (lf 3211569)) (node (node (lf 3422871587) (lf 1008900880974135340) (lf 3422871587) (lf 3422871587)) (node (lf 11953940565911115702276) (lf 999900281473581064) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 1908841) (lf 3514795))) (node (node (node (lf 9463472261) (lf 981879286095626284) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 9150611986836148224064) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376005711) (lf 6125039693076896153626) (lf 6376005711) (lf 6376005711)) (lf 8523800663)) (node (node (lf 927837190414745734) (lf 126452897726550) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 169328347856932) (lf 9371981940512506298464) (lf 169328347856932) (lf 169328347856932)) (node (lf 1558295504352788506) (lf 7453277332776530870314) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3383707)) (node (node (lf 981886983751221386) (lf 126458467762266) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1581121) (lf 134702523793446) (lf 1581121) (lf 1581121)) (lf 6913024067) (lf 3506491)) (node (node (lf 12148056227) (lf 1144008871808729132) (lf 12148056227) (lf 12148056227)) (node (lf 125908377182341) (lf 7305577262904345001996) (lf 125908377182341) (lf 125908377182341)) (lf 16040878283) (lf 3506547))) (node (node (node (lf 1368199) (lf 981883680853491723) (lf 1368199) (lf 1368199)) (node (lf 3288719399) (lf 1008918474234003532) (lf 3288719399) (lf 3288719399)) (node (lf 16040714439) (lf 8781415875692177211418) (lf 16040714439) (lf 16040714439)) (lf 16712130745)) (node (node (lf 10805715081) (lf 136347495825419) (lf 10805715081) (lf 10805715081)) (node (lf 1396180759832051734) (lf 1103475376321282056) (lf 1396180759832051734) (lf 1396180759832051734)) (node (lf 15101305045) (lf 1044942878038360132) (lf 15101305045) (lf 15101305045)) (lf 3260687)) (node (node (lf 846764701211852940) (lf 17046683760) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 106115557105825) (lf 1103496269726875696) (lf 106115557105825) (lf 106115557105825)) (lf 57731139018789) (lf 3293511)) (node (node (lf 6912532515) (lf 1144013269855027252) (lf 6912532515) (lf 6912532515)) (node (lf 15638077639) (lf 8781343810401557757964) (lf 15638077639) (lf 15638077639)) (lf 62129856897071) (lf 3539327)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15033171979) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416491657) (lf 918836586081779770) (lf 12416491657) (lf 12416491657)) (node (lf 13893214411) (lf 7305766414088694906892) (lf 13893214411) (lf 13893214411)) (lf 7584161841)) (node (node (lf 9887652990688889487364) (lf 105558888153099) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 35737416622125) (lf 1117009263874408532) (lf 35737416622125) (lf 35737416622125)) (node (lf 6107619411) (lf 6272640672762163413028) (lf 6107619411) (lf 6107619411)) (lf 141304358756543)) (node (node (lf 14161240211) (lf 125356808634426) (lf 14161240211) (lf 14161240211)) (node (lf 846779546229620890) (lf 1103464382010146836) (lf 846779546229620890) (lf 846779546229620890)) (lf 140202833862863) (lf 3178789)) (node (node (lf 10625756967207516225552) (lf 864785693971841068) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13624729795) (lf 1103512764549021776) (lf 13624729795) (lf 13624729795)) (lf 131407143526567) (lf 3391835))) (node (node (node (lf 7158066364012550996100) (lf 810742494416699403) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994520702000933650442) (lf 8412634137495366893632) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 121510062301387) (lf 6125012669280108625942) (lf 121510062301387) (lf 121510062301387)) (lf 1728691)) (node (node (lf 647199) (lf 1117004866834595916) (lf 647199) (lf 647199)) (node (lf 864788446912544912) (lf 8412724223781565628506) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12618104422856248672326) (lf 891813892429758502) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 1157564758855778496)) (node (node (lf 10256777031044682629126) (lf 126458065109076) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8523358271) (lf 1103489671583268896) (lf 8523358271) (lf 8523358271)) (lf 15101321377) (lf 3375413)) (node (node (lf 12013838499) (lf 981879284283686956) (lf 12013838499) (lf 12013838499)) (node (lf 117111747289283) (lf 8191246156226359771144) (lf 117111747289283) (lf 117111747289283)) (lf 66528037642341) (lf 3228009))) (node (node (node (lf 13221601413) (lf 94565516541959) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292645) (lf 1116998268758130752) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 6493992588950267789338) (lf 7449731147) (lf 7449731147)) (lf 974935)) (node (node (lf 3288473613) (lf 119854284357643) (lf 3288473613) (lf 3288473613)) (node (lf 101716973740197) (lf 9150621013826612281444) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610245066955) (lf 936849889374634032) (lf 122610245066955) (lf 122610245066955)) (lf 3260681)) (node (node (lf 14832378011) (lf 125359358771296) (lf 14832378011) (lf 14832378011)) (node (lf 1441187619047604256) (lf 1103496269055787046) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 15369789635) (lf 3408193)) (node (node (lf 125906229436579) (lf 7822338320538517733428) (lf 125906229436579) (lf 125906229436579)) (node (lf 12027736546106338197510) (lf 8559955859918876213260) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 15973761226) (lf 3424633))) (node (node (node (lf 1188959098322862084) (lf 98965107114036) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 4228243499) (lf 1035940071998275660) (lf 4228243499) (lf 4228243499)) (node (lf 62128917192781) (lf 936849887898239002) (lf 62128917192781) (lf 62128917192781)) (lf 16712016057)) (node (node (lf 14027071633) (lf 112161729380396) (lf 14027071633) (lf 14027071633)) (node (lf 16711622837) (lf 1103490769484300296) (lf 16711622837) (lf 16711622837)) (node (lf 1810645) (lf 1044949475108126800) (lf 1810645) (lf 1810645)) (lf 3227925)) (node (node (lf 990895282450497676) (lf 8043591158634331406380) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 7121298999747529801888) (lf 134703463465030) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1099005867797004452) (lf 3244363)) (node (node (lf 15503515811) (lf 8412724202890844700724) (lf 15503515811) (lf 15503515811)) (node (lf 15638077637) (lf 828753600296828940) (lf 15638077637) (lf 15638077637)) (lf 13503584177088541540430) (lf 11543863340)))) (node (node (node (node (lf 1335429) (lf 15436144742) (lf 1335429) (lf 1335429)) (node (lf 15637881009) (lf 1026922976333447226) (lf 15637881009) (lf 15637881009)) (node (lf 13893198019) (lf 7453376395475658784780) (lf 13893198019) (lf 13893198019)) (lf 974899)) (node (node (lf 11611021453) (lf 1144019866924613643) (lf 11611021453) (lf 11611021453)) (node (lf 11215908654132681342992) (lf 119854284357718) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698569923) (lf 7305676355290286866468) (lf 14698569923) (lf 14698569923)) (lf 140203773386943)) (node (node (lf 46732801122309) (lf 123158187999296) (lf 46732801122309) (lf 46732801122309)) (node (lf 12685107373) (lf 1103478675661520916) (lf 12685107373) (lf 12685107373)) (lf 1144037465621479630) (lf 3260711)) (node (node (lf 15101075617) (lf 918828889500385324) (lf 15101075617) (lf 15101075617)) (node (lf 15235375299) (lf 6272523563778688778248) (lf 15235375299) (lf 15235375299)) (lf 131407143297191) (lf 3244383))) (node (node (node (lf 2483101701) (lf 864785690750451723) (lf 2483101701) (lf 2483101701)) (node (lf 11745452195) (lf 9371900858127027437632) (lf 11745452195) (lf 11745452195)) (node (lf 114912724033677) (lf 6272631657866327261206) (lf 114912724033677) (lf 114912724033677)) (lf 2007253)) (node (node (lf 1187975) (lf 981901276059746388) (lf 1187975) (lf 1187975)) (node (lf 483379) (lf 1026940569324912730) (lf 483379) (lf 483379)) (node (lf 2040021) (lf 1044936279760633894) (lf 2040021) (lf 2040021)) (lf 3227907)) (node (node (lf 1269787) (lf 15033172054) (lf 1269787) (lf 1269787)) (node (lf 140200686117051) (lf 1103478676735262756) (lf 140200686117051) (lf 140200686117051)) (lf 15101304993) (lf 3359031)) (node (node (lf 12013887651) (lf 1008900882047959084) (lf 12013887651) (lf 12013887651)) (node (lf 15369609413) (lf 5903624713299868942348) (lf 15369609413) (lf 15369609413)) (lf 15638257893) (lf 3244399))) (node (node (node (lf 7231862348606289805445) (lf 1116987273641295883) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 103915460010125) (lf 8412670172889455689804) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448523) (lf 7453232287984164061210) (lf 14027448523) (lf 14027448523)) (lf 139654621749478)) (node (node (lf 5435957257) (lf 125353386180708) (lf 5435957257) (lf 5435957257)) (node (lf 101716973625493) (lf 9372063007504822370404) (lf 101716973625493) (lf 101716973625493)) (node (lf 999920078253867210) (lf 8560289146082511536176) (lf 999920078253867210) (lf 999920078253867210)) (lf 3195149)) (node (node (lf 12684845197) (lf 126459138850916) (lf 12684845197) (lf 12684845197)) (node (lf 106115691421857) (lf 1103478677137915946) (lf 106115691421857) (lf 106115691421857)) (lf 15504007331) (lf 3178821)) (node (node (lf 12148056197) (lf 918833287546896436) (lf 12148056197) (lf 12148056197)) (node (lf 15503777987) (lf 7453160222693544607756) (lf 15503777987) (lf 15503777987)) (lf 925797) (lf 3187075))) (node (node (node (lf 1122437) (lf 918836583665713163) (lf 1122437) (lf 1122437)) (node (lf 7449600047) (lf 1026937269984608340) (lf 7449600047) (lf 7449600047)) (node (lf 14027448525) (lf 7453376403172240179226) (lf 14027448525) (lf 14027448525)) (lf 2105533)) (node (node (lf 1543675923) (lf 123156845821996) (lf 1543675923) (lf 1543675923)) (node (lf 34638576050203) (lf 1103509461182251016) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034767) (lf 8781532989073698357310) (lf 53332690034767) (lf 53332690034767)) (lf 3277079)) (node (node (lf 4228128799) (lf 9150395803058917769260) (lf 4228128799) (lf 4228128799)) (node (lf 9445602264933327044768) (lf 134705745166440) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1892455) (lf 3244369)) (node (node (lf 12416508069) (lf 1026919678603984948) (lf 12416508069) (lf 12416508069)) (node (lf 15637979273) (lf 7010528436916257636364) (lf 15637979273) (lf 15637979273)) (lf 17114718439) (lf 12483387450))))) (node (node (node (node (node (lf 286725) (lf 14228185172) (lf 286725) (lf 286725)) (node (lf 15637815463) (lf 864793388808405050) (lf 15637815463) (lf 15637815463)) (node (lf 1044949476048404616) (lf 8781415867995595816972) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 140203773452463)) (node (node (lf 352267) (lf 1035930177937129530) (lf 352267) (lf 352267)) (node (lf 11745452199) (lf 1008922872280514644) (lf 11745452199) (lf 11745452199)) (node (lf 123709085556881) (lf 828753601639006240) (lf 123709085556881) (lf 123709085556881)) (lf 2089087)) (node (node (lf 10403094675) (lf 112162266251316) (lf 10403094675) (lf 10403094675)) (node (lf 105015911276715) (lf 1103473177566429196) (lf 105015911276715) (lf 105015911276715)) (node (lf 69825364418639) (lf 8560289153779092930622) (lf 69825364418639) (lf 69825364418639)) (lf 3277083)) (node (node (lf 4228112407) (lf 8264979109117012951084) (lf 4228112407) (lf 4228112407)) (node (lf 5033746499) (lf 1103503967784779846) (lf 5033746499) (lf 5033746499)) (lf 56631493189671) (lf 3391829))) (node (node (node (lf 1597575) (lf 1138800) (lf 1597575) (lf 1597575)) (node (lf 1044931881714614408) (lf 9371972912422530613306) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 44535388921925) (lf 8781559983183671934988) (lf 44535388921925) (lf 44535388921925)) (lf 2007251)) (node (node (lf 112711552835717) (lf 1008918473160097803) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702701) (lf 1117015860944044118) (lf 11879702701) (lf 11879702701)) (node (lf 186922681647124) (lf 855785095276511268) (lf 186922681647124) (lf 186922681647124)) (lf 1148553160883421374)) (node (node (lf 117110136283283) (lf 119860458373196) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685058221) (lf 134702523662358) (lf 12685058221) (lf 12685058221)) (lf 193520556818512) (lf 3244331)) (node (node (lf 2885984291) (lf 9150539918246993887276) (lf 2885984291) (lf 2885984291)) (node (lf 11953868503918561476612) (lf 6494019600652427411464) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 9076843046387410583718) (lf 3408225))) (node (node (node (lf 2483200005) (lf 94567060389932) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131685) (lf 981890279399964736) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 999900282413105174) (lf 1695823) (lf 1695823)) (lf 8121147479)) (node (node (lf 1433735) (lf 123151745466379) (lf 1433735) (lf 1433735)) (node (lf 12550824083) (lf 9372063002007264231514) (lf 12550824083) (lf 12550824083)) (node (lf 1558297154224275530) (lf 8781650069469870669862) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3449251)) (node (node (lf 14698111123) (lf 17046683734) (lf 14698111123) (lf 14698111123)) (node (lf 1144019871287689390) (lf 1103509463061299236) (lf 1144019871287689390) (lf 1144019871287689390)) (lf 9445746397716005126304) (lf 3359035)) (node (node (lf 55528894341157) (lf 1035922479812231212) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377247941) (lf 828743704692031500) (lf 125908377247941) (lf 125908377247941)) (lf 16712016101) (lf 3359091))) (node (node (node (lf 581639) (lf 918833285130780683) (lf 581639) (lf 581639)) (node (lf 846773498580074636) (lf 981896876469731404) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14966972619) (lf 7453250302382673575962) (lf 14966972619) (lf 14966972619)) (lf 25233924200)) (node (node (lf 10805715085) (lf 1117018061242564708) (lf 10805715085) (lf 10805715085)) (node (lf 4228177943) (lf 1103458883646619656) (lf 4228177943) (lf 4228177943)) (node (lf 14832853205) (lf 1044939579503476798) (lf 14832853205) (lf 14832853205)) (lf 3162383)) (node (node (lf 14832377997) (lf 136354877866086) (lf 14832377997) (lf 14832377997)) (node (lf 141300197744817) (lf 1103489672657010736) (lf 141300197744817) (lf 141300197744817)) (lf 6778806309) (lf 3211591)) (node (node (lf 125906229436549) (lf 9150539922645040398388) (lf 125906229436549) (lf 125906229436549)) (node (lf 15637995717) (lf 7010456379322219577356) (lf 15637995717) (lf 15637995717)) (lf 630829) (lf 3408255)))) (node (node (node (node (lf 286739) (lf 14630469643) (lf 286739) (lf 286739)) (node (lf 12416589989) (lf 9150449853951027707962) (lf 12416589989) (lf 12416589989)) (node (lf 12175256455500821782538) (lf 909828289194442764) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 62129856913457)) (node (node (lf 1400971) (lf 1144016568389681163) (lf 1400971) (lf 1400971)) (node (lf 16040452263) (lf 9371972926716181774420) (lf 16040452263) (lf 16040452263)) (node (lf 5839167571) (lf 1044936279357980704) (lf 5839167571) (lf 5839167571)) (lf 1720444884563509310)) (node (node (lf 12013723795) (lf 112162668904506) (lf 12013723795) (lf 12013723795)) (node (lf 855787295844221098) (lf 1103486371706159116) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 105785658223678075989245982) (lf 8781650087062056714310) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3244321)) (node (node (lf 53330676293649) (lf 9371783753541599313964) (lf 53330676293649) (lf 53330676293649)) (node (lf 13624713411) (lf 1103503968053215306) (lf 13624713411) (lf 13624713411)) (lf 131407277777063) (lf 3359063))) (node (node (node (lf 1335443) (lf 17046757502) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 1144016568390123578) (lf 1400875) (lf 1400875)) (node (lf 5436448837) (lf 7231979442191768993812) (lf 5436448837) (lf 5436448837)) (lf 2023603)) (node (node (lf 385041) (lf 1026932874555457612) (lf 385041) (lf 385041)) (node (lf 11879686289) (lf 136347495825494) (lf 11879686289) (lf 11879686289)) (node (lf 52232641470487) (lf 828759099599880230) (lf 52232641470487) (lf 52232641470487)) (lf 17249018081)) (node (node (lf 954862087049461892) (lf 136353133035596) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362592315) (lf 1103473178908606496) (lf 4362592315) (lf 4362592315)) (lf 123710025212113) (lf 3244337)) (node (node (lf 6644097059) (lf 1026915279752052780) (lf 6644097059) (lf 6644097059)) (node (lf 13758931139) (lf 1044936277747367944) (lf 13758931139) (lf 13758931139)) (lf 62129454243941) (lf 3539297))) (node (node (node (lf 10000343173) (lf 1008900880973791243) (lf 10000343173) (lf 10000343173)) (node (lf 3020251173) (lf 9371972915721065496640) (lf 3020251173) (lf 3020251173)) (node (lf 7449747535) (lf 6272613645666841002010) (lf 7449747535) (lf 7449747535)) (lf 1040503)) (node (node (lf 1187857) (lf 7516897291) (lf 1187857) (lf 1187857)) (node (lf 169328347856916) (lf 1144037459111051360) (lf 169328347856916) (lf 169328347856916)) (node (lf 12765570287405265141786) (lf 8781442906086034505770) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3178761)) (node (node (lf 10805797013) (lf 14630649946) (lf 10805797013) (lf 10805797013)) (node (lf 35738356162593) (lf 1103486373450989606) (lf 35738356162593) (lf 35738356162593)) (lf 6913024035) (lf 3522875)) (node (node (lf 15369281699) (lf 9372062976718496792620) (lf 15369281699) (lf 15369281699)) (node (lf 8412670172895966150788) (lf 7453151215494289850380) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16040878251) (lf 3252619))) (node (node (node (lf 1630343) (lf 1026919680147488820) (lf 1630343) (lf 1630343)) (node (lf 4228259887) (lf 8486529206778466173004) (lf 4228259887) (lf 4228259887)) (node (lf 16040845519) (lf 7453277323980437848090) (lf 16040845519) (lf 16040845519)) (lf 17249018089)) (node (node (lf 11879456905) (lf 136348770959472) (lf 11879456905) (lf 11879456905)) (node (lf 1396180759831953430) (lf 1103478674856214536) (lf 1396180759831953430) (lf 1396180759831953430)) (node (lf 15101305037) (lf 999907981276201030) (lf 15101305037) (lf 15101305037)) (lf 3293455)) (node (node (lf 990879889287708812) (lf 139654620758136) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 106115288670369) (lf 1103503966308384816) (lf 106115288670369) (lf 106115288670369)) (lf 6778560549) (lf 3342663)) (node (node (lf 6912598055) (lf 8265123228703135580212) (lf 6912598055) (lf 6912598055)) (node (lf 1908935) (lf 6272631652368769122316) (lf 1908935) (lf 1908935)) (lf 69826572574767) (lf 1105931)))) (node (node (node (node (lf 1106053) (lf 15033524320) (lf 1106053) (lf 1106053)) (node (lf 15637880997) (lf 8412670162993851039802) (lf 15637880997) (lf 15637880997)) (node (lf 120410282221763) (lf 7453340366678639755276) (lf 120410282221763) (lf 120410282221763)) (lf 7583965233)) (node (node (lf 9887797105876965343236) (lf 981890277923356683) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 62126769446959) (lf 9372062998708729348180) (lf 62126769446959) (lf 62126769446959)) (node (lf 14698586323) (lf 828753601907441700) (lf 14698586323) (lf 14698586323)) (lf 140204310388959)) (node (node (lf 7748434236364146507923) (lf 12483166266) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855786745484361882) (lf 1103469879568367636) (lf 855786745484361882) (lf 855786745484361882)) (lf 140202699612367) (lf 3227941)) (node (node (lf 10625756967207516225552) (lf 9371810775139363586092) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14161600707) (lf 1103509466953613406) (lf 14161600707) (lf 14161600707)) (lf 127008828350631) (lf 3440987))) (node (node (node (lf 1089541) (lf 810742500255236140) (lf 1089541) (lf 1089541)) (node (lf 11745468587) (lf 918839884616663104) (lf 11745468587) (lf 11745468587)) (node (lf 114912724082829) (lf 6272586621870053474326) (lf 114912724082829) (lf 114912724082829)) (lf 1108019663920054450)) (node (node (lf 647215) (lf 1117004865827602443) (lf 647215) (lf 647215)) (node (lf 1466419) (lf 8486511200076538052698) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672278) (lf 909828290939273254) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3162371)) (node (node (lf 10134634630) (lf 14227996756) (lf 10134634630) (lf 10134634630)) (node (lf 4228341807) (lf 1103509462792863776) (lf 4228341807) (lf 4228341807)) (lf 141302345490641) (lf 3391797)) (node (node (lf 15235063971) (lf 9371927868729675431980) (lf 15235063971) (lf 15235063971)) (node (lf 125907840311491) (lf 8781650052977196253192) (lf 125907840311491) (lf 125907840311491)) (lf 1621357445551800420) (lf 3309929))) (node (node (node (lf 11074183301) (lf 94567060602924) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292621) (lf 1144019866925006912) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 7453223280784909303834) (lf 6375989319) (lf 6375989319)) (lf 17114800375)) (node (node (lf 5435957261) (lf 1144034160575987723) (lf 5435957261) (lf 5435957261)) (node (lf 101716973740181) (lf 9371981942711529554020) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610245066907) (lf 999900284157935664) (lf 122610245066907) (lf 122610245066907)) (lf 3293449)) (node (node (lf 10403094669) (lf 126458870415456) (lf 10403094669) (lf 10403094669)) (node (lf 175926222913568) (lf 1103503965637296166) (lf 175926222913568) (lf 175926222913568)) (lf 15369789603) (lf 3440961)) (node (node (lf 12148121765) (lf 918833285802065972) (lf 12148121765) (lf 12148121765)) (node (lf 12027736550504854511622) (lf 8781316788803793485836) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 15973761194) (lf 3449251))) (node (node (node (lf 1188959098322862084) (lf 98963563118603) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 7449468971) (lf 9150621000632472748108) (lf 7449468971) (lf 7449468971)) (node (lf 12396644407632502292496) (lf 999900282681540634) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 9445854497302812360888)) (node (node (lf 14027202705) (lf 116559775957036) (lf 14027202705) (lf 14027202705)) (node (lf 16711688377) (lf 1103492968507588616) (lf 16711688377) (lf 16711688377)) (node (lf 1810637) (lf 1044957171689521246) (lf 1810637) (lf 1810637)) (lf 3162391)) (node (node (lf 990895282853150860) (lf 8264952087519248678956) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 9445602264933595545776) (lf 134703731900490) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 9003056068993060733092) (lf 3342667)) (node (node (lf 15503581351) (lf 1008905280094470196) (lf 15503581351) (lf 15503581351)) (node (lf 14027366537) (lf 7453232280287582666764) (lf 14027366537) (lf 14027366537)) (lf 13503521126143398363182) (lf 12080701492)))) (node (node (node (node (lf 1597573) (lf 15435874315) (lf 1597573) (lf 1597573)) (node (lf 15637815433) (lf 1144016568389910586) (lf 15637815433) (lf 15637815433)) (node (lf 14698537163) (lf 8191246158425383026700) (lf 14698537163) (lf 14698537163)) (lf 679987)) (node (node (lf 13758505101) (lf 1144019867797536832) (lf 13758505101) (lf 13758505101)) (node (lf 11216124826914795126800) (lf 1117012562409111638) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698569875) (lf 7453250307880231714852) (lf 14698569875) (lf 14698569875)) (lf 1153061708850118878)) (node (node (lf 1243022085866012676) (lf 125357211287616) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1548475) (lf 134702523645972) (lf 1548475) (lf 1548475)) (lf 139653010940110) (lf 3309863)) (node (node (lf 123708011454609) (lf 9150503889449974857772) (lf 123708011454609) (lf 123708011454609)) (node (lf 8338874188302428700867) (lf 7010429355525432049672) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 135805189808295) (lf 3277151))) (node (node (node (lf 4630585349) (lf 918828887084204043) (lf 4630585349) (lf 4630585349)) (node (lf 12550791339) (lf 1026926274868330560) (lf 12550791339) (lf 12550791339)) (node (lf 990906280989769924) (lf 828753600967917590) (lf 990906280989769924) (lf 990906280989769924)) (lf 2007221)) (node (node (lf 1433745) (lf 1026937269984591883) (lf 1433745) (lf 1433745)) (node (lf 12550840499) (lf 9371972930014716657754) (lf 12550840499) (lf 12550840499)) (node (lf 2040033) (lf 1071957877524906022) (lf 2040033) (lf 2040033)) (lf 3252619)) (node (node (lf 10404224882845061103626) (lf 15301640278) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 140200686117039) (lf 134702523777060) (lf 140200686117039) (lf 140200686117039)) (lf 17248821457) (lf 3408183)) (node (node (lf 15235113123) (lf 8486529189186280128556) (lf 15235113123) (lf 15235113123)) (node (lf 13758931077) (lf 6051198665889813790732) (lf 13758931077) (lf 13758931077)) (lf 15638257893) (lf 3285391))) (node (node (node (lf 1105927) (lf 1116987274916986924) (lf 1105927) (lf 1105927)) (node (lf 846773498580123812) (lf 954875278705459276) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14027448519) (lf 6494019610548032061466) (lf 14027448519) (lf 14027448519)) (lf 2039929)) (node (node (lf 3288604689) (lf 125351842578443) (lf 3288604689) (lf 3288604689)) (node (lf 9002857885867424759972) (lf 1117019159479058534) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 999920078253867162) (lf 891817192172601406) (lf 999920078253867162) (lf 999920078253867162)) (lf 3244301)) (node (node (lf 14832328845) (lf 15301738596) (lf 14832328845) (lf 14832328845)) (node (lf 106115691389105) (lf 134702523826218) (lf 106115691389105) (lf 106115691389105)) (lf 1859779) (lf 3195205)) (node (node (lf 15369412773) (lf 954862082821095476) (lf 15369412773) (lf 15369412773)) (node (lf 15503843527) (lf 8781325796003048243212) (lf 15503843527) (lf 15503843527)) (lf 925773) (lf 3219847))) (node (node (node (lf 1187977) (lf 918836587893719098) (lf 1187977) (lf 1187977)) (node (lf 11879702699) (lf 1117009263874195540) (lf 11879702699) (lf 11879702699)) (node (lf 123709085573325) (lf 7674755346455666966554) (lf 123709085573325) (lf 123709085573325)) (lf 2007261)) (node (node (lf 1812111379) (lf 125355869110316) (lf 1812111379) (lf 1812111379)) (node (lf 1414164371814629418) (lf 1103512759717183496) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 69825498701915) (lf 8560181067388035842110) (lf 69825498701915) (lf 69825498701915)) (lf 3326231)) (node (node (lf 6375612447) (lf 7084387488397454164012) (lf 6375612447) (lf 6375612447)) (node (lf 9445602263833815416992) (lf 134706147819630) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 61029942616135) (lf 3260753)) (node (node (lf 11208532105) (lf 9150611980239078457396) (lf 11208532105) (lf 11208532105)) (node (lf 1908945) (lf 7305676342096147333132) (lf 1908945) (lf 1908945)) (lf 16040911055) (lf 12886007872))))))
set_option maxRecDepth 524288 in
private def p25654 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b123a8c7510f851ee63a887b88f471d443d147838ea21e0a3b1c7510ec51e863d087c08f6f1e843db479f8f7e1e7a388c7bf0e211aee3ef86ba8ebf1f7c3af46218f9a1882362c7c70c41005636280148d831b0400a46bd8d7a005235dc6bb00291ade35b801480e7036403080729caf05e472b4d6d811e35b26b2c6391ac9108e04884228157022c05545758c7615d2171c63f05c534b60368d2c83f301b40fc4243811e090a697c08f1a5d15ee31d857a8aef18ec2bb45798c7615e2256c63d09590b8631f82e085cb18fc17242df8c7e0b7a33bc6390ced354e31f8d529a3301b468c4e5b8d561a1272cc2911bc91c8e391823280e7382c0394e57810a03fc09f4e558abe00d2369c6d30f9e1cbc14e85e1054505be34286250bb505b60b7868302d939461378e509ca703ec09b4e5181be0d3c14e413b80d604ea6a4c5391a91393e31585da87c301bc1f0437d8a6a147a1bac37d0cfa0dd24d5c50113551dde3a887768e031f743804e4d8106035412880430129392e01883ce9c93023472146ed80660f3a0f8c06503e102e637680b89c8f03dc722c45f0199390e07b8e4188c20332361c6c3013138fe15580cc9c7b184423c413980de04e271dc34f032138e63b286ce9c6f1c0c3b34e35870e1042719c0f71c611dce3ef87729c63023c13f80cc8dcf018403bc0b90dce1f743678077000e1f826e4c0b91b9204d2717c06d05020332716c039013138ae06d84510d7d38a62248061070e0f52713c06107a938963bc84788de31bc405c4e2380c204d2379c5250de538866ef877c8d7f018435f4db78dce02e23f0cdb703e11f263f087c90c41386e0308e1a9c3f377c3974e1d81b201ee030807a9c3700f40394e1980c236c270bc061007e01d270ac34f0545384e292847a9c231bec3824dc1802a02e46e086ba8e531e8439447618f9e1d82707c1b304c5350e08281368edf1d443b746c38d8602e2374c6e901711bce05c847b1a861b9a08fc03b00c2036403a86f3023d38366fc83569c1737840c84e0980c2034404a80751c0f377c36f4e05892a13ec2644e0389f62b2a700c283068d08c604382309bff0cc41a84dfd8fce1d263f087489bf71e0c3a886e49bf31f543ab4da9892236a2364c6c90f1537de32186629beb1f9c3cac7e10f291f563eb87d48ddf1bbc05c47878fc21e1a6adc2bb059d1c8e3918d5b053937ce6cf82cc9be31934280868e9bdf0aec1664ded8e761d6c3ed8d1e9bd70b346f4c73b0eb61f6c3324de7857a0ce418047e38fca1f8c6d046f38de61f7c3684de588c6033209bc06b026d375e15d8dd69bc71f74391471b8f9e1c6a6f0c70f1bbf1f3c3694ddd8e560a8a6ebc2cd1b0a0c023a3c7e50e8d373e6cf86628e4b1c946e7829e8dbb1f7c36e4db39b660a7a6e3c7df0e491da60ce837e8e3f01946eb471982f202e404b86c38dce1f7436d46b98e321c7c35c86c30d9e1db46e346eb8dd602e235fc0b90dce1bac35c86bf0d9e1da46e3cdc700ed376e3e787689bb31c7c3d0876c9baf06ac0f84dd5870e12cc1ec4dd38a8206826e8c095053a1b746e7c7df0e5937360488dcb88ba033237dc7cf0df5372637d87cf0dd51cc636187309b8f00241ea46f78fba1bda6e2c063007a03646d8c073017236c436747078f7e1c1a6decdbd0e31370e3ee87188e071f7c38147658fba1d926e0c7df0dd136fe38581929b7b1f743674dbb8fbe1bca6dcc6c30e3d36de38f80b90d861bba0a6c08d021a05326dac29d1b6702e43958db18fba1b9a6d7c0bf069536b669286609b5711c421f4d29811a05323a2c6431a511b2e36587449b0b36143a34d71864a13dc6b84da9894e1e2c33286c98d921f626d3c6431b4b3684366c6cd0fc5368e04f84449b43190c3474d7b9af61d1a6cfc7d30e6f1f8439b4d9d8fa61992363c7d50d8e1d5c1a8478f8f1e1b3636687d10cc9366e14983509b33123c2534d97868e032c28f4d9582320b3a6c9c61f059d364632186649b1f06dc01a4d8d892213226c5c64f0d1d36263a9873d8fca1cf239cc73906a61b1c3ab4d878fc636163f287349b070ae41674d8189d21a123e5c7cb0c411e263eb87889aff195c3504d7d822a044c31b47938f321eb43a647858f0a1f943c94d7b8fca1f426bcc6210f2e1f5c3e54d778fca1e3a6bac7d70e7135ce27b809f033605ca6b8c199013e05ca699c6251a6535be19286849adb0a241214d6b89e60f1c21f4d6989d2106c21f4d678cc21ea629387d50fae1ea22b9c63b0ae5359635486769ac7193c19a82ea9ac3123c2524d5f867a0c4229bc3950a6d29de6af8d610b5e16d453b4d6194f216c453a4d5f94e629c42d98a6e9abb0a7c38c8d5b8fba1caa6acc31d0629355e3568d5586461a1237ec7bf0df9354e18d82bf05bd354606280c9006906de0da81b70c6d353e32b851a9a9b11bc0664d4b89de11026a4c4610a31351e27784449a8b11dc3b28d438fba1de26a0c2850c1114de0488465084514be29b852f0d0934fe31f81df0af534f60f381d5006934ee3138d3989ee34de19586849a6b189c699c3251a6313dc3424d2f8372090a696c59d1a3134ae085811502e112062408489019934a63318d278d1a34963e88d238fca1f8a690c6470cc9347e32486649a3b126424d80349a370af419782fe9a3306e414381f89a2f13ec68ac495098d) (q (ReplayFast.packedGroup 6 0x23c0158be105fa302c7c88bf097cb2f8c61b8c5f18c60b9c1288c5903fa314a5f0c24501220064047802b17ca3e445f04f9b86721d12605c24d048e302a652c7d30e6e37ba5f2c08b011a09341238be497e32fc41248ca49f330244046851309c13e5e278819d02e522be048808f0bca22ba64acc9b187a0b9c64a4f958922129a7c9c4a7059e3ad639d878c98ab022c0148019011a3ad40b64be18116023c0468be118a6092462a4f919d1207a27c7c49709c53e1e1938f869f1b0c8c045808f1f113e2e2f088ee91c3024404785e11d121794470489f865e0ce444f4edb88a23b6a457ce89115d3e2615682629f0f075c1324f858c920bb433286cb0fb53c9631f8f249f0713fc2644f3d805204da446c3231e7920ee41d85e111193e0602a80aa9eff19e47bec1bd037e18da7bdc065034a1ada7bcc1011b913dde04484530f593dd613c818b0dd53dce074825701553dc6325868c9edf03cc066425584fe09547b6c1b304851f8e3f187d09ed73d64066808d06293da62148427179537e66fc8d1e9ecf3b341e94f659bea1322177c0f501ce2f42174c2e90c3a0bba7b1c0390852025a7b0c4c508153d7e02b812e9ebb16740fc46af8d5e1a1209fc181020204fa7adce2108f13d66047828901993d5e0898d289b93018c6e44f5580b600d27a9c6ab0d3d3d4615883230142098a7a7c26b034e091c1194f4d88b215fc1ea4f4b8c220a8a7a4c30b05120d0a7a3c30b1ad93d1607480aa9e870de40b186849b4b0ce46d24f4189ee02a40bb4f3f891e37c425387898f121fa279ec2ad06fd3cee0eb82de9e7313b43424f37877a15ca79ac28906913cce075848a9e6302a41334f2f81d602aa796c2bf0629133e28284ce9e57125c2564f2986620c0a793c2b9066a0bb2792c3210d093c8e1e385789e431d2c6ba8d5a9e3f08ec6ac4f1d8aa617526f3c0851bcd3c6e0ce83789e3313a420d84dc9e2b13ac78a4f178f4e149a78ac14909bd3c4e2ab8034899713fc2654f1185120d1a787c12b09593c362ab855500693c2e24b84dc9e1318b426e4f07863a1a12782c6470cca37e66fc83529e07066c0664f01825a0b8a77fc63b1a6d3bf620d86250ba93bee11d85d69df3154c2ba4ef784760c3a77ac2bb06093bce15683769de31a6c1884eef9c0a1e5c776c7d50cc93bae24884cc9dd30a24185834a9dcf01943b68ddb1b721bac00581f09dcb022422a87ac9dc7022c07380cc9dc313dc6b88325019a022c0b94edf89d2138a76ec6dd0ecd3b6e1c38ece9c8303d47204ed9807e3b5e06d80749dab15642ea4ed389e205da768c03f1d9f0f54766ce3900e93b2e613858918393b2608681369d8f18342bf85f69d8b0d3c0be80728e4b091c0d387249d8705943424e558ac23952760c4610a3d0426018810902160f8475fc5930b3218da6e9c36f01e6374a75ec4f50d093aee27b80aa872f0e641cb86369d730ca416f4eb79b7a07c21b6c37306da1a1275ac12f09ea05ca759c62b0ced3ac622687ac9d5f0a0c1a14ead807210c403a8eab9c0e025a754c28505693a9e301869e9d4b154c2b94ea386be0d0a750c06b01993a7e068803900e93a6e2798684801f0bf413a87011bc63a6c00782349d3b03a412d82b49d370bf40c1813e9d33377c03c4e978506390a38bc1a704661c5c0e44e958ab2176a749c38307a53a463a887209cb301ac72c4e8f83e2004c1ea4e8588de3a12746c46b07c13a2e13685810c1e17da6a6c2911a993a262a985da9d0f15642d34de19bc2064a742c69d1cf13a0e15d82fe9d0310c404b4e7f8d9e01d273ec2cd0e6e1d541a846c1826a1bf43604e6f8f5a39ba12ec25d0d0939ee31c86849abb09b42c0860f1aba07c26dfc7ad1b7d38963d68e249cf30a443044e77805e07a273ac123039a00d2708c1351c2205022fcc7a10bf1399673283429ce7176c2a9856103d139c61c683e09cdf1b3c03d4e6d85f60d0a735c2fb027d15c62b8822a9cd318fc31c82f89ccf160c6ea871e9ccb0a4434f4e6387060f5247fc5dd11fd39861488e5f88da0332392c26b0e4a08ca72ec69d0a3d391e34e8e3d85220d2271ac291019938b617d834d068538ae6ef807a8e47021c12381a70e45389e1c983910c6d388e0c287ac9c2b0a4434983489c271cf439a472781b609ac01e8247034e08cc6e887268e2f1c5c3934e098f56149a6ecc0d5008609446e24dd59bb20f526e8cddf00e91c8e13587229b8b020c6e846c381061b0a3f0c0650fc11c6606987189b6f038c71e47e5811238aa35cc0670d711f7e0bd8dc48fbb037423b47d7889a384a3e7c26f1c291f360448e348f97114c6ea411f81fe047a3e3c0831c111f160378e468f8705ec71147c18896389a3dfc0831c5901e6030807880eb018403a413f810a04fa04cc083013108ce0438232828302140a04143810a050a1eac06707a902560418094881b022420643d380ce0f4a1ecc06707b10f5e03383d6826b018c09a440b8112102a207c089081d025e04180968137020c04d4235810e08d2208c08908211eee3eb87ca8f231f5c3c847418fae1d0235ec7cf0d791ed63e787b48e2f1f3c38b46f58f9e1bd23d6c7dd1b6d1ade3ee86b68ee31f743dd475b8fba1dc23acc75b0eb11d3e3ad874e8e771d6c39d47ab8f5a1eaa3ccc7ad0f311e2e3d6878a8f631f143d846c58fca) (ReplayFast.packedGroup 6 0x3f8e2da85b314411f1e01c87c689af045426b4fe180d203946a64fdf8aba00d26d6c6431b5a1a2a7eec34b06920c6418a44db822a136c6944fdb809615b41d44fd988ce136428e4fd78abe10642ea4fd5836207e27e9c23b04bd3f4604281010302370279ec5891e793aee05e80171d753f3e27b81769f9b1d6c2064fcb89e612b27e4c49109493f1e2ee88228d9b1b343454fc1843a3f027e2c17b01be37227e1c189096604d27e0c20f0ae93efe0bd80729f6f13a4220478f8c8e1e3c25a453f82f603647db453b8a7614fa7dec08703561aea382c0d3012d1bd609086f50e093eee2b98fb98c6212b229fc53f0d093ede6f080748133094404c4fb58ece3ece3b9840c9f6306ac3f0471f84e61c7a3f1c7e31bed37a66f48d5a9f5f154c2bc41af8fa61cdc6c141ad835e06b43624fad8d9219827cfc5510ae91c6604287188b531cdc16945a58b5218ac2d24c4d82f631327bcc00d07b13b76321868a9d9f106c2ea4d6581521112687c1a51f21339618f834698a70e1c2054ba783023de23d7cba70ccd19b62e5866c8f4b004c0038ece8cdb19b43c687af018e0d2406487ff0a3e20bc19a8ce48f1b195c6b2466d8cda19cc3d787a508e2032405e806f00da01a4011801703421ffc25e84071016201c1d0848f094a1e343ac873b05ea314c3fb812f105e0ae416681c3044e0a4c1a8832d065e1a8c3fc85190fd70c7c7d747af85ee1ac42e586770cb21ebc40e87eb00da343c65d4ed18ebe1b4273ec3251d793826367876507a5344e76e80969a1f160c67b41ef9c361b3c0f787ac9a1b0ae473e4cc787063b42662ce1f053d1ebe06487ae99871d7c1d347af8cae147a3d3c7a7198a330c2bf8cc68f4f1e9c68685811a1d1e9e2c185891a251e963d387af102620bc32585270f4a348c34585eb10451e9e3d3881d0b763e7a3f5c06f19dd1e9e3d780c9102620bc7d68e090d622fbc317880b0a3e1e9c19687ea8f4f204c67283390ff20c641888379027a063429581490f4e20343ca8e049c13204c3d7882f0ffe0cd43f5cd8b1c121faa7d6c7af105e19b46294fab866a362c1a88fa38eb21fb2629c06d00d20bd462987f70ffe0ae419a864f0d1e1f9c3f687370eb20b347d583508f5f02f432b86a91f4219d417a8c530342204c3ff87f71f4613d43d785269e830cac7a047af8572032403680690f4e1ebc39b8759059e0b3408c81c3044e0a4c1a8832d065e1a8c3fc8519063e3eb27d1c7f7057201b40348023002e04bc40385270f4e1ebc39b8759059a070c113829306a20cbc3fc831f1f4620347d7c4eb1f5b05240b84fa383861e1c24884a50ade0e847d14fab83860a4c1134fa9867a0c641bd4fa78fee37bc3fc4fa589d61a127d1c57b10313e8632b85cb1ac93e7e41185dd10313e76037806d1f3315442d34f978daa1dac1e9800900e93e4e2e885d30b413e4613687e08d731ae40f84f8b834a3cf613d81f09dcb11dc6e8cdd10ef93ade3b087749d2b03040d04e7b8bfe15642d04e4f8872392e1c784229c2309c406a86ea89af135c6944ded863e34c20a1c4c50285377603181890ddd333e1b0836b061d33361ce86369997136429b4cc980b212ac1e74cab822204da651c18102023842650c19f090e151a64fc32b02e63b4c0838d2894eb29d42f18ad2993b1d343cc84c899370c643424c998cb61a7a30ec6b31aa9186e30d861d1f253256278854698a70bdc5f74c418836110a5f0c55117c130f62a982370bad30de33d84150881049e161812705c5302e27f84c6878b0cac054826287670ecc1e28034980b006c7254bfb866a0d4a5f9c091011e3a525f8c65917df1ac433b4be58ffa022c04782ad03ae098241dc1d705c9204675b80748ffb20ec40884bf0ff9217e048808f1c9d1ff63fe885e97c316f42b948118ffa204442fcf8b10bd2e7619082de9093058c1b648118d6220441928639109234c442248178d6239ea408c81709f22044419c091011a13ac270481780561ac440b86571739205e01580c501860d2c28f8ce5067220ca408c81109f6205a5d1c6b1173b172c33b478b8122022c5ce46218c421e2c25248e18f161882457c4f7088121363e98d1e908b179c45747fd91c21ff241bc091011e3a223fec837108a0af432487fc908313947cc47fd8122023c33287d30ffa210442687c90a92176a426c091011a12342488edf109920de5d1808b011a0c940ba8119025a347c41b8ba78fa61cdc6ad4ba389e61fd63fe8840805700ac7c687f4973b120c22047fd8122023c3fe48539bd20b3a3fec5e31d12214a1b7c2b91bda0b42015c02b0ff90bf6192808b011a3e5a015cf3d0116023c04682f1064a31541b7836105fa2f94178832518aa0dbc1b082fd018602440458081011e00ac5d18ba7173a2f841288bd905ce2fca5f0cc4105ce32aa5cec20b03f208245ce4ba78116023c664825117f92e762be8183066e0ce45d38c0117b22fec6028b9d00c61f9406d8bff0b3a301c3078be0974f15f4128804318822e9c666806301a23b6c665859d199e3b9473f4be188aa17ec3d086ee97470bc41928c5506de0d8417e834d01860244045808f00562f8464d8c95187a2fbc64f8c9903060cdc10581f90412018c06a8ca10afa2e8c3f28c9d0b3a328c3078ee51bb92f8612280910032023c0158f9085fb0914048808b0032))) (q (ReplayFast.packedGroup 6 0x2a7e2808a9e9bfb0cc43478dfd0605254e09382e3058200d24a4c12d05c924f605488ae92330cbc48c493b92762524282893c928f254c27d8946940b0ce450250e98e821fa2871c4f7088541ae27584dc9fef154c2ed846903b63fda81fc09d02e5327e78180cd013a327a807c49f09bd3fde195857504be16fc6a04f9d8656154c11d85d71f3a403c0a484eb1fee391c189500fa01e40fa7c1c3351f05403e11d832b0152076c1324f9d8aa608ec2eb85db08d20244871906b0c5e43a481f863b0476154c2ed85d708d2438c835862f012213dc80783c50832355c1628f9d1a8143a6871832b029213ac7fb83131a9a3a147cec5bd1f3940fe11d85530bb6175c234903f0845439e19d80cca1cb13c430e506b81220cac6ac830f02920cec0668027084641ac1b383c4a1c70cac04e82b104c5434601490d0940316c42da8a00a1c3052427150df829e3cd286ec4f1063e396a86dc4271dc943663248660953b12442478a9ca1af1acc79250d585060d22869c33506a1434600c812f20f9433e4e581c71405433606085208d5f13c435750cb8922125453f5073868241cc1874487890e11fc06650c987f2089a7efc55b1fbd431e1da84ac9ddf191c6af813d1ddd3bb66f88eed0fd143160e681dd0069430e1a48291051a16927c1c4ff1f0637d46c550c19bf611da6cec6491b3942fe6ca80cc8f2312543c884c89ecb193424a85051eca1a3a267c505099e42f66fa9000a17702947e750b9827a05c273bc0571ced42de17b9064a16b00bc85450b389fe140454e49ab89fe26aa858d0011b0e412a49dc4ff0a0224ea7d0c2f51f4142be15a82268f231e4425b503188fa40c272fc06f1cbd128601984a09f1f13d40a48f8ea10b0524842415b82b61a12856c4fb0a5142ae1cb83e0a15305c40b990a780a204ba852c0c10a3d349e6938664a147191c77750a181960a2c35685190d49427e32d86a09b5710246d5457783be15da84ec5010d15426e02a8174a13307f42d34f35862a3cd418850978d6e1d741d447a98f52199284ac17102ea039c0554f8389223e0a849c1e10af542461de906ca11f0ae432482eaa11b16247c8508b88c2104c21f508988ce147a010c08d0042420a4f9c2c5061d27b6233846920a127a64f489f309f627b24f4c50109fe27a2843c379041e0dea842c31f20e9420e1888313011e0b12840c08d011e0c4a62ac0bb0342315283fc0c10a310b1616282c7006941f6046808b02e941ee2ab81c0a0f306840b95041a08241ba83bc33d06f141d60b8817501ce0682839c28b0d4141c62e78636a0df1ab419e86a2a0db17242b94f1789f63c5c68b4d9583320dea246c48d0c3e3652835c63b1bd941a62808dac97c30f045f04d959b2a12b2833c13d099941962e08bf0a03b124480e506384a6412a3c8c7910f2d414635490509b3f367c1694a9989fe2a62553c50509fe2a9a2d4c1190b512a862828aa0a0c318cc187505f8aae073c2ba46c78d8e198a82ec349061d343619a8d0ca0a70a4c8294da389ee368a81ed03d0cc1367615c87c91b39416e31186250b4141663db876c8ca70ae432986c49e2715ec2ba83cb1e25366e1968d9aa0af412c1298350a0ab071c6f9cdf31a3d37ae15c8deaa0a706341ab50518cae1a7a827c9a7209b071c825c2b9059933361cd8ccca093189c342504788d20332822c2b92085186e149825e894f186c253504383860b32820c62f1abd40fe1c7900a9be70ae46f9503d8fa61e5468b50139a2e252a787c323202516a62d486649b3f367c3334a998a022a621e4c4f307923c3a776c6431dd940ee1978df8a0731aa48025037866a37e278bc7951e2d3bd609e8ef4a06b00c400f812ea06700bc69442d185720b42818c48501991abe31c86ae9c1b3834332502f8c9e0cd4346502d823204f40ba502b8d5a1a7a2d5c65b0b5540a61ce838f0ae5409e0df81b30ae940362d9868b201a1fa2812c3bd17c1129e33287d30e6e1e1c253502383860e842bc47859a2e1e146cc50219be6199a345c64b0bd61a2a80fc6590b4116a62d487d2a03b302c3c284a495471414551501b81c6389280cc6230d09405e10b8376a02b0ac41334d859dea36146f75013855a099a808c5bf0ae906be0d78d1ea01f0f2c0f28578a01b1f546fb4f718bd63dc2805c1db0af1375e1988dd6a013076c2bd487583b615d2437c86f0bba21d2803c5c30b49401632b86a29b270abc13344a79b26129a772c0dd1dc9327e2788c9e9b4b193c6d24e7583ba39d26e2c0d51b893e5e06e8f969c23020c7084f4b81c63d2a7bac0651ee93b1e22c8ec6821311b40844db7889e36da7f0c08b1fc1026602180989f7b01947de4143830a050a620c4e918813a0606b8e80a0070a0c7b744cf892a133a756c0d71d591f5e07087d68f9f037c3e747cd88a21f323e5c0670f953fe62758ff88e0b01043824d6589ee35923c5c4ef0f153d761478f5ca0030cd46c547bf81a21efa6afc3191abd3fae15f8fea9aff1aa46bf4d2f850e34ba7ffc05303d13ff67fa88849ff7162435c4ff9829213827fbc4df0c6a0c527fac085010e3bd27f9c46f051603327f8c4750a4d3fbe0c682ad06f53fb63648d20992b067464a4feb86360c3a7f4c6330b4d394615f831b06211e961238e508d731e9435c451d88de1a7428e4fe78d561a8a7f2c2a703d1) (q (ReplayFast.packedGroup 6 0x3fb62f085f69fa3139428984de9f4f036c66280749e670a3c7ea4d619fda3582778c05b0dda07a2777c1c31be53b7e22484789d67016c0f4457585ea077c76f82df0cfa3acc2ba4edf8c6615d2761c31b05c5384e23384229bd3154c8084dd5884213726e5c2f7216e370668c822499d7016c87d4ce9886e3cca64dc64f1c252eb618f83110c5237b245ec08d01ea372a45dc1671d85214e071829f08f21e0c39947eb807603fc06c8141221e01d234dc451070e0f4a0dfc243037e1752345c36906ba1a1232ac5c91df10e2e2e4855310e906a62a985d6831f22ec3aa40c98192202a0b6c63d1d7904c6324869b1bd5032634580c90d5205b433684f90d46204c27d880d19d204c4099c325226504c640984fb101a031c05e81a10fd60d0a064c65509821fdc41482b91a421f4c39b813105f21ffc825813309ea204c42981191a421f446bb87d30f2a1cdc064806d00d2123425684970a32203427d8d170f92063c67584b5175a32ec2288587198d04ce0e1806d00d20fe411441319052130432a8edf0262139c6ea88bc826304c4099868b0d5a204c69087d90f561f446bb873d0fa61e543a487370fee0ae43f7865502da032402f851922822034351906f092a345c19687f91f4e149c29487c9096a11441c5908f1d0637a40d480e104e6011c6e048bd8d161ab43fb863d117a326c3fc4edf8d161ab44148d210fa235dc3e987370fee0ae4260865502da03247c2832d0d4613e428c84b709ce37542464ebb8d5a39f631e8e7c9c17034476d4de98c8e37a2411c7f10bc2208a6eac3bb228d200e46e8802917b197c6f484c102323caa345c82f117a204c40585010d9a17a469087d11a46375440e868b10453756037806d200d159e139824f0ace1c5a6c6c5591df533a60118017097a04ba45ec813105212c6898866c82db05b4258866d105114ae317862d02923c5418f8ef0896305b44149135102505b60b687ff0962204c8a1880b02da12c431684f90cbe031c17c8f1506861fe4197852a8d37070c113452b80de01ac62184b319bd063e3ed87590fb21eac0c7852b01c60d5a258c4b102da1ffc19a8da68963202c45e882f0c82197c0b686650fa21cf417c806f0cb61fdc3ff881d09620ae434b869b10a604646c687f9065e43f4674858919bd36362759084976f0c7c1884bb588b206946ea48bd82da197c0648519105e196c17c87f7096301bc036806b188e33bc65d84b1226e20720b6c16d117a20ba466c4090ba922f6897913b0d9a17a4036912f0cbe05b432e806f200d22ee3a4913c835b197c260416d819205b40d68518910f106c76f41ad8d5a188c8a4416da25e204c3fb86ad2276188c45d9149064a190432d86650fb21eac3e887d3069a05b419686990a4e14a4070880d1aee1cf43ca87490e6e017c15c82eb05da22f44668887092a345c7028d5b1bde3a0c25a81ad070e114402382731fa122f645e817b1c1601ea45ec06f00d22ed42c48bb682db22f40118d290d5a190433287d90f561f4c39b8529031a1fe43118d5b02321a1475d816c917b1ab432086650fb21eac7f7852891771ab489d912f0c82188c3178813208204f489c8d8d193613d445e8eef1175363633287d30f2a3634406513b9026451489d514989d635ba8a3c803078223728a2c6ad064a44fc8a1c80b228313ec406513f8c463e9289ec2bb060144ee8988812a27318b478a51378b0e3672471c5dd11c544be89784c1102619b489ac657226144ce2758816a26320bc280880aa25f12f441448dd8bc6177c46e512d80de01b465a84b3197544ae15d86c486ab036c06c83549cff00f47bd8e7ea25312cc00250fd857a0cbc1754ef7863a3bda871cefb047641827a5c2711e9541de3569076a1c302a4871500f89d6438264ac6b319293f4e18e8fd28133035404c50058d5240127cbc4eb201d3d9e18d90fc83df01940f74f43864a3d0a6eac5891baa3cf23e1c17b21f11c7638e86d500ea001c0f840059f2e1bf43e18011000a3d9a893c2b1055203322a3c6ab09ca151a802c6570d3e0a44802512586561aba79dc3271e75181e32d86070d41448e2b9905f076544861938684a23f03d46f2511d833e446279cc6ab1e71446e1428f6ea2330cfc06645478a26151a83bc31920ed445e27f8d8aa02b027480a5079811a022c83c5115811602442215113811a024427143498c5a18bc08b4021863e030c1a48020a223039405543b98aaa0ee42b9510f8e061b42886c59b0c6d442e192819d1da5254e078822a879b0f344a94abb892e126c69445578aae074c2ba4aa782ee05cc0838f5e953f01640974a59954e2a7c55d4a3194622962884c035028a420a69ec1e71a79441e1238350a20b0ee424c84aca20702340478314a20319f40bb5033a066090a83cc0bb20f143ee04890faa1ff3b04270500f828e403a6cfc1191b3d09fe13f82850bad3a060228e80a1fb0afc17050fb871e00d287cc0fd02690e6e1cd84229fef154c7fb47398e720b3269ec3291a7943de84484e29e4f193c7934ba789662e9a518c32f146143d619883529c27412c7098f269a7b34f487590f4941f0cd450750f582460b82879c03b00e943c60888636a1df02fc1a350ed824600d2875c2c1058600d24a9c3290772254a7fbcff70bad349e3218d268d9b190c3664953825a254a507c339141d) (ReplayFast.packedGroup 6 0x1bce22686f2a3e30fac5e851578d3a17448ab85209d473a8c5e351ef978e07f45df51eda39a2efa8f5c06901de03328f4c17d04de1eb213ac08704ea1baa719c26d04e62f147198bc2a3cf118c34e85310a3d471617791bd88961124226844f179a2f3c5e98bd7238a41026decdbd00f53d567138f549ccf01a407683fb17960fc42008bcd17a20e0c225840517aa206c8ee846f019a09a4145828f1786399c5e04fed84da038c237846917a62f3c044844b00ce3fb46ed91630dd53fb61c3840507aa160c5ea4f7780ce2f14071803d00ea1b3c7f68bc104da47445eb846f08d22f4c5e78f7722c706240c291bd17713fb65e280e3007a01d436787651fda15f48e08bd708de11a45e98bcf0d3612cc8b18bb89fdb38a45e784691fda2f5a8f2c0ed05de2e6c8f1c03d23bd478609b8bb8a3bf037403a51d5a3aa0f528eec3fb17960e0c5eb8ec70c1a2f141089198a3b72f1410d8bc6a3b3038c30c847aa3af091c14f4fed9fda1f028ccc57f23323d348ead0590b6d3ec60438fb0a3a72f0c7a48bbaa39f473c8e8c0e31d2309ec7fd400b8c1e160413691d100163a428e8c26d00ca1bbc3d085f696a716044088b52a39f2e6c8e6c215178d472e09d8bb899572f442be826d1022206c038829316021b9c225844f089a2f345eb8bd300de471407c8d4d19552046001800b1021472604484490dcd47162ce8bc116024714655cbc91956471e1738bb8a38b11ac1bec69d06f932ae09b8cab021e3afa748c5f71d2207c27f6c38317963b1c1fc8bd49d8f184413880e31d8e0a7c2bf844b238a1ef47f651c58c2209c40718ec7053e15fc3da85e50b6d3b1e1388ec70e5547065e2827101c63fec5e091c1238707f45e351c1978a47045ea827101c62efc01e80750d9e3b1e3b88ec6a38309c40718ffb178246fe1058bc6a37b3b245dd51bb84422f1a8dcc81b0c1a183c5e88bc505061f128dac32b013a05da515c97f236a17948db4a0b94160cbc51551b7949e0cbc51351b58bca282619a83391411265e19a8a0a92ff46d44bf8339132d46d619a832f131d246648c892294633f541164a0f941e28c28d9c0d9032146c62f1899ea35f13dc21f4dd181ba37445c551ad87063d328bacb99171216245ac4edf80b60f3a6fdc0550c7618f41c791749717109c76f46ed8c7618f400e86ec96a709ec3734a43948616042c18b8a94872d6c2bf8b52947b37ec23c401180220f4a1b5c53101ea0dac0d04a1b94360cbc51e4a1f943e0cbc52147898f123f22341c12d065213d483e44e383be37a218bc091011e023418983170d0618d42714d7b9a3e35ec68d4f878116023c7c351ab8116023427a9138a35313c472d51a781860d2c7c44bfb97f640028d2c6310bb5468e33d867d20f12f9671b8be491df18bc31985a091cf23bc2ee883711cd206e41b881aa34308242d3519f83fe3e7a8cec33d055a1ff28cdc0c30ffa0d0a7f4c62f1fd146665df856d1795455e28f84e509c503165f980c3018a1824048808f0bb142fe384877708213ee6048808f0bb53e26045808f1e5a1ff41918f889e5b023c0468f229de70c8c779402b811e02340158f2386320c4a71bc08f011a0c6c79647cb8f9638dc0a148218cb615648ab481b97e6208440d85af104d0b2601980310591356627983c71f723c8a20bc32b217d104e1da841708850aa61549127090e104c6a5414b8aa600c411d82c71df63a246ac84690296108a8cbc32703ae097a8cac415087d464e2348e78a32318e44b5518f882a17528c6c6290d02023c045910304c61ff28c5c5b50b6625728c4c5b112c927ee50089fb0b6627f28c3c4d90a31461606e80db16d9373e3248dcf209542fe89390bea307258c2ee896ca303177449f49ff8bba25aa4adc95b13fd45fe2ee890aa2fb2bf48bdc21715e145e671c807894d745e453585df159145e62f185dd14d945de2268ee4a2eb10e41e751738a96194a8b8c67f0c761a0431e838f1c960f3c26c909aa2df061c87c4a85950e1774542516d81e6099a8b5c0dd1c2d45a62ee85df14c1459e2148ee4a2cb16cc4af4a93951a2a542d78a92a2c704dc01781f895ab177456a51618b6616d45444a91951616c4548515f823219fc340907c92b7177450149478cfe189c06291130a3124ee49d894712b545762ac85d6a2b732f462482e719cd45662ac85fd0bad186e1978d1b06a208bc30d4ebd8c7a0cac75e51578bfa168288dc46f2235455620d8ff8a2a7196c2fe85a2a2a312e41e7514f8a4a065205cc06101b609ac05c4dd9869e09bc6ec4e1f9c3e386a8a6c497110d3b7627f8edc9acf191c27d8d668e0b010406980950bce1c128a5c68304c53ade1c2840d1d6e0ea2888c04d22210bfe19c82bd05fd451e27a84aca23f023c145911ea00f09b4635c583200d294e043808518d5282e529833914153fee22c8ffaa28b1ab488c86a297f73e8c5fd4e879d0e18228a1c039012904d60808134a28304040a0513b8c0208f42eb5139864a05ca7becf7d048544de23384d91c9544d626184671c9544ce01c853ea2633df46b64e1f9c3e0a72897c38708a20f52180c2bd06012f8e043808517c51c8e5e28bbf0e462f0a887c03300620b2471341bf837e176285bc7630dc94216027812ea08311941ca83e0a02316047c587210f7216da803cee707aa3fbe00680130fc1)))) (q (q (ReplayFast.packedGroup 6 0xd260058bcd005e11645eb82b1851e07e208bc13d0276002c15891bf022d0ac61f08bd1027a0ac4146834902762ee40c0808500162f34031811101f6008c0148463019a443407886cf0dee1eb422b92290d3a2f4a1f0d205178a04f4158828d069215f409d8bb9030202140058bcd00c6044422585950dde1bc45eb87310ede163c5ea861907ae0a8c5e9834d1c8d0d26005813b2422165c5e28207022d0ac6903813d00162f3409d8023005216b408b828f0562111c22580cd17a20bbc07b80f1177a387c5e242b18276002c09e85ad022e0a3c2cb857d02762ee40c0808500162f340888bc704121afc5cd4117869223bc2d08631022d002e09d8bb900c6044458083e10afa39140058bc10b3a16445eb8bd505622eec04281810dce1bbc39887a10e122f249028bc50c1e480c19a85fa8e1304ec5dc80631c8a2c041f0800b17820ac45dd81810222021437386ef0f4216445ea859d17ae15f48dc85f68dcf0f840058bc103ee008c01480cf241e033422f8bd08563044c08a82b08017002c5cd83e10afa04ec5dc82e70dce2f245e380ad02f606045de8bbb06c23d245e18dbd0e3d1b9e014813b17720b9c5e4811107c215f4722800b1736164c5e386e7178a0d7c3e28bd1241e3ec43848bc28dcf002c5cd8e4507c215f4088921110221b9a384cf4917760214373459385060a245e28bc324223ec2005c13b177246f474b83e11c8a04ec5dc8e67177a05ec7c8870917a2483c2be8b01178e086c10a8221178a2efc5ea8d0f001602145eb8bbb0b32164c6be4f918afa0a0c0fb8289178a2f045e192111f2146f65e482e71d2f47745e04e45a43a3914058807a9c8b01c4223813b17721b3c6e183eb17a2113c22691bd17ae2f4c7228bc105ce3a5c5e48bc71c5a03e274bc3e10afa04ec5dc802305ce1c7c5e48f59178538be09d8bb9004600a474b80f7179238bc5a9c2e717810f860188b5307c147ee30891faa45b00fc9078dd108f22f3c2128ccaa4571b5403d519f822234645e180871c312d4e09d8bb9005e032c223846b08be11b40fc8bd317a22f5c5e08189241e0fc45cd8b5307de2f52722c44f1c893d769028bc09c8b39145eb459fa422162468791ec8b2f008c01480cf241e03342318bd08b2b11641068b9b2382081c35f857f17a90ac62cb859f0c6d04460178b0104d20ac42ca8bd703f23d745dc810f0222103a7aec02904d2008c2ca8bd7005e0ac40fc85ff019a17f47ae8bcd01f6467c03f92299f862f4c28f85350a62481407c519f84d216545eb802f056207e42ff858f0bfa15f47ae8bcd016e02bc018801b0dfe1bf43b786d507aa0f5c004838707062f4c03a8bcf1796148428f8b9b09aa1364443919f22a144365e880f1217f01ec5cd4f5d856239142ca8bd69c8b00bc7ae45958b2a0ac2384c023005203c4722459584e248220a1c143179d103e2ca910c85632f041398bc304f22f24158830b217e09ec5eb840f17a6104634e9157093e1482207cbc104e62f0c13d8bd70ba22f3c13c8bc905620c2c5dd82fb004638cc5e880b701f613140a187090eee104420783871ed248061f28bcc85632f041368bc5005209a485f82791792008c0668273178600bc6b682b1068542fe5e08279179209a4900834b04f62f5c2348bcf08da2f341c3846f17a609cc5e18279179202dc07d82fb06162eec26290bf0285480613d860317ad38ce13d8bd708c638ca838c69920e11bce0bf86f28e43160413d81f10e421e0c3a89200a44f113c22c845517a22f345e780910f8948962be859d0f822f32911c2851bc948863908dc30ede1b3c1ea800900f1487e30987d6a41f0374070920ea43b0fc45cd521b88ee3ecc3bd5219810e02249098bc2a42f46ec5cd521587fe2f525a9c27b16a5484e2e88bcea423037c06d920f977a399c5cd520384e2480a906c0db00f5482e1f58bcc87af12cc1eb5209a40a2f12903d1bf17a9387e5cd8bc9069e09bc06c91c3177e00f470f8247178634b468c8bcd0afa174476d8bcea40b080c5e352038c1e0a8a745c03f07ca2f2a730c06f103603347ac8269051a0a0c5e18bc1178a06ac73081f10e421d44745520184f6111c235845f08ca17ec5e98bd1179e03748e4850308f547fe06e8e189fab11b41f04277816e02bc134806d10360e1c8ff857d1a3207e47ea8bc3005e2efc135803d178a01d4367876507a604dc5dc84b304ee35345e951ff815e3b6c01e91eea3fb03cc75051f988920e14206519997960e0c8cc420d840a08345e28ec717a9399e73391dd84122f1a733ce6707e22f32878c0e30c322e2a733cbc123762f542c183fb17960e0c7338bd308ae0f543b68db90e3e2f0c8ee8bc7043643c45e251dda3762f5420083f117a247745e651f7843a2f1a82cd0590b7143c6145808f01da01a488f8bd11fda0332730c81b0b0616045e68e6117ad3e4604381ab1f21406e308901a8fbf04dc08790f084ef03dc5e891f701de2e6c07b8bd101e62ef43ef8bc1017e09dc5e691f903f109de0798bbd01de2e6c0bd808700c203dc5e880cf000a12cc70d8bd30d9e377c3d6827504ee2f248fdce8517ad47e601980c107c147de224844b179e41045e647df810e09cc3ef82e7089a113c5e38bc917a62f5c716c35f1c8d08c613582471c3e38b411851f5896647828f9c7651a5a34645e6857d07ad) (q (ReplayFast.packedGroup 6 0x9540d28bbe8d270fdc08845ab90360fdc5cd8029050a2f44066920f08da11a45e68bcf1c521dbc36c859f87ee42fa2c7c2710dd50fde8ed91cd23762f542cf8bd7103601a42c78bd101e20fdc22f80cd177e3a5c8dd8bd50c1e09a49088e67177a16040d281f11aba1c6c123872f17861f3c1448bc88b3f46ec5ea881b00d2163c5e880f107ee117c06692110526399c5de828b05222f241a791cd0e45165e17391e087ef163c5e880f123762f5440d8e67177a01a45e6859707ee2f5c23180cd051e0a2c1488bc117862f2438f871b0e5e1e948f643f7979a163c5e891bb17aa183c8e683f72331165e07891bb17aa206c03485830afe2f045eb828f1bc9163e74b858f23951656136844b0b0647643be8ddb0e363a3a2c7c26d242246ec5ea8e67177a05ec1f88bcd089631aa287c00b026d14362258e62886b2f345e0850f177e14345eb91d11d8e10d2287c26d00ce483c223800b239e2f5c234846f179e2f4c044838722c61bac6ed91f507a5143614980cb1fda3ddc5cd44c5978a186490881f9036206e45df87251785103e030808904e2111c80d8e191ed200dc1c68d5087c30f945e5904107de00fc5e78bd5240a2f1430c8dd08563033c03a42819b861d9479e80131e990836238826d242201842be88110f5a32ac227819797aa16345eb41438ba202245e74117a3ee2f52088cb9b016303645de9211178a483c5e88dd3178d00a607b922280472ef45cd80290162008c1428e428163024440d8bcf17aa11441f68bcc805302c405a806d00522f02011cbbd17362f140888bc11c3e14c40114111816202d4014c0b705ce2f24723834d0046148c0cb8e850e2215f438e40238d3a111c28f400b9602002c5e681171776044c08a802308b2115c228844b17ae2f4c5e78bd10b9a18dc34b85311fb1008e0a18bd30046483c90882b117a22f140658e2e8047002c5e6813b177208345e0814317a6045c5dd8023005204440bd8187177a2f24733853506fa2e6c5eb82811c822f448e88bc51ede0d9474a42818a6a032c1f04111841a2f040058bcd081e2f24088828305120a445e28bc317ae021c0d5908c8223044490c828117ad044609d8bb9041a2f042078bc900162f3403181110dd6377c262820d1782045c5dd813b1772018c088802f1f621f845e181a506163d1c7a48bbf04aa09141a68db5178913162c1807b086b485c5ea440f82762ee41068b528503002c5e6820d178216242f4814317a6045c5dd80230052021c044881f17862f3c23384d9019a43342e985aa841b050c5e9820d050e2f0c043811105022f14908813b1772018c1468bc9030e1bc43bb84350f5a1c2c065840f177a0d3c0c385190a46065a21ac1171776002c5e684c309b21f345e7440f841a032c0a18bd3022e2eec29a83e1828e1462106c11717760454089802f1602103c1f0820d1736002c5e692052381103e5eb840f03f10836005820d17990df6237837c8823119c8c343e182862f4c1588117177604ec5dc80630222008c0148bd11c8211845de80cd02f614c428c84d9179e02243d686cf22190ac60118029019e483c066846117a1050e0a18bc102762ee40c4800b179a12cc0889205178a2f1c908820903fa2e6c5df803d00ea1b648cf8e190ede15f47bc414382862f142c7813b17720ac41738ea317910ac608b81451775050e908813b177206240058bcd096604440a1858917ae486409d8bb9022206240058bcd096603ec6e441439dce3fbc1ec4117822e050a11acbc10276471a08bc2b117ae045c5e0813b177202140058bcd0222008c01482850b2e08d406680f717a2112c5e38ba717a60d661738e2d179108d61588bd702762ee40c0808500162f340318111088e11a423786f1179e2f4c3b7823482870ac45eb813b17720604042800b179a018c0888bc52422167c378876f028611a42378bcf17a608d61c384b307a5050e5e2921102762ee40c08111010a018c2cf86f10f461ba46e3811717822f1c1738bc907c20ac45eb813d0062006c011802908222f4c0a18bc30b2a045c5e081ab00162f3409d8bb909660ac45eb8181022200c458086870d26143c28684c3098a2f3c211823505f60d0c1b08359177a1a14292843517a1050e0058bcd02762ee409e82b117ae2f141f0811717820b9c5e48bc708222f4c25992110302044404280630b3e1bc43d186e90e0603ec0a186870a1e131490941438696174417d8142882300a4011803100361a74723834b06b20b1420883148b3f04ec5dc811717820b9c5e483e105622f5c09e800b179a00c400d80230052115c2288bd3179e1a742e8859586960b147ee45939d0a2f4a1f0c2b117ae045c5e0813b17720a441f042b1822e2f0409d8bb90302002c5e681110b12116415882e70b262f222c7c13b17720a0c1f0c2e717910ac60058bcd022e2f042c4813b177203ec01180290562033c9079211019a2f445e282e708c211745e48bc717a62f3c1af8e6d0f950ac60058bcd08b2045c5e0813b17720604042806302221bbc6dc82b1178a167c79e8b9b000e36c2158c13b1772045c5e08bc700162f3422c81810222021403186ef1b7216241078f8b177d045e0178117056248445e28349850207e2158c117069204ec5dc8181010a002c5e6811105622f5c5e3820b04122f545cd857f0d7d0ac608b802f0561) (ReplayFast.packedGroup 6 0x182423485da8047022c18f802280ef03648944023814a4422005c00b022e2f040118bc904de4822011c1171782481408b8bc107ee2e6c058800b00ee2f1407c827104d6008c5eb8bc3179a485468c82770b5a166c7c98bce82730c2c7a38d2909d646d208bcbc7001609e45e4827b17ae01dc05e8e3317a209b45e283f7173602c45de80cf022e2efc70d86d90f0608745ea8e2d243e2f4a08bc00b04da083c5e240b1801601dc0798bc504de2f241358bc304e22f5c1368bc1016e143c5dc8023179a02c436791f309660df45e940b180ee03cc5e2800b04da2f048f291ee8047002c1358bc304e22f5c1368d2d1781002e03b800b238a0fdc058807701f2002c011920a8163002c2878bb900ee02fc07b922717a22f5c22680b117a62f041ac8bc68163008c5e683f71736113c5eb859d07c1008e2878bb900ee0fdc225845908ae2f441778bd700462f4a006c2bf1d85002e2878bb9022e083403b811705621b3c6f1850f177206045dd800d01622f040058139178a033c05f83f7173606ac5e1814323dd06ae0cc8f488287069c1184117801a02c45e0800b02722f1403b80cf07ee2e6c0308db1006e00fc01e81431795002e03b80bf00162c040438089010a2f0c5e78bbb03720c2c7a38d2909a646d43458342816300342878bb907ee2e6c05886d50e222f1c08b834d06c22ef40cbc17b2365045e1fb8b9b022e2efc0d28077019e02fc00680b10d9e370c6f18235178a08c45e181f10a1e2ee40d58f4903de06045dd40b1822e2efc1fb8b9b007a02c208bc077019e08d45e28117069a1b4c1584117846a2f14006850f177201dc1fb8b9b0356045c0c4817b17a62ef417782b10d9e1b646e18783032e2f348e88e4717ad065e03b850f177205ec5de82ef03122f4c0c08bbb001a030405e80bb07ee2e6c005836b179648b430c8611032e47ea1b5c05b071a00d40d181f10afa39c2158c077019e167a08bc11700ed08d60068bc706be04e40d5c087010a474a09cc50f177201dc0798bbd02f6045e06783f7046a2e6a006c50f17722f245a992090a1e2ee45e48b530a1e2ee45e4818707ee2e6c0308077019e00343d686cf02722f2c08b8037007a050e5df81b100ee02fc05e80bb07ee2e6c00581f90afa00d487d838d179e1f945e641178a1e2ee45e4818707ee2e6c0308077019e00343d686cf022d04e61fb8b9b007e045a006c50f17722f245a98077179204e45de82ef07ee2e6c0438bc3001a000c0678d190afa2f1c1058bd50c3201d436786d70eca1dc439887b7244a0a8c2dc8bd7206e17ea09cc3f71736000c762411787ee2e6c058c2b100ef01dc5e6836b016211ac8b18bd2816301dc5e680b1022e2f041b581391772061c5e4814303022eec046806f03122f4c6a68bd71cc22f540d58bd10c223d645e1826d24220f5c36b873123ae2f1c10b8bbe87af0fdc5cd80b1242201ea1b5c14300ee2f3403780b1022e2f0413683f71736484400583d717860dac5e5803f1c3202245e784651eb2165c5e4436b87ae2f0c047814300ee2f3403780b1022e2f0413683f717364844030836b0dd602245e78465019a0a2c5eb840f0afa2042207c077179a045c5e083e7103e16045ea43d7828602c408b8bc104da0fdc5cd921100c2021c375836b87ee2e6c0d58bd11bbe45ac5e58077240108360bd8bbc835701dc905414380ee2f341f28bcb23e20fdc5cd803f016a01dc5e680b1022e2f0422491df179e1b3c1069040827301dc5e6800b027101de0058143016a01da0a1c14317a20fdc5cd80b12422045c5e0826d03561ae203bc13700ed06ae2c1921480ef050c5e880b1022e2f0413683f7173648445dc8bc700ee15f40d58bd70d721f9422b8bcf17a6008c0a18bd10a72352420884d106d605d20d5c3f7173602c408b8bc104da48447fd40778162045c5e0826d07ee2e6c908806103562f5c2c48459103e01da0d5c14317a202c408b8bc104da0fdc5cd92150b061f945e785d117861c7c6e186cf1db20fcc5e5414387a202c408b8bc104da0fdc5cd921123a210d42258bd70d7215f40d58bc3011e0a2c066806b17720f5c0a1823487af061c2078bc88357045c5e083f7173602c4136844b24221ae42be91d117ae002c0d58bc907ae4784207c1890b250f5e08b8bc1010e112c1fb8b9b016209b4908823580c239ba0d5c235022f045c1438bc3051e2f5c0589211237e2f5430791c30e4a2efa08bc06d022e2f446e68bcf07ae06ac5e643d7822e2f44036845f019a206c1f68bd48357045c5e8806d03562f4c23080cd10364852140c425081906ae08b8bd100da485405883f71736206c066846317ae15fc13891630fc9045e03680b1052646fc5ea881b019a13141fb8b9b17aa02c4908800b03562f342ce846b08ca2f5c5e98bcf03ea04dc08b840e835702c476385ff17ad045e0c48bb8822300fc6e840b1978a045c7ae80b1103616042c18bd7179a0a1472f40b187ee2e6c088806b00da01bc5dc80b117822f341738bc9178e083c5df81a5007a01d436787651b860a040f88bd7016e38b41eb8bd282233d742d58bd707ee2e6c13d81ab1c622f0c088871f1b861b3c3498bcd08b21ae2349c3f717363a2c03a41ab84f6206c1fb8b9b0196111c34986b9179a1f14235846517a22f4c5e7860d23921c840c2818b03562eec5e48bc30616))) (q (q (ReplayFast.packedGroup 6 0xcd4197882f0ff20c6c8d4405f9026202c69087db0eb21f4469187d30f2a1e1c78287ef00da01ac02f84f10652311472d882f1b42349c1c485090a0e0d546df827b096d311627884f91b4e20bc28984c910192eae05a87f70ffe06345d58f0510152eae196832f0ff23d9c0a78e508667148c2518ea3098102d675187ff1d6a02d41994ba18bba0ea2199c2cb019102d608d811d00da01ac29188291016191c690848f0fb61d6419984f907122e8405a84b7a25a30fa05ac0750daa1c443f7806f00d612dc05a84570326311417383529743036406d8e0c896f01d436a8ddf0e223dd41a984b582fe064a1c4c06f00d601a45d084b317550cce69087db0eb21f446bb86470fde148c0368069096a12dc199835306a205ec06f81930e1e1c2c6ef8075174a37cc6ce83891ef50cce3f7852300da01a402f818705ce2e9489685350a620ccc6438cb901b2112c6df4eb59d46129c4144eb18972032272dc63f1cb51b2633286c91b313aa60968329228e18d41704ea38b961e3425f84b18962204a74bc3c119b93a3e17a8cf7897e032267ac06d19c92f2e76786311e3115362a68bca99e30eec7e54cd5833240fa647c0592135312611d8f1f062618a431986851c2a3bea186c637061a3df2608c9c10bce29c2392d1190e492ebe2ea85db05163df24f7c3c709e63eea03bccf719e2115c6788c8f19ea312403b8bae93d7023406649e993d227ac4f74c0999aa30440718c0899ab035406b8cd49d170d0c815834a97d3020c0448be89ce31354233839a8bf7113c13886110bf539be68e84ac9cdb0ce45064c9399261462733c6ab0c0d127624f849d0069324e29086ab0d413246227861108f5322e0798365056931366498c910b12322a61dc23508d23bea61acc3502f2060461d4c35989a30d2732c5610472175a731cd190bad388e18e823b04c520ee193883a998b023c7f94acb810a388a4fcc0db198a3b624f5c9f90a0a27aa550caa11595329665286609cc318f474d4e5f86320c3a692cd1f1a4a40ba4e1c9c30bba272a723c091234a444a571c44f20352b765718ae50b5e2b72722c345058a3cd24e4c9c9139616bc4e14e338d42446c3514e2f8076036403a4e2d810e09ac3754e1f9d2600fc8bc4bff810e020c5ff4e098d5a3ea26fccdf914e6179c4e14df98bca46c26e9c5e50bc623d2651c4691c952a6e11c81c0831f04f40c74a4d95360d4a51cc5dd14991e4e75a8f948e2b1e4c26546fb9ba6288a377c3830ddd13f651c85dd1475072635b87150391063e0c7835286030cbc15e8d1f1bf23e143e987db02fe03f43e187490eb21bec68d830106a21c3c043826b1946037c7e284fd0325379623484229bc70a441a34dd7942a178c5114dd38bba177c5094a378bc628da64ecc9d060137460e581d90069370e19783009b7b17744ee4db98aa621d62e388749b6b24a46d8c5dd125936562e986369b1f070c6eb4a09941246da087c10f026d36262278ee49b0f0ce46f84ac794b22b1a069c17901a51fae0bc87ea9afb46747c4441389ce104a6aec3251b2902e604380b89a7f0c9480a4c5388a2314a696c42723f116ae27785aa8e3f01a438f4d1388963a4a688c0f71d5133a627990c699cb15648a9455d8aba44ea66ec55320d9336e22e8ce8803300b400c4bd589de2f52655c4e71e152f8e0418be28aeb171c2ba4ca1863e4422635c33f2141008606d8eda803300640104bd789d2422a5eac6b3194128c6518822a97a7015c6c740d381a6064a09ac18102692f46124914286cf0c2c05f8d292066041c8da435b86b60d9c3424bcf825604947ef4527877a10fa263c527098e11c420491ae979b1d041754bcb8a96153c84b4bc983320dfa392c6ad0e492f1e32c8f9f03fa3e62326c64d066237fc7d1868e8b2f17242cb4bc589de396a264c4911f2a13245e1c11921712f0615383c4977f0ef42e49008977b3eb47e44bbb956e34641874bb9819a2e9e28b860320552e6e2fe8ed496a7176c2ea8b0185161822568c0f303412b160f5829304492ae612081c0956f0a340fc4ab18cde1a12392c7250d452a6e6c482ea931b0ce44c64a27857a1f22512c44b08f1246602283a7216e025a486c2310c62221a408cca51b211f961988df08fc30acc1bf47cd8bba289a3e5c5dd14491e8e2ee8adc8a3b0a4434e851d0f461a74148846f0a4205241a54005889600123e2c17b03251e8e0b9913919c9147627584f10a391dde2e48d3e8e4b1ab41bc837722361a82391c0d70072344c714472185ba3d7a38fc0ed1eb11c7673286a28e3715b403c8ed107551c262298f608ddf477c2258e088dcf05cc02881708da7015c02981748d7f3b3434d46b98bb609942348e4e8d27296456845ab8c4618722cfc03304860a2c7eb459b84760c741324597a246417c78683b32125164e8258d87205d163e33d84448a1f0cac0b844d3812201b4147904689a3024423380cc898b120c6a3445f88be34443078cda88bf18343088cdc886b13ec558440fa2d22ac21fbca9b0a022ada1f0cab921662b121ebc96b06fb177c497436b8d660c9478d435984e63ec2177c63f22410ac61948f0084f3037c6d942779e2a422480742358476176a118c41b0bb505b618f816c841b037c2c741f192320cd419c890c83df0c941bd41ab8cf644020a1c0e11d61045e02a90fa8163) (ReplayFast.packedGroup 6 0x4a468e4f858652017c68e82e09dcf0c6477343df87be14621dcc3c7077107560ea886e9efb179c4804f79957e13ec5554d258c36288a13ccd1f0fb61d64692845b206e434c0bf82789eef14540664f6f9faa3a3434f4e8983523a2430184229ed7014c02b817693df16b44f74f698b5a3a924f7c3c11d490ee627a85ad13de15ec09283b893bb179c4ee4d6f89e21acc6b74f6183c2073c01a4f39817e032c24543b98b5a0ee431d881b0ae618c43158f389ebb0edc2b94c498af60edc6244bd797ae147a7acc9a30bce29727aac48f22552ad600d80aa95432a8455a46e78dce02ac89c4f5389ba19fc31b4f3997a612b279ac3b100693cc62f289c68b53070c2d44f2b8a22107c26e441788de105a78dc125002d3c566c887db0eb2349c30783509e2714043664f0d8bc22712785c5e1134526e656485e113713c266728d2f22b13c1618e90e29e0718d41e447e1833e1f82780c119228d3b9e6a689f2904713dc411456589221592771c32b1dc302a427b817289db13b430e4ed18d6606740f7435986720af43218d251a3e40ec3e987d10fb636940bf87490e7a1d6422d82ff05d637fc06f8358903313dc40c4ecd8bfe18040664ec7807a14fa73dc5ff1cf6119476a4ec5892a45ca761c2a7055e033275ac65b0bfa1a9a719c6ad06ca38ca758c26b19593a9e8cd8da09d4734a40ba4e8f9a5244e273ac33f193d39be0968f669cb7412c6c181c302323d04829838890170cac4054e55844a47ac1144e519e5a38fe1598e3e80df144c0374017802e39ba662c017198927ae00b89ea893b005c24e4bd3802e2f4a719c0171c65374600b8dd09c8b005c7224bcf802e2f3a5dcc0171771134600b84d09c93005c7ef4023802e008a6e6c0171b99045e00b81169c87005c7aa4ceb802e33aa014c017005138d600b8e348553005c1544417802e105a720c0171e1938fe00b8e3e9c63005c8a24def802e447a4f9c01713e5375600b91269b43005c88c4d77802e44726b4c0172235165e00b85969943005c6504d3d802e34f26a6c01721cd347600b90ea879b005c1e64487802e121a64fc017193d33de00b903099eb005c86242c5802e0b12624c0171e250ece00b83b2988b005c7184bc9802e3dba5dac0171eb12ec600b8f6a9757005c80148eb802e3b8a471c0171e05237600b8ee09193005c72048bd802e39d245ac0171a9922c600b8e489157005c72140cd802e0332240c017090100d600b803490df005c68e485b89623bea42bc5131e3120a678480c89047005c0548f411aca438445e8174903b0d4411782930789206619580a921c205d42049066902f0c9427b8816902708bc2eb4565944e15947e4480d8a2a3252405c0a904c91c9600b8725224e2f22403ce130ba9128601784a0900718b41cd8e711d4d1ffe30190508ff30c7462447f78476418411a47f1802e0c7c0a48f8f0842420a3f7c27f01d20ad2364c6c90616221a3b4c46f0a3d1b2620d82310bb21564742466d802e12746ea80348b8b139428986310c5613742e680c8896f18dc258c0171ca909ee0ef8ef8826317f46c640c98a263d4a05ac3410c0a1a82037d06f0c460c648d4406d9a6a3c6202fc017025243b200bc05f002e0bdc036801719ee005c05a857504f501b60368813002e19b427d84b1101a1e341fc83ff0b8a35a4401406d897e005e00b805f055a208a034c4f121ad009e1c183a6804b0e0c5da40179052009c034806d044e0094064801700be00940e183250a7618ec6f9886e804f0ffc00b4025802e0ffc0134017804a005c02f82f10d91009600b802507f2009e02f806d00d20bc411540258982017c00b82f11d51005e3fb84b70c9219943e9873700de01b40348027002e009475881310ed2101c11383cf038607a40548def1c461fe23b4c3f90c9219943e9873711ba1da46b28819209a177442b4769916217744554131896e01b403485c9026112de25b806f00da01a42e48407044e0ef40ed88b50bce216a364c6b3064a1da2158c12d056218d48a340c789fe132205ec63d1e7102d602f806d00d20ab405a406b89ce3caa02fc05f0cbe1b2408c806b0982031c3fc8fc710320c7c27880bd002e18ec66e838b077a1a140558543035519160e18654818f031c3fb880b00d6201c247805f0fde207432286650fa61cdc6f782bb03861f242a586551031031e405806b100e123c364811900be1ffc3f7881d0c8a19943ed87590fa21cf43e98749018e01bc03482cb0fe21fe41a190fd065e289c6e183530b0e047c5d8406b8d92046402f87ff0fde207432286650fa61d2405e84b91d6213d40d083290fe201ac0b846c980be1ffc3f7881d0c8a19943e9874911920ca43648807097213d409690750fe201aa364c80b00be1fbc40e86450d91232602f8eb10fee129c40347f1863e0afc3f882e2908f112c1e9405f90523a3c02f47f183be075c40c85e50fe11fbe02f87ef1d1e20a2417c1d705611fbe2e18cf500da01bc2e185a50bd21ffc692882e8a13077c32a4507865e441c68d44b791c623aa1c4c32b1e610d561de8cdc815b02b403a43338d56427a13dc8470bca232205ac1d70445017e02f8807097202f40d0805f100e3a8c41487ff1016032469087d30e9213d4096832902e23d9c035c13d1b861fe202fcea3105202d43ff833310261fdc31f8bab00be)) (q (ReplayFast.packedGroup 6 0x19641ee8e270b4e07fc203899b090a3e641968a590bc223da1ccc0c31ece0afc034863f0d6a38f40adc15b0621030e03480c31f1641e427b85748187030c7eb80c307620b7c1cc85d487c318d455243b18186157c2ea80c30abe0ec42e0885f0b3e108428d838f0eee3aa400f803100d20d1409b840113363cec0eb883b056e04641bf8d19044a095c36d83e1153234046848ca91982183442290108db728245028997140e152c247865111c236621f0c51b1a1633fc6818cfb1836341c625806708b2020c06b8e81155a0f840c486db0bda1eb22cfc38f0066101c1a481d70b3d217e2e583b08b83170480f46778f0e282450285e31f2a28cc508833114d1167e2af803312ad0ec61c78ea90981030e03480c305be0ec427b90791f160e341cf43b187623e2c2bacf870fe90ec6061839905be11b453942df81220e547c540c385be030c27b80690c7e1a141cf83af15ad0e7e27b911521c23e2c1c9c55f0723167c0b142df8186024420c8f8a818724d42ba8a1f0762030c57083cf00660e441c982df03ae217c0eb863f0cb22eba16fc9350b9615d41d88a1f01862b841e78393072200b4019863f05be18bc1fd8349045a2ebc170c2af1d99030e2e5806915ba3ae417081cd03ba048c061839f0c5a3cec33b85a710bf2d4c0658f888cef34bc2ed40c38c56030c33b91a31c910e7e31f839f0c6e217c7c54add80d218d431786330cee0e7c56bd1a31f152b3605f80c10c11030e25885cf0185287e56681d701221744234826504be027415380cc940f281c50f4acd959a1a0c75c4acd81220ecc4cd4ab38c9e1a345e687e8940f0ce419a8a068f471e8c5724aad955a2aca563c5a51a2208aa560cf590bc617944cc4a91981a2ea46538cdf19c2010c70543db873e0f6c539c3dd16a5286e5488a94940b286c19a8a04869308b41a48228908b146c2b68a9919f10bce04780c381860bca3fac8450fe923fe2ed8fdf0ba923f635a8ac68a7b150c29e82ee91f33e1447f890083cf079c56e48f7920a23dc47e8f3f11f121262d7896a901b21242ef85dd14e510d65048fa3141d0c866da85df0bc6257a178c2bf1a3a167c560406980d20c841788be5159a10d41b5833f1b4212044064acd80d23e842608b9d03ae0c8403486ad03be2b1e730899a958318cc0b18d1c957f0f742e188ee83cf079c2d985b515ad2a867018abe95332a641f0499d9d9a16924b4c1631335255e79c8f8880ef062463b406980d20bc403b832105c218bc5d1893587621302179c55f06fe354430441638832176a03bc2f1025a01dc190863f09821ac4179816306ed137e87b84de926730dc4cd48bd8bc217744df484994f2178c56c468383be266a12ac40107f6111203bcbe5173a077415582b3024622f412a84b1026e03345ce83db083a1a0c109811903be0bc431f84c10d6241945f7862d04ee0e7c6a783f300ee3d0c1968a5912ae21242d78932909325a44a08f3f126901de5ce821304220bc431f884900ed09561788b9d0d0613040ee81cd0556048c12a90651fa9266e4ce85e10bbe17744cd499d9822178c2f2899c9267258c49f8f3f1265255e4aa85af12ad2a665508aad0b5e2a647bc4aad87ee2b0427d8aac95432acc2d78aa095670fdc5664a59928625b449b8f3f12b1270e4e185e10bca2b62349ca590d262b1c27d8ab2973b1a0c1788b9d0c5e2e8c2604f89848602c27c2c5e112df17944af41e3896202c20b1c1630d1507467c481d103c63e124a8c94512a214144b74cf389e6110a2c0cfeb0b02160c6794feb996a15fc65f41f79d9a07dc76a841d019902c605885d69fbf0a2c1214fd586fe3504058855f1aa10dfe2eb85d9012212c2179c32105e61ac41bf4acf8b320e5a557c22b156e0dda3f0caaf1586141457244358d661f821f0c43507c12a96319839e87c32a94567850507c110d6859843507c10d2e065834a9f8f0eec035424b9a36092c1a845658f0e15927ddcf951f92046415846538922194a722cca11c8a00d27c7c4950ca5131e27d84c6932326442f08a409ebb177c4944e41825604947204e45828a3912753c1251ba107560ef81d4876717241d946838d063e3a66ac33d1d4d32461918cd49917038c6484bd181a22f421e6c0e11f75001606c800483ab0f3434181d487631a0c1d847f7863a1fda141c283191515562aa8f5c97d302145f44ce9893233a235cc6b90bad1c6e01e871a978f11bc8ab4ae384e22b8a2ddc5bb178d1afe01f86be8e4710a43914fc581be47a20a1c17f02853eee0bf914e9e8b119c8b849f3a10227ca69ecd3d1f113cd618e905c879b1a0c1e64d938142364a74ac059079d2ec6471817080bb029402e494986522522570c1dd00b20b921a0c341176120be2e191a1080d20660ce84f12216041c89c43c3945216c451142b187422062093c82f0562049c16083c31e6927ae33e825e83cf2b6c2d88ae083ab04b4158914703ce07522bbc1751d2a27aa1d9c63305820b0c1d9857684b7096c7a24fb1949616c452843aba312257a182c2bd0609005600a876307553eb623084631d153ea61368fa69f4716c44cb4f9f95322a827cccfeb047e03327c8c1451ba1282e3db85b6932f265c5054aa38b6224fa1fbc3f709fe2a8a7c7c2f1076304b41948ea905c20f0c1d88d1c9f173e240ee81cd1f093e261948eb905ca) (ReplayFast.packedGroup 6 0x2032006c123001a01760eb83271f0e049a006c05d00d200340e6812903ba0cd44af85b10e8a1f8c2f285f310aa216413c41dd932a07062f28a4a801b01a402e800d025219240e685b30cc61f446918a2b1ee104a609488bd1e61048e006805d00d2030c17a812303ae07040ee87a3141e0c9c4b58f710fce1fb43a487591472186c3e541dd95aa2b7a0e0c123064e075c06182f5001a017403486490382079c33187d30fb61d243ac81dd145e186c52b41dd83ba1f3433187db0eb21f4c3a4861a83bb177452741c180ba1924091832703ae003403481c1064e075c03481dd03ee083c2d882030cc9083e19a86630fa61f6c3a48759064e075c30d87450be61f8c122888b111209e2101c7db0eb21f4c3a48d2483ef3ec45068a3b1496198c7cd8339057a152c3e885e90fc61b1451b84f909222f2c52341dd94520d6452841c1838216cc2f587450bba28220e0c9970382192433187d30fb61d243ac81dd0bba186c51041dd8bba2922091c0c305ea270c06182f5001a01740348123039b01f47868ada838307047d88359078507062da8f151491048e0e681c1086a266c6d381231a4d07360ee81cd025216cc1d541dd8c92198c3e88d230fa628ac0ee85dd0bca26d44d28565131507760948f7112bd07362ee85e50b62271a0e0c99b14561f8c3a2812389f217a45e5400d81860bd40e6831b1c6e01a431f8123001904a64df85e115a5048e0e682bf063638dc03480c305ea18fc16e8129024612c40e0805f05be1ad46f6899a839b0afc03481d704763f4c1538f3483832ae412081f320b901f62f285dd1399017606181c106522fcc02e81d705c601f4300862f0b8639ec17a8127098213c429e91b5019901f616182c10c5e075c2ac85c30b462afc101803501460bc202ec32901860bd4034805d097223f202ec99b01860bd431f805d039a0b540e0832917e613042788523041e08540ee85590b8601a4212839111fe120c3428cf50812106c2a185331da605c4695809f087204f431b8ecd0c82175c1178a2b068a07dc16b807d05b62b0c3f08a2d2196327203ec6650fa61d243ca830312263bac488405d83ba07042ac899b06520b8c16182c109ee0e4483e82d9006a01f402e41dd8c7e01a406182f503820ca471b800d801a07340ee899b1bda39141f086b485b7254422f42d799fa2ecc6848d05009245da0fbcb9f186230cc617803f1b11070606182dd05ae07045f982e500be0b6c10182f1013a07da16dc0c305ea0b5c09482dd03820b9409684c109e22fcc09182ef0a6619b402f83dd05c2170c2d286010bfe327a0e0c99b01860b6c16b82dd0ab2170c17a80690c7e13dc3428bf30d6a120c1f0805f03ea070455c823d05ca0c4417983f113390c4627b809f1ae6110420d903285e715640fa81c1047a42ba178c32704cd0b6616182c10c660ca483e88ff08360b62172c55903ea2a6a170ce370ab2075c7e982e11df50b66194831100aa3a8a15ac9b90bca17744de41df87f60d220adc56102b5030e19480c282b70bcc25840c382b6354c0ef80c3057e3cec71b839882b7030c35782b51e76056c06182d91f161e2c3fa42d98cba3ae40ef8f3b0c7e389c666839f13350ad63198fb91f16007c15a81d705e21a0a15ac0c30d5e18cc7dc83b302b618cc7dc8f8b003e0b0c16080c309e20b64061815b0c663ee47c582b507c2252403482e502320b0c4cd880d003e3ee41d885e90baa0dfc20e8d19046e39521d8c40f086a349c0f342b582b618cc7dc8f8b003e0b0c16080c309e20ad416cc66d084214445a942b5880a18cc0ad8fb91f160ec406183e10b5a25241728119058601a44068137003e3ee41a285230c920b6420785e90baa0dfc20e8d19046e088c47182570569103e32490d905b2349c3e9840f0f0e366449c43b1818618cc7dc839985be3e2a188c2c305e234a484a42df87c2266a0adc15b00d2030c15f8f671aa6170c1cc83b105be437c2d281ff1a86148c861831087630e642e1815b057e38dc7c58f67018601a431f8acf1a8617fc30088e321860ec403f8ecc87c30ebc20c8483235d0ec629183118622055c15a42df85be3b521ccc15b057e38dc7c584e31e760e640ad8e37057e0cb4188830f047e030c2408f6702ae138c79d85d11a96266a0fdc5dd12c5056e03480c309c6170c0ad8f8b0f16206c1a28ce7113e28242f1887e82b70f742ad85c302b63cec75c84e3039a07ec0ff85a50c02090c4b442d98cc219dc3e941fb82b6156c2e184e31e763ae403481fb1a5e25a215acba9191a310c8998c0c840b25ac2f0890283f70d142be822b0b4a2b1c14284071d3a0e3c0f88ba919be338c67087231819056e0ad8bf31f15056e1ee815b05ca170c06180691fd207ec1728fe903fe23bc147802d05860d142be84f10bfe2ec40f88d2908422ea46168cdf19a6338401d802082b70f7406185c311de3fa416c82b5040a3be40ad83fb07c217448cb899a856b0b642e1822d00d23fa4477828f005a15f415a82af03ed0ad61a282b51a2203a4203838f03e22a420adc01f005a18fc17884190a7624f2061c0c31aa6077c71b82bf1f163cec0ad83999fae266a0adc0c31c6e0afc79d8f671aa6077c034863f07322b3471e83111f32056c0ab846312650e661cc85cb018638dc7c582bf1e76157c7b381191aa6077c737863f0bfe))))) (q (q (q (ReplayFast.packedGroup 6 0xaf402f835f07330c9427b90d106e7066415683c5046e033420a847d12790d8e15683c486bf0af402f80a909ee0d7a194c3dd1c450a0e1fc83ff1ac9031e766823e80bf0af427b83250ac6031c02f90d1050618942af85610d1632841df832885070c9427b90d1033208fc766836306c20a0c8c9805886c70c9427b90d1033208fc1e1839906e638fc0148bad082a0d8a1ccc39903323b3427b80590832105426985d11dce02941df915b07fe111202cc4f70bb609046f78d19235e3acc02c43c389ee0c941b886850c52333c5db8def0ba20d8e0a888ae80bf031c15e83250ac6017c31985610ab22eec27b862500460d6c6998363064a18cc88185610806088c11283fd00fe0f0c20a8d4c88073ffc5534059844608941fe83c280470c9431991030ac2157c0118ca1065201647e743c3880610fa194c5610abe18cc27b8e5f0046174c22142ef8836403a02fc325057a13dc86880c700be02fc04f8d711f9e051454f82ee80bf17944828325057a13dc868805f018e08fc76685e50bd2199c3e881ab0b8236b4171c9ab0c0d08fe2eb85d5047e0b8a0d5cecf0ed24552063c2bd018e0f0c32486650fa606ac32485630bca04a42e08787065106ae318841b110e054462083f31f6d031e02f82bd09ee0c940d5834b078618c4312862b0ab244c43248e790cc617643e9841b018d0aae20d8ecf1d9a2d4a0d5c2bd0556469c1e1805f0c92198c3e982bd09ee0c940638631110e051c0d580a50961031e32485c10f2a1e1c2f280c7065332942ee856f06510f0e2f283c287bf336c2ed88ff0baa08f42318ecd0c1106ae27b81ab066744e40838a9f188234a2155c4f7064a0d34342837b210e0de410e821b166e2d1c5c08afd02fa00f403942a99d92041485440c7930a261c4c780c71305017e15e82a9055602a42d5833300be13bc1ac42ab833a1acc27b83250d0a34d43118857066614541558ed119aa382404f835886670bf464a8bd508fe38c2154c2bd09ee0f7c199405f833a13dc054913905fa0aa426c83c51da20a2402f43df81520dae0ce835f864a2a9c7874333833a1acc15e84f7064a34d433387d30f0e1e542f283df06be13e4199832d09061f8c4d484c9136d0d7e17e8c9517aa11fc6a6836b06be3b421efc5e50d6634cc1e1c5630bba04a417f89cc86671acc19284f70d0a06741b58ed1043a0ccc8438b4686671acc19284f70d0a0dac768821b043a2bf40ce8b370a4604ec7638b28857b0f7c75d83df1ba60ab41e185e30cce1f4c3c385dd1b9e070c2b782bd064a0ccc22f441d9ab62f0c89e43df883a37dc3e983251ba60ab43a485630786373c0e18fd307be097a2bac5751941194e27a81490fe204ac647806a87333b2409b82c7176d0e461c883991a510d0612d918e814f12e42b540a1863a08ec2cd80a70142058c04582c513e60d0412d84150bb118762cd8131014e0b122bac24113e50b7e2fe855905bd13be277878b0c3a18a431285748c0f26ec4d68ec5136117062ee859f8bca25ea1d5cedd0756302a2bbc41b046a1fdc31884828aeb08ec77b8c3b1ea235322b5c41b07762f5c65542ff9bee1f4c3a48f9b05fe17a440943df845e0f7a098cef71b363f4a02ec13100b9159639f87370ad6412a2adc5e112e9150e1e1853d93fa14462ef89da87bf0f7c20e42ab85660aac6be80cc8a130cac41141638abe058a1afc35f1ca113b6191872489c7038437944e1876219b2241c6c922a9117e2758d3f1aae3e343118bb8886b18b4835441d8bc6177453d440f85fa13c479580cc87c318f427643df8bba0bfc6eb43dd8fee3c142348dd48787178c6de43b385220dea164c2c919990ec6046809109c10ebe2a58652875717a4466439f8c6239048a34399956a0d621c8c19d09e20c943734359833a13c440c8e8e857b0af45334333846e097a194c9a51f9226d2193c32713ba25ea193c5df0bc225c218dc5df13b10c4619e83190d5a154c83b8fc106f50bd618e823b0d7109ce139871685e716b477c42f183523c7412180cb1c950b6616c89810bbe262a177ccf708890b9623184610d490b8e20a80cc85c31b4c84a425b8c0a180c066405380a6096a16fc65b19320f7c2d042db85b6297c2f389a485b717842ef899885b3179c2f08a1485af1ab419f8606854f177c2ee8a3484f7106c274888709c218c43488ece83af2a1c2ef8a5a818709e44cf85df139501a66358f6c80bb17f48ae8333046e0d0a006c05d1f42003202fc4871a95017600680c30652017431f8bc504f601a427b832920f2075c6c9805e84f714244e140c384f6030c02e8509054d0b562ed85d50c0a3db2153cfa1101909ee13d81d7054e0bd402e8ef9101909ee17a805d1bf209ec153c2f500ba20341c582a68587090c6b680cb0c0a324c35342c18bae17642af8422854f0bd402e85c91bf109e62f385e114f1017e054838910160a9c11c827900be10641d790e084f313dc2bb8fce80bb09e4006863f064e46a432f84c100ba09e215ecfc914bd09e628488f8841f181435242038406177c7be4203925a178447a41f78d2e201a0f3c4b1072200d20eececd0bad07362e185a28383268c2f08a8a825304a42ee85e5131504a64c485e11445049e7f183c28247048c2f081c0824726542ee8992801b142403480c305ea18fc091800d13860c9c25c86b51d36) (q (ReplayFast.packedGroup 6 0x3104284841b1d9e39942ec86310c6618943158237110e137c72182668aab05d41178ef48a5f05243fc451d865e063a284c147093e221a277c1cb00bd086e195826704be028c10d44ed83860bca273c5551ec23122270cbb5198a324a26fc4f7127a22c426e44d38cf60cac04e916d2369063e0c781191ab61cd439b87470eaa2074741418f89ee02a41958f4102ea06340c744c9866202a426487550e6e1d246ad902d2279132687a8dff031a0a4c7708389027a363a262ccf7127912c63c49116894303646df449997e63b32058c28f1a3202c2241c4d91c25117e2558a9e837707cc0dd905c84f716c40118a0114a20ae4324827b1499004e32f802305f1001e22c858924423cf4009800722f20f52222c60d1e9a15fc8ea876d00461edc2dc44439fc21472220c60d08f110fe386870302020504261851a883b03dc2204417864a18ec3568d308807070c56243e18c9e0bac8748d8a87bf070c77c43dd83ca074c01a43db8a0219321dac637036e044c67543ab80ce022422886ea873716bc1d4434b86963e7c55541e9836600340f44399867a0ca2177cf1f0c6608d212ac31f08360bbc8aa86270c6214bc12a42e1827a0b821cbc4311a8a14321c9c0bf06850dce3e987d10f2a348c1d5437181aa38b21b5c449084e1f721b3c0e31b663894122842522210c261848f5680231bdc3b284b308ae00447e14363807e01d48b580d919110d7e25081b684bb0974170434b9f3e2a821a4c3971edd05de568817686833334211433b88c61822199c02f003607a218accb508ae32ea183ce0104c50bfe31c86a91a710b8e4be85e114050b7e2a98ece84ff09fc7ea42d187763594870847105a10b5e2af814509623744051859a814b0efc0528c4085a3102478b42bd89ce125c26f42ab80ae07a2141c37f0bb611a471a421b8472017a0f3d15d0bb617fc1cd407b9c4201ea0b9c0a9065613dc7a0833302e501f610d84b90436079c3c5807d001a0a0a03ec541127a10544718ec300f90a0e054832b09ee3d040b98107153e131213ec1e9036639ca13dc27d0bed09566a585d50bb6027c662423f828a0c5210dc00d0046079c1958c550cbe0be427b81ad1d7a0eec35a90e11aca106411f828304360fac410423f8396076478d8dd0843702a427b880b04720a0c12a83488357381c74f412b825606aa0f3c56311f106ae1778631035504ae27b831f02564124177412b829209ea011c00d0045017e2758f9709c1008e0f3805f004616d409582ad1da20cb427883e106d6027432483250d6640640ce881b0b5a086c73d8d4d121619943e987370e92107448b41e78046017c09581e70b6a192433287d11a46178c5368a7b14c63bb47898d87065a17a47828a14843716c42da856314e9079e40d85ad03ce1ab432d82d705be33945d3845f03fa13b20f3c5b5231104ae011881b0256017a0f1c56d05a104ae05482ad1e1e0f1411b80c70776438428484191d4d031e0548f0f09ee0c941b98aa680bf008c2da859f0b6a41544804059882a118c8d74023857a017c1dd805903320af427b802321c2359488a845d1b9a375403ec2370789016615e805f0776017c15e80231e82049419282ff2356438420c803504720d8a011c02300be18f415e84f7064a158c03e8ded0d160dc479680590c62157c1e4857480b318f427b868b1e5a0db40cc8325047e031c02c85d10832397c78189f280fb017c15e83bb0ffa0af4011819d0682199c3e8819900be13dc192812b095a3f1c318849b1d46029400b83df087e1054066855d00fa1794171412b8ffa0af4011819d0682066402f84f7024a04ac0b084b103ce33cc62084451b9a01f411e837f0bd20aaa011c05f004618f46b74023864a0af402f82ff23560d040f1821b004615d424c83b508320f6a17fc12b21750aae6d685e513560bfc4c3421b857a017c1dd8325057a0aac10d805e85c7158c09485c105c63692155c05f09560af41c9805f235604ac0928035055615741a0856b09ee34a467b919511b90aae15e839300be46ac0958125006a12c431e832509ee1a141a084a90cbe197433387d1175e3dfc20d837f00fa17a46d689e90bca0b8a0f1c05f23560d0415e84f7065a078c15580a70ab2031c6b883670bae17a43a2807c8557078c196834100be46ac15e84f7064a0d2c6d78307179e0aac33387d30e6e1d2403e87e313d2179420e89ab130d0c1e1dd821a83c7017c8d58341057a13dc192865f0cba0d7c19d8307217605c4774814503c50c1e31e8125025612c40588241060e21bc25b435f8cbe0d0432e805f235618f415e84f7064a0d2c73c835f1dd244c4254817086bf18f42eb86310c660f2425b812519e1086e27b821b02e10d0675d805e84372aec7e5405f857a017c10d839909ee3e3419286ad2032355c31483411a6634ec0548f412272041c1ee835f06f50f766948ecf0d3a3c621a0c6ad064a0cf4839906f082e1a8210dc325057a13dc10d90d10332017c3568d332032096c1a08cd50d4101de1ee807718710f760c08185188d0cce0838a9e84370af402f821b067a466c3568d33067a0ccc04f834119a90cce27b832506663f3a1e1ca9f1881086e02f821b05790d7e80c86a30d420a144558d2909b2110210dc3250d5a0dec1bc84f7069a421c10e821b0d0a2cdc5a38afd007a3efc09d8b2880bf) (ReplayFast.packedGroup 6 0x32e465a844b00ce033c01f8cc700ea15f436786d91bbe1d6c3c180b30c2232fc7428cb102fa09d46968575195902ce0788cb901ce321c0748caf0896019c0678b8b08f632dc291841118b602140bc820d1c5a0c52049c3ef01262fd407280e90455024e5a680c100060fbc65e83e5196603c465c80cf086202cc65780ef174a19dc07c8cbf012642ac34b8d4081f3113c2204093996603c465c84310126000c0678b4d1d7e03e465b844908ee148c2fe90a481f313547388d4720fd02ce00183e5196603c465c843101262d3406083ef197a0a4c30c83f1174a03e411985350a3204442278cb7197e410426a8ebe800703c465c80c1017e32ec22680030a4a321c07688eb01e62e945fa8caf016632d408683ef046703c465c80cf197a3a7c30c8f5a821b000c0598cb5017e03040788cb91976149464388eb0c9a2fd2059c0bf018203c465c8cbb0a4a321c4758bf501da2e9401c80f3195e02cc65b823308ea043465f82711f4e32e42188cb3195e09141288249192e32b402d83e8846702cc65b80bf018203c465c8525190e23ac5fa808301da2e9403080f3195e11341198249195a174465f82710c222b8c6db85030bf21e02119c0bf018203c465c8525190e23ac5fa80ed174a06ac3df40b381e232e42928c87017e03044758bf501da2e94226838701e232e4214840d00ff19743ba4003997601fc65a800317ea0e5c64380ed016619b465b40b381da2e9401c80b301e232e42268ee5021b03cc65780ed174a020c03380f11972113406784310ba232cc656826b021a371c39486e91bba06142b5410d849209ac03382331e9e068c64b8ceb0cba0dc40c2818918b6043461f43978106019c0788cb9089a033c0bf839709c6050c37587790cba11dc5d2843101de32cc657861907fa32f21cbc0b301e232e42268397174a03bc657826f04d632c4656850b0efa1dec6ed87730ba232dc1c384290d361c2420584b318b6130c61f830b0299142e0788cb9019e11dc2148574872f03c465c844d019e19743be843308ed02ce0788cb9089a033c0598cb7070e10a490d40b3997e02cc65780ef174a03cc643806701e232e42c683970cee1f5a1cbc0b3195e03cc643817f01de2e940788cb9089a033c06085ed0bde0e5c659865d0efa1e7423b850b084a130c725458d990e020c0788cb9028615c6367859e8167020c03380f119721134067827119161de43d68acb031215aa001c07f196a019c65d80f1197203a40738caf190e000c65b8089016632fc138861109c502ce65b80e5174a03c465c8cbb0ae202cc6594571889a00fc86d40b3996e02240738c8701d232bc03380f1197202cc656826b09c602e630c83f9197902ce02a8cb701ce321c0748caf01ca2e940788cb9016602e412c83e98ae207a205ccba523c6325a059c3870112019c0788cb9089a2d3436787651f8a38a41e98cb10afa12cc5668c3f0d32173c3ef400381ce321c0bf80e9195e019c0788cb9089a033c00191d9191632f465f85d1195a38b405c8ddb016502e61c183f9196502ce0788cb901d232bc6458cbf089a033c23b842501ce321c0bf80e5174a03041e987c1096615f461f85d1159a32b434380b90f3e142c2618423006204da001c0e7190e03945d280f11972033c2c6800280ff32ec03f83e9196e02cc5fa858d81d21632059ccbb00fe0fa465b80b3174a03bc2c6ccaf04e209ac18ac315197d02ce1f48cb7016603c465c844d019e163465780f3190e378474f458d8b1a19de3be865d9bbe3a7a1f4c0f11972113432e877d0ef6377c36e83e9195e03a4077859f17e90fa60788cb90cee2fd47408cb31d3e0fa45d2467781ca48345d2465d81e232e406784770852109c5fa8cb301d219dc657407f81e232e465d844d00fe2fd407280e901ce2e94657865d23b2163465e8cb707ce0dac659465d974a321c0788cb9019e000e030877d0ef2377c0a1800300e916360788cb91916476465f8cbd0b1a410203fc0f1197232ec22680cf010601fc61f806303121eb432e407f81e232e465d844d019e030405f80bb00fe321c07691fd174a32bc01c80751dca1b642188783196619de8ec83e7197919b65d2803901e232e4226916680ff020c0788cb919761134336807f028519b60788cb9019e19763bc84770c9b10c41f28cb280ff018403f8ba48c13018c61f44558eb634b218ac5d1195903c607580f117ea2e9474f8455197e03d464380eb17ea181c3048c2b07d60c52304c6d10dba1c12303c17f02fa32ec8f38cb0862b32d436a871108aa32fc0788ba500c203d464380eb17ea03dc65780cf0c0e0c548f38e3b1961181e36780831f8a32c48f38cbb002216ae6a18c3e8aeb174465b445581e22e940758bf50072033c03a83eb196a11642ba8cbb01ee32bc13880f1174a01840758bf5010603d464380cf0d9e11543d6817918b515d62ba8cb301ee32bc0788ba500c203ac5fa80f5190e116c0bf8e111bbe3b622cfce9f1749115636886dd0d9e15d465980f7195e09c40788ba500c203ac5fa8039010603d464380cf08aa3f143d68cb102f630fc04b842d196e13640a68bd1061632b222ac45908aa32d465b8485199515d61f18cb508b203dc657827101e22e940758bf50072020c0678e1901ea321c0bc817b0ad7316c7648c3e8abf2c8c342455d8c721aa46f644df8152))) (q (q (ReplayFast.packedGroup 6 0x39a076c43f0f1a1302074c0e10f8a02ec3898bf50f06005423b407181c21494008870b0f89014e0028cb322d61b643c186d50e221b3c38086f700e2321c070802702323ab45fa816902ae05ac62d808502f2064c6a184c1187e04d48a08053126e2e2c3c24005990e00140768c3e800b0f9465a83fb174a0fe40708027000a12cc2608cbb0f1a48ac28d84c302f61c1c3889141032e316c1a681491b2e039e0f88cb080e732e40398cb307f60f941fc8cbd103632e45d280dd196a05840a78bf518b600e474f86cf0da21c0436e80971ec6109465b838f199234f422f80e701f630fc0c08011028244d465d407380e62e941f88405196a32f41c1844b02c22fd402284311d02039408486df0a1a1d841cd407382c23ab45fa405381c22d345d28061007e45ac03986cf0daa0d34388819308e61eb41348297195e3a745588228804f014c65c84a3095612a465984bd01d210940138ba507e2101465a8cbd0772042407c850c82130e0c3b38ddb0ebe1df47ed8c97042232bc0718619144903e607c916512c103e62d88848804f2d3406e803f22d61b4436c875f0f06009c1d383ad196a0e041c283ef196e32f4048904101f215b465f8c97021216645e940e981d212ac6598053197210bc49240e9895632cc0298cb9094612f40748cb50706049449786470cca1f4c39b81e3174a00fc0ca916a83c712ac6598119080a32f400689071d4a078c4944125895610bc65940e9897a12ac65984a307e20fbc5d28cbd007e45ac36786d10e021d7c1128431084e2fd465b81610a6e321c0ab81250986316c09b817901d1089649783ad0b6a24b20caccc30da1014e2558cb3046632dc1c28195094610041ff84bd174a32f438d8c97044a3a9465e8cb719ca29dc115842d00a62fd2112c2251d8232aa119c195041b000410642258a3624ec65d420d88ba122a0dac461091506562128195036a321a0e4c941154625120dac4a3080212ac5d28cb301b200fc1f58075196a1b443af8026832b13cc21284a3077632cc88a8d43187e10041ff83eb174a32f465a803f004e1d743b1876500221b648d68cbb241a32fc6b48cae830b10045d24165974a02145a6868b06da32c4657826f23fd050e65e8c87069a003465a844b00ce32bc0718619028632fc2c085a524061cac39987b90ee216dc13d85b8828732bc0a88c5b010a05940b381610b5a18640a183691962060c13783668287089465780e31856316c07f8b4d06ee09747f084251976061405c410f827630fa083cbab045503c61fd8cb281df0a142348ea081db0034073c10508bd039606b8a3d012d033e227844d197e35a465d4015997a000421280ab048a033c1088f73002a325c65683a3074a069c0e440cf997a32bc112861906ce0964758401584223dcc64b8cad009615b40d380148173021465e8caf044a18641b3847904de09ac3bd8cb1195a1c0c0d982591cd635b2059c107025e055c2518bf508622462049ccb5197e16047a6860d20b1010e006812e8007377c70e40018002000c5fa4001816632ec05c8c8701e232e4292844d019e020c04984770ef61de43bf86dd0e220f3404b8001008600e40a18c97174a08446578295013502ee21890c11d01000e001810f01e232e40598cbb01ce321c29280e5019e30fc3e2870f1bbe08ca059c0bb196602e464380f1197202cc62d80ed01de03946578bf5008a10c47408da30dca1e0c6db8cbf088632c41ba834f04de224438c844b02730fc465a40ed8166316c05d8cb3000602e464380ed01e2033c5d283630d9e1b5438087110326148c83f84c3021e03a60a08101187d02ce05d8cb3000602e464380ed0c6618bc31a80f11972033c05f8b4d02722e9403083631d5a377c5fa80e90166027404f8caf061a332c6568cb7089238b209cc0bb1966000c05c8c8701da18cc31780f11972033c5a680ef01ca32bc5fa804508623a0418a86e10dc61b9438887310f0636dc65f844319620d3c1378195054211cc3ef86090d8502ee05d810d87f62e92076c17b021e30fa05dc0b9190e02ec61f817b00e2018400180f11972033c1f28cb5089604340748caf1c3a377c7168cad037a03b40448085196e316c089811681db000c03880b9190e0f9465a810d01d232bc03080bb187e05ec0788cb90896033c70e8ddf1c5a32b40de863501da32c41068cbf178e044c0ab813881db01c405c8c8707ca32d408680e9195e03c465c844b00c23f1436782328177043c00140b986e232cc05d80c1017e2f2465788eb17ea03b45d280f1197202e42148cb7071e1f1c00180bf017609141288249192e32b40da805b058a090a05cce9f0da21b7401c80b886e3030405f88eb17ea03b45d280f11d5a32e218ac0030c6618bc31a80bf169a0914124830d195908ce70e8ba4812703c42198cb8800703c465c80cf012632d40018bf5046603bc6578315196610c40228405197a1864512877b0dba02e218ac3fb0467000c086cbf5174a00e432e86df0219044662d9137196d04360788cb9086602e60678096800703940738ba5190e38740788cb90006024c65a80e7190e02cc65980e9195e112c06780c10d9e1b5c36c87710e621e0c05c847b0a460fe465e87cf1962147c343869d197e16042fd40b98006024c0598cb301d232bc07880b9197102ce0738c8701d232bc0728ba501e2) (ReplayFast.packedGroup 6 0x3646638e1710361604367860700e21eb200accb3000a32dc00f8cb5070e114465c84270082101400a4041996632d465e8407000a32dc65c8427000630ac02484510086010464b856d1d6d010e2138049070e1df43b08569075101060028cb721e20844657401f800a32dc1f28cb3070a0fac65c8449084e0fc400acba522d6003e7e686ce800b00145fa8015190e000c6158041001e32cc0248043084a025a002c01f086e32e400a8c87000a32ec292844d009a32d4070842508ee0fc40278ba4800b013465a8015190e000c615800507e2316c5d287eb098601ea026c00318560054643805118b605e4042804d003e10dc65c8425001e32cc048800100c201c613480cc80c3112c1c1806701c201243d68e250eba2e82028c051003e10ec5a6815d0d0a14cc2084051803e10dc65c801500c2321a026c01f086e32e400a8c8701c2014200fc015190e013465c80e1003e01462338050803f01c400a8c87000630ac00f8cb50a6e332c26183f118b61fac5d2401f80e22d3400f8ba522220cac05585330a5a1a12055c01f174a444403880150006104428784eb0a31007e0268cb90896003c659838300ce01c427c8015190e03840018c2b009210248b58cc70d9e1d943808d130ca2007c291841118b6021407f8179023e050472b86b71a2a125415d854f1af1007e0268cb90896019c0388015190e024400080cd04d202e462d84d909061484018801f073a096c6948efb015502e60428179094101c600a8c87009a32e4030c0e100a332ec0bf85250326003c659870f1bbe45ac5d281390e1632ec008810e809b00540218c86802b00040388bf5002a117421b8050802b024465c8015009a32d423283ef027630fc0078cb3174a45ac6ef8cb9174a03740308001020e32c40c3822b019e311413a8cac809b043c22580d3001e32cc00a8ba522d61b3c37b8ddf01ba01840008fc3197614d420884d118b609a404281810dd500560388bf5001e32cc048800107e2101465a8cbd00ce0e0c22580150212034c1ea858108d238d40268cb10dee039c65780e302a2316c0c180b881cf024400080ef1ad230fc7e18cba809b0e0c0018c2b00921d743bc8fdb0752325c2d78211144a038c657401580e22fd402683f1196a112c0078cb30706019c20280031856054462d808501fe00540c0810e81a3100402040718006003c615804108022e9465980490126109403840559f8612cc37f876f1d25003e0078bf507e60102007c38f000630ac21c805507f62e9401d83f31972037403a86d11b76003c1e784a301a20482007c3f9000210e47c08557022e039c72784eb001d039e07383f907e632e41fd83e5196a2e9406e80530f7a112c65e846708d232ec7cb8cbf0b02169430683f70be9003e1fc800108723e042ab8117000630ac1fd8ba500760fcc65c80dd00ea1b3c7278f97028e3e7400740e787f20fcc65c83fb07ca32d45d280dd00a61df42258cbd00aa000421c8f81071e148c278915123b23bfc65786ab1ee63fda007c32b18b6000c0008b4d0a1e1a142688237195a003c658869506d20d12072c539091502ce07f86f51cad01ee2358395012200047468559019a146429081dd176a399a020c0b3174a32e40018c2b008201ea059c3fb197232cc7568ba5000630ac02081391d021b7c3b0843101660e0c5d040d3800630ac068c0fd01fe15aa059c44b0862039203dc433012501e665182f080e32e940008cb31d5a32e422e80518a82122a021c18501b2010c36a871108ba000424585230a62064c0bf8cba8087000c7178c2a804f45ac710836a800b11ac82084d907de33942904003800a148c0218bf500a205840ab8c8718b602140bc8003196601c465c80e103261c3c6ef916b174a0fc40138cb5080a30fc033838308960404074407180862fd40b480e68007010c5fa8169000a034c086804317ea0584643815718b605e40028523197203840c980030e1d010e002852300f232cc03d8ba50166321c0218cb901a23a7c03886d519761c4425a40438086316c0ac80e7800a034e5a6853a808702cc643807b174a0014291804301a502ce03d8079196600140a7819d18b616ac2a08ba501a201840418523197202cc65e85710176112c1f38cb48177060438087ad027e09a419b82fb068632c2059c181007203440498e9f084a10a436786d9196e1c043c191410986392c6518447197e183423d407b81e201e603c80d701a2061465c4079800a148c6a18c3f00f210041f88cb9196a112c05d40798a462e947568cb90a82321c3e280438cba1c3a013c4b900850016002807b1966009c03c8425086e2fd40228097830a024e74f80d11d5501e6002820d004f01ec659802700f2010c5d2803f196e024c5fa8e9f01a210b4755409380f20414013800d214d01e661f8cb700f632cc002840107d62e9465a84511c3e00141f58cb5096632ec002846107d632d4228807b196610045d2803f070a000403c86cf0eb60a04245407980f22e9203dc3f3000901ce23780cc80e3038401c8e9f0da21b5436e8711012e3d8c06984250221013e070807a80870414027804280a738ac5d240059972009c0008073190e03840028cb300a62e941f8804f080a32d465e800d0706206c84280b30216041462d8c35187e01c465d80ed03220d34260865f0f1a024c28d88b504ee)) (q (ReplayFast.packedGroup 6 0x3f447a485d6809b01340cd85130d561a94420825a809b066c02488410a26013471a829108d23fe41a1404d819218b47e881530d5644fc06440499082144c355804d009235dc0cf820f019901262a385130d5601847688fe70d4a0a1407b804880c301342a3806109123352026c0610a2601bc35580cb018206742a3847f05ca118c02640618a26210464a8061067e1202030c6ab1da20b946ea405584b6216a020c4bd008225ac1be8041097a20b41dd805512c20e7c8364055897a27fc020c07b00aa250c030807112be27bc1e0831f03aa014c32a81c31b3e209c32a84f500d6451c882894f0936010485183dd05c101ee02a807b00e2257a03dc055122e250c32389ef03aa014c3228ca480e3158c02a85e3125a23e41dd80551286018416890e10836253a030c4b912b2015602a84b91d2e17744aa405580c2015474b800d2316373c0294055897a01840e1865500aa199c69081c880ab070c3e985dd0caa01844ae85b3127e1e54038832109e601544a58d671b56345a038c3bb1eb901860068be100c207ec5f0807b00e2156425c85fd0cb6025c03f81cc812f196c2ac85fd039a07ac038864700f619843ec87ab0fa21cf43e98795012e0cb45cd8eb50d42102427c867d0d5a345c7f8807d1236249c32990fd121d025e03d80530cb615642fe81cd03d601c432386610fa21cf4847407f83d6014c32386610fb21eac3e8873d0fa61e5403f832d211d01fe5cd8eb5081213e42088d171fe2252c8a6892880f701c403085ad0b6a27bc4b1800d0bfa196c672882100a607ac1e883e51a421f4c3e887370e7a423c1968eb50d4213e433d848d0f1d01c603885df124901c6812918080c301c41e0864300c219843e88d230bbe3a942de807b0aa641a484e85e912563b3c020894c80f71a1c25c89251282029c49d900c80e3177432180610cc21f4469187d30f2a1a1c2ef8929127e41a484e85e912ba3b5405384092025018634385df0c8616cc2da89ef125225740538559129619941b98495127d014e0298061120d014e8bf8909084a014a030c5df12150156620849700d6055c443405386aa241a028c6850c520c3a027cecd1b1901367458391009318b420740438aa608d40e981e50296108401a40418c8e0f1c7b48d67207a11c42048d6a804f15442b983e50b75007e2488fba802b00542ee85e1001a25e42a189e3003e15dc32489f11a3e36a424887d30232010200fc5dd002a00344f185430bc225e400f81190152009c4f886491b51009e28483c2803f177400a800d0a8621cc2f089791e82063400f80c713a5007e2ee800d2076274200ac5dd064223e400a801f004e245200ac8f90bba0c840218915035e04644b188111b22070c3e987490029010e47c823b0bba0c840218a8f0c86202c2d485dd11820c8447c823b02c60c7427b80a910163e440ba4043894e258c08c85771b22252c3e9849100831e1c3ca82b10949009e77780a0803f06bc08c832111f217747778f41031a13dc165832b21a200541c4874b0e920a4c3ea875506ae199448f86411c65005627b832b01521554405400f8146098a002ca8503ae00145df89a0800b1784543400389d614ba000c003174a00040028cb707d60f9465c80431965000e1f880018276001465b8cb5070e114400a8c87000230fc0078003096632ec29a81a1003e022c2008405197232f40a184451ad232fa00fc0d117e9000e00f8005196e32d41c38451004e001465b8cb5187e007c020838708a20f640078003185603f40338015190e02240008b4d1f8604d48b78cbb18b632c404688b50b0232f410c8c97008e10343ba86bd0346069c6568f491e8e0d941ae83691176099a020c005196e0e1c2288fb4801f30fc65a8005196e000c6158ba50076003c020869a804f3ecc37c400f80922e9400f8c3f196a12cc65d8003185600ec0028cb7196a0e1c2288027197203740078074804f32d400a8c87000a32dc6a48027098610f4629807f17e901260018c2b174a00ec00f8c3f01fa001465b8cb508a200546438cb300aa32ec0248cb91a92130c6298e990ee901260028cb7008745ac22a86ce804f00546438535000206d200fc003185630fc07e8005196e32d42288015190e0004212801f1972009c65980551976118407240418ed61dbc37e86d9015a43e2013cc3f003e0fcc65c401f800a32dc00a8c870852109c5fa8cb302a2059c62d801f01ba043200fc181000630ac0028cb7196a11440338015190e02241fd8ba5007601d40b280bb0d9d005600a801f197214940028cb7008232d40218cb3004e0fc45d240418082010c6594041800a32dc1c38015003e32e429280e108a6109c23b877d0082376c4234043803e005465c852501c205fc1fd80530e1e064a00fc01502fe001465b800318560fcc6598049003e10041f58ba5196a036403a8ddf0755007e00f818480830054259810e803f02bc0018c2b07e632cc0248005196e005422980750d9e0fac65a8cc7002230fc1ff801f197a32bc40d80290b01007e000826f04d609c46588cad197e023c72c4015997600540028cb7003e32d41c3845100ce000c615800107e60fec1fc8cb9174a32f4070803b00ea206c02986cf0eca0f542c088b5196205f413a8cc5195900560028cb7003e32d4228806701120004659801508c210041ff8ba5197a) (ReplayFast.packedGroup 6 0x20c043801701ca0404085810918022fa4078903920a234a4184811520e103c608780170212020c0448087180204040788c1721de2ed2078c0890212020c00b80f1184e0394080810b021a308a078c01701060224084810117d2378c60b810f01ca05345ee810b184603c42598c1d0222020c044808716023002088c083011216741738bf6821f039408080170212042c04080cb0ffe1314041808901962fa40a68bdd18460d1c60b810f08da04ac60e410f8112020c6118c271e3a1a2447485e311710426085810101ca005c31c8083022e032c4f6846908ca0d1c092811f029a3d5c26d85d30c6e1964087881f1a32044408441178216040407280170c72045c5f18125025a195c17f903906120d02096c083010e02046f18bfd025a3b0c1e2412d810e020c5f1814d17b2300c29b8bff025712cc0784125802e042c080832b20a20c1c0418017010e301c085905118060404072810d17f9045e085810101ca005c04185d120a2049432c8345103e410468c811f0212053408b41258216040407285d120a218e4788811f1eae136c6ca411f821641440808017010a020c5f58bed17ce1a2444e832f111d045e087811181e2020c0868c2109662f7a087c083183230545ed84b3118e234427f88c4821b1a2407888db09f6235a085c0e50202005c08584670a31042e6a7863917d23d5c26b86370a32020c044846f08d615646138c1d103e3b2c2bf8bf7184a082c6074101802e0404040823b18760b5c5f1410181023b0c71140e5800613ac00b832b0102039417f8bbf0216104c24b82bd0792051c01a80e7052605dc08c812d021a040444585dd11090406080807110ca0f6c435410d911e040443c410b801a039400b832b0102022404180870836310426f88af180237bc0b9403386560994131803302ed03c644a88d10662220a072cdb9064100ce7af82dd03a1005e195863900661aa47d2801700661aa400680a901ca3af408580f10bc62292078c085011203c4775410b8bc62282078c0f10bc6219a078c79b0e9e3fd42f1887c81cb005c01986a9001a02140448db9110a234c4388ff50e9a3af43cc8eeb117d017e0788f1e806702a4019805f0216005c08680850112021c2ef810f1125005e1958017013a028c072410d8bbe229a072c0811e3e08ec31982c705060c4a02fc0850112236444d88f111aa132c27f90bc8067005c01984eb01ca017c478889b010a021c001888b1e521d3c3f687e5119d017e0548085010e000c02f810d022231a47888c7a822302140438475117221f4794874f0fda1f94451410d8152043423a88b9066221f2086c32b0c720214044808718fe31a412b85d11f4a31c4642860f18ea19c464140e599b643fa03fc00d10c9017e2ef8892806702a40724017821a1aa400b8033028e0274051807f0baa176c11c8cc500bd00ce08686a90152021404480870066039408885df112622e4087c87d021e2292088c0850112021c44d88f111162354087c7151e51039645385df11b100ce00b810d0d52028c0a2807f0469005e072810d0d523f6405184ef021e043435480e504b23fdc05480170066042e47885df117100ce04280331132221446988cb06623d92019c53704b2336c31c8033103e19642ac81e722ba0ed42ff86010d5219bc74381ff080d00ce3258085010e042c2f18501112637f443e4017815200cc0ab815f014602040a28117002e044444c85e31125044608888f10bba23a2088c1110227178c2ee88b28223021445f8f8311a5043e08686a901ca09647fb80a914d5039608686a901520204087804f01ca29aa027c09d014602a4001814504763f4c027803300fe09fa072c081021a043c3548fd919b6054405180a9010e044c08889eb01ca017c29b842301c2032c23485590b96207c0fc87a7153231342928cd0822700c42108d2881cb027405480e51cca107c24c8d40822305440af80a3065618e411c82570ba600d469581130c6e19a432c866b1b81043e3378ef8821b057c31c8d36820b4494082410b91961774467410997f230a42c48c1e820f21442f088de81f303e441a41058fe6178441240ff81fe20ac006880f020a12f4404410580a602240428eeb0f361d3c35886391fea1fec6f688050bbe2092080cf211fe903fe09980fd81fa23942ee88ec81fb23b407e8bbf0bbe22da07ec85d0bc223b207cc5e110ed03be85180ef1a2d03de2f1807d1b6103c6163805481df04f420482ee81db0cac275821b1ed6017a074c07d1335039e7078266806700cc072c561047203862eb8de50bb5036635682b31ab9035e58f868481a7286c8b08a9281a303e44b2895d0b6a259a067c5dd1489032600682f8817716b479b40b98c9235d43ea904b09da198a037c0b900de245205cc5dd122d02be3c98d82812700e4049400f8656003a056c0d71ec502ae0c09140814f095409540a18c5607da04bc0cb1f5901fe2ac815a803f1e1c3ca801e80e327dc03f831b177e01c203fc5dd13e901c60388976804f19d4013407b87422ef2038c5e113ed01be2a9865520da076c1de82d880c3411432a404d95ca0cc452a4049897e01840268547108201241478480809301342a383ff001a012417c8061009a151c0378841005201c44a980cc80e31814030406f8a26139422e84631051018628980490b8a1aac06486a50c5a)))) (q (q (ReplayFast.packedGroup 6 0x4562e0801712f1000e00186c08227000c6df411180061532087c0031c3104360018e7e8217000c687410980063772083c0031ef504160018f748203000c6e440ff8006389207ec0030d7503e600186f081e3000c37440ef800636ca060c46f1cb902f619584f1009246a480c80850c4a1a7c2eb851509c1029e77e8d80811339b452b407f80fe253a043c0391f51020e4da85e5157901fe041838b00fd021605f80c1193d020e2f088fa80f3073c2e4855319ba0b5479b8078810317844d9407f8bba252a03bc077049a09445ae40779676092459e40718e420b7473b40458d622234038807f055a01146e58260808b2fbc3158875055a1ac4779813b00fe01145f8878d0c7207fc20084bf07e200046048d55229613ac0aa871f0a362a64223807719ae401c677407f8d62020a022c07100fe2fc4358834d07f633b477982ad0106304c0228080810718e445d408199b209146098081156e06e40ff8260810300041368dc480ff1ac4446407197e21ac419182ad14622abc0f9822a80d711840664029867a1a940148e0880c30cf419286ad0219010e4ff896107ae2efc10240178bc2242a001c0030fa6005a001c003002f347c00b4003801a000c03580f8800701fc03580430fa2348c3ca8061069a005c006808100e2000c43580ef10d9020618e823b00c2005c05e886b121621e43238335021501fe006806b0e9201840428dc310c501ae03f806b0596010c3a480810386020c08483c71f5d020e03587491fea1774445407f80d61d247fa82cb10fa179c41c85e307160422035c06b0106021c32a807f0bca178c41f40878386020639b904a80ff21442f388ac80d7010c1dd80430e6e021c0e182d3023233a4166861f010213cc04184ad00d6126c7b0807e80b3105402c85d480ff1e54042808900fe1794266884a810f0ae404180430e6e0b3c08c8d59002e01f4083408380c21f6c3ac8737010208ec04181630c3a01840e182d3059a046415b8ef7065a0d4c0c68f40810701841a6800300c2010c3ed87590e6e020c0e181310c6a0adc31982cf05ea3c02041c7371f3a1e54166861f022601fe0428089099a234a021c04300fe020c4508087177e22fa043c0830086029c4504083808601fc0418089010a1e54775874900c20d3404388a5000621f47fa800d10cd021e04480850f2a3bac04388d3014f01f400b40878e92005c2bb800d00fa0422041c07f0e922efc006856310ce3fd4078407f80fe195404380830bc222cc0e781e1011202143ca8eeb0aa6020446a841b093a403c47f408790861784461407f820e01fc08385e5010720fc07f8089010a1e54775884b0e923fd405388388087178c02180830caa179c42840838e6e070c2f3800d0201010e04480850f2a03f477587490106070c021408380c20d3432a88d3000600340844043884a1cdc006904b0f2a1d240308081010e21c40418d1b0086218a07ec749117e179c421800d10d23fd47ce888080ff17944214061802e01843328649002d018603f80fd00c20412084cffd10e1041600b802311bd018600687d30e6e018443b4083810a022404140fd8fa61d2403f8017004603f4084800d021e3e743a48085010e04141828862821f1ab40068323010221c47fa8885067a04361cc823b1e46057c02841098fa603f400b80230fa2348c3a48081021223a43248de7110a08ec085832d065202a42ef88ac82171a347b885e922ba207a084c0fd001a04245df85df10cd04263e981058e6e018207ec0170046178442886550fa61e5439b80850112070c07e884b1dd6210c2ef883f020a1ab435988610996213a082c4f31e4a0406825883481fb03f42ef883e81fb154c16f82310516029c7b6408390d23bac436407f80fe226c04185e11079020e16580fd113202140438f9d10f6020c32a40fd802e192444d8085011216d433187d30e921e5407e8003112e133424a889481ff003441a40fd90ca3fd443d40f190fa3e7445640838386361200bc0fd01fe04140418101002e03c408586a902da0422080c10b01e2203c087801701e2042c4078101066a0432087c0850112236c26788c6821b021404484cb1bea445a084c7f3021a1574084410d810a203c40a88091f0620c2085c083002e029c084883f0bbe2162084c5e10bce22ca041c08301e3005c08440838106005c3fd8331010a021c18187490eaa03c41a840838106005c080c8610bc223c2078c7f310020a6c41240e5886e3cba041c081010627b4072903920a20e4c71a40e581ca020c00b86a90c7203c40808d7f010e02146318be30b9a22ec3f78c4f18be0d3c084c83d0bc2226a080c083002e0394078869d010e021463685d7010a021c2ac881f208231942c4857f18b2294c1058c6081e327b432b86390ba235fc89884d50a3103960418411207240141a140838d52005c31c808301ca03c400b80850112021c6338289037e0224042808718ce005c0788d6d037a34bc62e85fd18e6207c35486570c72021404483490cea31f42c18c8081e3005c04186a9001a18e40428089010e35fc0788c6718f23f7c2e781b311761fbc62b8c5118de0d3c41e8865038e22642e3902681e3005c04186a90c7203960ae815f0d09020e32b86390112020c0438c0117d2039481c8d7f09ae173c5d740e5810602240438c011e922fa200bc6390112) (q (ReplayFast.packedGroup 6 0x399411b8c3d05820f146b2880b00b63f9203cc0491e7201e411b8bc080f301fc238808500920ad4324800d00521ea427d81150252048c0398301094d01ce03989a50bca2a2a039c5dd1e1501a62f185df151501760678a4680930034024832b00d2017435584f11a6e00a4291865f019204ec5be8b2700e62ccc1fc8b73080a2bc401f853e80e71aac2788d370c4a066c12d8efb0179017635584f10052017477f865f01a101a627890d080930124034406d8e921cf43ac80a080930124036807300fa020404180790c9201ec7d7408381020034485802901d2288c4e08a4b012e373a040c029001a242c2d68f090102049c07489c1014e292a040c04900f20bca03ec029001a242c08b8a1900fa269419780b90e961d5c12540738c9200a4006806d0102045c03e85e1130625cc19780b90eae0d4430a8072810300542ef85e10aa602042d68f3711e9020600a85530c761924006806d0092001433087d30f0e3f241d08faf05aa0d7c16482c321220382036c06d11f101f60e0807d158101b631d90dc80d3012403f402b8102020a002c005005601a4006838b0a8501a6002800d00560c9a030c9d31af62742015c0050056195c006895b0cae00345df82e280570014006806d002a242a002c06900da188c00280690d5634e4311800500d2018401486ab00fa00ac4d78a3f1bda2874053cdf3012f093c6bd402b80c200ac311800500d21904355807d012e34843ed87590fa21cf43e987491be604946f68129014335ec283827321f9025e01489930bc2292a034c0050d56188c01680a1133500ae32b802b152a01a42f089a6805701a401582da80e7005c33187db0eb21f4c3a4856300e626942838a1880e7198c3e8873d0fa61cdc2f089731306360c6bd90fd008e09ca015c02b0c5602ec00680690c8a005e6e7801712e501a61c5802b80d2195c32d802b12ce00140248a8314fe00344f38a8d0a963e3c39a904e80d300143558623005900ae01580050d56188c560802d89e234da015c02900fa00344f181170c8219946f987d30fb61d243ac802d142e00ac0e0402d865e141c0c789a2800b196c3208061005203dc0348005022e19943e987d10fb21cdc3ca873d0f5601cc04b8a8914fa360c8258047014e00b454084fb215a38147c784950f1e02cc2c390fc814f018403480f7012e2a2c07b85df14b9025e030809700e7018403486410cca1f4c3ca800501ee196c00689df13c6279448585b30bbe275401689e11a2e359c204847109ee149a034c06101ee00340348073016a144403080f7016a01cc03485df0052190432d86650fa21cf43e9873714de22a45308a35024a360c2478d612096046c06c8a650a56284c6bd80a7144d03660888f8e816b018403980690142177c006862b13ae35842f083a1201625c2050c061012f19540e186411bd501ce03080f7012e01cc0508eef0ca902862478aa8812f0034485407380c203dc03480730142025c03086410cca1f4439e87d30e6e129c08e80f700d201cc32d8aa9157a2b4c295904b144635ec08f80a78ace43f204bc0610c8219943e9862b012d028642680290f0e12941d08a4b0052190432a8f69148e070c652852b141901ce320862b001a1244039890b0cca025c3e940738922190433287d30f0e1e542528ac9155229c42158d1680d3018407b864100d201cc248806d0cca1f4c3ec87870f2a1eac25283a11592131c5544073805a18ac006807312162a7442680978e6e1e1c2529023209501ce0168abc80d301840368014805718ac317802a80c3195c021402d8c5618b476786971e3100ae77b86991df5002e7ff82ab001500a6014838b0052154c848802b005218ec03086ad001a1954016855305aa200c16481b705863a22016c02900561ab419e8f2d20de1a8405a8311033201ca015c029005600b40188596805701a401480970caa01840508e890052025c32a80610d5a3db40d98fdf067e00aa050c6ad06320cf48434069833a01a204bc4170051021603c865480db18ac848406980da00a420b8655064a18ac03086ad05aa01a474481a920521a64109901680db00a4356863b064a1a143178d5f02aa0c42015c0a10d4900a6014865f0d5a39f42604029864a018435682fd033a00ac0148c950a2a37547048e7506f500a6015819d05fa018435685310052021403686a3012e38c2036c6ad09e20c9480c402b9336067403086ad00da029c35285150055029e17e833f067a121c1ac8c95013e3dda036c6ad033a0c9403682fd090e325428a869d01b20332036c28507650186275832500da145c03080a70d5a3e3480c825b1b421a82053c06d014e04ac4cd402b864a07bc1bc802b1c7d030620881710232360c29e406180da1ab40cc800d056607bc34e84eb064a01840248e7d229218942ea85d70822324485a8d6c814f13ac192851700921ab4053841b0d0a18140608947019a357404f841c80db1ab4036812b026204cc4cd819910660c946ea809d01ce03b2099c13110661ab46d0825b0d4904c620f8435174d04b66f9854280c3018418c812b0d5a04b4053899a825b0cf418b86ad0c0638fc6ae825a80c30cf418b806082573a5c02481ac824b04740d7411f8ca23d52085d02f2002116c19a82b90eb21cec365835106a6412c6b180df02fe042a08bc4fd0aa617241c58f3705b5) (ReplayFast.packedGroup 6 0x120426040118afa188c314867900221a7c1468ec91a323f7200fc01f07fe2bf2034cafd00bb082c578401f80ba15f402386250c4601a41f583f307fe169c5c4905b17062dc4147838301b6386c36786d70eca1cc41ea912f08ae2e445cb80911192007c59b4069800e0ffc5a3405d800e01741ff8afd168e00f45c08541166e0fac034405d8cf2188c02e86a3000e020479c833b07fe011c57e8b71168e2e045cb8b9901b600f4137818b08b6043a040c6250cf2188c02e86a308fa2d4c66d8425000e011c1ff8afd16e22d1c58981ab013101ee5738727161101e65798af515d20094575406b808e089a02ec6251f72118427c8007008e017402483ff17062bf45b88b471702036c137806b01ea14e4245842500ea1b3c3688ddf0eca1d6c36e80991626336c5c883eb17120eac35f912f18a6061c0c186510f2101ae02383ff16e22bf40038b4701b601740248b3700ea1b5c3988227003f011c5b88b81069e09bc3d2801f16c22c4c14380eb00d501a60be804716e209bc06d8b8900ea043c36b845908a21cc45cc8b910f4a17445b0404980922bcc0258ae880bb0f8c1fa8007008e2bf45b88b4717022e2406d803d00ba232429c8f3900ea109421e86d116261b7404c405d95fa00f40238b7104de2cdc0be805d08a22e446fd8dd91625017657e804716e2036c087400787e6001a008ca4322e9001e02e800707d616b403d8060800f0fac02e80470cfe1a0433c806900f22dc45c18b89007e0e0c008855f000e2ca40fe80810da23b5a040c04716e2036c5c486250c46169c5ac8e91173202045b08e531f79020623186390c7a2c0403ec005008500460238b7101b618ec31e81fd00e22d6439082451dae03ec3688fbd0dba2d8404a82591625001e5c4807b000e07f45ac4007808e2dc406d90f30d9e00445cb800705ce2e647428b8080f71894311909880f3085c02e406980ba085c57e405d80ba0fcc5b9405d80ba011c5b18af116fe01a45be8ed90d9e1d948d683eb16e901a6578805d040200041f6804716c6036c5bf8e9116e90176023805d07fe08aa02ec463051e0174045805f81d6033202ec28f036208041f5804700ba17445b18af116fa2c345af824904d618544fc405d83f215f40238b6315e22dd45bb803f0041012601f803d1681011e023806901e6017c10f805d043a081c1098af100022cfc02481a080db00540214049807a0fbc1ff83f90a6a01245ba8b7916e62dec25980dd07062c9c729810c80bb18e431e805c80d3017c2d68639043a081c10f821300022bc459f803d00862bc459982930cfe1a0433c864900f2035c036806880f32ccc149867f0d0204640b88ec900d32c9c7df82e70d8d017e034805e80e70d34064406d8cfe1a0431e863f055101a631d8e69055a23e202fcb7d00be018631d863901a1017e31d86231cf63b0c47c405d833a130202ac63b0c721a4c07b834a80930ffc1fc83ef16ea2de43778b72808f18947dc402b8b26182c68640298656132200fc0d504a20a72002c01f06aa001400b88f8803f007c002899b002f08ec18f802904ca388c15781d9002e0bbc048805e802f08ec18f802904ca076471182af011a005a014c08b013a028c02f8017828a0152002c0690656192400b804909d60ec402380f70052003401580050cca1f4c39b805d00c201b409681c304ca027412d406d9f2e1a9c1bf8eaf001d01862e8823706861a9a02ec4eb076200a4006906b0c621c742ea85db04b608bc0308df300e6360a024c047009203dc006802b002e13ac27c86490cca1f4c3ec87370f5629ac294818d00d20cac060806d0d22005c275816f009203dc00b84eb0056011c014800d0c9219943e987370fb21eac27c8a6b0a52063402e822f00c2360c08c91b500d101b6002804901ee005c275802b008e00a400686490cca1f4c39b87d90f5613e45358529031a01741c980bf00da1a84117867d00c203046f98d83037e01ce0e1811909a501760158049002e011c535851709d601740368e4704b50176047805d019901b6024800d01ee00ac00b86490cca1f643d587d30e6e13e402384eb0a5206344cd832b01821762034c02b008e266a02ec2371335011e00b80050836142402e804700d217542ec86310c66189404780a5096d01a628b8605019a3314046890c808f106c023405d883613ac1d88bcb04b6011e04f84851f6d00ae00b8837003e14242cb401f871619540e1800d1be60c9a00bc0170716005c07b80290056045c00f884c8057213400b8029001a00ac3ab87d51a3d00ae07b80470055007e525805d003e0a9a023c7490e6e0cac0238e5b003e27c2023c12d0386186c37d402b8e6e03dc08b89e300d2396c52e40178cbe00a407b800d002e00ac2d68f090c92034c4fd812700fe19940578df30fa61f443ed8123023a01b2015c00d005203dc08a812902461ebc33382bb0fa61f443ed90210e921cf43ac80470c92028200bc5530c7600340158005002e16b41798f691eda443c79b8e88802f003433387d30f0e17247528ef90742070c0398fc9002d01ce00681c31b9e156c485402b800a0034302807900f600ac03981a880570034302807900f600140158073847a0b0a015c0f7001a181403c807b22b2175c2a4802b0cbe01cc06989fb09223672039c6490cc6045409487d122561244039407b8196))) (q (q (ReplayFast.packedGroup 6 0x1b5c36c87310f060a8c7a587d7016e2d6c5ab847b116a1a7429190a4804318ec31e863f006e00ec01f8039007a2c6c5a88b07167204bc0ab80711dc6301200fc047000e00748c2800b0012007c010834d06c201441228049169e09bc151872f1bbe3a7c03a803b0045012631d863f04da0a8c3978ddf1c363a7c03a803b00922c64590833305ce04dc58a4051808e4614152872f1bbe3a7c03a803b0046012459082e702762c52024cd4302c22c0c1738b0e80472c1c0b08b1a804339a400fc047003a002c0048223000219fc31d86810cf2007c06b803b12de3ea200fc63b0c7a18fc02b812f0666058412280871619007600f800b00122bac1368065000e2be4071863d232200144b68021089a0074693818b01fe179c077401d95e20074004863b0c4a188c31c85e9039a008a010c63d003e18e48c8800512da2bc400e80090c760084366802381a22bf41f7821700f1008631e801f2322001400480470c761894311863f0b86168c11585e90d9a004c56d401f8016001c30b8af8803b001c57c800b003a18640108afc803b002c00e805b003e2b9c011800915d609b40038af901c618ec31e829f0e5a1b7402481cb00a210942148c0519d62bda028c681008e007c0038af90016038c00e8ae700b6008c0048aeb04da0a7c39686dd0e661e0c024826310a636dc2248aff0ba22bda024c63f0c7618f477884250135008e31d8245049207a4576401f803a45f400f800715f237ec57b8449003a002c0048aeb04da038c31d863d0c32214c14f84250e5e3b7c6ed838d15ea160c8974021a2f6007200fcdfb003a016c31d863f048a09f200ec009008e4322005c007008e2db4577918500161b4436e86cf00122d2c00e8119003e2cf4113803d008e18f431f83f907de2d9c5b48e8107062c2c08380fb214d007e31c80430c7e014c0e1836e803b001c0238b6d15de00245a59185003a011c585800b0da21b746ef867f0c761a0431e81750f8e3ab404980ad048a2d9c2128b6b071e1bb47a28edf16de01dc22681051e8e2d9200ec047000e2db45778009169646140238b1d00161b5438886cf0e021bdc09d8b2505ce2d9400e81350f862cac0a88b30803b011c31e8639008600145b186470982148c3e28b311c1a05441b0853512462cac5b785050155002e023863b0c7a18fc8b58b671c363a7c03a8b3d161600ec58e8b6300e240d40548e948013002400582450c7618e400889c28017002468c801f0416011c0048681003a097c0108b7116c2002c3938b46804318ec31c80111391007e00e80470016002468c8b63167e1c9c5af401d8012189468c8f330bad002e00581fd15e1002e004805d15fa004431c863b008e2bbc0038af90c322b6431f868115d202148674009801201a42e18047000e007c00580090afa1a045c98023173216745c4840716fa07f400e401f80160024003801f004216442ce8b931732008e0118b4703fa2df2011c03d0c2209c41298fa68043001c00f81f5001600242be863b0c7e170c5c4905b080e3acc5a3803d1dae1b3c3b2912f172217443938b60803f0024034401d84ce2d1c6fd803d1dae2e4471c8e288017002402385c316e100260058047001207f45b1400b8016011c0048aef000e2db42d6857d167a478c36b822d0f6e0122005c0470012001c3098b6c801315f4003801d0012183c30c8b950b3a001c2d68b85080e011c8c28021007a386c76d86d1171a1b746fd8e4d1621002600e857d000e002c138801f03fa012402391850afa1ecc3dc87650db201d470d800900422d243e0859d1685007e00582710afa00740038b7900a22dfc3d987b90b3a1d9436c8b7523be00243e0400b8afa007400381f50c7e242c02391850b5a18ec00f8021004608b402887b50f721cbc36c829f23be3a7c122803b001501462be85b701ee16e2011c047230a18e401180498b7216dc31f801280471ed43978073054500865a281fd16f1007e01e8ed71f4e1b5c0e38a0a803b18fc0038af90c32242c071857d03d618ec31e801d000a192400f85b715b61ed4332872f0fa21f6c691873d0216423c13782a2803f008c7348af0803b001c57c8619008e18ec34086390c7e16e456c87b30eca2bc40fe8ae90042433c1f2826715ea37ec8978af68023189431e80050162398a003c0111036001c0238681003e020c231828f003a017c133402195d215b4579401d87d6007c0408083003a15f400383f3009200442d686250c4618a431380511f2620847a9802100aa007c041828f0022206c2404021808e2bec5c38b6f00422e3a028c01f01060a3c23185e90022206c003806b00a2017c03d4051802219fc31d86810cf2022c0478d27011a0cb4028408f938a16d44e6408d8c76349c4bf802306722622045c63903d618a4340863f139e25f415c8ab3065a0c3c4c6407b808e01dc5858b05048e2c2200ec28f0022001c023863b0c4a1a0431c863d0676001468c81f904be176c00e89c901ca01dc585807b1609021668c825e810700441f5801f0b5a188c31285a11cc5020629886390c7a1302035c6390c7a18ec00289c2803f00442d6800700d500461ff8afd000e0fcc024804716e23b5c3678765003e18e431e80110a621302008c3eb07fe2e241f98b83070619fc34086790c7218f45cb845707aa0f4c2598b291a86157c008829122be) (ReplayFast.packedGroup 6 0x4006805307be00aa003c38b0001000e00080210061000600080330082000c19084f700020034029800511f20cac05490d10bba258c014806f047601b40b18026800700f447c4001800a0034029896d0082257c0188937066a000c08c832109ee23e41958f41015214740c6800102ea01bc1a9896500f60ebc3a94003866a360c39a87371a461cf43aa902f20023c9c1a883530006116c1388189000d0016002804506aa23e2002c3210716080a001c043000a00742f586870bd2003c00282b90c96002439f87e705da00b400184af0d1d000e002800300121f9c32582b9005a152c8b98735059a15bc6f88621006e006c01740098006001432582b90a9600d2002c01100ca0074001854b057217c42f585f30c960cd40028f27004600243aa87c9095e004a008c01d00060ae42f885eb0be600946b1856500210096001854b0572192c01282eb0e7e00d63e48041006e123c0164025803a17ac34385e9001f0cb40128f05001d00762f28003800617ac0184003803a0ae4325803b0b0a07b401c8f27006a35d43dd904b1b06071401f8fab095e062408190f900061be42498dbb024100fe00e803b006a35d483140358c9617cc2f8801d0b0a00e4793833505721d5c3f4835306a240040bf829904a60b3401a873480730cd401c403b866a0ae46b180398e7e1d0439b875720ad00d63628103095e0402004c35300120d4200ec5eb0039008e5fd80091f5500764af838b1201004e2f58942801305ec00440058d961d043f687570d1e0d4c00283508023152c15c83350c96004c17583e102fe1d0c3a087b10eae162c1a8806700110006000801109ee0c82008c011004600ec47c800180020042005c00b2162326c2c98d0d02fe018c00e401786aa177c49840118022005c7528011006a0ef40ed8202803f007c03c803e806b00446f4801720be077c2bd4011802200e400c800d00a6011c2ee8035127d011e00680530062250c0238958806b00d402389548073006401c40478a020ae419a90b11f56100c1f040398072460a019c5dd0069003e0078088804f003c0194001804e0002022c2ff000100f6892800080731e34000402d801e00b201bc00f022d00d6007891e8063003c490402f801e2472012c00f1329008e33980008043003c00085e11b7223ca00dc4bb0001004625f8000801f000417b800f0406004400040198b96000200bc5c70001003e40b80018082000400740158812407403f4001800200341aa805b00d6031a000c35500b60054000804700fa012a00ac07100be17741aa801480270ae43278a4c801f01741c5805e80030004009801680030064007800100c20314010802f003600c403a40218aa60c7c27380230b7e10641db80208047154c7b08579079600d41628077048241ea010c05916a50006000802100aa0d5402d40218002177c0284019863e00dc00bc0410981003e02d8001802e008c01c8021028a009402280010032435470a800e804b008c25c8ef70046008403d813d0072006401287970fd200f478284090bd23bac024902f022d00966ba8023057e01a415b80210072410c00c804f0b35008601184b9004600e400c84f1063e00940548ee3001a0082012cf9d00b9008e7ce802300b9003e007885a804708ec05484f700460f1435a802500e5011e3438047009a003402b818f121501fe20d807e80f7052403f4079893e01fa014c4f7005101de0dc81ba80db0c7c0364075863e3912001c063000501ce796832880d301a448580718bba0e2c00a406d858e08fa00ac01512c1013600a804c80d700544734069802a0b8a030c01504f1017e00a80c280bb0054406405b802a270a02bc01514a9015600a899e80a300544e5404b802a2b92024c015152d011e00a8a2c808b0c2c7884015808201141c580f7002a257a00ec0df04e20072022c8f90caa070c6f98043801a014a01fc4dd00fd008601081750a8a163c81a83bf058a3c7a01ec2d7046900b6016838b132100b651f85dd14810006000802c8077000469b40398002439201bc00123510096000835a804700046f6402180023c1a00fc4e900fd007622d8112802700046b740118b960112005c2b9066a1ce2004c0df01dd001e06f85f70ea21e8407c810900ca0ba2002c0df02fe03ba000c009000e000410a80048003000400383f120b618ec31c80d116f9001600383f107f6000400580051731002e000800707e2416c0304005800e2e245c18b47041200945ac4001800218e402140018002002c31e80050c7618fc0098962801700042f486cd1a4e002c0c58007042a011c110820916e22d1c5ac83fb08020fc41378065034a2e0c5c98b890096038c226838301e203f417380fb026e2ca2005c001000e0fec003863b0c4a188c31c840107e220bc06840018c7218f400084c0801310140034001800e00042028b7c8003011c5b1800916f2038c29180070c7618e430c83f107f62dd45b9844b0b2a11ec000877d03fe376c59f850d0ada15f40088ad880131004003c0070c7618e431e806c800f011c0048007044608ac0e185ad0c7e18e44858dcf0085001e00f863f008e001c00e91850016002431d863d004209b4734834d05461cbc6ef8e1b00ea00ec01f8e1d165a2c5c59a903500e205cc76f4021808e46145aa8e69165e011c3408679069a0dec8c6802100ea)) (q (ReplayFast.packedGroup 1 0x2a003c041000e003c4ac8827126e00144b680030002003402983351df2070c85884f904063a941d084e70962005400f400f80020014004c0170006) (ReplayFast.packedGroup 0 0x3200140008009000e00144b68523001a014c001800107be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25654 : (runProg 6 (evenMask 217) (s25654,get4 s25654 0) p25654).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h27 h28 h30 h46 h54 h64 h76 h78 h79 h84 h91 h100 h107 h108 h117 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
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
  have good : Claims4 f s25654 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3999 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1000 84),(R Z5409 u120 120),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z6976,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,(R u117 Z2864 117)⟩,⟨⟨Z194,Z4383,Z194,Z194⟩,⟨(R u71 Z1161 71),Z5762,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u100 Z2061 100),Z7386,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4781 u12 12) u76 76) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6030,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2407,Z7788,Z2407,Z2407⟩,Z3441⟩,⟨⟨(R u7 Z716 7),Z5224,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1659,Z6594,Z1659,Z1659⟩,Z2620,Z3694⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4032 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1016 84),Z5572,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u117 Z1914 117),Z7021,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z289,Z4515,Z289,Z289⟩,⟨Z1206,(R Z5796 u107 107),Z1206,Z1206⟩,⟨(R Z2131 u107 107),Z7510,(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R Z3259 u125 125)⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R (R (R Z4835 u12 12) u76 76) u120 120),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨(R u126 Z1539 126),Z6134,(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R (R Z2453 u79 79) u107 107),Z3506⟩,⟨⟨(R (R Z809 u76 76) u79 79),Z5270,(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨Z1712,(R Z6754 u28 28),Z1712,Z1712⟩,Z2660,Z3756⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4212,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u117 Z1067 117),(R (R Z5622 u107 107) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1974 u118 118),Z7227,(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3018⟩,⟨⟨(R u71 Z322 71),Z4568,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1270 121),Z5831,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),Z7602,(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,Z3323⟩,⟨⟨(R Z621 u14 14),(R (R (R Z4871 u12 12) u76 76) u107 107),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1594,Z6370,Z1594,Z1594⟩,(R u108 Z2498 108),Z3575⟩,⟨⟨Z859,(R Z5300 u120 120),Z859,Z859⟩,⟨(R u100 Z1752 100),Z6888,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u84 Z2701 84),Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4251,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1125 u118 118),(R Z5719 u107 107),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2012 71),(R Z7333 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨(R u7 Z343 7),(R Z4684 u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1337,(R Z5867 u120 120),Z1337,Z1337⟩,⟨(R Z2345 u125 125),(R Z7735 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3376⟩,⟨⟨(R u78 Z689 78),(R (R Z4892 u12 12) u76 76),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1638,Z6486,Z1638,Z1638⟩,(R u121 (R u117 Z2551 117) 121),Z3635⟩,⟨⟨(R u84 Z906 84),Z5374,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1817 u107 107),Z6918,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u62 (R u54 Z2787 54) 62),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4011 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1004 84),Z5515,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1871,(R Z6982 u28 28),Z1871,Z1871⟩,(R Z2876 u120 120)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4409 u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1169 71),Z5774,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u100 Z2074 100),Z7418,(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z3231⟩,⟨⟨(R u65 Z421 65),(R (R Z4793 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1485,Z6054,Z1485,Z1485⟩,⟨Z2420,Z7795,Z2420,Z2420⟩,Z3449⟩,⟨⟨(R u7 Z723 7),Z5229,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1675 1),Z6646,(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2632,Z3710⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4042 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1020 84),(R Z5578 u120 120),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1928,Z7035,Z1928,Z1928⟩,(R u121 Z2953 121)⟩,⟨⟨(R u78 Z293 78),Z4529,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1210,(R (R Z5804 u107 107) u120 120),Z1210,Z1210⟩,⟨(R u108 Z2166 108),Z7536,(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u126 Z3291 126)⟩,⟨⟨(R u78 Z483 78),(R (R Z4853 u12 12) u76 76),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z6226,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3524⟩,⟨⟨(R u1 Z821 1),Z5276,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1735 u36 36),(R Z6839 u28 28),(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2664,Z3760⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4220 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1079,Z5638,Z1079,Z1079⟩,⟨(R u7 Z1981 7),(R Z7255 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 (R u27 Z3022 27) 57)⟩,⟨⟨(R u71 Z329 71),(R Z4598 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1282 u91 91),(R Z5840 u120 120),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7634,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3337⟩,⟨⟨(R u78 Z635 78),(R (R Z4876 u12 12) u76 76),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R Z1604 u79 79) u91 91),Z6398,(R (R Z1604 u79 79) u91 91),(R (R Z1604 u79 79) u91 91)⟩,Z2507,Z3591⟩,⟨⟨(R Z887 u20 20),Z5305,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1756,Z6892,Z1756,Z1756⟩,(R u100 (R u84 Z2708 84) 100),Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4275,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1129,Z5731,Z1129,Z1129⟩,⟨(R u71 Z2019 71),Z7338,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3102⟩,⟨⟨(R u71 Z363 71),Z4691,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R u27 Z1362 27) u28 28),Z5974,(R (R u27 Z1362 27) u28 28),(R (R u27 Z1362 27) u28 28)⟩,⟨(R u126 Z2382 126),(R Z7740 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3384⟩,⟨⟨(R u78 Z695 78),(R (R Z4897 u12 12) u76 76),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1642,Z6506,Z1642,Z1642⟩,(R u54 Z2572 54),Z3645⟩,⟨⟨Z915,(R Z5382 u107 107),Z915,Z915⟩,⟨(R u100 Z1848 100),Z6926,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2825,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4020 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1008 84),Z5534,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1897 u53 53),(R Z6996 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,Z2888⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4425,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5780 u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2089 57),Z7472,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3245⟩,⟨⟨(R u65 Z428 65),(R (R Z4816 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1496 u125 125),Z6082,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2429,Z7846,Z2429,Z2429⟩,Z3472⟩,⟨⟨(R (R Z779 u12 12) u14 14),(R Z5238 u107 107),(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨(R u65 Z1694 65),Z6666,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2649,Z3719⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4047 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1044,Z5586,Z1044,Z1044⟩,⟨Z1937,Z7140,Z1937,Z1937⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z306 7),(R Z4542 u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1222,(R (R Z5815 u107 107) u120 120),Z1222,Z1222⟩,⟨Z2204,(R Z7588 u28 28),Z2204,Z2204⟩,(R u126 Z3303 126)⟩,⟨⟨(R u27 Z509 27),(R (R Z4858 u12 12) u76 76),(R u27 Z509 27),(R u27 Z509 27)⟩,⟨Z1557,Z6306,Z1557,Z1557⟩,(R u108 Z2485 108),Z3550⟩,⟨⟨(R u65 Z840 65),Z5285,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1740 100),Z6849,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2668,Z3789⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4231,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1088,(R Z5644 u120 120),Z1088,Z1088⟩,⟨(R u7 Z1990 7),Z7301,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z335 7),(R Z4619 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5852,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2323,Z7680,Z2323,Z2323⟩,Z3352⟩,⟨⟨(R u78 Z680 78),(R (R Z4881 u12 12) u76 76),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6418,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u121 Z2535 121),Z3613⟩,⟨⟨Z895,Z5334,Z895,Z895⟩,⟨Z1765,Z6896,Z1765,Z1765⟩,(R u117 Z2761 117),Z3858⟩⟩,⟨⟨⟨Z141,Z4291,Z141,Z141⟩,⟨(R u7 Z1139 7),(R Z5740 u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2030,Z7348,Z2030,Z2030⟩,Z3115⟩,⟨⟨(R u71 Z367 71),(R Z4727 u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1431 84),(R Z5990 u28 28),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z7752 u28 28),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3390⟩,⟨⟨(R u78 Z701 78),Z5197,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1651,Z6526,Z1651,Z1651⟩,Z2602,Z3661⟩,⟨⟨(R Z940 u20 20),Z5391,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6950,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,Z2842,(R (R Z3982 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4026 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1012 84),(R Z5548 u120 120),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u117 Z1903 117),Z7006,(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2897⟩,⟨⟨Z270,Z4447,Z270,Z270⟩,⟨Z1196,(R Z5790 u107 107),Z1196,Z1196⟩,⟨(R u121 Z2117 121),Z7501,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3255⟩,⟨⟨Z440,(R (R Z4825 u12 12) u76 76),Z440,Z440⟩,⟨(R u126 Z1530 126),Z6114,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R (R Z2449 u79 79) u107 107),Z3498⟩,⟨⟨(R u78 Z798 78),Z5258,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u65 Z1701 65),Z6710,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2656,Z3739⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4199,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u117 Z1056 117),Z5611,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1957,(R Z7178 u28 28),Z1957,Z1957⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u7 Z317 7),Z4551,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5820 u120 120),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u108 (R u100 Z2279 100) 108),(R Z7592 u28 28),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,Z3318⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R (R Z4867 u12 12) u76 76),(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨(R u27 Z1566 27),Z6350,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2489,Z3566⟩,⟨⟨(R u65 Z849 65),Z5292,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1746,Z6884,Z1746,Z1746⟩,(R (R Z2691 u20 20) u36 36),Z3800⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4243 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1108,Z5652,Z1108,Z1108⟩,⟨(R u7 Z1996 7),Z7320,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z339 7),(R Z4663 u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1322,(R Z5860 u120 120),Z1322,Z1322⟩,⟨Z2336,(R Z7695 u28 28),Z2336,Z2336⟩,Z3359⟩,⟨⟨(R u78 Z684 78),(R (R (R Z4886 u12 12) u76 76) u120 120),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1633,Z6442,Z1633,Z1633⟩,(R u121 (R u117 Z2544 117) 121),Z3619⟩,⟨⟨(R u84 Z902 84),Z5366,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1791,Z6905,Z1791,Z1791⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),Z3863⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z4311,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R u7 Z1146 7),(R Z5750 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2053 u36 36),Z7364,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u126 Z3200 126)⟩,⟨⟨Z386,(R (R (R Z4775 u12 12) u76 76) u107 107),Z386,Z386⟩,⟨(R (R Z1443 u76 76) u91 91),Z6010,(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨Z2401,Z7773,Z2401,Z2401⟩,Z3424⟩,⟨⟨(R u7 Z707 7),Z5202,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1655,(R Z6550 u28 28),Z1655,Z1655⟩,(R Z2611 u118 118),Z3689⟩,⟨⟨(R Z969 u91 91),Z5402,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z6968,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,(R Z2849 u53 53),(R (R Z3994 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4006 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1001 84),(R Z5415 u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u100 Z1863 100),Z6979,(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R u117 Z2865 117)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4387 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1163 71),Z5766,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u100 Z2067 100),Z7390,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u1 Z402 1),(R (R Z4782 u12 12) u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6034,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2411,Z7789,Z2411,Z2411⟩,Z3443⟩,⟨⟨(R u7 Z719 7),Z5225,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1663 1),Z6622,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2623,Z3696⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4038 u12 12) u76 76) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1017 84),(R Z5574 u120 120),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1919,Z7024,Z1919,Z1919⟩,(R u121 Z2949 121)⟩,⟨⟨(R u78 Z290 78),(R Z4519 u107 107),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1207 u20 20),(R Z5797 u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2136,Z7511,Z2136,Z2136⟩,(R Z3260 u125 125)⟩,⟨⟨(R u78 Z472 78),(R (R Z4837 u12 12) u76 76),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u126 Z1541 126),Z6162,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2454,Z3517⟩,⟨⟨Z811,Z5271,Z811,Z811⟩,⟨Z1729,Z6794,Z1729,Z1729⟩,Z2661,Z3757⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4215,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1070,(R Z5624 u107 107),Z1070,Z1070⟩,⟨(R Z1975 u118 118),(R Z7248 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z325 71),(R Z4579 u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1271 121),(R Z5835 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2295,Z7615,Z2295,Z2295⟩,Z3326⟩,⟨⟨Z625,(R (R (R (R Z4873 u12 12) u76 76) u107 107) u120 120),Z625,Z625⟩,⟨(R (R Z1600 u79 79) u91 91),Z6374,(R (R Z1600 u79 79) u91 91),(R (R Z1600 u79 79) u91 91)⟩,(R u108 Z2499 108),Z3577⟩,⟨⟨Z864,Z5301,Z864,Z864⟩,⟨(R u100 Z1753 100),Z6889,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u100 (R u84 Z2702 84) 100),Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4259,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1126 u118 118),(R (R Z5722 u107 107) u120 120),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2013 71),Z7334,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z344 7),Z4686,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1339,Z5868,Z1339,Z1339⟩,⟨(R Z2346 u125 125),(R Z7736 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3378⟩,⟨⟨(R u78 Z691 78),(R (R Z4893 u12 12) u76 76),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1639,(R Z6494 u28 28),Z1639,Z1639⟩,Z2560,Z3641⟩,⟨⟨Z907,Z5376,Z907,Z907⟩,⟨(R u100 Z1845 100),Z6920,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u62 (R u54 Z2789 54) 62),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4014 u12 12) u76 76) u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z1005 84),Z5516,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1893,Z6983,Z1893,Z1893⟩,(R u54 Z2882 54)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4411 u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5776 u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2080 u120 120),Z7421,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4796 u12 12) u76 76) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1487,Z6058,Z1487,Z1487⟩,⟨Z2425,Z7796,Z2425,Z2425⟩,Z3469⟩,⟨⟨(R u7 Z725 7),(R Z5232 u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1678 1),Z6650,(R u1 Z1678 1),(R u1 Z1678 1)⟩,Z2637,Z3713⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4043 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1021 84),Z5580,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u54 Z1930 54),(R Z7097 u28 28),(R u54 Z1930 54),(R u54 Z1930 54)⟩,(R u121 Z2955 121)⟩,⟨⟨Z296,Z4530,Z296,Z296⟩,⟨(R u84 Z1213 84),(R Z5806 u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u108 Z2177 108),Z7567,(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u78 Z484 78),(R (R Z4854 u12 12) u76 76),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z6250,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,(R (R Z2479 u44 44) u64 64),Z3545⟩,⟨⟨(R u1 Z823 1),(R Z5277 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1736 u36 36),(R Z6841 u28 28),(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2665,Z3762⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4223,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u54 Z1080 54),(R Z5640 u120 120),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u7 Z1984 7),Z7263,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z332 71),(R Z4599 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1288,Z5842,Z1288,Z1288⟩,⟨(R (R Z2319 u46 46) u61 61),Z7636,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3339⟩,⟨⟨Z644,(R (R Z4877 u12 12) u76 76),Z644,Z644⟩,⟨(R (R Z1605 u79 79) u91 91),Z6406,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,(R u57 Z2509 57),Z3593⟩,⟨⟨(R u84 Z891 84),(R Z5310 u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1757,Z6893,Z1757,Z1757⟩,(R u100 (R u84 Z2712 84) 100),Z3837⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4279 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1132 7),Z5732,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2021 71),Z7341,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3104⟩,⟨⟨(R u71 Z364 71),(R Z4722 u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R u27 Z1363 27) u28 28),Z5978,(R (R u27 Z1363 27) u28 28),(R (R u27 Z1363 27) u28 28)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z7745 u28 28),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3385⟩,⟨⟨(R u78 Z696 78),(R (R (R Z4901 u12 12) u76 76) u120 120),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1644,Z6510,Z1644,Z1644⟩,(R u54 Z2573 54),Z3647⟩,⟨⟨Z917,(R Z5383 u107 107),Z917,Z917⟩,⟨(R u108 (R u100 Z1849 100) 108),Z6929,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,Z2830,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4022 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1009 84),Z5536,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1899,(R Z6999 u28 28),Z1899,Z1899⟩,(R u54 Z2890 54)⟩,⟨⟨Z247,Z4427,Z247,Z247⟩,⟨Z1182,Z5781,Z1182,Z1182⟩,⟨(R u57 Z2091 57),Z7488,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3246⟩,⟨⟨(R u65 Z430 65),(R (R Z4818 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1497 u125 125),Z6094,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2430,Z7852,Z2430,Z2430⟩,Z3475⟩,⟨⟨(R (R Z780 u12 12) u14 14),Z5241,(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨(R u65 Z1695 65),Z6682,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2651,Z3733⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4048 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1046 u53 53),Z5600,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u54 Z1940 54),Z7144,(R u54 Z1940 54),(R u54 Z1940 54)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z314 7),(R Z4543 u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1225 84),(R Z5816 u107 107),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2207,(R Z7589 u28 28),Z2207,Z2207⟩,(R u126 Z3306 126)⟩,⟨⟨(R u27 Z512 27),(R (R Z4862 u12 12) u76 76),(R u27 Z512 27),(R u27 Z512 27)⟩,⟨(R u27 Z1558 27),(R Z6310 u28 28),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u108 Z2486 108),Z3551⟩,⟨⟨(R u65 Z843 65),Z5286,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1741 100),Z6855,(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2671,Z3793⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4232,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u54 Z1089 54),Z5646,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u7 Z1992 7),Z7308,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 (R u27 Z3033 27) 57)⟩,⟨⟨(R u7 Z336 7),Z4627,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5854 u120 120),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2330,(R Z7688 u28 28),Z2330,Z2330⟩,Z3353⟩,⟨⟨(R u78 Z681 78),(R (R Z4882 u12 12) u76 76),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6422,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u121 (R u117 Z2538 117) 121),Z3614⟩,⟨⟨Z897,Z5346,Z897,Z897⟩,⟨(R Z1787 u36 36),Z6898,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u117 Z2764 117),Z3859⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4292,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u7 Z1141 7),Z5741,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2038,(R Z7356 u28 28),Z2038,Z2038⟩,(R u108 Z3116 108)⟩,⟨⟨(R u71 Z368 71),(R (R Z4771 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1433,Z5998,Z1433,Z1433⟩,⟨(R u126 Z2391 126),(R Z7753 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3413⟩,⟨⟨(R u78 Z702 78),Z5198,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1652,(R Z6538 u28 28),Z1652,Z1652⟩,(R Z2607 u118 118),Z3663⟩,⟨⟨(R u84 Z944 84),Z5396,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z6959,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,Z2843,(R (R Z3983 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4028 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1013 84),Z5550,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u117 Z1905 117),Z7007,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z2940 57)⟩,⟨⟨(R Z271 u14 14),(R Z4459 u120 120),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1197,(R Z5791 u107 107),Z1197,Z1197⟩,⟨(R u121 Z2119 121),Z7503,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3256⟩,⟨⟨Z450,(R (R Z4827 u12 12) u76 76),Z450,Z450⟩,⟨(R u126 Z1533 126),Z6118,(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R (R Z2450 u79 79) u107 107),Z3501⟩,⟨⟨(R u78 Z799 78),Z5262,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u65 Z1703 65),Z6713,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2657,Z3741⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4200,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u117 Z1058 117),(R Z5614 u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1959,Z7189,Z1959,Z1959⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z318 71),(R Z4554 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1242 57),Z5821,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2280 108),(R Z7594 u28 28),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3319⟩,⟨⟨(R (R (R (R Z544 u76 76) u79 79) u91 91) u107 107),(R (R (R Z4868 u12 12) u76 76) u107 107),(R (R (R (R Z544 u76 76) u79 79) u91 91) u107 107),(R (R (R (R Z544 u76 76) u79 79) u91 91) u107 107)⟩,⟨Z1581,Z6354,Z1581,Z1581⟩,(R u108 Z2491 108),Z3570⟩,⟨⟨(R u65 Z851 65),Z5293,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1749 100),Z6885,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2694,Z3818⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4246,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,Z5710,Z1114,Z1114⟩,⟨(R u7 Z1997 7),(R Z7322 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u7 Z340 7),Z4671,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1326,(R Z5861 u120 120),Z1326,Z1326⟩,⟨Z2339,Z7724,Z2339,Z2339⟩,Z3372⟩,⟨⟨(R u78 Z685 78),(R (R Z4888 u12 12) u76 76),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1634,Z6446,Z1634,Z1634⟩,(R u121 Z2547 121),Z3620⟩,⟨⟨(R u84 Z903 84),Z5367,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u100 Z1792 100),Z6908,(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),Z3864⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z4371,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R u7 Z1148 7),(R Z5751 u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2055 u36 36),Z7365,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u126 Z3202 126)⟩,⟨⟨Z387,(R (R Z4776 u12 12) u76 76),Z387,Z387⟩,⟨Z1447,Z6018,Z1447,Z1447⟩,⟨Z2402,Z7774,Z2402,Z2402⟩,Z3425⟩,⟨⟨(R u7 Z710 7),(R Z5205 u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1656,(R Z6558 u28 28),Z1656,Z1656⟩,(R Z2612 u118 118),Z3690⟩,⟨⟨(R u84 Z997 84),Z5403,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z6971,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,Z2850,(R (R Z3995 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4007 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1002 84),Z5511,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z6980,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,(R u117 Z2866 117)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4399,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1165 71),Z5768,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u100 Z2069 100),Z7391,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨(R u65 Z415 65),(R (R Z4783 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6046,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2413,Z7790,Z2413,Z2413⟩,Z3445⟩,⟨⟨(R u7 Z720 7),Z5227,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1666 1),Z6634,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2626,Z3707⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4039 u12 12) u76 76) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1018 84),Z5575,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1924,Z7025,Z1924,Z1924⟩,(R u121 Z2951 121)⟩,⟨⟨(R u78 Z291 78),Z4523,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1208 u20 20),(R (R Z5799 u107 107) u120 120),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z7513,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,(R Z3261 u125 125)⟩,⟨⟨(R u78 Z473 78),(R (R (R Z4850 u12 12) u76 76) u107 107),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z6190,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,Z2463,Z3519⟩,⟨⟨(R u1 Z814 1),(R Z5274 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1730,(R Z6808 u28 28),Z1730,Z1730⟩,Z2662,Z3758⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4216,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1076,Z5626,Z1076,Z1076⟩,⟨(R Z1976 u118 118),(R Z7250 u28 28),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z326 71),(R Z4591 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1279 121),(R Z5836 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2310,Z7630,Z2310,Z2310⟩,Z3327⟩,⟨⟨(R u78 Z631 78),(R (R (R Z4874 u12 12) u76 76) u107 107),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R Z1602 u79 79) u91 91),Z6382,(R (R Z1602 u79 79) u91 91),(R (R Z1602 u79 79) u91 91)⟩,Z2500,Z3579⟩,⟨⟨Z881,Z5302,Z881,Z881⟩,⟨(R u100 Z1754 100),Z6890,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u100 Z2706 100),Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4263,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1127 u118 118),Z5726,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2016 71),Z7336,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 Z361 71),Z4687,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1340,(R Z5872 u120 120),Z1340,Z1340⟩,⟨(R u126 Z2377 126),(R Z7738 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3380⟩,⟨⟨(R u78 Z692 78),(R (R (R Z4895 u12 12) u76 76) u120 120),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1640,Z6498,Z1640,Z1640⟩,(R u54 Z2566 54),Z3642⟩,⟨⟨Z909,Z5377,Z909,Z909⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6921,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,(R u62 (R u54 Z2790 54) 62),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4018 u12 12) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1006 84),(R Z5518 u120 120),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z1894 u53 53),(R Z6992 u28 28),(R Z1894 u53 53),(R Z1894 u53 53)⟩,Z2884⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4412 u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1172 71),Z5777,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2083,(R Z7444 u28 28),Z2083,Z2083⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u65 Z424 65),(R (R Z4813 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1490,(R Z6062 u28 28),Z1490,Z1490⟩,⟨Z2426,Z7830,Z2426,Z2426⟩,Z3470⟩,⟨⟨Z758,Z5233,Z758,Z758⟩,⟨(R u65 Z1689 65),Z6654,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2645,Z3715⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4044 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1022 84),(R Z5584 u120 120),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1931,(R Z7128 u28 28),Z1931,Z1931⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z304 7),Z4531,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1219 84),(R Z5810 u107 107),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2187,(R Z7568 u28 28),Z2187,Z2187⟩,(R u126 Z3294 126)⟩,⟨⟨(R u78 Z485 78),(R (R (R Z4856 u12 12) u76 76) u120 120),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1553,Z6294,Z1553,Z1553⟩,(R u108 Z2481 108),Z3546⟩,⟨⟨(R u1 Z825 1),(R Z5278 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1738 u36 36),(R Z6845 u28 28),(R Z1738 u36 36),(R Z1738 u36 36)⟩,Z2666,Z3763⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4224,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1082,Z5641,Z1082,Z1082⟩,⟨(R u7 Z1986 7),Z7294,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3030 57)⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4602 u107 107),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5846,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7637,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3341⟩,⟨⟨(R Z651 u79 79),(R (R Z4878 u12 12) u76 76),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1606,(R Z6410 u28 28),Z1606,Z1606⟩,(R u57 Z2521 57),Z3595⟩,⟨⟨(R u84 Z892 84),(R Z5311 u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1758,Z6894,Z1758,Z1758⟩,(R u117 Z2757 117),Z3840⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4283,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5735 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2022 71),Z7342,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u108 Z3107 108)⟩,⟨⟨(R u71 Z365 71),(R Z4723 u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R u27 Z1364 27) u28 28),Z5982,(R (R u27 Z1364 27) u28 28),(R (R u27 Z1364 27) u28 28)⟩,⟨(R u126 Z2386 126),(R Z7746 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3386⟩,⟨⟨(R u78 Z699 78),(R (R (R Z4902 u12 12) u76 76) u120 120),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1646,Z6514,Z1646,Z1646⟩,Z2576,Z3649⟩,⟨⟨(R u27 Z932 27),(R Z5389 u107 107),(R u27 Z932 27),(R u27 Z932 27)⟩,⟨(R u100 Z1850 100),Z6931,(R u100 Z1850 100),(R u100 Z1850 100)⟩,Z2832,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4023 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1010 84),(R Z5539 u120 120),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u117 Z1900 117),Z7002,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u54 Z2891 54)⟩,⟨⟨(R Z268 u14 14),(R Z4435 u107 107),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1184,(R Z5786 u120 120),Z1184,Z1184⟩,⟨(R u57 Z2095 57),Z7489,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3247⟩,⟨⟨(R u65 Z431 65),(R (R Z4820 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1498 u125 125),Z6102,(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2435,Z3488⟩,⟨⟨(R Z782 u14 14),(R Z5244 u120 120),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u65 Z1698 65),Z6686,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2652,Z3735⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4191,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1049 u53 53),Z5602,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1952,Z7175,Z1952,Z1952⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z315 7),Z4546,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1232 u120 120),Z5817,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2210 u44 44),(R Z7590 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R Z3315 u120 120)⟩,⟨⟨(R Z515 u12 12),(R (R Z4863 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u27 Z1560 27),Z6318,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u108 Z2487 108),Z3563⟩,⟨⟨(R u65 Z845 65),(R Z5289 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1743,Z6866,Z1743,Z1743⟩,Z2677,Z3795⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4241 u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1103,(R Z5650 u120 120),Z1103,Z1103⟩,⟨(R u7 Z1993 7),Z7309,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 (R u27 Z3034 27) 57)⟩,⟨⟨(R u7 Z337 7),(R Z4639 u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1316,Z5855,Z1316,Z1316⟩,⟨Z2332,(R Z7692 u28 28),Z2332,Z2332⟩,Z3355⟩,⟨⟨(R u78 Z682 78),(R (R Z4883 u12 12) u76 76),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R (R Z1631 u28 28) u64 64),Z6430,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R u121 Z2541 121),Z3615⟩,⟨⟨Z899,Z5363,Z899,Z899⟩,⟨(R Z1788 u36 36),Z6899,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),Z3860⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4302 u120 120),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u7 Z1143 7),(R Z5744 u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2044,(R Z7357 u28 28),Z2044,Z2044⟩,(R u108 Z3117 108)⟩,⟨⟨(R u71 Z369 71),(R (R Z4773 u12 12) u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1435 84),Z6002,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z7761 u28 28),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3415⟩,⟨⟨(R u78 Z703 78),Z5200,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1653,(R Z6542 u28 28),Z1653,Z1653⟩,(R Z2608 u118 118),Z3665⟩,⟨⟨(R u84 Z947 84),Z5397,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u100 Z1856 100),(R Z6961 u28 28),(R u100 Z1856 100),(R u100 Z1856 100)⟩,(R Z2846 u53 53),(R (R Z3984 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4030 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1014 84),(R Z5553 u107 107),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u117 Z1909 117),Z7016,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u78 Z287 78),Z4467,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R Z1203 u20 20),(R (R Z5793 u107 107) u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2126 121),Z7505,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3257⟩,⟨⟨Z460,(R (R Z4831 u12 12) u76 76),Z460,Z460⟩,⟨(R u126 Z1535 126),Z6126,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R Z2451 u79 79),Z3503⟩,⟨⟨(R u78 Z800 78),(R Z5265 u120 120),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u65 Z1704 65),Z6719,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2658,Z3753⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4203,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u117 Z1062 117),Z5616,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1963,Z7203,Z1963,Z1963⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z319 71),Z4558,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5825 u120 120),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z7595 u28 28),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,Z3321⟩,⟨⟨Z599,(R (R (R Z4869 u12 12) u76 76) u107 107),Z599,Z599⟩,⟨Z1583,Z6358,Z1583,Z1583⟩,(R u108 Z2493 108),Z3572⟩,⟨⟨(R u65 Z854 65),(R Z5295 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1750 100),Z6886,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u100 Z2695 100),Z3821⟩⟩,⟨⟨⟨Z87,Z4247,Z87,Z87⟩,⟨Z1119,Z5711,Z1119,Z1119⟩,⟨(R u71 Z2007 71),Z7326,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R Z3069 u91 91) u107 107)⟩,⟨⟨(R u7 Z341 7),(R Z4682 u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1328,Z5862,Z1328,Z1328⟩,⟨(R Z2342 u125 125),Z7730,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3373⟩,⟨⟨(R u78 Z686 78),(R (R Z4889 u12 12) u76 76),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1635,Z6450,Z1635,Z1635⟩,(R u121 Z2548 121),Z3632⟩,⟨⟨(R u84 Z904 84),(R Z5370 u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u100 Z1794 100),Z6911,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u62 (R u54 Z2783 54) 62),Z3866⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4379,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u7 Z1149 7),(R Z5755 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u100 Z2057 100),Z7377,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u1 Z389 1),(R (R Z4777 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1461,Z6022,Z1461,Z1461⟩,⟨Z2403,Z7775,Z2403,Z2403⟩,Z3427⟩,⟨⟨(R u7 Z713 7),Z5206,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1657,(R Z6562 u28 28),Z1657,Z1657⟩,Z2613,Z3691⟩,⟨⟨(R u84 Z998 84),(R Z5405 u120 120),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u100 Z1860 100),Z6973,(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R u117 Z2862 117),(R (R Z3996 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4010 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1003 84),(R Z5512 u107 107),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u100 Z1867 100),Z6981,(R u100 Z1867 100),(R u100 Z1867 100)⟩,Z2869⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4402,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5771 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2071,(R Z7413 u28 28),Z2071,Z2071⟩,Z3211⟩,⟨⟨(R u65 Z418 65),(R (R Z4788 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1484,Z6050,Z1484,Z1484⟩,⟨Z2418,Z7794,Z2418,Z2418⟩,Z3446⟩,⟨⟨(R u7 Z722 7),Z5228,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1672 1),Z6642,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2629,Z3708⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4040 u12 12) u76 76) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1019 84),Z5576,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1925,Z7026,Z1925,Z1925⟩,(R u121 Z2952 121)⟩,⟨⟨Z292,Z4527,Z292,Z292⟩,⟨(R u84 Z1209 84),(R Z5800 u107 107),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z7522 u28 28),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,(R Z3263 u125 125)⟩,⟨⟨Z476,(R (R Z4851 u12 12) u76 76),Z476,Z476⟩,⟨(R u126 Z1544 126),(R Z6194 u28 28),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3521⟩,⟨⟨(R u1 Z817 1),Z5275,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1734 u36 36),Z6818,(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2663,Z3759⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4218 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1077,(R Z5629 u120 120),Z1077,Z1077⟩,⟨Z1977,(R Z7254 u28 28),Z1977,Z1977⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z328 71),(R Z4595 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1280 121),Z5837,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7631,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3333⟩,⟨⟨(R u78 Z632 78),(R (R (R Z4875 u12 12) u76 76) u107 107),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1603 u79 79),Z6394,(R Z1603 u79 79),(R Z1603 u79 79)⟩,Z2504,Z3589⟩,⟨⟨Z882,(R Z5304 u120 120),Z882,Z882⟩,⟨Z1755,(R Z6891 u28 28),Z1755,Z1755⟩,(R u84 Z2707 84),Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4271,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1128 u118 118),(R Z5729 u120 120),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2018 71),Z7337,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 Z362 71),Z4688,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u27 Z1358 27),Z5954,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u126 Z2380 126),(R Z7739 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3382⟩,⟨⟨(R u78 Z693 78),(R (R Z4896 u12 12) u76 76),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1641,Z6502,Z1641,Z1641⟩,(R u54 Z2567 54),Z3644⟩,⟨⟨Z910,Z5380,Z910,Z910⟩,⟨(R u100 Z1847 100),Z6923,(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R u62 (R u54 Z2792 54) 62),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4019 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1007 84),Z5519,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1895 u53 53),(R Z6995 u28 28),(R Z1895 u53 53),(R Z1895 u53 53)⟩,Z2885⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4419,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1174 71),Z5778,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2086 57),(R Z7451 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u65 Z427 65),(R (R Z4815 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1495 u125 125),Z6066,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2427,Z7831,Z2427,Z2427⟩,Z3471⟩,⟨⟨Z778,Z5234,Z778,Z778⟩,⟨(R u65 Z1692 65),Z6662,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2646,Z3716⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4046 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,(R Z5585 u120 120),Z1023,Z1023⟩,⟨(R u54 Z1936 54),Z7137,(R u54 Z1936 54),(R u54 Z1936 54)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z305 7),Z4532,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1220 84),(R (R Z5814 u107 107) u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2202,(R Z7578 u28 28),Z2202,Z2202⟩,(R u126 Z3302 126)⟩,⟨⟨(R Z490 u76 76),(R (R Z4857 u12 12) u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u27 Z1554 27),Z6298,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2482,Z3547⟩,⟨⟨(R u1 Z827 1),(R Z5279 u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1739 100),(R Z6846 u28 28),(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2667,Z3764⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4227,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u54 Z1083 54),Z5642,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u7 Z1987 7),Z7295,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 (R u27 Z3031 27) 57)⟩,⟨⟨Z334,(R (R Z4611 u107 107) u120 120),Z334,Z334⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5851 u120 120),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2321 u61 61),Z7642,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3351⟩,⟨⟨(R u78 Z679 78),(R (R (R Z4880 u12 12) u76 76) u120 120),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1614,Z6414,Z1614,Z1614⟩,(R u57 Z2522 57),Z3596⟩,⟨⟨(R u84 Z894 84),Z5312,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1763,Z6895,Z1763,Z1763⟩,(R u117 Z2758 117),Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4290,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1137 7),Z5738,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2023 71),Z7347,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u108 Z3114 108)⟩,⟨⟨(R u71 Z366 71),(R Z4724 u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R u27 Z1366 27) u28 28),Z5986,(R (R u27 Z1366 27) u28 28),(R (R u27 Z1366 27) u28 28)⟩,⟨(R u126 Z2388 126),(R Z7751 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3388⟩,⟨⟨(R u78 Z700 78),(R (R Z4903 u12 12) u76 76),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1649,Z6522,Z1649,Z1649⟩,(R u54 Z2579 54),Z3651⟩,⟨⟨(R u27 Z935 27),Z5390,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z6947,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,Z2834,(R (R Z3895 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4024 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1011 84),Z5545,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1902,Z7003,Z1902,Z1902⟩,(R u54 Z2894 54)⟩,⟨⟨(R Z269 u14 14),Z4439,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1191,Z5788,Z1191,Z1191⟩,⟨(R u121 Z2115 121),(R Z7491 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3254⟩,⟨⟨Z436,(R (R (R Z4823 u12 12) u76 76) u120 120),Z436,Z436⟩,⟨(R Z1499 u125 125),Z6110,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2441,Z3491⟩,⟨⟨(R Z783 u12 12),Z5246,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1700 65),Z6702,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2655,Z3737⟩⟩,⟨⟨⟨Z35,Z4192,Z35,Z35⟩,⟨(R u117 Z1053 117),(R Z5605 u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1954,Z7176,Z1954,Z1954⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u7 Z316 7),Z4547,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1235,Z5818,Z1235,Z1235⟩,⟨(R Z2212 u44 44),(R Z7591 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3317⟩,⟨⟨(R (R (R Z540 u76 76) u79 79) u91 91),(R (R (R Z4865 u12 12) u76 76) u120 120),(R (R (R Z540 u76 76) u79 79) u91 91),(R (R (R Z540 u76 76) u79 79) u91 91)⟩,⟨(R u27 Z1564 27),Z6342,(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2488,Z3564⟩,⟨⟨(R u65 Z847 65),Z5291,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1744,Z6882,Z1744,Z1744⟩,(R (R Z2689 u20 20) u36 36),Z3799⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4242 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1105,(R Z5651 u120 120),Z1105,Z1105⟩,⟨(R u7 Z1995 7),Z7314,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u7 Z338 7),Z4647,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1317,Z5856,Z1317,Z1317⟩,⟨Z2334,(R Z7694 u28 28),Z2334,Z2334⟩,Z3357⟩,⟨⟨(R u78 Z683 78),(R (R Z4884 u12 12) u76 76),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6438,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u121 Z2542 121),Z3616⟩,⟨⟨(R u84 Z901 84),(R Z5364 u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1790 u36 36),Z6900,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),Z3861⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4303 u120 120),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u7 Z1145 7),Z5745,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2052 u36 36),(R Z7359 u28 28),(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3119⟩,⟨⟨(R u71 Z370 71),(R (R Z4774 u12 12) u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1438 84),Z6006,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z7766 u28 28),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3422⟩,⟨⟨(R u78 Z704 78),Z5201,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1654,(R Z6546 u28 28),Z1654,Z1654⟩,Z2610,Z3670⟩,⟨⟨(R u84 Z950 84),(R Z5400 u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u100 Z1857 100),Z6965,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R Z2848 u53 53),(R (R Z3986 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4031 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1015 84),(R Z5558 u107 107),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u117 Z1911 117),Z7019,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u78 Z288 78),Z4468,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R Z1205 u20 20),(R Z5794 u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2128 121),Z7506,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3258 u125 125)⟩,⟨⟨(R (R Z461 u12 12) u14 14),(R (R Z4832 u12 12) u76 76),(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,⟨(R u126 (R u78 Z1536 78) 126),(R Z6130 u28 28),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,(R (R Z2452 u79 79) u107 107),Z3505⟩,⟨⟨Z804,Z5266,Z804,Z804⟩,⟨Z1706,Z6739,Z1706,Z1706⟩,Z2659,Z3754⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4211,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u117 Z1064 117),(R Z5619 u107 107),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1971 u118 118),(R Z7217 u28 28),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u71 Z321 71),Z4567,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1268 121),Z5827,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z7596 u28 28),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,Z3322⟩,⟨⟨(R Z620 u14 14),(R (R (R Z4870 u12 12) u76 76) u107 107),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1588,(R Z6362 u28 28),Z1588,Z1588⟩,(R u108 Z2497 108),Z3574⟩,⟨⟨(R u65 Z856 65),Z5298,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1751 100),Z6887,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u84 Z2696 84),Z3823⟩⟩,⟨⟨⟨Z88,Z4248,Z88,Z88⟩,⟨(R Z1124 u118 118),(R Z5714 u120 120),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2010 71),Z7332,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3071⟩,⟨⟨(R u7 Z342 7),(R Z4683 u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1336,(R Z5866 u120 120),Z1336,Z1336⟩,⟨(R Z2344 u125 125),(R Z7734 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3375⟩,⟨⟨(R u78 Z687 78),(R (R (R Z4891 u12 12) u76 76) u120 120),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1637,(R Z6454 u28 28),Z1637,Z1637⟩,(R u121 (R u117 Z2550 117) 121),Z3633⟩,⟨⟨(R u84 Z905 84),(R Z5373 u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u100 Z1797 100),Z6916,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u62 (R u54 Z2786 54) 62),Z3868⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4380,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u71 Z1158 71),(R Z5759 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2058,Z7383,Z2058,Z2058⟩,(R u126 Z3205 126)⟩,⟨⟨(R u1 Z392 1),(R (R Z4778 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6026,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2404,Z7780,Z2404,Z2404⟩,Z3430⟩,⟨⟨(R u7 Z714 7),Z5222,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1658,(R Z6566 u28 28),Z1658,Z1658⟩,Z2619,Z3692⟩,⟨⟨(R u84 Z999 84),Z5406,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z6975,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,(R u117 Z2863 117),(R (R Z3998 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25654 ok25654)
