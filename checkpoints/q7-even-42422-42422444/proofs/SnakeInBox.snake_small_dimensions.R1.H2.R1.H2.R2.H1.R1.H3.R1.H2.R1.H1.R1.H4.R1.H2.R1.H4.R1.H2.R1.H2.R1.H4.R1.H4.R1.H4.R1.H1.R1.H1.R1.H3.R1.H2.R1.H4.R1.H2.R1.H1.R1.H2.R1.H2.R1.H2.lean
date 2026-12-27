import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s35663 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440961) (lf 909801896486158344) (lf 57349)) (node (lf 14966579355) (lf 963886874261880843) (lf 14966579355) (lf 14966579355)) (node (lf 106115288670369) (lf 864790092957876276) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369789603) (lf 1026943867457142880) (lf 15369789603) (lf 15369789603))) (node (node (lf 13490069641) (lf 3473779) (lf 101165002440724) (lf 13490069641)) (node (lf 30239724199971) (lf 1117019160754192486) (lf 30239724199971) (lf 30239724199971)) (node (lf 57729259986953) (lf 7896125297933001785398) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908937) (lf 138001058529300) (lf 1908937) (lf 1908937))) (node (node (lf 792721505079361672) (lf 918828891312324652) (lf 101166076182564) (lf 792721505079361672)) (node (lf 103915460010125) (lf 954848890023739420) (lf 103915460010125) (lf 103915460010125)) (node (lf 1513252360850833424) (lf 8043744292016778559552) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 8121147479) (lf 1130531060959739942) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416458901) (lf 1035927978913873974) (lf 12416458901) (lf 12416458901)) (node (lf 9002857885867424645268) (lf 8486403088396713525292) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232909840411) (lf 1008918473831350348) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326221) (lf 6051207670890045292552) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597573) (lf 3244363) (lf 828743704692031500) (lf 1597573)) (node (lf 15100813471) (lf 1008923973335646294) (lf 15100813471) (lf 15100813471)) (node (lf 14161633475) (lf 8043735278220454035508) (lf 14161633475) (lf 14161633475)) (node (lf 1099005867797004484) (lf 1103458883646619656) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 81000834017446539126980612) (lf 3441023) (lf 828753600967917590) (lf 81000834017446539126980612)) (node (lf 11879637129) (lf 7895981168451274506268) (lf 11879637129) (lf 11879637129)) (node (lf 99740291179273090748661770) (lf 963870382929657910) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438324327) (lf 1130514567211335702) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 46731190509587) (lf 1116987274648551468) (lf 828759099868315690) (lf 46731190509587)) (node (lf 909359) (lf 1008892086894460956) (lf 909359) (lf 909359)) (node (lf 14698569923) (lf 1008911878103760960) (lf 14698569923) (lf 14698569923)) (node (lf 206716307161192) (lf 134703329247300) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 120407194837147) (lf 954868679756480519) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416639157) (lf 954857686116761644) (lf 12416639157) (lf 12416639157)) (node (lf 14832853197) (lf 9150548947436481200212) (lf 14832853197) (lf 14832853197)) (node (lf 3326231) (lf 693629114103578632) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630585349) (lf 3424599) (lf 7231844329804901122060) (lf 4630585349)) (node (lf 11208532131) (lf 1117012563684425818) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182403) (lf 9150566944242804670516) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143526567) (lf 138001058430984) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1187979) (lf 819740903416971292) (lf 7453205266386399789082) (lf 1187979)) (node (lf 1044936280432230564) (lf 7527091322972686172188) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 630853) (lf 9150620988537844842550) (lf 630853) (lf 630853)) (node (lf 15973810352) (lf 1130493677161185312) (lf 15973810352) (lf 15973810352))) (node (node (lf 12147990677) (lf 981883680853491723) (lf 111063023042630) (lf 12147990677)) (node (lf 1450159) (lf 8264952087519248678956) (lf 1450159) (lf 1450159)) (node (lf 1761367) (lf 8412670170690432434248) (lf 1761367) (lf 1761367)) (node (lf 1153058959936684220) (lf 138004682096710) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 1279039888305586188) (lf 1116998269764829248) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 2039993) (lf 9150593961442522431532) (lf 2039993) (lf 2039993)) (node (lf 52232909938767) (lf 1035944470984310868) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195173) (lf 6493992579054663139336) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1105927) (lf 3391845) (lf 6272586620770541846548) (lf 1105927)) (node (lf 12148056227) (lf 123154631475296) (lf 12148056227) (lf 12148056227)) (node (lf 56629748359235) (lf 7527136373262611120182) (lf 56629748359235) (lf 56629748359235)) (node (lf 15638257893) (lf 1130494775330652172) (lf 15638257893) (lf 15638257893))) (node (node (lf 1140957193) (lf 85769020735499) (lf 828753601639006240) (lf 1140957193)) (node (lf 1417261) (lf 8486367050803601473564) (lf 1417261) (lf 1417261)) (node (lf 909391) (lf 7896125303430559924288) (lf 909391) (lf 909391)) (node (lf 2023635) (lf 138001058660388) (lf 2023635) (lf 2023635))) (node (node (lf 84023517546408279781031942) (lf 864791193073483830) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282405043) (lf 819749698637578284) (lf 12282405043) (lf 12282405043)) (node (lf 16711950551) (lf 1035937873914544200) (lf 16711950551) (lf 16711950551)) (node (lf 3326211) (lf 7231754255613330292744) (lf 3326211) (lf 3326211))) (node (node (lf 8117414157133615890572) (lf 1035937872303685643) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4362526751) (lf 8043600170231632674868) (lf 4362526751) (lf 4362526751)) (node (lf 1004422578034032798) (lf 9150621006130030886998) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3375413) (lf 8191120055436793167880) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548869) (lf 3195205) (lf 8191264170624869285896) (lf 548869)) (node (lf 53328528793629) (lf 1026937269984591883) (lf 53328528793629) (lf 53328528793629)) (node (lf 1153027620096901280) (lf 8486403092794760036404) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 1876069) (lf 123153758896224) (lf 1876069) (lf 1876069))) (node (node (lf 106507) (lf 3408249) (lf 8191237155624174780436) (lf 106507)) (node (lf 10847144912193109417990) (lf 136348502524010) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 7047028745) (lf 918834386655871030) (lf 7047028745) (lf 7047028745)) (node (lf 7181459531) (lf 1130534358286712852) (lf 7181459531) (lf 7181459531))) (node (node (lf 5570207763) (lf 963864887586111532) (lf 765703200816054310) (lf 5570207763)) (node (lf 846771849111306380) (lf 8412679153700431380508) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5839167571) (lf 963875880487796800) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 1130511270018580522) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416458889) (lf 100064887128118) (lf 12416458889) (lf 12416458889)) (node (lf 11437512780695877238806) (lf 7822338316140471222316) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1558295504352788506) (lf 1026932872340865100) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260687) (lf 828744803935240200) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597575) (lf 3211601) (lf 8559955859918876213260) (lf 1597575)) (node (lf 15100813469) (lf 1035945568885194763) (lf 15100813469) (lf 15100813469)) (node (lf 46734412161093) (lf 954862085505450036) (lf 46734412161093) (lf 46734412161093)) (node (lf 1099005867796758692) (lf 1130485978969063432) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 112711552868493) (lf 105562176487435) (lf 882806692101259286) (lf 112711552868493)) (node (lf 15637733513) (lf 774704904928591900) (lf 15637733513) (lf 15637733513)) (node (lf 120410416455883) (lf 8412697182392592056374) (lf 120410416455883) (lf 120410416455883)) (node (lf 13503516619794991923246) (lf 1130491477735243802) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 46732801187861) (lf 94567329153068) (lf 999900283755282474) (lf 46732801187861)) (node (lf 11745452199) (lf 1026906485403975708) (lf 11745452199) (lf 11745452199)) (node (lf 186922681647172) (lf 1026926276613275712) (lf 186922681647172) (lf 186922681647172)) (node (lf 16712016057) (lf 138002266783818) (lf 16712016057) (lf 16712016057))) (node (node (lf 8043492070650799079562) (lf 1008911878707740736) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 136902151184567) (lf 8412679162496524402732) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101304989) (lf 981901274113589332) (lf 15101304989) (lf 15101304989)) (node (lf 3277083) (lf 6051252706886319079432) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2483200005) (lf 3391835) (lf 828755799320117260) (lf 2483200005)) (node (lf 11476983971) (lf 1026943869403299936) (lf 11476983971) (lf 11476983971)) (node (lf 125907571875973) (lf 9150593965840568942644) (lf 125907571875973) (lf 125907571875973)) (node (lf 1071984270166999206) (lf 1103492968507588616) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1695889) (lf 954848891969896476) (lf 828755800259641370) (lf 1695889)) (node (lf 1044936280432214152) (lf 8412535038512355262492) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 121509793849485) (lf 1116992771602710582) (lf 121509793849485) (lf 121509793849485)) (node (lf 974931) (lf 134702523744288) (lf 974931) (lf 974931))) (node (node (lf 14295670933) (lf 1026919677798285323) (lf 1044946176573243466) (lf 14295670933)) (node (lf 1450157) (lf 9150395803058917769260) (lf 1450157) (lf 1450157)) (node (lf 12618104422856248672326) (lf 954873080621727816) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17249018049) (lf 1130531064717836382) (lf 17249018049) (lf 17249018049))) (node (node (lf 86322065875085) (lf 105561572507659) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953559221) (lf 9150611975841031946284) (lf 12953559221) (lf 12953559221)) (node (lf 105785658228184424664121374) (lf 8265123247394833252438) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211559) (lf 828753600028393480) (lf 3211559) (lf 3211559)))) (node (node (node (lf 581639) (lf 3309929) (lf 7453178241490100633620) (lf 581639)) (node (lf 12148121765) (lf 125353386131556) (lf 12148121765) (lf 12148121765)) (node (lf 56630687948871) (lf 8265006136212335362102) (lf 56630687948871) (lf 56630687948871)) (node (lf 16712016103) (lf 134699570216972) (lf 16712016103) (lf 16712016103))) (node (node (lf 2214731785) (lf 1116978478823964700) (lf 765699902281170976) (lf 2214731785)) (node (lf 24741897609229) (lf 7527172387765978988572) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 8486421113790339317824) (lf 6375989319) (lf 6375989319)) (node (lf 2056371) (lf 1130514568150859812) (lf 2056371) (lf 2056371))) (node (node (lf 12282224791) (lf 900819990360948790) (lf 12282224791) (lf 12282224791)) (node (lf 12282388627) (lf 7896071249239915102252) (lf 12282388627) (lf 12282388627)) (node (lf 2040023) (lf 954875278302806092) (lf 2040023) (lf 2040023)) (node (lf 3383707) (lf 5534689829625983565832) (lf 3383707) (lf 3383707))) (node (node (lf 270367) (lf 1117002667811340360) (lf 270367) (lf 270367)) (node (lf 450607) (lf 819754095341912116) (lf 450607) (lf 450607)) (node (lf 15101321437) (lf 8412724223781565628506) (lf 15101321437) (lf 15101321437)) (node (lf 3522869) (lf 8191147077034557440008) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 286739) (lf 3227975) (lf 8781650052977196253192) (lf 286739)) (node (lf 10625612834976808796176) (lf 1117009264881107028) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1597507) (lf 7822338320538517733428) (lf 1597507) (lf 1597507)) (node (lf 7047258181) (lf 1035953267077333092) (lf 7047258181) (lf 7047258181))) (node (node (lf 1155211) (lf 3506553) (lf 5903651740395191353366) (lf 1155211)) (node (lf 15503646887) (lf 8456585227) (lf 15503646887) (lf 15503646887)) (node (lf 15638012041) (lf 8265096208204882935862) (lf 15638012041) (lf 15638012041)) (node (lf 13355938164155175485482) (lf 1130494776001740822) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 12013707411) (lf 1008900883859898412) (lf 101166210400294) (lf 12013707411)) (node (lf 3288719399) (lf 963856090620674076) (lf 3288719399) (lf 3288719399)) (node (lf 5839151123) (lf 8412697187890150195264) (lf 5839151123) (lf 5839151123)) (node (lf 16712130775) (lf 1130531061228175402) (lf 16712130775) (lf 16712130775))) (node (node (lf 828750302433935496) (lf 100064014286859) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 828762948696850582) (lf 8412634126500250615852) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 120410684874907) (lf 1035940072937799756) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195157) (lf 8191029983444245594120) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335443) (lf 3342673) (lf 6125012663782550487052) (lf 1335443)) (node (lf 15101075617) (lf 1117010363385823243) (lf 15101075617) (lf 15101075617)) (node (lf 55531042086981) (lf 8486466143189543338036) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029942616135) (lf 1130493675550572552) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 112711552966797) (lf 123154362793995) (lf 882787995034877974) (lf 112711552966797)) (node (lf 12416491657) (lf 7084360458003596869660) (lf 12416491657) (lf 12416491657)) (node (lf 981897982156300426) (lf 8412724203990356328502) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16040911023) (lf 1130500273828397082) (lf 16040911023) (lf 16040911023))) (node (node (lf 10182981059645083369476) (lf 864790088797028363) (lf 882806693846089776) (lf 10182981059645083369476)) (node (lf 35737416622125) (lf 85770363551772) (lf 35737416622125) (lf 35737416622125)) (node (lf 186922681532436) (lf 1116998268758081600) (lf 186922681532436) (lf 186922681532436)) (node (lf 2056413) (lf 134703328313412) (lf 2056413) (lf 2056413))) (node (node (lf 1286173) (lf 1026926274868150283) (lf 1286173) (lf 1286173)) (node (lf 12953526453) (lf 963864886713696300) (lf 12953526453) (lf 12953526453)) (node (lf 1826911) (lf 1008922871877861460) (lf 1826911) (lf 1826911)) (node (lf 3490077) (lf 828750301493461000) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221568645) (lf 3162463) (lf 101164465569804) (lf 13221568645)) (node (lf 1351717) (lf 1035951066443415563) (lf 1351717) (lf 1351717)) (node (lf 125908377182341) (lf 9150611980239078457396) (lf 125908377182341) (lf 125908377182341)) (node (lf 1908841) (lf 1130531058946473992) (lf 1908841) (lf 1908841))) (node (node (lf 1302663) (lf 963856091493089308) (lf 1044936278955327514) (lf 1302663)) (node (lf 7181000739) (lf 819740902544556060) (lf 7181000739) (lf 7181000739)) (node (lf 112713499443340) (lf 8043681241621995257920) (lf 112713499443340) (lf 112713499443340)) (node (lf 679987) (lf 1130514567882424352) (lf 679987) (lf 679987))) (node (node (lf 7822230220957683957892) (lf 98963160465415) (lf 999906875724578884) (lf 7822230220957683957892)) (node (lf 1450129) (lf 7527091331768779194412) (lf 1450129) (lf 1450129)) (node (lf 14967038163) (lf 963880279876485192) (lf 14967038163) (lf 14967038163)) (node (lf 3162371) (lf 5534653800828964536328) (lf 3162371) (lf 3162371))) (node (node (lf 103914654638221) (lf 963880280480464968) (lf 103914654638221) (lf 103914654638221)) (node (lf 12685058205) (lf 1116987273641803820) (lf 12685058205) (lf 12685058205)) (node (lf 123710025195679) (lf 981902374967394390) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195179) (lf 8191102041038283653128) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1122313) (lf 3244399) (lf 720657308937617428) (lf 1122313)) (node (lf 15369412773) (lf 125352782102535) (lf 15369412773) (lf 15369412773)) (node (lf 98531217821735768226848774) (lf 9150449851752004452406) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15638257865) (lf 1130534357749841932) (lf 15638257865) (lf 15638257865))) (node (node (lf 270353) (lf 810742499986800684) (lf 101165807747104) (lf 270353)) (node (lf 3288702989) (lf 900805694495195164) (lf 3288702989) (lf 3288702989)) (node (lf 16040714443) (lf 7896161332227578953792) (lf 16040714443) (lf 16040714443)) (node (lf 9224480056518695862450) (lf 1130500274633703462) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805764245) (lf 954863182198259723) (lf 10805764245) (lf 10805764245)) (node (lf 169328347856916) (lf 8486367059599694495788) (lf 169328347856916) (lf 169328347856916)) (node (lf 1745097) (lf 8486466156383682871372) (lf 1745097) (lf 1745097)) (node (lf 3260681) (lf 6493920521460625080328) (lf 3260681) (lf 3260681))) (node (node (lf 6375596059) (lf 981896878281670732) (lf 6375596059) (lf 6375596059)) (node (lf 8523276335) (lf 7822284277342989189172) (lf 8523276335) (lf 8523276335)) (node (lf 1153045214564941984) (lf 1026940568922259546) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3440955) (lf 909828288926007304) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1106053) (lf 3457353) (lf 6051198665889813790732) (lf 1106053)) (node (lf 10805829789) (lf 116556688949259) (lf 10805829789) (lf 10805829789)) (node (lf 6644359235) (lf 8412634130898297126964) (lf 6644359235) (lf 6644359235)) (node (lf 13134550210374361710628) (lf 1117019159479009382) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 1155085) (lf 3416479) (lf 828750302432985110) (lf 1155085)) (node (lf 12416508069) (lf 6715389547731715719196) (lf 12416508069) (lf 12416508069)) (node (lf 58829979623499) (lf 954863185017077814) (lf 58829979623499) (lf 58829979623499)) (node (lf 827469) (lf 138001058545686) (lf 827469) (lf 827469))) (node (node (lf 14161240211) (lf 1035922479140667403) (lf 1071957877524906022) (lf 14161240211)) (node (lf 385067) (lf 981870487788011548) (lf 385067) (lf 385067)) (node (lf 14295916691) (lf 8412724209487914467392) (lf 14295916691) (lf 14295916691)) (node (lf 16577650871) (lf 134701986136112) (lf 16577650871) (lf 16577650871))) (node (node (lf 6107160603) (lf 900825487919087680) (lf 6107160603) (lf 6107160603)) (node (lf 1107986675685179542) (lf 918828890439909420) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 9224362949183415074970) (lf 8043744303011894837332) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211543) (lf 6125012661583527231496) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1089541) (lf 3490133) (lf 693631313126834188) (lf 1089541)) (node (lf 2885984291) (lf 1008926169741606923) (lf 2885984291) (lf 2885984291)) (node (lf 117111478853827) (lf 8265123228703135580212) (lf 117111478853827) (lf 117111478853827)) (node (lf 108203214782563847118798918) (lf 1130496974085505032) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 7527046286980976582794) (lf 774704907143184412) (lf 6272613645666841002010) (lf 7527046286980976582794)) (node (lf 15637881009) (lf 9150395794262824747036) (lf 15637881009) (lf 15637881009)) (node (lf 5167996997) (lf 1026920777712959542) (lf 5167996997) (lf 5167996997)) (node (lf 17248936113) (lf 1130514567479771162) (lf 17248936113) (lf 17248936113))) (node (node (lf 99516339626131) (lf 954862086109429812) (lf 999895880608301104) (lf 99516339626131)) (node (lf 1369129474381430800) (lf 7379508371979579588652) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14832803989) (lf 8412634141893413404744) (lf 14832803989) (lf 14832803989)) (node (lf 2105533) (lf 138002265882694) (lf 2105533) (lf 2105533))) (node (node (lf 18143888187405) (lf 105560230330375) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711622837) (lf 9150566939844758159404) (lf 16711622837) (lf 16711622837)) (node (lf 53332690034719) (lf 1026937270387376212) (lf 53332690034719) (lf 53332690034719)) (node (lf 3244321) (lf 8191075019440519381000) (lf 3244321) (lf 3244321)))) (node (node (node (lf 11074183301) (lf 3408225) (lf 5682272796012252938260) (lf 11074183301)) (node (lf 10773132750418740527108) (lf 1117015860944044043) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8412670170696942895236) (lf 1116991671688314932) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500738633) (lf 1130485979237498892) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1695903) (lf 1026906486276390940) (lf 999883785980395546) (lf 1695903)) (node (lf 783720904639398026) (lf 7896071240443822080028) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1695823) (lf 900825485704495168) (lf 1695823) (lf 1695823)) (node (lf 2007251) (lf 1130494776941264932) (lf 2007251) (lf 2007251))) (node (node (lf 10256632915856606773254) (lf 1116991671687872523) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 434227) (lf 8412535047308448284716) (lf 434227) (lf 434227)) (node (lf 14430150857) (lf 1026930673317609544) (lf 14430150857) (lf 14430150857)) (node (lf 3252619) (lf 6124949611188743929864) (lf 3252619) (lf 3252619))) (node (node (lf 8117288054694580748428) (lf 1026930672914726919) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 532527) (lf 7379517383576880857140) (lf 532527) (lf 532527)) (node (lf 8265145767599913156766) (lf 1026938369899003990) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3244337) (lf 828755799051681800) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1188989884648439812) (lf 3482023) (lf 747678906701889556) (lf 1188989884648439812)) (node (lf 125905692565637) (lf 126450951569419) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259987013) (lf 900819988146356278) (lf 57729259987013) (lf 57729259987013)) (node (lf 16712016101) (lf 1130494775867523092) (lf 16712016101) (lf 16712016101))) (node (node (lf 11879456909) (lf 819749699509993516) (lf 1044923081460072480) (lf 11879456909)) (node (lf 95119232770189) (lf 9150503880653881835548) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510190665) (lf 8486457142587358347328) (lf 6510190665) (lf 6510190665)) (node (lf 2007221) (lf 134701315047462) (lf 2007221) (lf 2007221))) (node (node (lf 12416458903) (lf 1008906378532012043) (lf 12416458903) (lf 12416458903)) (node (lf 9002857885867424759972) (lf 7527172396562072010796) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2040033) (lf 8412697194487219961932) (lf 2040033) (lf 2040033)) (node (lf 3195149) (lf 7453151213295266594824) (lf 3195149) (lf 3195149))) (node (node (lf 10805829787) (lf 1117004867103031372) (lf 10805829787) (lf 10805829787)) (node (lf 4362477601) (lf 8412580087702768582708) (lf 4362477601) (lf 4362477601)) (node (lf 6913024067) (lf 1117012562409242714) (lf 6913024067) (lf 6913024067)) (node (lf 3244351) (lf 882780298453483528) (lf 3244351) (lf 3244351)))))) (node (node (node (node (node (lf 90117) (lf 3522881) (lf 999873890375745544) (lf 90117)) (node (lf 14966579351) (lf 963886877818667092) (lf 14966579351) (lf 14966579351)) (node (lf 141300197630113) (lf 8043681235024925491252) (lf 141300197630113) (lf 141300197630113)) (node (lf 15504007363) (lf 9150612004428334268512) (lf 15504007363) (lf 15504007363))) (node (node (lf 13490069641) (lf 3506547) (lf 999900282278887444) (lf 13490069641)) (node (lf 10846928735012479320070) (lf 126452897923174) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7047028805) (lf 8043699250522946633782) (lf 7047028805) (lf 7047028805)) (node (lf 16712016073) (lf 134700107087892) (lf 16712016073) (lf 16712016073))) (node (node (lf 1204243) (lf 954857684640038923) (lf 1044936279626416164) (lf 1204243)) (node (lf 846773498580123812) (lf 9150539909450900865052) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1513262256589733904) (lf 8265105220901695832128) (lf 1513262256589733904) (lf 1513262256589733904)) (node (lf 8121147447) (lf 1130534359494672422) (lf 8121147447) (lf 8121147447))) (node (node (lf 1319061) (lf 1035927979182309430) (lf 1319061) (lf 1319061)) (node (lf 1499191) (lf 900814490588217388) (lf 1499191) (lf 1499191)) (node (lf 1558297154224275530) (lf 9150593979034708475980) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162383) (lf 6124994647185017716744) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1138823) (lf 3293515) (lf 666609715362562060) (lf 1138823)) (node (lf 123708011454623) (lf 1008923970718318603) (lf 123708011454623) (lf 123708011454623)) (node (lf 15235375299) (lf 8265096207105371308084) (lf 15235375299) (lf 15235375299)) (node (lf 1099005867797004452) (lf 1130480481410842632) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 81000834017453136398098442) (lf 3506559) (lf 747680006213517334) (lf 81000834017453136398098442)) (node (lf 15637815463) (lf 8043555121041219354652) (lf 15637815463) (lf 15637815463)) (node (lf 99740291233317385855918090) (lf 9150548930943806783542) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030076833871) (lf 1130525562327777302) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 46732801122323) (lf 1116987273641295883) (lf 882806693443436586) (lf 46732801122323)) (node (lf 11879702699) (lf 8486529180390187106332) (lf 11879702699) (lf 11879702699)) (node (lf 14698569875) (lf 8486529200181396406336) (lf 14698569875) (lf 14698569875)) (node (lf 25233924214) (lf 138001864130628) (lf 25233924214) (lf 25233924214))) (node (node (lf 120407060603027) (lf 954868683179196480) (lf 120407060603027) (lf 120407060603027)) (node (lf 136901614297269) (lf 9150539918246993887276) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832853149) (lf 963886876946251860) (lf 14832853149) (lf 14832853149)) (node (lf 3162395) (lf 7453178234893030866952) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1409392645) (lf 3473751) (lf 720652910891106316) (lf 1409392645)) (node (lf 11476967587) (lf 119855828156506) (lf 11476967587) (lf 11476967587)) (node (lf 125907840344261) (lf 981883683269722164) (lf 125907840344261) (lf 125907840344261)) (node (lf 135805726941351) (lf 1103489669972656136) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1187975) (lf 864776894657298443) (lf 828752501724708890) (lf 1187975)) (node (lf 1044931881714614408) (lf 7822239228152575868956) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 5167947789) (lf 1035927978309894198) (lf 5167947789) (lf 5167947789)) (node (lf 17181819056) (lf 1130494776672829472) (lf 17181819056) (lf 17181819056))) (node (node (lf 14295474325) (lf 981883684142137396) (lf 122058139484230) (lf 14295474325)) (node (lf 12953460911) (lf 8412526040109193527340) (lf 12953460911) (lf 12953460911)) (node (lf 47834326425623) (lf 8486457146985404858440) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523735135) (lf 1130525565817438282) (lf 8523735135) (lf 8523735135))) (node (node (lf 88521223397525) (lf 1116998268757737483) (lf 88521223397525) (lf 88521223397525)) (node (lf 417835) (lf 1008900882987483180) (lf 417835) (lf 417835)) (node (lf 69825364451415) (lf 1117009263874359380) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227941) (lf 828752500516749320) (lf 3227941) (lf 3227941)))) (node (node (node (lf 73735) (lf 3359079) (lf 828747003763834900) (lf 73735)) (node (lf 15369281699) (lf 1035953265466703879) (lf 15369281699) (lf 15369281699)) (node (lf 47834058006599) (lf 7822284278442500816950) (lf 47834058006599) (lf 47834058006599)) (node (lf 136904835916005) (lf 1130496974353940492) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 2214731789) (lf 85771235967004) (lf 747685503771656224) (lf 2214731789)) (node (lf 26941055131685) (lf 864776897476165660) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 8043699256020504772672) (lf 5302214727) (lf 5302214727)) (node (lf 2023603) (lf 1130511269615927332) (lf 2023603) (lf 2023603))) (node (node (lf 10671546515) (lf 864791188308672523) (lf 10671546515) (lf 10671546515)) (node (lf 12148170915) (lf 7379562415175108132908) (lf 12148170915) (lf 12148170915)) (node (lf 1843415) (lf 1117002666804592712) (lf 1843415) (lf 1843415)) (node (lf 3350935) (lf 630578719320277000) (lf 3350935) (lf 3350935))) (node (node (lf 1302559) (lf 109958276907015) (lf 1302559) (lf 1302559)) (node (lf 8523358263) (lf 8264961099116549947444) (lf 8523358263) (lf 8523358263)) (node (lf 1843297) (lf 1035945570495938646) (lf 1843297) (lf 1843297)) (node (lf 3391797) (lf 828759097586614280) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 155659) (lf 3227973) (lf 8560199052099731406856) (lf 155659)) (node (lf 53328528777233) (lf 1035944471588290644) (lf 53328528777233) (lf 53328528777233)) (node (lf 1153027620096835744) (lf 900818888634728500) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 7047258211) (lf 1117015861346893920) (lf 7047258211) (lf 7047258211))) (node (node (lf 221195) (lf 3424633) (lf 909808493555925012) (lf 221195)) (node (lf 88859811120685952352403462) (lf 136347495776267) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12101532526851584983048) (lf 918834387998048310) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7181459499) (lf 1130488178931875862) (lf 7181459499) (lf 7181459499))) (node (node (lf 1812127763) (lf 981879286095626284) (lf 8781415882289246978086) (lf 1812127763)) (node (lf 846773498580074636) (lf 8486466129995403804700) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6107603027) (lf 9150548936441364922432) (lf 6107603027) (lf 6107603027)) (node (lf 7986798647) (lf 138000118366250) (lf 7986798647) (lf 7986798647))) (node (node (lf 1319049) (lf 1116992772206690358) (lf 1319049) (lf 1319049)) (node (lf 101717107859607) (lf 7896125292435443646508) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610379350171) (lf 9150611993433217990732) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293455) (lf 7231799291609604079624) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1204363) (lf 3244369) (lf 8781316788803793485836) (lf 1204363)) (node (lf 123705863938193) (lf 1035945571368353878) (lf 123705863938193) (lf 123705863938193)) (node (lf 55530505183301) (lf 8043744285419708792884) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892455) (lf 1130488177992351752) (lf 1892455) (lf 1892455))) (node (node (lf 95118293049477) (lf 109960223064075) (lf 101165136658454) (lf 95118293049477)) (node (lf 12416589989) (lf 9150359765465805717532) (lf 12416589989) (lf 12416589989)) (node (lf 120410282221763) (lf 8486484158687564480566) (lf 120410282221763) (lf 120410282221763)) (node (lf 13503584176538449985582) (lf 1130493676758532122) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 46732801122309) (lf 819754091852234759) (lf 1044936280029069354) (lf 46732801122309)) (node (lf 16040452267) (lf 1035913683316555804) (lf 16040452267) (lf 16040452267)) (node (lf 186922681647124) (lf 1035933474525855808) (lf 186922681647124) (lf 186922681647124)) (node (lf 9445854497302812360888) (lf 138003608961118) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 981871590655615114) (lf 1008911876090232843) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1515703) (lf 8486466138791496826924) (lf 1515703) (lf 1515703)) (node (lf 14832804045) (lf 9150566961834990714964) (lf 14832804045) (lf 14832804045)) (node (lf 3375389) (lf 6125039683181291503624) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630683653) (lf 3440987) (lf 765688907164893196) (lf 4630683653)) (node (lf 12013887651) (lf 1026943867054456843) (lf 12013887651) (lf 12013887651)) (node (lf 125908377247941) (lf 1008905281033994292) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108013067185963174) (lf 1130514566271811592) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 1302667) (lf 954848888546885643) (lf 792718201510559770) (lf 1302667)) (node (lf 1400875) (lf 8486322014807327686684) (lf 1400875) (lf 1400875)) (node (lf 121509793800333) (lf 7527172407557188288576) (lf 121509793800333) (lf 121509793800333)) (node (lf 974899) (lf 138001058627616) (lf 974899) (lf 974899))) (node (node (lf 117108525670533) (lf 1026919680415924276) (lf 1044957171689521246) (lf 117108525670533)) (node (lf 12953460909) (lf 810742499382820908) (lf 12953460909) (lf 12953460909)) (node (lf 12618104422856248672278) (lf 8412679177889687191624) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2105569) (lf 1130534363252768862) (lf 2105569) (lf 2105569))) (node (node (lf 103914386186389) (lf 105562445430848) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953559213) (lf 1026915281496997932) (lf 12953559213) (lf 12953559213)) (node (lf 105785658223678075989245982) (lf 8412697199984778100822) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3227943) (lf 7231871349203642138632) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1122439) (lf 3441003) (lf 6272613642368306118676) (lf 1122439)) (node (lf 11611185285) (lf 125353654567012) (lf 11611185285) (lf 11611185285)) (node (lf 98530627489893313900199942) (lf 8412580088802280210486) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638257865) (lf 137998105100300) (lf 15638257865) (lf 15638257865))) (node (node (lf 3288473609) (lf 85770967695388) (lf 828759099197227040) (lf 3288473609)) (node (lf 3020251173) (lf 7822320292945868685340) (lf 3020251173) (lf 3020251173)) (node (lf 7449731143) (lf 918839884214009920) (lf 7449731143) (lf 7449731143)) (node (lf 1859795) (lf 1130525563267301412) (lf 1859795) (lf 1859795))) (node (node (lf 14429905047) (lf 918834388870463542) (lf 14429905047) (lf 14429905047)) (node (lf 819754100241744018) (lf 8043645201829859950636) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 15101239497) (lf 9150539935839179931724) (lf 15101239497) (lf 15101239497)) (node (lf 3178761) (lf 5682263782215928414216) (lf 3178761) (lf 3178761))) (node (node (lf 6375612447) (lf 1117002668079775816) (lf 6375612447) (lf 6375612447)) (node (lf 1040439) (lf 819754096684089396) (lf 1040439) (lf 1040439)) (node (lf 17248821471) (lf 1008926170412744794) (lf 17248821471) (lf 17248821471)) (node (lf 3522871) (lf 8781442887394336833544) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 548883) (lf 3260743) (lf 5534689831825006821388) (lf 548883)) (node (lf 10625756950164884652048) (lf 1117009263874179083) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 4765294659) (lf 7896125296833490157620) (lf 4765294659) (lf 4765294659)) (node (lf 7047258149) (lf 1117018059967381604) (lf 7047258149) (lf 7047258149))) (node (node (lf 1269899) (lf 3539321) (lf 828747003898052630) (lf 1269899)) (node (lf 127005875298467) (lf 9329164394) (lf 127005875298467) (lf 127005875298467)) (node (lf 127556839309448) (lf 8412670160794827784246) (lf 127556839309448) (lf 127556839309448)) (node (lf 876645) (lf 1130496975025029142) (lf 876645) (lf 876645))) (node (node (lf 10403111059) (lf 1026915282100977708) (lf 909828290939273254) (lf 10403111059)) (node (lf 401455) (lf 8265123215508996046876) (lf 401455) (lf 401455)) (node (lf 6107586627) (lf 981890278997311552) (lf 6107586627) (lf 6107586627)) (node (lf 16712130743) (lf 1130534359763107882) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269787) (lf 100064887291958) (lf 1269787) (lf 1269787)) (node (lf 1107986675685277862) (lf 8486421102795223040044) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 9224371956933029675210) (lf 1117004865827848268) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227925) (lf 8559964864919107715080) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597587) (lf 3375445) (lf 6272586616372495335436) (lf 1597587)) (node (lf 8265006124671624773776) (lf 1117010364661170262) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 97926090784102505085681668) (lf 963869283418030132) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029942616103) (lf 1103473177297993736) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 6346382602072256233604) (lf 126452897726475) (lf 999881586957139990) (lf 6346382602072256233604)) (node (lf 15637880997) (lf 7527082315773431414812) (lf 15637880997) (lf 15637880997)) (node (lf 981896882577490058) (lf 1008906379203444790) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 131407076245678) (lf 138001058578458) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10537312403) (lf 900818890580885556) (lf 101166881488944) (lf 10537312403)) (node (lf 11215908654132681342992) (lf 1116978477951549468) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916741) (lf 105561572851776) (lf 14295916741) (lf 14295916741)) (node (lf 2056381) (lf 1130525565414785092) (lf 2056381) (lf 2056381))) (node (node (lf 18143888236565) (lf 1026926277485690944) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953526453) (lf 8265123224305089069100) (lf 12953526453) (lf 12953526453)) (node (lf 53332690034775) (lf 9150593983432754987092) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522845) (lf 7231844327605877866504) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000375941) (lf 3277151) (lf 999900281742016524) (lf 10000375941)) (node (lf 55528894275619) (lf 123154362876000) (lf 55528894275619) (lf 55528894275619)) (node (lf 8412670172896167502018) (lf 1026919679543509044) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66527500755045) (lf 1130534357481406472) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1433735) (lf 981870486713761803) (lf 1071957876719599642) (lf 1433735)) (node (lf 90068884478223274941366282) (lf 7379562406379015110684) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120960038027404) (lf 8265042170506912530496) (lf 120960038027404) (lf 120960038027404)) (node (lf 1666396739890462770) (lf 1130525562998865952) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1237015) (lf 98963160465419) (lf 1044942872669372484) (lf 1237015)) (node (lf 12953460881) (lf 7822239236948668891180) (lf 12953460881) (lf 12953460881)) (node (lf 16577716439) (lf 9150566955237920948296) (lf 16577716439) (lf 16577716439)) (node (lf 3187075) (lf 5682227753418909384712) (lf 3187075) (lf 3187075))) (node (node (lf 103914386137229) (lf 963880280748900424) (lf 103914386137229) (lf 103914386137229)) (node (lf 12684992669) (lf 94566456573996) (lf 12684992669) (lf 12684992669)) (node (lf 122610245099727) (lf 8412724221582542372950) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244331) (lf 8560036922513145774088) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1188959098322862084) (lf 3285391) (lf 7453205263087864905748) (lf 1188959098322862084)) (node (lf 15369281669) (lf 125352782102539) (lf 15369281669) (lf 15369281669)) (node (lf 98531217821735768159698950) (lf 864791192469504054) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712016101) (lf 1130485979774369812) (lf 16712016101) (lf 16712016101))) (node (node (lf 401425) (lf 810742494416699403) (lf 1044936279357980704) (lf 401425)) (node (lf 3020201997) (lf 9150485866255372320796) (lf 3020201997) (lf 3020201997)) (node (lf 16040845519) (lf 8043735284817523802176) (lf 16040845519) (lf 16040845519)) (node (lf 2040053) (lf 134702523793446) (lf 2040053) (lf 2040053))) (node (node (lf 12416376981) (lf 963870384875814966) (lf 12416376981) (lf 12416376981)) (node (lf 1387137825643986964) (lf 864785693569187884) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 2040021) (lf 963882477557563468) (lf 2040021) (lf 2040021)) (node (lf 3293449) (lf 828743704423596040) (lf 3293449) (lf 3293449))) (node (node (lf 253975) (lf 1035940071326973963) (lf 253975) (lf 253975)) (node (lf 8523276319) (lf 7896071253637961613364) (lf 8523276319) (lf 8523276319)) (node (lf 1859683) (lf 9150612001129799385178) (lf 1859683) (lf 1859683)) (node (lf 3473723) (lf 999900281473581064) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1138821) (lf 3490121) (lf 6124985642184786214924) (lf 1138821)) (node (lf 106113677910173) (lf 981902375571374166) (lf 106113677910173) (lf 106113677910173)) (node (lf 13624713411) (lf 918833287144243252) (lf 13624713411) (lf 13624713411)) (node (lf 128108474425541) (lf 126452293779558) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 42334217805837) (lf 3359103) (lf 720658408449245206) (lf 42334217805837)) (node (lf 11208532105) (lf 7084324429206577840156) (lf 11208532105) (lf 11208532105)) (node (lf 58829979639883) (lf 8043744286519220420662) (lf 58829979639883) (lf 58829979639883)) (node (lf 827437) (lf 1130511268676403222) (lf 827437) (lf 827437))) (node (node (lf 7748434236364146507923) (lf 1035922481624170540) (lf 909818389160575014) (lf 7748434236364146507923)) (node (lf 7449468971) (lf 9150566931048665137180) (lf 7449468971) (lf 7449468971)) (node (lf 14698602707) (lf 8486511185782886891584) (lf 14698602707) (lf 14698602707)) (node (lf 1117028512710705334) (lf 138000521019440) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 6107127827) (lf 918839882200645639) (lf 6107127827) (lf 6107127827)) (node (lf 1107986125593821334) (lf 8043735273822407524396) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9224371956382669815962) (lf 8265105231896812109908) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227927) (lf 6272586614173472079880) (lf 3227927) (lf 3227927)))) (node (node (node (lf 872488965) (lf 3539285) (lf 7453178237092054122508) (lf 872488965)) (node (lf 2886000675) (lf 1008926172627337306) (lf 2886000675) (lf 2886000675)) (node (lf 125907571876035) (lf 8412697181293080428596) (lf 125907571876035) (lf 125907571876035)) (node (lf 108203214782563847118798886) (lf 1103478674856214536) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7527046286980775231620) (lf 810733698323546123) (lf 828750302701420570) (lf 7527046286980775231620)) (node (lf 15637815433) (lf 810733703289798684) (lf 15637815433) (lf 15637815433)) (node (lf 5167996941) (lf 9150611981338590085174) (lf 5167996941) (lf 5167996941)) (node (lf 17248886961) (lf 1130525562596212762) (lf 17248886961) (lf 17248886961))) (node (node (lf 117108525670547) (lf 954862082686615563) (lf 107764488126532) (lf 117108525670547)) (node (lf 11879702701) (lf 7527082324569524437036) (lf 11879702701) (lf 11879702701)) (node (lf 14295802005) (lf 918844282260521032) (lf 14295802005) (lf 14295802005)) (node (lf 2007261) (lf 138003608223814) (lf 2007261) (lf 2007261))) (node (node (lf 1279039888305635348) (lf 105562176831552) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1581241) (lf 981879285223211052) (lf 1581241) (lf 1581241)) (node (lf 69825498701911) (lf 9150611997831264501844) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277089) (lf 8560009900915381501960) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221666949) (lf 3440993) (lf 675621312663830548) (lf 13221666949)) (node (lf 10773348923200854310916) (lf 1117015862219309152) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412670172895966150788) (lf 98964503085108) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1621353597059760200) (lf 1130488178260787212) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1695919) (lf 1035913685262712860) (lf 1044919782925189146) (lf 1695919)) (node (lf 95669055742090) (lf 8043645193033766928412) (lf 95669055742090) (lf 95669055742090)) (node (lf 647243) (lf 9150485886046581620800) (lf 647243) (lf 647243)) (node (lf 2007219) (lf 1130496975964553252) (lf 2007219) (lf 2007219))) (node (node (lf 10256777031044682629126) (lf 98964502642695) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3557187603) (lf 8486322023603420708908) (lf 3557187603) (lf 3557187603)) (node (lf 16711868629) (lf 9150611991234194735176) (lf 16711868629) (lf 16711868629)) (node (lf 3260675) (lf 6272523563778688778248) (lf 3260675) (lf 3260675))) (node (node (lf 8117414157133615939732) (lf 1026930675263766600) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 532511) (lf 7527091336166825705524) (lf 532511) (lf 532511)) (node (lf 1008928926708973726) (lf 9150611998930776129622) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3260721) (lf 7231889363602151653384) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1188989885118226438) (lf 3359091) (lf 8191102047635353419796) (lf 1188989885118226438)) (node (lf 125906229436549) (lf 126453166194790) (lf 125906229436549) (lf 125906229436549)) (node (lf 40136939708425) (lf 9150485880549023481910) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241481) (lf 1130496974890811412) (lf 15638241481) (lf 15638241481))) (node (node (lf 10805715081) (lf 900814492534374444) (lf 828753601907441700) (lf 10805715081)) (node (lf 103915460059277) (lf 918820094346887196) (lf 103915460059277) (lf 103915460059277)) (node (lf 6510157841) (lf 954868681233039424) (lf 6510157841) (lf 6510157841)) (node (lf 2023543) (lf 137999849930790) (lf 2023543) (lf 2023543))) (node (node (lf 1319063) (lf 1026920777309929479) (lf 1319063) (lf 1319063)) (node (lf 9002857885867424759956) (lf 7822320301741961707564) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2040009) (lf 981896876067078220) (lf 2040009) (lf 2040009)) (node (lf 3244301) (lf 8191020976244990836744) (lf 3244301) (lf 3244301))) (node (node (lf 10805829783) (lf 112158642372615) (lf 10805829783) (lf 10805829783)) (node (lf 175926222913568) (lf 8486367063997741006900) (lf 175926222913568) (lf 175926222913568)) (node (lf 6913024035) (lf 119855224012890) (lf 6913024035) (lf 6913024035)) (node (lf 3277119) (lf 7453367386077380771848) (lf 3277119) (lf 3277119)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 1044909887320539144) (lf 155653)) (node (lf 999887088878043286) (lf 981901273039798283) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 869298094524989600) (lf 8265042163909842763828) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15504007331) (lf 1026943868799320160) (lf 15504007331) (lf 15504007331))) (node (node (lf 1646729) (lf 3252619) (lf 1044936278552674324) (lf 1646729)) (node (lf 10847144907794593103878) (lf 126452293746699) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4899512329) (lf 8412634131997808754742) (lf 4899512329) (lf 4899512329)) (node (lf 7449960523) (lf 137998641971220) (lf 7449960523) (lf 7449960523))) (node (node (lf 1543675923) (lf 954857688331354156) (lf 999889283538534436) (lf 1543675923)) (node (lf 792728653582860428) (lf 954848891365916700) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1513262256589701136) (lf 8412679173491640680512) (lf 1513262256589701136) (lf 1513262256589701136)) (node (lf 8523800679) (lf 1130500274902138922) (lf 8523800679) (lf 8523800679))) (node (node (lf 1220745) (lf 100062672109575) (lf 1220745) (lf 1220745)) (node (lf 30239992635415) (lf 9150485875051465343020) (lf 30239992635415) (lf 30239992635415)) (node (lf 1558297154224275482) (lf 1008918475173527628) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211535) (lf 6272568599774962565128) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1204359) (lf 3342667) (lf 7453151215494289850380) (lf 1204359)) (node (lf 10805813393) (lf 1008923973604081750) (lf 10805813393) (lf 10805813393)) (node (lf 1613893) (lf 954862084163272756) (lf 1613893) (lf 1613893)) (node (lf 9003056068993060733092) (lf 1130484879457419272) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 95118293082253) (lf 98965106622475) (lf 8191102048734865047574) (lf 95118293082253)) (node (lf 12416508041) (lf 8264916049926136627228) (lf 12416508041) (lf 12416508041)) (node (lf 99740291233317385788735498) (lf 963870384271835190) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826438291535) (lf 1130531059885998102) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 29139004465157) (lf 1116987274916986924) (lf 101166478835754) (lf 29139004465157)) (node (lf 11879702695) (lf 1026906484061798428) (lf 11879702695) (lf 11879702695)) (node (lf 1744981) (lf 1026926275271098432) (lf 1744981) (lf 1744981)) (node (lf 25233924200) (lf 16443179078) (lf 25233924200) (lf 25233924200))) (node (node (lf 120407194820755) (lf 954868679756480523) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953526455) (lf 954857687458938924) (lf 12953526455) (lf 12953526455)) (node (lf 15101305045) (lf 8265123246295321624660) (lf 15101305045) (lf 15101305045)) (node (lf 3195163) (lf 8191047997842755108872) (lf 3195163) (lf 3195163)))) (node (node (node (lf 2483134469) (lf 3490135) (lf 7453205258689818394636) (lf 2483134469)) (node (lf 12013838499) (lf 119855223881739) (lf 12013838499) (lf 12013838499)) (node (lf 125908377215173) (lf 8412724202890844700724) (lf 125908377215173) (lf 125908377215173)) (node (lf 1108016365787996386) (lf 134699301781512) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 1302673) (lf 900805696441352220) (lf 828753601236353050) (lf 1302673)) (node (lf 1044936279761125512) (lf 7896026204447548293148) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 630797) (lf 1116992771199942710) (lf 630797) (lf 630797)) (node (lf 17181769904) (lf 1130496975696117792) (lf 17181769904) (lf 17181769904))) (node (node (lf 12147925125) (lf 1008905281637974068) (lf 127555697705030) (lf 12147925125)) (node (lf 12953460909) (lf 8486313016404165951532) (lf 12953460909) (lf 12953460909)) (node (lf 52232641372183) (lf 954873079279550536) (lf 52232641372183) (lf 52232641372183)) (node (lf 1720444884563640414) (lf 1130531063375659082) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 88521223397517) (lf 1116998270033264704) (lf 88521223397517) (lf 88521223397517)) (node (lf 352283) (lf 8486529189186280128556) (lf 352283) (lf 352283)) (node (lf 69825364418639) (lf 116556689129556) (lf 69825364418639) (lf 69825364418639)) (node (lf 3309861) (lf 6272640657369000624136) (lf 3309861) (lf 3309861)))) (node (node (node (lf 188423) (lf 3457383) (lf 7231817312605183361044) (lf 188423)) (node (lf 125905692565667) (lf 1035953265466703883) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630687899719) (lf 7896071254737473241142) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108608659657) (lf 1130500272888872972) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 3288473613) (lf 1116978478555529244) (lf 8191102054232423186464) (lf 3288473613)) (node (lf 26941055131661) (lf 9150449837458353291292) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 8265060184905422045248) (lf 6375989323) (lf 6375989323)) (node (lf 2056419) (lf 134701180829732) (lf 2056419) (lf 2056419))) (node (node (lf 12282159251) (lf 864791193341919286) (lf 12282159251) (lf 12282159251)) (node (lf 12148170899) (lf 7527136367765052981292) (lf 12148170899) (lf 12148170899)) (node (lf 16711868617) (lf 109959619362888) (lf 16711868617) (lf 16711868617)) (node (lf 3514795) (lf 8190984947447971807240) (lf 3514795) (lf 3514795))) (node (node (lf 2214846491) (lf 109960223342664) (lf 2214846491) (lf 2214846491)) (node (lf 8523358255) (lf 8412535051706494795828) (lf 8523358255) (lf 8523358255)) (node (lf 6510338081) (lf 117656200757334) (lf 6510338081) (lf 6510338081)) (node (lf 3424565) (lf 7231916385199915925512) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 286731) (lf 3162439) (lf 8781559980984648679432) (lf 286731)) (node (lf 53330676293661) (lf 1035944469373550603) (lf 53330676293661) (lf 53330676293661)) (node (lf 1153027619828400288) (lf 9150485879449511854132) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 6778806309) (lf 1035953265735155812) (lf 6778806309) (lf 6778806309))) (node (node (lf 352267) (lf 3449251) (lf 999880487445512212) (lf 352267)) (node (lf 12282290339) (lf 136348770959466) (lf 12282290339) (lf 12282290339)) (node (lf 15638012101) (lf 7896161326730020814902) (lf 15638012101) (lf 15638012101)) (node (lf 7181262891) (lf 1130491477466808342) (lf 7181262891) (lf 7181262891))) (node (node (lf 10134659219) (lf 1008900883591462956) (lf 828759099599880230) (lf 10134659219)) (node (lf 1433647) (lf 963856089278496796) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 963875881829974080) (lf 6107619411) (lf 6107619411)) (node (lf 7986667575) (lf 1130514568553513002) (lf 7986667575) (lf 7986667575))) (node (node (lf 1515681) (lf 1116992772475125814) (lf 1515681) (lf 1515681)) (node (lf 100617327796375) (lf 8043699245025388494892) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245066955) (lf 1026932873683042380) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326223) (lf 675614715594063880) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335435) (lf 3260753) (lf 5682272791614206427148) (lf 1335435)) (node (lf 123708011454621) (lf 117654858416139) (lf 123708011454621) (lf 123708011454621)) (node (lf 55531042054213) (lf 8265105214304626065460) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029942616163) (lf 1130491476527284232) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 112710479093893) (lf 112159246352395) (lf 999900282413105174) (lf 112710479093893)) (node (lf 11879620745) (lf 774704906270769180) (lf 11879620745) (lf 11879620745)) (node (lf 8043708269824413548682) (lf 981884781439172662) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13503584176538181550126) (lf 1130494776270176282) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10182836931262867980292) (lf 819754091852234763) (lf 1071957877793341482) (lf 10182836931262867980292)) (node (lf 16040452263) (lf 1035913684658733084) (lf 16040452263) (lf 16040452263)) (node (lf 1531270608053633044) (lf 9150620994035402981440) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2056411) (lf 134705745166440) (lf 2056411) (lf 2056411))) (node (node (lf 981870491076804746) (lf 1026926274868150279) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 16711622839) (lf 963864885371519020) (lf 16711622839) (lf 16711622839)) (node (lf 14832803997) (lf 981901275455766612) (lf 14832803997) (lf 14832803997)) (node (lf 3391773) (lf 6272613635771236352008) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630814725) (lf 3490139) (lf 7453250294686092181516) (lf 4630814725)) (node (lf 15235113123) (lf 1026943869671735392) (lf 15235113123) (lf 15235113123)) (node (lf 117111747289221) (lf 8486529193584326639668) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108016365787996326) (lf 1130525561388253192) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 1433739) (lf 963856091224653852) (lf 101165405093914) (lf 1433739)) (node (lf 3154485291) (lf 819740901202378780) (lf 3154485291) (lf 3154485291)) (node (lf 120960038027460) (lf 7822320312737077985344) (lf 120960038027460) (lf 120960038027460)) (node (lf 811091) (lf 134700912394272) (lf 811091) (lf 811091))) (node (node (lf 117110136348821) (lf 1035926879402246196) (lf 1071984267011932264) (lf 117110136348821)) (node (lf 11879686289) (lf 7084369473998944649260) (lf 11879686289) (lf 11879686289)) (node (lf 12618104419007622332438) (lf 8486466154184659615816) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2105537) (lf 1130534363923857512) (lf 2105537) (lf 2105537))) (node (node (lf 121506572230805) (lf 918844284475113544) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953559197) (lf 1035922479409578028) (lf 12953559197) (lf 12953559197)) (node (lf 123710025195735) (lf 981902373625217110) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260711) (lf 747672309632122888) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1237127) (lf 3457387) (lf 828750302298767380) (lf 1237127)) (node (lf 15369347237) (lf 1117018059967332363) (lf 15369347237) (lf 15369347237)) (node (lf 98531217785703672605851654) (lf 8486367065097252634678) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908967) (lf 1130514566540247052) (lf 1908967) (lf 1908967))) (node (node (lf 139273) (lf 85770362912779) (lf 792721500045443104) (lf 139273)) (node (lf 26941055082509) (lf 8412616103305648078876) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 9150503900445091135552) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 1130534359360454692) (lf 1859763) (lf 1859763))) (node (node (lf 118209782145171) (lf 954863182198259719) (lf 118209782145171) (lf 118209782145171)) (node (lf 1482805) (lf 8265006130714777223212) (lf 1482805) (lf 1482805)) (node (lf 16711950549) (lf 954875279644983372) (lf 16711950549) (lf 16711950549)) (node (lf 3211529) (lf 5903624711100845686792) (lf 3211529) (lf 3211529))) (node (node (lf 2080595991) (lf 109960223506504) (lf 2080595991) (lf 2080595991)) (node (lf 1040431) (lf 7379562419573154644020) (lf 1040431) (lf 1040431)) (node (lf 15101321377) (lf 9150593986731289870426) (lf 15101321377) (lf 15101321377)) (node (lf 3359035) (lf 882806691161735176) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548899) (lf 3293511) (lf 5682263784414951669772) (lf 548899)) (node (lf 87046201075363972919820304) (lf 1117009265149542484) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5033730115) (lf 8043699249423435006004) (lf 5033730115) (lf 5033730115)) (node (lf 57731139018789) (lf 125352782151780) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1400971) (lf 3187075) (lf 693636810684973078) (lf 1400971)) (node (lf 8486322024707295297670) (lf 136348502573176) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 8486457137089800208438) (lf 1663051) (lf 1663051)) (node (lf 876621) (lf 1130500273559961622) (lf 876621) (lf 876621))) (node (node (lf 12013723795) (lf 1026915282369413164) (lf 999900283486847014) (lf 12013723795)) (node (lf 7449485359) (lf 8412697168098940895260) (lf 7449485359) (lf 7449485359)) (node (lf 14698586323) (lf 9150566950839874437184) (lf 14698586323) (lf 14698586323)) (node (lf 16577781975) (lf 134702523875376) (lf 16577781975) (lf 16577781975))) (node (node (lf 50029725442067) (lf 900825487650652224) (lf 50029725442067) (lf 50029725442067)) (node (lf 1107986675685277846) (lf 918828889097732140) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 9224371956933029675162) (lf 112158642618444) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3277077) (lf 8781325793804024987656) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597603) (lf 3391829) (lf 828747003226963980) (lf 1597603)) (node (lf 1335331) (lf 117656804900950) (lf 1335331) (lf 1335331)) (node (lf 97926681079912863791333380) (lf 9150548929844295155764) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273252903) (lf 1130494775062216712) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7526974222789667537028) (lf 774704906874748956) (lf 1044917583901933590) (lf 7526974222789667537028)) (node (lf 15637717129) (lf 8412526031313100505116) (lf 15637717129) (lf 15637717129)) (node (lf 981897982089117834) (lf 1008906380545622070) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17248936169) (lf 1130511268944838682) (lf 17248936169) (lf 17248936169))) (node (node (lf 12147925139) (lf 900818886352863243) (lf 999900284157935664) (lf 12147925139)) (node (lf 1369121227842879504) (lf 6715425585324827770924) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14295916693) (lf 1116998269160849472) (lf 14295916693) (lf 14295916693)) (node (lf 2105589) (lf 1130534361507938372) (lf 2105589) (lf 2105589))) (node (node (lf 18143888236557) (lf 1035933476472012864) (lf 18143888236557) (lf 18143888236557)) (node (lf 136902151184565) (lf 8412697176895033917484) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332690034767) (lf 1008922873220038740) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178785) (lf 720650711867850760) (lf 3178785) (lf 3178785)))) (node (node (node (lf 11074117765) (lf 3318163) (lf 1044936278015803404) (lf 11074117765)) (node (lf 55528894341157) (lf 123152416636939) (lf 55528894341157) (lf 55528894341157)) (node (lf 7822338331541218279556) (lf 1035926877456089140) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731273498697) (lf 1103463281961631756) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1695879) (lf 1026906486007955484) (lf 882790194058133530) (lf 1695879)) (node (lf 96218878664867) (lf 7527136358968959959068) (lf 96218878664867) (lf 96218878664867)) (node (lf 990904631520952460) (lf 8412616123096857378880) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023669) (lf 1130531060557086752) (lf 2023669) (lf 2023669))) (node (node (lf 47832446984211) (lf 98965375500340) (lf 1071967769371164742) (lf 47832446984211)) (node (lf 1466419) (lf 7896026213243641315372) (lf 1466419) (lf 1466419)) (node (lf 14967038103) (lf 981894678385999944) (lf 14967038103) (lf 14967038103)) (node (lf 3195139) (lf 5903588682303826657288) (lf 3195139) (lf 3195139))) (node (node (lf 121506572181645) (lf 981894675969933323) (lf 121506572181645) (lf 121506572181645)) (node (lf 864795044384964764) (lf 1116987274044571692) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 122610245099679) (lf 1008923972731666518) (lf 122610245099679) (lf 122610245099679)) (node (lf 3178801) (lf 8781397851398063046664) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9740205138888510980100) (lf 3309935) (lf 738671707447132180) (lf 9740205138888510980100)) (node (lf 99517413499013) (lf 125353654730852) (lf 99517413499013) (lf 99517413499013)) (node (lf 1646665) (lf 7822320307239519846454) (lf 1646665) (lf 1646665)) (node (lf 15638241481) (lf 1130491477332590612) (lf 15638241481) (lf 15638241481))) (node (node (lf 9731940489) (lf 810742500255236140) (lf 882793492593016864) (lf 9731940489)) (node (lf 97318390292645) (lf 900805695837372444) (lf 97318390292645) (lf 97318390292645)) (node (lf 130856783569098) (lf 8265096213702441074752) (lf 130856783569098) (lf 130856783569098)) (node (lf 2007269) (lf 138001058676774) (lf 2007269) (lf 2007269))) (node (node (lf 1237141) (lf 981884783653765174) (lf 1237141) (lf 1237141)) (node (lf 169328347742228) (lf 9150449846254446313516) (lf 169328347742228) (lf 169328347742228)) (node (lf 16711950537) (lf 963882478899740748) (lf 16711950537) (lf 16711950537)) (node (lf 3326217) (lf 7231790284410349322248) (lf 3326217) (lf 3326217))) (node (node (lf 6375596055) (lf 112159515033676) (lf 6375596055) (lf 6375596055)) (node (lf 11732696719620319854622) (lf 8043645206227906461748) (lf 11732696719620319854622) (lf 11732696719620319854622)) (node (lf 6913040483) (lf 1026940570264436826) (lf 6913040483) (lf 6913040483)) (node (lf 3506491) (lf 1044936277747367944) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 6272559594774731063308) (lf 1204357)) (node (lf 123705863954589) (lf 981902372551442443) (lf 123705863954589) (lf 123705863954589)) (node (lf 14161584323) (lf 9150503893848021368884) (lf 14161584323) (lf 14161584323)) (node (lf 125909316706469) (lf 1117019159881777254) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 80999653353768227677749252) (lf 3383707) (lf 8560009908611962896406) (lf 80999653353768227677749252)) (node (lf 15637733541) (lf 7379472334386467536924) (lf 15637733541) (lf 15637733541)) (node (lf 58829979607107) (lf 8265105215404137693238) (lf 58829979607107) (lf 58829979607107)) (node (lf 630829) (lf 134700241305622) (lf 630829) (lf 630829))) (node (node (lf 1220629) (lf 94567060553772) (lf 999890383050162214) (lf 1220629)) (node (lf 385063) (lf 981870489130188828) (lf 385063) (lf 385063)) (node (lf 14430134467) (lf 1008911876761583680) (lf 14430134467) (lf 14430134467)) (node (lf 2039929) (lf 1130514568956166192) (lf 2039929) (lf 2039929))) (node (node (lf 85232590831888008332066826) (lf 918839882200645643) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115288719541) (lf 8265096202707324796972) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101305051) (lf 8486466160781729382484) (lf 15101305051) (lf 15101305051)) (node (lf 3277079) (lf 828747002958528520) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1409359877) (lf 3359063) (lf 6272613637970259607564) (lf 1409359877)) (node (lf 3422871587) (lf 1035947767908483083) (lf 3422871587) (lf 3422871587)) (node (lf 117111747289283) (lf 8486484157588052852788) (lf 117111747289283) (lf 117111747289283)) (node (lf 108203214755541699262988326) (lf 1130500272620437512) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 385035) (lf 810733704162213916) (lf 7231844337501482516506) (lf 385035)) (node (lf 15637880969) (lf 7084369465202851627036) (lf 15637880969) (lf 15637880969)) (node (lf 42336231399437) (lf 1026920779055136822) (lf 42336231399437) (lf 42336231399437)) (node (lf 17181819112) (lf 1130531060154433562) (lf 17181819112) (lf 17181819112))) (node (node (lf 117110136283283) (lf 963869285364187188) (lf 1044942878038360132) (lf 117110136283283)) (node (lf 11879702701) (lf 7822230229749414133804) (lf 11879702701) (lf 11879702701)) (node (lf 121510330671253) (lf 9150503904843137646664) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007229) (lf 134705744511046) (lf 2007229) (lf 2007229))) (node (node (lf 1279039888305635340) (lf 105560230330379) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 16711688377) (lf 8412724198492798189612) (lf 16711688377) (lf 16711688377)) (node (lf 53332690001951) (lf 1026937271729553492) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326241) (lf 8781370829800298774536) (lf 3326241) (lf 3326241)))) (node (node (node (lf 13221798021) (lf 3490145) (lf 8559964871516177481748) (lf 13221798021)) (node (lf 10773348927598900822020) (lf 123154363039840) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412670172896167501956) (lf 1116991672091082804) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1621361843598311496) (lf 1130491476795719692) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 7600842271574581133446) (lf 1035913683047514123) (lf 828752502127362080) (lf 7600842271574581133446)) (node (lf 94569476931722) (lf 8265006121918684200988) (lf 94569476931722) (lf 94569476931722)) (node (lf 647239) (lf 900825487046672448) (lf 647239) (lf 647239)) (node (lf 2056439) (lf 1130500274499485732) (lf 2056439) (lf 2056439))) (node (node (lf 10256777044238822162438) (lf 98965107228724) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 450611) (lf 819749697295401004) (lf 450611) (lf 450611)) (node (lf 1761493) (lf 1026930674659786824) (lf 1761493) (lf 1761493)) (node (lf 3293443) (lf 6493884492663606050824) (lf 3293443) (lf 3293443))) (node (node (lf 8117414157133615939724) (lf 1026930672914726923) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1040449) (lf 7822239241346715402292) (lf 1040449) (lf 1040449)) (node (lf 1008928926708908190) (lf 1026938371241181270) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309873) (lf 765686708141637640) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1122437) (lf 3391859) (lf 828755799856988180) (lf 1122437)) (node (lf 8412526040113556504708) (lf 1117019160485757030) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047028807) (lf 900819989488533558) (lf 7047028807) (lf 7047028807)) (node (lf 16712016073) (lf 1130500273425743892) (lf 16712016073) (lf 16712016073))) (node (node (lf 11879456905) (lf 900814492802809900) (lf 828755800930730020) (lf 11879456905)) (node (lf 97318390243469) (lf 7896161312436369653788) (lf 97318390243469) (lf 97318390243469)) (node (lf 1513262256589733960) (lf 9150539929242110165056) (lf 1513262256589733960) (lf 1513262256589733960)) (node (lf 8523817079) (lf 1130514568285077542) (lf 8523817079) (lf 8523817079))) (node (node (lf 1237129) (lf 1026920777309929483) (lf 1237129) (lf 1237129)) (node (lf 9002839869819446395028) (lf 8265042159511796252716) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1117015867253227720) (lf 981896877409255500) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 3260685) (lf 8559955857719852957704) (lf 3260685) (lf 3260685))) (node (node (lf 14966595743) (lf 112158642372619) (lf 14966595743) (lf 14966595743)) (node (lf 106115557171361) (lf 864790091615698996) (lf 106115557171361) (lf 106115557171361)) (node (lf 15504023779) (lf 1117012562812010586) (lf 15504023779) (lf 15504023779)) (node (lf 3350935) (lf 8191237149027105013768) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 286725) (lf 3178821) (lf 1071931485487415304) (lf 286725)) (node (lf 1318945) (lf 1008922873824018516) (lf 1318945) (lf 1318945)) (node (lf 1153027620096901296) (lf 8412616116499787612212) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1035953273856082082) (lf 1035951068054077536) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 1138699) (lf 3375481) (lf 882786895523250196) (lf 1138699)) (node (lf 10847144912192639614982) (lf 126453166358630) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729259970569) (lf 8486421108292781178934) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960491) (lf 1130514567077117972) (lf 7449960491) (lf 7449960491))) (node (node (lf 1812111379) (lf 963864884028997643) (lf 828755801064947750) (lf 1812111379)) (node (lf 846773498580123788) (lf 8043744272225569259548) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1728595) (lf 8486466149786613104704) (lf 1728595) (lf 1728595)) (node (lf 8523800663) (lf 138001058709546) (lf 8523800663) (lf 8523800663))) (node (node (lf 1515669) (lf 100062672109579) (lf 1515669) (lf 1515669)) (node (lf 3691307031) (lf 900814491930394668) (lf 3691307031) (lf 3691307031)) (node (lf 1558297154224209946) (lf 8486529206778466173004) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244303) (lf 6493929528659879837704) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335431) (lf 3178833) (lf 8191020978444014092300) (lf 1335431)) (node (lf 12953329821) (lf 1035945571099918422) (lf 12953329821) (lf 12953329821)) (node (lf 55530236715075) (lf 9150539922645040398388) (lf 55530236715075) (lf 55530236715075)) (node (lf 1099004218327990436) (lf 1103464381204840456) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 112710479126669) (lf 100064618266635) (lf 792716002487304214) (lf 112710479126669)) (node (lf 15637880999) (lf 8412490002516081475612) (lf 15637880999) (lf 15637880999)) (node (lf 113813212455107) (lf 8265123229802647207990) (lf 113813212455107) (lf 113813212455107)) (node (lf 69826438291503) (lf 1130534358420930582) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 46731190509573) (lf 94566456066059) (lf 909828291207708714) (lf 46731190509573)) (node (lf 16040468655) (lf 9150611967044938924060) (lf 16040468655) (lf 16040468655)) (node (lf 46734814781461) (lf 9150611986836148224064) (lf 46734814781461) (lf 46734814781461)) (node (lf 17249018089) (lf 16845832262) (lf 17249018089) (lf 17249018089))) (node (node (lf 711654513434574986) (lf 963875882433953856) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12953526455) (lf 8043744281021662281772) (lf 12953526455) (lf 12953526455)) (node (lf 15101305037) (lf 8412697198885266473044) (lf 15101305037) (lf 15101305037)) (node (lf 3244315) (lf 8559982879317617229832) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4630618117) (lf 3359067) (lf 828753600296828940) (lf 4630618117)) (node (lf 15235063971) (lf 119856096591962) (lf 15235063971) (lf 15235063971)) (node (lf 117111478853765) (lf 1008905279691817012) (lf 117111478853765) (lf 117111478853765)) (node (lf 9076870068535266394278) (lf 137997836664840) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1433745) (lf 918820094950866972) (lf 747682205236772890) (lf 1433745)) (node (lf 1044936280432230536) (lf 8264961085922410414108) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 112713566560397) (lf 100064014712886) (lf 112713566560397) (lf 112713566560397)) (node (lf 974947) (lf 1130500274231050272) (lf 974947) (lf 974947))) (node (node (lf 14295408773) (lf 1026919677798285319) (lf 130854232637510) (lf 14295408773)) (node (lf 11879686289) (lf 810742498040643628) (lf 11879686289) (lf 11879686289)) (node (lf 65426780905495) (lf 9150539933640156676168) (lf 65426780905495) (lf 65426780905495)) (node (lf 2105593) (lf 1130534361910591562) (lf 2105593) (lf 2105593))) (node (node (lf 103914654638235) (lf 105562176995392) (lf 103914654638235) (lf 103914654638235)) (node (lf 172626681348122) (lf 1026915280154820652) (lf 172626681348122) (lf 172626681348122)) (node (lf 105784551419033653416149022) (lf 1117009264277127252) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162407) (lf 6494001586253917896712) (lf 3162407) (lf 3162407)))) (node (node (node (lf 319495) (lf 3228009) (lf 693635711173345300) (lf 319495)) (node (lf 125906229436579) (lf 1035953267949748324) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630687883331) (lf 8043645207327418089526) (lf 56630687883331) (lf 56630687883331)) (node (lf 15638257893) (lf 138001058463756) (lf 15638257893) (lf 15638257893))) (node (node (lf 139277) (lf 1116978477548142603) (lf 828755800662294560) (lf 139277)) (node (lf 3288703019) (lf 864776898818342940) (lf 3288703019) (lf 3288703019)) (node (lf 7449731147) (lf 8412634137495366893632) (lf 7449731147) (lf 7449731147)) (node (lf 2056403) (lf 137999715713060) (lf 2056403) (lf 2056403))) (node (node (lf 14429642899) (lf 900819990092513334) (lf 14429642899) (lf 14429642899)) (node (lf 12282388643) (lf 7822284272944942678060) (lf 12282388643) (lf 12282388643)) (node (lf 1761481) (lf 1117002667207360584) (lf 1761481) (lf 1761481)) (node (lf 3547567) (lf 8559919828922833928200) (lf 3547567) (lf 3547567))) (node (node (lf 2214846487) (lf 109960491778120) (lf 2214846487) (lf 2214846487)) (node (lf 8523358239) (lf 8486322028001467220020) (lf 8523358239) (lf 8523358239)) (node (lf 193520556818464) (lf 1117010363788755030) (lf 193520556818464) (lf 193520556818464)) (node (lf 3506485) (lf 792708305905909768) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 548875) (lf 3211591) (lf 8560289124092278980616) (lf 548875)) (node (lf 53330676293649) (lf 116557561544788) (lf 53330676293649) (lf 53330676293649)) (node (lf 9445602263833815416992) (lf 900818889976905780) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 55531981545509) (lf 9150621013826612281444) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 614411) (lf 3473785) (lf 1044916484390305812) (lf 614411)) (node (lf 12282355879) (lf 8456585223) (lf 12282355879) (lf 12282355879)) (node (lf 13490495625) (lf 8043735279319965663286) (lf 13490495625) (lf 13490495625)) (node (lf 61030076604459) (lf 1130493676490096662) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10403094675) (lf 1008900880973791243) (lf 882806693175001126) (lf 10403094675)) (node (lf 3288719403) (lf 9150548916650155622428) (lf 3288719403) (lf 3288719403)) (node (lf 5839151171) (lf 8265123235300205346880) (lf 5839151171) (lf 5839151171)) (node (lf 16712130791) (lf 1130525563669954602) (lf 16712130791) (lf 16712130791))) (node (node (lf 1515657) (lf 100064618856502) (lf 1515657) (lf 1515657)) (node (lf 135801968320663) (lf 8265060173910305767468) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245001371) (lf 1035940071595622476) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178773) (lf 7453160220494521352200) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597579) (lf 3293521) (lf 828744804203675660) (lf 1597579)) (node (lf 12953329809) (lf 1117010364392734806) (lf 12953329809) (lf 12953329809)) (node (lf 55530236715013) (lf 8412679166894570913844) (lf 55530236715013) (lf 55530236715013)) (node (lf 57731273482311) (lf 1103472077786349576) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 112711552835717) (lf 117656804573195) (lf 1044936278686892054) (lf 112711552835717)) (node (lf 15637815461) (lf 6715425576528734748700) (lf 15637815461) (lf 15637815461)) (node (lf 927853687049044106) (lf 981884782781349942) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16040911055) (lf 1130496975293464602) (lf 16040911055) (lf 16040911055))) (node (node (lf 10182981046450943836164) (lf 864790093561856052) (lf 1071950177185087530) (lf 10182981046450943836164)) (node (lf 1450033) (lf 1116978477548781596) (lf 1450033) (lf 1450033)) (node (lf 1531270608053633044) (lf 1035933475868033088) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2105595) (lf 138004280049768) (lf 2105595) (lf 2105595))) (node (node (lf 981871590588432522) (lf 1026926277217255488) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 16711622839) (lf 9150548925446248644652) (lf 16711622839) (lf 16711622839)) (node (lf 14832738461) (lf 8412724220483030745172) (lf 14832738461) (lf 14832738461)) (node (lf 3440925) (lf 6493974564656153624584) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9463472261) (lf 3539291) (lf 882806691430170636) (lf 9463472261)) (node (lf 8338730055520019054755) (lf 1035951068658057312) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840311429) (lf 1026919678201331764) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108016365720846502) (lf 1103509461182251016) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1695883) (lf 963856087935844363) (lf 999900282681540634) (lf 1695883)) (node (lf 7181017131) (lf 9150404801462079504412) (lf 7181017131) (lf 7181017131)) (node (lf 990904631520952460) (lf 7896107289032050409536) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 811059) (lf 137999447277600) (lf 811059) (lf 811059))) (node (node (lf 117110136283269) (lf 1035926877187244043) (lf 909834881834991684) (lf 117110136283269)) (node (lf 1581233) (lf 7379517379178834346028) (lf 1581233) (lf 1581233)) (node (lf 12618104422856248573974) (lf 963880278534307912) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17248821441) (lf 5460866824533992112136) (lf 17248821441) (lf 17248821441))) (node (node (lf 103914386186381) (lf 954873081225707592) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685058221) (lf 9150620983040286703660) (lf 12685058221) (lf 12685058221)) (node (lf 123710025195727) (lf 9150566962934502342742) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309863) (lf 7453232278088559411208) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1368199) (lf 3162479) (lf 7231844334202947633172) (lf 1368199)) (node (lf 12148056197) (lf 1117018061242564708) (lf 12148056197) (lf 12148056197)) (node (lf 98531217821732469624815622) (lf 864791191127326774) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16712016103) (lf 1130525561656688652) (lf 16712016103) (lf 16712016103))) (node (node (lf 3288604689) (lf 85771236130844) (lf 882806692772347936) (lf 3288604689)) (node (lf 3288703013) (lf 8486403079600620503068) (lf 3288703013) (lf 3288703013)) (node (lf 14966972619) (lf 918839885556187200) (lf 14966972619) (lf 14966972619)) (node (lf 1728691) (lf 1130496976098770982) (lf 1728691) (lf 1728691))) (node (node (lf 7896026205551422750854) (lf 954863185621057590) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 169328347856932) (lf 8412580083304722071596) (lf 169328347856932) (lf 169328347856932)) (node (lf 1843413) (lf 8412679180088710447180) (lf 1843413) (lf 1843413)) (node (lf 3227913) (lf 6124985639985762959368) (lf 3227913) (lf 3227913))) (node (node (lf 253979) (lf 963882479772155980) (lf 253979) (lf 253979)) (node (lf 1040415) (lf 7527136372163099492404) (lf 1040415) (lf 1040415)) (node (lf 15101304993) (lf 1008926171754922074) (lf 15101304993) (lf 15101304993)) (node (lf 3391803) (lf 101164197134344) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 5903624713299868942348) (lf 77978150488493595035746308)) (node (lf 10625756967207516225552) (lf 116557293273172) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5033746499) (lf 8265060178308352278580) (lf 5033746499) (lf 5033746499)) (node (lf 6778560549) (lf 1117018060370149476) (lf 6778560549) (lf 6778560549))) (node (node (lf 1663115) (lf 3219847) (lf 8191048005539336503318) (lf 1663115)) (node (lf 11879637157) (lf 136348771008632) (lf 11879637157) (lf 11879637157)) (node (lf 50032947060803) (lf 954863183674900534) (lf 50032947060803) (lf 50032947060803)) (node (lf 876589) (lf 134702523662358) (lf 876589) (lf 876589))) (node (node (lf 12013756563) (lf 1035922481355735084) (lf 1044936279760633894) (lf 12013756563)) (node (lf 3154468903) (lf 8486484144393913319452) (lf 3154468903) (lf 3154468903)) (node (lf 14295916739) (lf 981890280339488832) (lf 14295916739) (lf 14295916739)) (node (lf 16577781943) (lf 138001058758704) (lf 16577781943) (lf 16577781943))) (node (node (lf 6107144219) (lf 900825483422728203) (lf 6107144219) (lf 6107144219)) (node (lf 9076626847213796245654) (lf 9150503889449974857772) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956933029609626) (lf 1117004866230616140) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162391) (lf 5903651732698609958920) (lf 3162391) (lf 3162391)))) (node (node (node (lf 7158066364012550996100) (lf 3424597) (lf 7231817308207136849932) (lf 7158066364012550996100)) (node (lf 2617548835) (lf 117657073336406) (lf 2617548835) (lf 2617548835)) (node (lf 112713432342723) (lf 963869284760207412) (lf 112713432342723) (lf 112713432342723)) (node (lf 61029808136231) (lf 1103475376321282056) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7527046280383705464964) (lf 774704900767711243) (lf 6125039693076896153626) (lf 7527046280383705464964)) (node (lf 12416589961) (lf 810733701947621404) (lf 12416589961) (lf 12416589961)) (node (lf 1679437) (lf 8486529194683838267446) (lf 1679437) (lf 1679437)) (node (lf 16040927409) (lf 137999044624410) (lf 16040927409) (lf 16040927409))) (node (node (lf 14295408787) (lf 918833289358835764) (lf 1044936280431722544) (lf 14295408787)) (node (lf 11215908654132681342992) (lf 7084360466799689891884) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14832804037) (lf 8265060189303468556360) (lf 14832804037) (lf 14832804037)) (node (lf 2105565) (lf 134703730999366) (lf 2105565) (lf 2105565))) (node (node (lf 15944730714125) (lf 1035933474257109003) (lf 15944730714125) (lf 15944730714125)) (node (lf 1515701) (lf 981879283881033772) (lf 1515701) (lf 1515701)) (node (lf 69825498701915) (lf 8486529211176512684116) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211553) (lf 7453205256490795139080) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221601413) (lf 3342687) (lf 999876089399001100) (lf 13221601413)) (node (lf 55528894275589) (lf 1117015861950873696) (lf 55528894275589) (lf 55528894275589)) (node (lf 8412634141899923931268) (lf 1035926878798266420) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500755017) (lf 1130484879725854732) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1433759) (lf 1026906483658555403) (lf 909811792090808346) (lf 1433759)) (node (lf 783720904639398026) (lf 7822284264148849655836) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 120960037978252) (lf 8486403099391829803072) (lf 120960037978252) (lf 120960037978252)) (node (lf 2056437) (lf 1130534359092019232) (lf 2056437) (lf 2056437))) (node (node (lf 47832447049751) (lf 1116991672695062580) (lf 1044957166320730182) (lf 47832447049751)) (node (lf 3691421747) (lf 8264961094718503436332) (lf 3691421747) (lf 3691421747)) (node (lf 1108007568553951382) (lf 1008916274808094792) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3227907) (lf 6051162634893771505672) (lf 3227907) (lf 3227907))) (node (node (lf 6936696433977169445004) (lf 1008916276754251848) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 532535) (lf 7084369478396991160372) (lf 532535) (lf 532535)) (node (lf 1008928926708973774) (lf 8486529212276024311894) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3211569) (lf 6494019600652427411464) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9740205138888510980100) (lf 3342703) (lf 828753600833699860) (lf 9740205138888510980100)) (node (lf 125906229502117) (lf 126452897759334) (lf 125906229502117) (lf 125906229502117)) (node (lf 4899528773) (lf 8412616117599299239990) (lf 4899528773) (lf 4899528773)) (node (lf 1908965) (lf 1130493676355878932) (lf 1908965) (lf 1908965))) (node (node (lf 10805715085) (lf 819749693805658123) (lf 999887084515278880) (lf 10805715085)) (node (lf 97318390292621) (lf 918820093004709916) (lf 97318390292621) (lf 97318390292621)) (node (lf 6510207049) (lf 8412670166292385923136) (lf 6510207049) (lf 6510207049)) (node (lf 2007253) (lf 1130511269750145062) (lf 2007253) (lf 2007253))) (node (node (lf 10805764233) (lf 1008906381149601846) (lf 10805764233) (lf 10805764233)) (node (lf 99517816152213) (lf 864785694911365164) (lf 99517816152213) (lf 99517816152213)) (node (lf 1843401) (lf 8265123241897275113548) (lf 1843401) (lf 1843401)) (node (lf 3178765) (lf 666607516339306504) (lf 3178765) (lf 3178765))) (node (node (lf 778271) (lf 1117004865827602443) (lf 778271) (lf 778271)) (node (lf 1581121) (lf 8265006135112823734324) (lf 1581121) (lf 1581121)) (node (lf 7181492323) (lf 1035947769519194202) (lf 7181492323) (lf 7181492323)) (node (lf 3522875) (lf 1071957875511640072) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335429) (lf 3195211) (lf 6493920523659648335884) (lf 1335429)) (node (lf 12953329823) (lf 981902375839809622) (lf 12953329823) (lf 12953329823)) (node (lf 15235326147) (lf 918833288486420532) (lf 15235326147) (lf 15235326147)) (node (lf 128108474179749) (lf 136347898544234) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 81000833945388945089052676) (lf 3408255) (lf 738672806958759958) (lf 81000833945388945089052676)) (node (lf 12416589991) (lf 7527046286976412385308) (lf 12416589991) (lf 12416589991)) (node (lf 99739700883462732043010058) (lf 8412679167994082541622) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1957999) (lf 137998776188950) (lf 1957999) (lf 1957999))) (node (node (lf 29139004465171) (lf 94567328989228) (lf 8781559997477323096102) (lf 29139004465171)) (node (lf 7449468967) (lf 8412724189696705167388) (lf 7449468967) (lf 7449468967)) (node (lf 14430134419) (lf 9150593972437638709312) (lf 14430134419) (lf 14430134419)) (node (lf 206716307161192) (lf 1130525564072607792) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 87421711769747) (lf 918839886428602432) (lf 87421711769747) (lf 87421711769747)) (node (lf 12416639157) (lf 8412670155297269645356) (lf 12416639157) (lf 12416639157)) (node (lf 14832853205) (lf 963886875604074580) (lf 14832853205) (lf 14832853205)) (node (lf 3293463) (lf 7231817306008113594376) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2483101701) (lf 3408215) (lf 828750301761896460) (lf 2483101701)) (node (lf 6644097059) (lf 1117012562409111563) (lf 6644097059) (lf 6644097059)) (node (lf 125907840311491) (lf 981883681927544884) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407277777063) (lf 134702523547656) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 81605370723245044590002182) (lf 819740897712504843) (lf 720660607472500762) (lf 81605370723245044590002182)) (node (lf 828759099600830600) (lf 7379517370382741323804) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5167996941) (lf 1035927976967716918) (lf 5167996941) (lf 5167996941)) (node (lf 140753462165680) (lf 1130534358689366042) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 10537312389) (lf 963869282075574283) (lf 1071964475802632260) (lf 10537312389)) (node (lf 12953460911) (lf 8043591158634331406380) (lf 12953460911) (lf 12953460911)) (node (lf 9003002017000365523092) (lf 918844283602698312) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1810621) (lf 138004279394374) (lf 1810621) (lf 1810621))) (node (node (lf 1279038238836817932) (lf 1116998268757737479) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 16711688377) (lf 1008900881645305900) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701855) (lf 9150621005030519259220) (lf 69825498701855) (lf 69825498701855)) (node (lf 3178789) (lf 6272631650169745866760) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7231862348606289805445) (lf 3514795) (lf 6125012668180596998164) (lf 7231862348606289805445)) (node (lf 11611185315) (lf 123153758814219) (lf 11611185315) (lf 11611185315)) (node (lf 47833655337027) (lf 7379562420672666271798) (lf 47833655337027) (lf 47833655337027)) (node (lf 1621361843598295112) (lf 1130493675819008012) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 1187857) (lf 85770967531548) (lf 738678304516898848) (lf 1187857)) (node (lf 95668988559498) (lf 8412580074508629049372) (lf 95668988559498) (lf 95668988559498)) (node (lf 778319) (lf 7822338327135587500096) (lf 778319) (lf 778319)) (node (lf 2023651) (lf 134702523777060) (lf 2023651) (lf 2023651))) (node (node (lf 10256777044239291965446) (lf 98964502642699) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 3691405347) (lf 9150404810258172526636) (lf 3691405347) (lf 3691405347)) (node (lf 15101255881) (lf 1035937872572366920) (lf 15101255881) (lf 15101255881)) (node (lf 3318163) (lf 828739306377019400) (lf 3318163) (lf 3318163))) (node (node (lf 8117414155484147122316) (lf 1035937874518523976) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362526767) (lf 7896026217641687826484) (lf 4362526767) (lf 4362526767)) (node (lf 1008928926440472734) (lf 1035945569153761366) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3326257) (lf 7453250292487068925960) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1187977) (lf 3424627) (lf 792714902975676436) (lf 1187977)) (node (lf 1368103) (lf 1117019159478976523) (lf 1368103) (lf 1368103)) (node (lf 4899528713) (lf 7822338321638029361206) (lf 4899528713) (lf 4899528713)) (node (lf 2040041) (lf 134702523645972) (lf 2040041) (lf 2040041))) (node (node (lf 11879587985) (lf 918828891043889196) (lf 828759099465662500) (lf 11879587985)) (node (lf 103915728511117) (lf 8486457122796149047324) (lf 103915728511117) (lf 103915728511117)) (node (lf 12396644405983100600336) (lf 954868682575216704) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 8121147495) (lf 1130525563401519142) (lf 8121147495) (lf 8121147495))) (node (node (lf 1515671) (lf 1026920779927552054) (lf 1515671) (lf 1515671)) (node (lf 9002857884217955877012) (lf 8412616112101741101100) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1794139) (lf 8412724216084984234060) (lf 1794139) (lf 1794139)) (node (lf 3293453) (lf 5903633718300100444168) (lf 3293453) (lf 3293453))) (node (node (lf 10671579287) (lf 963886877550231636) (lf 10671579287) (lf 10671579287)) (node (lf 106115557105825) (lf 9150449850652492824628) (lf 106115557105825) (lf 106115557105825)) (node (lf 15369789635) (lf 8486529217773582450784) (lf 15369789635) (lf 15369789635)) (node (lf 3408193) (lf 8560172030501967134728) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p35663 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ac403180eb23f61d4e3a987c6a5cb010403b52e39d560b8c7588eb30dae1b9415c862325c231bc65c825525914b861d2839f17fa095469252d1998e0eac7594e6787860fac1eb8d3307763aca1e1c3c325a20fac1eb8d3325ba0eec73352df869e102a733c7330e5e10240fc92271cce0ba477052dd8e661cbc96c8251077a0ec470f8c5b06de4b6e3f4880511264582968d1f907861ba436e92cf07ba4b4412892db05320e6c63792c9077a33141b786fd25a54b6e8fc87330dd21b7439792daa5a347e439986e90dba1cbc96892db872a31bc96cc34f080d4b4637492d1073e465463752d1a3f24b3c39986d70dca1cbc9688be918de0ef466286fd25aa0b8c12a82e91972188c15c840b1cca4b5e0fc9226a5ab0dbc969c7e9100a224c39152d18dae1ba437286dd07360e9415386230d363492967c6d70dd21b9436e8cc7072a0e6c14c82a70c461a6c70a52cd856e0ac475882e31d5547e60ff91f8a597024c396810f039206b2964c3a507622fa23c8c791112e1db2963ceaf0d1e3ae28bad1751c554b1639786c4a5871b9436e86b30cda192a960c30f06223bba95fc417002d4af62748efaa56703d493c51f1818a032c8f8523d8d6613648fb521ba47a019c3c487cd017e1a9414547d185a602fc90d87d0a5274acc9498e62a57700ec03952b9910a1f2a95bc1591d254ad607580e51c454ace17682e51db54ac63dc876f910a1dba957c06725214ab63478efca55713ac77d52a980ca02fc9218160a54f1cb42a085450bc23bfa952c0bf25471e0c3a9c7530faa0ce2950c0f3017d4a7e44e87ec9e7f18cc31b8f3e8eb31f643ac876f00e54a763e5875910e21aa294dc0ef01d638b294cc36f252f475c39047d78fae1de294ac7d10faf1f5c19a529385c6397a948c03d00e547668ec8720a51f3bf431b8f38a51b225c3bc528b9d5a4a2631b8eb6a50f01540595285862a4942941c7c9112e1f42920d2410f954a06116840ea4bf019c92f527f83ca06d405f809f24fb1e0c44a8776a4f703941768334a4f3024402780b2a4ef00ec3af8077050a1dac00a8753101a11b293ac4e709d63ce2939c8170ec702fc3b1878c8ebf1f1c3e787530ebe1dac40a923aa4e31e1c05f526f817e1e0c3c387530eb21dac408923ba47601da936c0bf08da1e1c935c885102149a617c82daa4cf1f3c42a8814a4cb019c0348efaa4c70a14930c23505bd497e11d8284a4bb48f43e6525b882e1514239525980620b7a92bd2271d8d47e604991f8a4ab17b42ee52538e5e1b0a928c0bf0f061d4c3ea8334a49f1e6c0ac524d80e600140ac524b813a0ccc924c7790faf225c3eb5247a48602fa91fd23f017d4916442879aa4871e6c920c8850f0d48fe3c4923da31e05623eec75f0fb948ee004846ca4731a3c75052378116023475752359dc20b8c7835233912a1e5a918c065007e03a4917c073245b02fc8fad1f50ed51ea643987a89dc73b8c718847b1dcd48ae12482dea41348243e3522983da0562913c1c52429489644a87c6a4470c2c910c24305bd45ee25b872d098e3d0479a806909ba104c23b921d1e9613bc2ee85e10bc615048bd521f912a203290ec4dd00d207c405f87830f0e1d4c3ac8827102213fc2d9846aa437225c3c252198f6a084a90bc211017e47d43da52158e5a06ae04981aaa4271d4c3b58072a4230a0c907c79d10e61f32906c15900e6482e3cb9209912a1daa903c8970f2148161a7840ea317025c8c552038f3e08ec14192018ebe1f3a8ffc7cf017e1d7c3c551f98e5a47e28fec09323f147ee11d8282a3f3044c0d751f7866602fc3ea91f5912a1e0a8f9c0f306661f543a98783017e13747a051f180a602ca8f7c4e91e81459e8b3871ea3db1cb48f5c093035d1fae1a786c48ecf1d9c3f551b5a36a1fb28f4c52b113720e439187658eca22423b4c7691135479e1a791e58e9a1b128f1c16b072d029e05384d6a3c3109426b51df8dfe195c38f51dd832e06ea8edc83906b21d943f38370a3b30dc48ebc8890fc722643f151d591121c8a8e5c6f923951da63b488870e45474e3a991d1904e14028e7c5090a55473638484650a91472e1b0837aa39304741b851c78de61d1c33f872aa38b1b441b851c38dfa1c8a8e0c20d0bcd46fe41b852aa37b142c2c251bb906a226442c51b98a1a16128dbc89b236b22743f051b386ae0dc28d8c5a10e8121fe43f86d2906f223441b4847908e22743d551af906646b644e8846a3571b4c425888d10fd46a62a48833107b227441e51a7a3461bc28d2c7af0fcb22343f2434386a60d0c06e51a3806200cc30351a1879a1d028cfc32905b146762d5844b0999466e445888d10b5188637a8620a33314242945197803a00cc22a51958df20ec41e48378a3270f2c3a051919026463e439879ca31b033c06a8036a31713bc25a51898d7a1b1419384f301b9461e2d384d2a30b07f42ec518389b6140a428c89510a146062d384d6a2ff030c0688232a2fb035c119517b88d645e627f880d22ef225441351759c96160472645db8df209c431445d78bb603642eb517384f6099c01b51718b5e0f4c3a0516f8b5e1d028b6c32b05b50b5e12482d690c32264430516b8dce1b648b4c5a70e81459e4439165913a226a8b1c7010e4545863818722a2bf145c28c8036a2bb09241948294a2b716cc8acc50d0b05) (ReplayFast.packedGroup 6 0x3c3478582a7096a1514788841126513b560468ed70ff607e40f180d90196018c396831924623b2c76882a7096a3b5476784110a8a4ca6240846a9daf4c143fd8193059a07e40f1808f1dae1a3c76283211e0e0a649188eda9daf0e0c3fd80631dae4ca4315925b1dce0a64793532981b2035c06882950d6609047764ed7811e4c143fd81f903c6036406b8ed70d66023c98280630c56496c76793291e153b5e76b8f1326530c6491847fb84fe064c16681f9040247e40f180631d223a34751930501d24c8c749808d063202fc3c18787112a22143b588110ff60e0c9a18ea10d1e4ca4753534381b2035c06880cb00c61cb425a8e9f006a104420d82951d3618ac9a0c47b08d91fee8fc82011d464c8c13f8e91260a3a4c18c81f91d1a03a40f18063011a02fc3c488730ff61e1c44288110f0622543b593291d4e1d0c1fa83f91d320a7c74a532981b2035c03186b324ba18ac74f8ea5090248ea993c5e50a09497606c80d70c7e1aca13fc1f9040247e40f180d700c64ca492e8e8d1d4603a418e932304fe4c9c05f8787110a1f2c930c0d7019647ec14192611d2509fe8fc925d063a07e474680e926521ba436e827f0736018c399872f08163a541fc8963265549760fc807124ba4d04074929b1d8d4d0699481e3267f0c74906533781ae032c8fd828324c23b12906c063249a21543e782830022001c906525da65208040f180d70196018c18e925d266e493442a87cf23f60a0c9308f0ea49b018c3b9879f2499497618e932903f2078c06b806301d2038472e92cb261e39d4762810524ba47ea99bc31d2652078c06c80d700c64cdc43987890f9a0a0c144800d0c5602fc359933d89da47ba99bd32923f21ba436e827f0736064c16681f9266e4cc499e8349267d49069208288a67f0cfc5b082cf1d894cf636e827f03f2036406b86e50e863b5c99dc6b326731adc3255337a65247e437486dd04fe0e6c3969333069e319a99aced50d6e3b5a999c72d07ba32ba998c7bb0f3a078c06580630e5a05640af81030b6606b40d88212a65f02fc1fa878910e61fea996cec505ea3b02990c1e30196018c39681590422040c9905329870e07e48fc80630e661cbc74680e9063a4ca4205931f07f24cac1f589c8a65747e40fc8e8d07f20804751932303c64a92994d1f92652396401d82011d464c8c18e81f91d1a03a40f1806301ae4c9c9175213a4261e0a994d1f904023a8c991831d03f23a3407481e300c6035c99380bf0f0622543b592cb252239ca993c08d01123a4c992d30f1cb14c8e2748e9ea64306c40d6531f870e3a5298ed2450f4d4c6e76e8f05263302549105317864e1aca98ad3151d7d0bd612182f4a62b0f14789480b910a202a989c243060d4c463fe8816a61f024417b82daa61b4aac35b8f02a4fb49f405f530b8f0a02fa8bbc0bf0a0a45dc3c15309864e1af23c8c03d00c603a40d980750f2204b296bc0e901c23b0c96b8e60a60f041c0828ead23f23a42982c09525dd4c0e40083fa85eb025417a82dca603018c07093009cef00ec01e8e771cae4a1c73e5301813a01d497fc76f0ef54bf60858158a5f714342d98584a5f316cc70252f7a3da043c0f047ef91321fba97ac06301d2079c1088159248a1ee2979c8310f031ff43c052f190aa1dfa943c09101f20bf49434801911620023b1c76310614bbe124832905bd4bb642a875ca5d702fc8fad1f500e94ba628591e88ecb1d9441c52e7a336179a96ec6fd0e41212644c88489117223444552c98f1602fa733c84510be228a41ac89910691fb61ac8370859b0b349648e670fd948ae39786b3232b19b43624e67a3f24b74399872d0e5e48ac7339195080e102c0fc81af244e00c4183830b05be0acc971c32b0d7d48ae96e87330dd21b741cd8395051e48ac14c83a506064b82968c3f723291fb6397873325924b443f69194a5a34b4437486dd051e4b3a970cbd307ba2dca968d2c9059a4b849688eaca5c34b74399872f24564b8c9708bd307ba2dcc1d28406a5c31ccc97052e38e66399c970c30305323aca968d2c90e661cbc13f87ed25a14b76399809501220c1c48f52d18dd21b748ca92cf87560e4a966c06723f60a0c9308eaea5930b341a48bd307ba0d3c5b95195a32a0f5c5495195998e0f746374e6797a60fac5ae4a9387d634ca36bd1d706dd0f0e1ac836e867f024c36b42cd85c21ccc39782cd067e0d741f583d7152634cc1e18eaf05b60c8c3f6c3bb080d0f0e54982e10dd247e496e919518b60f0c36bc2dd05b600c406b91ec87871b5c3728e931db60e1c12a8eef1e0e38541538622867f0b3496687ed113a221c3f082e10e661ba436e872f1cce4b3c1ee92c90786024c8fc839518de101c19f82db1e0d4b3e16692cf23f20f0a964c6d70dca4b241d283ad073e34cc6988bfd0dfa1c841b7865104a2188c97052c98dae1b946638c6f25920ef41b78cc504a2095437e8721197219443114e67859a1ba436e8e66a59b1ba436e82cd078e0d74733c359078647e496783dd1cce4b3414c92c9073631ba966d1f901261ccc36b872d0dd21b74397839518de2fa4204837b03f2043c0d74e678dd21b7473392c9232a0e545f44e678e661b5c3748bfd18de0e7c1bc43c385c21cbc757809505b60c8c19586c2859b0b341e18e6725a20f749718eb3259a0a641558e2b1d5a)) (q (ReplayFast.packedGroup 6 0x32c39682df05b600d417084b523ee139c7a151f380c60c741c380eb0ea63b54045815503c6035c06591f30e8613b499751f3a3e64c5417082da8ea7036406b86b30c561d4c1444ed5863a05540f180d701963b5496687cf0f8e1f2c42a8895110a1e2c3b987d50ff20fd43a18ebf25a23ac40758338a5a305540f180630d6e3af407684df091202fc00180769dc3035c1e2931b1dc210043be8c73032e16dc55e821d18d13b8678382f51dc14b0618f806301d64a9295dc31101b2035c359862b0ea60a12955c2df1d8921f644c887d0da549361a482da8b831d6401c815302aa078c37486dd063a0e1c1cd93330b823b548f8924d1e3e03ac906524d870e484e045831d01ae032c03183c5032e3c3c16f82db261e08d41708e6f0506038401d809d25e21f3a8f8c387063a07f40458ecf03fa078c03180ed09ba02fc3c388850f964cda76acebb03fa3aa22e0c38726660c7476a83dd02aa078c06b80cb00c626448f885c101da02fc3c388850f964b328f8c5b102a61b74373855719493b560a981550b62081499983dd032e086456847598072054c0aa80d901ae032c39686e90dba3ab476181fd07363bfc3ac87fb0b023bf425a803505be1f6a3fdc3d726651d6601c8ec303fa3bfc95e80d702a61ba436e839b02aa3ab404581e301b2032c031872d0eb23bbc16f82db006a0b8425a8efd0b021df41a58ef101d64d223bec72d18ce0fac68b475982aa0f14756427f80c61fea01cc1e304fe00e4074933e807309fc0aa803901d2035c756810b0efa4bd473081b1036639e48f887590fb70f14777427f82aa0e1c7568ef504fe1f6a3acc2e100c64c3c17c8ef11db20c4c01f875906651f6e3be8e6102aa3ab401c80e903c6035c06582110f760fa41e288731dde1f6c16d930f05c20ccc778477d82aa3ab4045803901d2078c06b80cb036a08443dd83c510e63bbc3be82db05c200ec04e407ba45a01ea3cbc0e908df018c03d42878a82178c2eb403987ae00e213fc1b3030e39e201cc0e902aa078c031827f050e3ab404592fd0f2e1e7444a88730ed61e2423780bf00723aae76c87fb807e01ca01cc0e9018a032c0318073007200ec730928701663bc417c92c08f9b00ec909446f81b2035c37286dd25563c0c35983f91de24c34325428781d205540f18ed508de3ac41438eab05ea1fec757428781d205540f180d901ae018c11b920d249a0c7c42a8ebf0f9e0a1a237c1e31daa11bc074806325fa1e5c44a876b0f9a4aec7324ed581d20c4490647cd80c6078c97e879d10e61f343cb88950ed603a406c80d71daa4834039831f000e00fc7718287850e493e31586b2a42706d404e4ee39e260bd47764ed583c603a43fdc317241909fe13f87330e62081c0aa81dd08df018c0f1846f25fa1e5c44a876b0f3a21cc3e680e903c6036406b8063241a01cc1888317063e001c01f931b050e4c3c31586b31e2511be074815503c6035c9068311062e3ac49878eae84ff1ccc398820702aa07740d880e902a6078c06c80cb00c61cb4756808b02164bf43cb879d0f36225443988850ed61e243d3819d04fe3bf425884c71df63bdc1f6c47f25c909fe04581e30dd21b741cd92d107b2126c05f415583c6036406b80cb0e5a1ba436e91f9040207e413f87fb02aa0fb41cd92d71dfe3b0c77193451dde0cfc16f82e1006200d40d684b503623bf4047846f07f24ccc7789331261e21cc730877d013911be77192d704224bd43dd930710e639e43be92cb013a39821f6c7fb03f208048fc930508de3b5426f83ec9dab1cc436e872f0dce02347628f0b0a8a155c2f885e514450fb6237930502aa1fec0fc820123f2078c03192131d8a03a41f680bf0f0e3b544428005249d0fb69828ec50e621b7439786e70be2155c78585e50a8a0fb46ea4ed583f24c1476280e91da9484e07681550ff6078c0319213000a056418c9246a463018c917521383c6018c07693289dab018c9094e5d9cba4b2c73a446fa60a05543fd81f90402078c0318ed31e1e03a4046831908de02fc3c18787112a22143da879b26420fe4795829f1e3d11be10084dd1e7505563fd827f03f208040f180d901ae034406580630e5a0e0c76a8eff1da64c140748f0f1e56023418c82991dd600fc11c923100e61dac44a880d0ea24d1c7a184b51e7600d4208841b052a005c799862b02aa11ec237534789c63cea76ac27f03f2078c06c80d70196018c3968ed525ae3b0c95e8ee3268a3bbc19f82df05c200c401a81ad096a06c477e808f268e225c3bc809d1cc24c3c77883f926930c4c8fb53478f0a1edc05f83df04214d1613f8ee3257a4b5c0f18063011a4ca618c922e9dc700ec01e8e61259639e276ac4df1dc600fc76a880d112a1dac98281f900c64ca476280e900e54d0e1908f12a6533b5440888850f0e07e40f1806300e2023418c9343017e03a494d829f1d8d3b8e76a8811110a1e1c0fc81e300c64d1414c93291d82023418c8ee2a68b3b5440888850f0e4c140fc81e31e0e02349a1c06306323b2c771c0e9017d3b5e1fc83389dab0e0c3fd80d901ae034406580630e5a3b5c76a8ee304820a6414a8f29053a18ac25a8f2f1e4e1044240846c9dc70364065806300e21cb477484b51dce104420d85451dc611aa994d3051e0e0a6476d4ed58ff6018c76b930501b2032c3968ed51e0e) (ReplayFast.packedGroup 6 0x47ce8f88063019603640f18039260a055491b80d70d6618ac24091ef1d8a172618c8505017e178c3c693110b9147c603180cb01b2078c01c930502aa48dc06b86b30c5612048f7872d23e214142f185c91022204c44288730f0e1e7405f83191d5e3c3c10185d71d261504085815a8b93018c396847108da150420b85d70b9147c603180cb01b2078c01c930502aa48dc06b86b30c56120499391ef8e5a20ac41888850ffa20443c6846d017e104420b831922ef12d47864f338bca45da770c76f10553b6e24087cd80c649ba2e4c0d90196018c3968f43096a3cec208841b0b911d8e2a292a8830306049294753a4ea3d042718f46830300e43978180840b1e0c05f4181a4ba1b1201cc15503c6018c102803903f61d4c3b18ead1d863bfc95e808b01d202fc3c188950faa060476b8ef0830300e40fd87631d8603a40aa8ead01161d4c0f18063040a3bfc95e80bf0f06225441381810d6e3c042f284890a091d8e06b8181007207ec10280cb00c61d8c76980e90f9a3c7c1fc92bb046a08ec16f8f0e8ec71d4c06c80d703021acc315803903f605540f180cb00c61cb43b18ea901d2137c76782df006a08d425a8759011e3ae2767d2371d5e08ec3ac47638ea6036406b81810d6618ac01c81fb03c6018c045876318e603b43ac84e91d9d31ce06b80cb046a08ec955476381b2035c0c086b30dca1b743b186510c951d8e074808b0ea606040f180630f9a31cc3b18e9b817e0fe49514c7381ae032c2748f1b07f24aec11a823b05be3c2a3b1c15503023b6c045803903f61a7c74d875303c6018c3b18c729db73ac475ec6b71d793a6e99a8ec698e706043e68f1b0bca11fc28247cd81b2035c35986e50dba4ce23a9c31d01ae032c18c83131dde49347784181830213b6190831d1e050606076803903f608140aa81e301b2035c06580630e661cb439781811e063afc7a591ef011602fc3c388850f9613b478982df006a08d425a8f470b020a0c1c187fb25be1df2276c155078a3afa0c0c0ed040a05540c08eff1d7613b496b45c9a6823cca276c1551d76022c0f180d901ae032c031872d05be00d411a84b51e86139c3ac86371e750606076803903f6078c03187330e5a1cbc27685c908161d4c3e6808b017e1e1c4428811030231cc7618efd1de21d0c74d4c7398e61cbc39981fb0816035c065872d046a08dc16f931b0e863b147868e9b87f2160468b4c7389da078c031808b017e1e1c44287cb0e5e1ccc0fd840b05060e0c3a18c731d363b442c087fa9dab0b8419a4c738e863a6c1fc8c730ff53a6e04584ed0e5a345c9608c738b023c723e6c72f0e6600e40fd840b09da05540f18ead1d523ac43a183f913924b023a9c03903f61724276815503c602341e28ead1d523ac41fc92c08b9313b4076815503c6036406580630e5a17241668ead0ea648dc96380bf096a1e1c9458eb70822106c4428eb510224d023a9c15503c6035c065806305be4c3c11a8e5b01124a243ac45c989da03b401c81fb03c6018c04580bf0f0622543b583c50b9209fc99645c989da03b40f18063011602fc3c3888510220f140c0878910e6214c3c188950eee035c06587430b92160478682db261e0b843e68e6c8b93078c2f285c884371cb478687430b0237da0c0c0d901ae032c031872d096a00d4208841b05be3c247778f0b0c6e4d0201cc205007205540f180d700c63a2c7488ea30116086c99181811d2631cc753831f0ea61d6407580e1264a3a52639c03902aa3a2c1028ea30196036406b81811d263a4416d93230436022c0f180630d6618ac076875906220d2474a4759a3fe0a120c0c039040a3a8c9918e9104360554745808b03c6036406b8063062e060475386b30c560a143e788550f16170607680be830300e47488317040a3a8c99181551d161cb40c08ea10b021a3c3a18dfa8303086c0aa8e8b0116078c06c80cb00c61cb425a8e9f0822106c31b8e9b008211ec236880f1022225c44287550f0e005c05f810701d239cc74681811d31081601c82031d2207f474686dd01b2035c372820507f23a542e08e9907f23a5410d81551d16022c18e80e903c6018c3ac87cf10aa1e2c27080be8eb30c74142863305723a92102c03904063a4410d831d01b2035c0318205050a18ac3598ea70ea718dc74f421b81ae032c11a823b05be3a4a102c0630072080c0aa8e8b1d2207f474680e9040a0c743e388950faa086c19c931e8437080c01c81551d161f3c42a877f043617161e28e928b834cec753421b82aa080c745808b03fa3a3407480d701960b6c98782e10f9a3962102c08b063a078c06c80d701961cb493087cf10aa1e2c05f83c51d260b7c01a84b509b63a8201cc6e90dba054c01c87590b820e1c1cd8ed50ea6171407091f1070e054c0aa820523e6042c1c3831d01b2035c0658063078a088c14482830c5608d411b86b305be4c6c76d8f131cc61d0c943821b18e5088e0f1872d0f9e1f2c42a88850f3e1fe40b083f50b76170c3be8223194d17161c38ed50216022c18e815302aa078c03191f1040a47cc770823705061f3c3e58855110a1e2c3cf87f9017e05842e283f4a3e705541028f2b1e3e1004909877c8ea700e43ac85c1070e3b5418e806301d61d4c8f991f125a23d2a8f8c38723e23b52968c08b063a4b4496bc3c51e1d4b460f180d901ae))) (q (q (ReplayFast.packedGroup 6 0x6541f68e5f258213749514e5f89ba3c2a24bc3f915a50fb6396803909de17842a08097096a106c208803500c6125c97792c105be13b419180bf0f061e1c44a88850ed620441f68e5f00c611ac239847b0c6e3bda24bc72d007213bc2ee85e3012e12d420d8411096212dc7858f09092e11ec8bc419580463c443a98e71064207bc011808b00c602fc3c18787112a22144138811032a4c147868f0b00c61cb420b847f0a0a0a1c23544978072018c3968eaa832b39c419081ef00463bb40ca849703de022c1908063017e397e04a8783112a1f543b58f1b1cbe0b8416e824304fe3b9a72fc3210669125e190808b03de018c05f8787110a1f2c3c188950ed6125c77e928f050a001c03944978116018c05f8787110a204401c872d082e125c72f80db1d5717842a0925c9cbf02543c188950ed6018c16f82431d55125e20b809500c602fc3c38885102200e4396863708e615042f080db05be08d43ac4195812a022c03180bf06460bd496882db05be0b8411a81951e721e1444b87550f0622543bb808b00c63b9c735803f092d06560458063017e1e1444b87550f0622543bb8e5f007e48ec77e8e61082e065291dc0632475397e3c288970eaa1e0c44a87770116018c7748e5f082e00ec0cac19501393bb6190808b03de018c05f8787110a20447868eef1e1618dc8fa4e7180463c447a384db1e26025497784ed03de022c03180bf0f061e1c44a88850ed620447a0841708fe025401c80630e5a11ac03b8541007600fc2f08e711dda036c9344ee38f0622543b5827f1dc53c460f7808b00721cb427985dd0bc64b94982832d0d663c2c97e863f25ae3c444068481260f22544138504a5cb487497a92fd25c948361c3920ca5fb137426d8f38a5eb0c4c18e8ef0a5cb13cc0f7808b00c602fc3c3888510221f2c96b92639e16498c195924ea4c7018c77d8f0b012a0cac93152d78e5a00e427985e10a82018c95d841724bb11fc235521d89e61f3637286dd064e4cea0f8c10b070e4aa2011c02303e248743e6523b8c6e1d6290ec0ed011607bc92992d71e963cec275831b00c602fc3c188950ed61e1c442881124ba3d2c79d84eb00c63bfc31b923a8f9b008c0f88f4b243a3cec275809701163c3c9778eff063e18dc07681ef25ae1f3479d52d788fe3cea90ec0ed24394b46191930ea43b07c47a181f125ae07c40118f4b09ce022c0f78063064202fc90e8f1f012a0c8492882e105ba090c1778eeaa43b02543c288970eaa1e0c44a877703e2022c0318323261e0b6c16f8e6f05c208d401d8497a5e2027424b8195832a005a79ac47f012e018c3968f34a3e702fc3c18895104e1e1c4428811012e1cb423f85050a0216cc25b846b082212ca8bdc2a30c893cd695e8471082216cc8f984b283e30f140f846ab883603e426b41f183e21aac191802324a50fb60318f4107da3cd2355c6ab012e1cb40f880db096a104425884b7061a487478541f1804603b48bd93051e164c1499e808b03e2018c2e480bf0f16215443a8f130e861cbc35686311e220a8c361517b804613b439686ab012e4cf40f8808b00c61cbc05f8783112a1ddc8bd92d105b60b7c1708035096612dc361930f25ca4bc601d80a0a5cb3984735847f25bf18dc3e652d18e86008c99e808b03e213b403180bf0f16215443a8f0b1dde18dc356517b812e022c01c872d1e260b6c16f82e1006a090c2598eed096e45ec01f80a11ce11aae011858125a24afc99e808b03e203b4031830d017e1e2c42a88751e8e0c8c78e87430d561a5c92852d18b0203b40118f47267a07c404592bf00c6025497782df1dfa08d418f928f0eb14afe1e28f0ca3eb136c031841723e94af603191f588fe11b28bbc06325de0b7c77f8243063a47d4775419b81d60384732419989be03b4031847f0a0a16cc23840238332066c95f85810e5a0f1495e8027004600a406980d505be45da95fc08b078a3c3c04a92ef06564b0416f8eff1e8608d4121831d1dd600fc03180ed09b602fc3c288970eaa4afc79d52bd8b020f1495e8f0b1e724b0604a832b05be00d439684f109694af61e2819909d2160404580390e621cb495e92bb80c63c3404a92ef065603b495d52bd812e13c425884b5096e00d4208841b09ae4af490ec08b01da11fc90e52bd861a0c4c06e82df01f23c1295dc2df08fe3bf4121831d1dd247d605f803f23e900e607680389e4f3d2c2a28ea68f1b1b9c36e85570e5a3a4c7878f130a8a1d0c6e84181801201d20aac78d017d00e60aa81811e4e00e2955cea30b023a82793c29f1e4d4a8e2708f40a51322143ab527589be3cea937d315078a3a4c78787430a8a172a930c0d9018a032c398872d016602e40108057096a13320aac0390302055492ec72f05461af2909cec5036639ea8f9c4b709fd47c6031815aa3df0b349638ebe9e8b1a3c25245c986324d0a0aac4dd01b2035c359862b007249740aa9305246e078c06580630e5a1724788831908fe02fc8f787870a02221425b8811096211b420b8f448b93036406b86b30c56055401c93050196018c396848123e217248f9847108da15142088417096a3a840fd8ed0a3e748dc0f188111026221443987870f3a02fc18c8ec51d5e07ec749810b0a8a0fa40b045c980c6032c06c81e300724c140aa923701ae1acc315848123de47cc0fe85c91e1d) (ReplayFast.packedGroup 6 0x3d0c25b8093096149ce01184f323a613c426c80cf1d560c640468063017e1e0c3c38895110a1dac3cd92732523008c01c80630e5a3adc0d7810f25223a12939c0230072018c39692411d723d0c8fc81af1d42040c7385269804613cc8e984f109b2033c01c872d24823ae47a18efd0ec747e40d78ea102060e1c3b14eab864e008c01c87330e621cb40769269260a3abc7558093242a06bc08792731dda49d607c80ff03c149ce0118eaf23f23a4c3968093007206bc0878e7b007a0b3403184f109e6498c7879259093a11fc2a2807508d649be90f876aa4d31f3407683270046033c27884f324d2496493191d3063a13649205259804600e43968eb724b23c2a934c02300721cb475692591ddd498e01180390e5a3ae47869259a4b206ba920c023059a12647a451d383e607dc75191f91d753d26047847f00c63d1605f91d30f0539ae031808f24e647d2011c0ed0045397e1a080dc8efb1fec3be44a587f21df2233d2c125f90ce69568f02821b0014039c06300e5008e01184e109ba136c7a08f3925820f1472f4023821a1cbc36184a508ce07bc1e2808b00c612947358313017e1e1c44287cb24c6008c0458063019e036c0f78efb063a02fc3c18787112a22143ea87cb24a20ce417087fb05b60e0c8fd8f0a9cd7043478d44a5821a1cbc25286c2903f1d0c31b8df6894b043440f828703de11fc0458063094a0c6403d44a5821a4bd4252881f08fe022c03180bf1e8a4b04195924f1cd53d160458063017e1e1c44287cb0f0622543ea876b1dde01dc003828307ae0ce2252c10d1e0a4b04252481f821a1cbc36181ef103d3c2678f85451d29207e1e284f109e63d14982847f021a008c04580630e5a1cbc7878f051e1a0c4c20b80bf0f061e147a48895112e209c40f849f0d8a12e42828f090b7612346aa4f45821a1cbc36181ef09e20f14252c10d0046022c03192f5257602fc20b8785112e207c2528695093d3aae26c872d09ba136c93a85dd1d563ce2771c0bf032a1e1273cc68f1e71203623f803900c61cb42f085dd0a82178c40649f1897627c26f5c4171e8937366fd8deb0b763732738c54502b5119e9828466821b39c40869305078a3c1a738c29f021939ae3c38885102249a495e4817a48202fa407c31723f51e061a582da8947203c0cac897103d043608684d909ba13843e68f40821b04340ca87cd09da1cb401c85e10a821f3404581ef00c602fc3c38885102205cc7388efa87db025c258417380c611fc0b9419583de0434011808b00c613cc27784ed017e1e0c3c28787112a225c4428827103e20441f68efb1dfa3c0c20b8e7903290fb604581ef00c602fc3c28897103e1e0c44a877709de036c067802307da11fc31f8f390f02128c24f868f0012205a1f6c08b03de018c05f8785112e207c3c188950ed613cc27780231cd63ce43c083ed093d39ae1e2808b03de018c05f92df1dc50436735810d004600e43e6872d1e763d043a18a43078a3c2c1919176a477018c05f8783112a1dac03b80070eb145de04a82db1d130d3406e4e6b821a036c06783c5249a3c2a40bcf0b25a20b6c73582e101411e0625d8e6b25a2119e1e28f0a821b04343e684ed08fe1374011808b032600e4031872d0dd21b740f780bf0f0e1e2444288731022214c0b98541102e03fc2338097096a00a401980dd064649bc0b781790725119e3c3888510221e1444b881f0dba1b9432784dd0046022c23392bd0f024a3c31b849f1cf33d1425d8e619dde4b4473044678e5a105c2338f431e8e39de3a18df6902f1f343c3888510221e0c44a88270ed6205c3c04d77896e140240bc47f09ba0fb495e86371dfe4c9c7614781878a3b8a0b9c46b08e2104420b8f11251e3d1a086c47f09ba0cbc045806303de1e0427680bf0f061e143c38895112e22143b587a51022205c2a08d77021a05c403a8009007a4af474486371cf1043606a8023032600e403187330e621ba436e810d02de0e4c0b9807503b600fc73b4d77811607bc03180bf0f1221cc42980db019e008c0c9926f1e4e45dc16f8545046a48ec74848178f0e22144088783112a1dac23f84dd0303018c0c0478183de137404580631aee1e0440b80bf063a3bfc2a2817b1d21205e3c08d7709e213743c38885102249a495e86b702f63a923c0c4f103de036c067847f09ba022c0318f49017e0c6418e92bb1dde105c96882db08d63984170881709761e049784f4980c61e1c442881124d211aa6bbc4f103de1374011808b00c61cc4396872f0be23d2405f8319063a4aec77f8eef1d864b442f284d31cc212ec6bb4f4989e211fc26e80230072018c3c28787112e22143d2881124d211ac95e85410d6e484c752cea50c6a3bfc2a28e909d4b3d242a28ea4a427035437486dd021a05bc0bf8392821b07bc06d80cf011600c4081810d05be06741e29212a4d307bc0458417078a4aea92ec0bf2486056a143c72f050d45e605f87830f0e2254442876b102206060c0846a901b0cb426e86b30c562032788c72d1def025c25a480d88e24c1c406402381da008a776c06f064a0372011c3c500453b9e24284fe9d57025c39684b5083600a4258832501ba03e48c04e7183e2155474f41f183de022c0f8463f89e63d021f6c06303010a1e19686b30c7e1b120cac0630e5a11fc235828709fd008e0f780230116)) (q (ReplayFast.packedGroup 6 0x483474f45c99d5e1a3416644b1833205cc1438199096247e4355817303364bd4961832b0b923bf49068ea08d57008c01c872d03e607a48e992551d19066e01c80e901d6495c0cd45c9882e138c04792f50e5a024c01c81af020647e403180bf0f061e143c38895112e22143b587550f361f2c2e486ab1d224a9c0ad46ab8e5a024c01c81af021e040c8fc80630476005c01e8e73070e47ea2e4c72d012600e40d7810f1cf64abc77744b1833205cc0118eb9050e05cc0118eb100721ccc39686e90dba1cbc75684b10bc217742aa855f0bda3a2c1cd840b1d520e1c23f83f918bd12c601192c306563abc271808f062603ac166806323a602fc3c188950faa0b3c19a419982e6008c01c80630e5a033c06d84d909e603b48e98199035e00c408782df0c7e12c479c8e85011e00f491744b182e6036c067872d007206640d7803105be18fc08791f9004613cc8e980d509621724315878c8c7f0c641898f048b931ba436e872f052a1b1415383948963036c067872d007205cc0cc81af00620b7c087810323f2008c27991d301da136403192f51d56023405f8783112a1dac2588efd255e3a1a258c41709b205cc97a802309e6474c076806301b6033c3968039033206bc01882df23f2040c0878eab011a02fc3c3888510221ba436e839b059a11fc3c6926908d618ac3fd8f09059e48f20ccc02309e6474c07684d900c63ac475c8ebb1d6e0c4c047847f082e02fc3c38885102211ac2a28e8b02fe3aca0b9c19900721cc439685c902e64c14192880d1ce2025c25884b50d563bb20b9c5c9004600e439681730c7e025c25a8eb7006606ba31fc173033213b42e48023059a00e439689f1012647e40d7880d02060c8c3ce8e7923f23c3474981f30c7d1e760318ea71e263c0c0f9838724063a9231fc72d012600e40d7810323f2008c1668063011e139c3478eef1d260e1c0ac879d10e61e2405f80e901c23b149138e6282e71724396803902e617062f085630bb905ce36e81990dca193c27685c9004600e4031872d23a605cc04b84b50066104420d91ed1d6a3afc75d928b08f613ac3a1846d150a204444287870b8105ce0cc87530046474c27685c9059a00e4031872d0dd21b740768e6b012647e40d7880d0736040c191863f1d46023405f8787110a20443cd81731d4a151491c4e6b81da1d4c0118ebf1d5a3ae431b8e6a901b1ccc398872d101939c601191ee8ec70234954463f8dba1b943278f0f1cee39c22e4c0db01aa033c0cc80390e5a1b9436e87630c7e27c48fc81af0062172231fc0230ec618fc8e9819909da3cd231fc0db019e008c166863f09de39e492c4f3581da136406d80cf0072018c39689f123f206bc018810305be3c2c77d8e9f011a0e1c91f4ea580c63a9c7528f029d57136406d80cf00c6498c7778e93011e0e1c05f9243256d27c60118eb68f1b11fc07684d901b6033c0318e6b24c63a1c046803d25d51d8e36e819913e247e419c80d50e5a033c01c81af00621b9406d85c9a2f63aaa19cc0db019e1cb401c81af00620b7c08191f900460b3437486dd07361d8c277833903e63a9c750868f1d250ce62e480ed09b2008c16680630f1a39dc04680bf0f0e22143cd833900c618dc7538ea5870e05623c6c6dd0dca193c07684d901b6033c0318e6b1e8e3bf49318ea1047602347524763a3f21ba436e839b01b6033c3968039035e00c416f85c9020600cc23f80ed09b2008c03191d309ea12cc25b8ea30ec61e340468f449d47008c8e986dd0dca193c2e480631e963c3c77f8ea3011a18dc11d8ea5870e486c66147638b9203b403187631cee02348f94e779e2618dc77747638dba1b9432785c901da018c738808d0ec539c67898eef1d261d0c1c38cc293e3008c1668ebf13e24c143438eae93e3008c75f832108fe03b426c82cd0e5a1b9436e864f1d5a18dc73892c709de3aec4f88e769ce3008c03192d124ee396a4f8c0231d7e3ab431b86dd0dca193c19080ed09b2018c8e984f51d761d0c5428763817e1e0c3c38895110a209c4088f3483331d8c0cc802313e239c43e649f18e621cb40498091012e396c26989f11d7139c601c83511dd91d8e3b1802309e6474c26c80cf01da0c9c0319259011a0c6405f8783112a1dac9484763804613cc8e984f109b2033c0cc80ed064e00e439686dd0dce1d8c9318eb91e86023418c91f9035e3a842ab81030a8a37441f592a88ec71d8c982802309e6474c26c80d5019e03b4193803900c61cb475291f9035e00c40818eab0c5647d47358813063221cc7878e930f3a39c2755c6e90dba0a5414f83949d4b1d8c982802309e6474c26c80c9019e03b475783191e9212dc25c84bb1d6a396c02b8349016d1d8e01184f323a613c426c80cf01da0c9c01c872d1d4a3bf49318eb91e860c7404687629d4b008c27991d309b2033c19380390e5a3aac8fc81af00620b7c7528ebd86320c747774ea5882e023c23f80ed00c639ac05f8787110a1adc4088ea508d53aae01184f323a613640768ead063a39ac31a8ebc901b024c90a81af004a043c93a80dc833303b4939802300721ccc398872d0332203475b8093242a06bc776810f24e9203607692730f99066619380ed24e61acc3158eab0632023401180630e5a137423f87cd101a474c05f92410f061e1c44a8885104e20440cc85011d76) (q (ReplayFast.packedGroup 6 0x5cc3c08e2b054a3aca3c0c3c502e64c140118e39054a3c1a3a9c1fb01b91aae0b2811a8c9f03bc0718e64833311f4936417382e60664011818b1c5505ce0cc8eb902e64bd47588ea91d5a193c2718eb68c9f023c07781e900ce3a6a2e4c09522d91706171925088cf0cac359428587ba322a111c0670509086e04a873324460b6a0ccc72f02e61b0c0b980230332086c9628e4b057a3ca20ccc1730332025419582df0b8208d497a86e90dba03640fd86b3073618ac0c581fd03f6008c71a91751c9a38a403387fb050a042c1c3822284371ccc0b98199012a0cac16d82df04860c2c2e080f7004e4bd40f7808b08ce03742799265258a086c195809505b60b842e2c0f324a1086e0118e3d04363c7a2e0c1990656025416d82e102e64bd40f7808b0b823bf478e8ed100ce0fe4077846723ed17060b981990656170406c922a8b831ccc04a832b05b60b7c121830b004e0b8497a81ef0116008c23385c109e6037407a85c51c791706397873308164bd40f7808b0b821714932808b03de4bd40cd8783112a1f5439786c50b92086e2c082bd0435172676980ef1dad17160118e351c5a4a6c03383f923ed1706398872d0e5e3b1c78f85810be2179468783dd1bdd06660cc80d901ae1acc3978173232906660cc92be89db03cc26f80be86731e2405f41998672062c0cc44b589b64a8210dc7330dd21b743978393080e1df20ccc1730e661cb4397840b033213cc2e04199878a06620cdc4db017e03cc0788ec683331cbc39885f10e5a3c147628f0f07f216042f28d0e82e705cc06580d70332066c92691ee83373ab418e80671d72023c0f180d901ae032c359862b09b6066c96882df1cb608d410d419b9d72136c06b80d90d6618ac75681e3096a039c0788e5b1d5208640cd44b5863a019c767421b81ce1d620cdc34924c1066636e817301b21f34372864f01ae032c37481991dfa3d1c94785c901b21f347a3928f0dba1b9432787330e621cb40fd82031e861d0c6fb83c5032e3c3459692d103b906660b980d90f9a13b436e86e50c9e1d4c932808b03c6035c06587330e621ba40cd839b033207f410d84b505960bd496882db05be077417082350b8a1aac77d8e911d86398476c8417021606d402280e3002e27c404e46ab870e3a7c7468e590c6e038c3ac45c580461aac2e28efb1c6a18c415d8f008b8b1aac2e282bb1e7d1aae3968cab032e2b2a2e2c0231c8e388c7168637036a2b2a25ac4b50b8a1f6a10dc6dd0dca193c01187330e621cb47298f031d4e3d0415d83871e9a18d46559315032e4b440ee8aca83331ba436e819b073605cc06c87cd01ae032c1e2880d03320aec10d82da83371b740b980d90f9a1ccc374872f03f6080c40682b7072610240cd877c8b930e6c750838719860f141ee8f0d0f0231b22e2c3870b8912d61e2878c8673008c1e28e3883330664787417382e6008c19c417381161aac0b9809506460b6c17092d105ea1cbc0f784b50046392c0118e5309ce38d403387a48437172410d8e628b931b74372864f0e5a17247818efb1dfe3c042c086311955172637386dd0aae1cb42e48cab19363cfc7938f408b9316047a58f3f0b91203636e86e50c9e008c3968e351ca6391c8ba881f1c991aae0b992d100461cc437486dd0dce134c40684f30d563aec75b8eb91c563ab472d817d09760e6c7458557070e1514640480d812a0c8c16f802722ed1aae04586ab02e6025419182db05c24b4417a9265243a4bf4406817d10223bf47508f391cda3d0c18e83870216151407392a89023487436e86e90736499404592d1012a0c8c16f823505b60b8417a88110216320c2c08e63868a1df2641cf3b1dd639bc20b80450976039c050801713e34a243bd48118e62134c39692ab1cb212ec6be83eb190520360118e4b0f4b008c71a8e311c460c7402284bb01ce1e5693e80a082e705cc35581ef23dd1aae0f7921d23a5086e2c092ab070e3bfa0b9c21b0d56086c37486dd02e60e6c7868eef1d260e1c3c6cf130dca1b74785864f1cee17263428cbe8437086c2e48eb8843705cc1e286e90dba0e6c7868eef1d260e1c749872d0dba1b9c90e8f0b0aae3c3c2a28581193505ce10d81730d570f148f744b585761af20b9c17b0f9a3af40b9817d050f008c0788e2c8437008c71c82b71e0d066678986e50dba3c2c3278e77043505ce93284f309b248dc01180bf02e60d3c0cc8287067338ac15b8eb2850f13cc1c180230efa45d415b8f2903371604795419989b2499405f8787110a1f2c0678327078a4b3475641738f1221cc4298785112e1e9426c8f0d1d5e3c3c76285810bca171c2a0921280ef04b401cc8730f29008e0b981990046494c278828680471cb40cc8023007201dc8e984ef0bc21554355407782e64bd401180771e363adc77d80eb23f21e3203bc17303324bd403b872d012e00e40cd81af00660ce425a419ba5ea01dc01180631d7e3ac4756928b09d603ac767819b1e22106c75a847b24761d7c00682848337008c75f84eb2516066c7564077804600e403184f125823c44019841b23da3ad47588eb7246e010423d80eb00ee1dac44a878309ba02fa3cec3f9042106660cc817324a5066e04a806301b60b7c11a828508fe1d7a0ccc17303320a1c0cd44b18d021b120cdc173033212c44f891f903364bd477d86ab0f1b) (ReplayFast.packedGroup 6 0x23c6f541f1863a07c2422c4e524b51e46083879090830224980440183ce100241cc1e723e120c626e92bc904b0224978407980c601e203ac06300e90a0e03382828143022405042d3811a0b4a0cec08b033911b6034846c813b022404e44a1811e1282235c06908d511ce034847288e301a4238428b80ce0a2a144c06705110586032816082b701940ad415d80ca05720afc06502bd05660328158893f023c24f409f8112027a051c0890145207e446887e903b223442047ad91321eb23abc8850ead206e44288668f8722143e14793910a1e4a102c89504091d4644a8750903322544374805912a2072401c80510051fde40287f68fd320143f447b3900a1eca408c85f10b9203e42f884c901b217c422480990be20e23fec85f10351ec642f87b08ff721e443647db90f221923e7c87910311d8644e87608f97227443147c78ffa21da3e2c7fd10ad1f063fe88308f77215443a47a390aa21a23cdc8550f891e3643988528f1721cc3dd4755912e1d523c4c89710111e1e44b87c08da7220c369478591021b4a3b0c87b0da5005e3b080168eb71d6c00b47578eae005a3aac755002d1d463a880168f07019c407478182160194914477d812a467a256c097095902ee04880ba816f024405b46238dea188a1bec6f906f90dfe37c837e895f025c25744b3812e12ca14ac06f05290b7e04a82de85b3025416c42db812a0b6a16bc09505ad0b7604a82dc8b2b1cb42ca45978e5a165a2ccc72d0b31164e396859282df01b40b740b5812202d2059c091016502e604880b88c531bd431446258dea1892313c6f50c4d14fe37b853e86f71be41bd43818df20e021bcc6f906f11cae379872a8353024c0d441a78126069a0d6c0930359166e396859a8ef3125405f475d80de4572011c0231c99193e0118e4a8c7f008c72344ed8046389225ac0231ca112963dc821083b303ac95741d783b21cfc0eb449d893a06d40d99024893b41140db907289370c4c19bc0ef07f20cda206c4ed09be17943c18895080b209c281433386260cda143c5dd0bbe146c2cc42858e6e1cfc203421b881a1ce420241af8b762e9a0cdc7fd1049062644a87a282e747fc14540bf83123ca40b98285017e062c25a40bf82e60a140c487a5011e064c37486dd23f20e54166872f0e66101c3be849b017e4c1414d863f033618fc78b8ecb03e6019407783f9246a47da0cdc08f23f21f2c3bc40bf82e6064c37486dd23f206241ca82cd0e5e0a1439984070efa126c3d2808f01261e043c692f50436066c06b81e3035e3c5c0c28ecb244203bc1fc91f7017e1e1c16788851cf61e6c20041afa3f23a3474a80ef2655066e8fc92f50f1a1e04049872d035e040c74c81f302b2490c0cd4189850a05cc8fc80230312392c78e8ea1054a0ac497a80651dfa3ba41c3823705061f3c42a877f050e07e491392151cda06c404480e505da011404e428782e60a140c480231c960a9477e82b11dd208dc97a91f91d4201941c382830f8e22543ea8f1d03260b3476880ef07f20ccc16782e1067e3c320c4c4a5054a0ac40c4821b8e5e1ccc20591f90f021ba436e839b094a023c0c982cd25ea1df424d849d09321de40f9878901ae031410d8ec71d863b041c38c73266e1f3c42a878b0eba02fc0728e5d020a0a1a10dc1f325ea47e43c0821b25961e1407783f9017e47dc3c182e1112a49e43da81b10421086e327821b0fb60fe494991f68fb7399476e8f0505d201143ca4789a3f21e0497a877901261cb40d78103021e1e247618ec11cea0e1c11b804905061f3600b92ed0f9d1e263968093035e043c90a81b103e64bd48fc87810f0a03bc1fc92168f0b1e047788e7d1dba4c7c11b921108011de68fc8e8d1d2a3a3c0f480ef07f247dc17082e3067e3a4a252c08f03260b348fc809300461ccc37486dd0e5e38f471484b5062601940f9840b253638b43c483f9067e4bbc170839b23ee126c25244b5811e07e490a81c30362489c8fc80231c7a38a495a8e231c4a0c4c03281f300861f3404e8779112e1e1425a47cd80460b84172833f1c711f2e0348e9e8f13023c8fc80231c7a4a6c7148e2d00ca07cc1fc87cb1c4a04143c482011c9a139405f87830f0e225444287b50f36085c0ac815b070616cc3be4789804647e47148065011e1cb490a81b104221ee43dd888510e61e6c3c4815b017e150426c84e50bc239323e5c0231c7238f439992cb1c460c1c172868d25c1066e047819a880304140ac428580460a1414f82a11c810a1e0248016850b05cc8fc86e90dba0e6c14381f9244e064c16691f9050a062c3d2428588020adc142478d8f1a3a623d2c0231c810a163be80230e6238d47258e29070e12642698284850f05cc8fc86e90dba0e6c14382b706920cfc399872f081205cc8fc86e90dba0e6c75e8f290efa47e43c08193059a1cc4047849b09323c1c74c81f30f1a0a1426992cb1dea47ec3e788550f161e7c05f8159020a03c473a478d870e3bd2142c28518c11e0603280671d210a1e0c982cd23f2024c011872d1c6a392c7168e2900ce0c7404781e9070e0a1c72984e70d1e38e419f82f525a20c8c16f82e11c62388c01880e3008a1e548f68499040232bc3a18e4c850f023c0338023064e0a1c26d80bf0f0e22143e58781051608d411d82df1c711e0601186b71ca218d472341738046))))) (q (q (q (ReplayFast.packedGroup 6 0x417e3f4883aa0b3024404a8306a06314542cc502da0620e1c82c9091037240b2818c091012642dc82f81b9206123061e59194850b0f2c18341799182264c1a7873f0e6e0a140bc840aa067024404a8093206642e40dc9060932747844c983dd12c947861eb83eb13953a162718e84a3a71a5c4715195812202548ca51bfa37e23e247ac8f50d2e255248dca7b0d2e246a8cac345060d23068ba919511820fac477519582ea05fc8ca817b23a5465601580cb02de46544bac97507d6291a8e9c1970122024c85d90350372418a3b3c7230ece224a8dfc6971311467e2db8584a32b025c049917b8a3616628bbc03b00ea4bfc4124409844e10228bac091012605d40bd81d6947b0f2c51e516d80ae02da8aec6c70d9a1522179c7e305e60dd284bc24b049a1bc2839c84910b2179a822c5ed0bbd3d3603382370ea13d2e27384170c6e11ca7a4c5a111b93d1e04784e504093d0e07c82f7016d3d0607f8f3f83fa037279dd0550086421273ace7508d53ce601d84bb013d3cd62c0849e9e5301d4793cee10a013c7e082810b20293c763aa876c9e3700f40394f1780ca4972789c7170de13c3e275863108d91f5e3eb80a09d8f07fc089816e9d53079c923815e9d370d841e8837a950b03e405b4a7f8b5e02c40f04a51a2ca1d1251ec345081d28a61348378876705241d9837a941b1d243a049e18b4a1d024dbc7130ce6253e3a3872a91bb146c2ca43b5821e069a115cea9141a08ac53f83b50af229421daca3d11ba08ac53f808b0112278475081bf037a26dc09482070e92253c1da8e9a93c308ac53f8a850f5e20dc40e8569145216ec28489e123313aa6115857314fd28f67548a3d045629fc7638a511e1e15cc5064f0f950a16dc047808b1da2212c40e8837045629fc285852913c215a451449e1845629fc54287070a9211dc2bd89e09d8f08ac2bc8a7e9d533aa42d1872d045629fc758c6f31d613b0e058830a88bb19e4311445388a6008422e4eb18e8e1d02755c057098e3a9e20d845494f320ec1ab87e906dd2996376862693e716dc2f3422b8456299248cc6cd0a511b9e41a8528845708ac528874b1d8e3b0c4448849045629447588a7913e61b9c37a89190e811b9e045808f0e5a1b9c51e844b1d55246676188890fde3a9c48c4eaf8a2a14fa756c27706fd1b9e045808f0dce1cb429f8eac845708ac7574ec58cea1882115c919011e3b0c444884901163b1c1158a0d1d2628f42d088350fde1eb40468ea71e1e23740588ec51d753c3e04580891d4206fc4db8129129e09dc786c3b3070108ae542808b011e08ac7688a3d0b3e14fc222844b13c213e44f94f0b82d63c2638c85569e0b1c641ca4f03869e086a780c5bb0bcd3bfe37586230c42017420e84549dfb0d841be4efb87920dea778c44b0c4d3bbe3f887e50fd93bb638c816b07293bae2d885949dd31d2c3a04ec7823a3ba47638a0c9dd3047404580891dd223740df87af11163b0a774c11d150a1bf40a6894f1dcf1c8c76ec8890fc61fb276cc601006d3b5e39c86bc9da71d3435e4ed18b6e161a115c08b011e141c28a822a9d9f142c765d1bf10953b1e045808d1d8622243f788350a563b1636883c69d87470c5424ec18e9a481275fc14b0a7d3af630085ff006d3aee8f085289d7314542c94eb78dea1d02753c08b011a0f3c7534e89867a3a22115c58914790876115821d01b93ad60a6837e9d6704a40df4eb18116023c2ce85a51d593abe4f98a798d2a29e2756ca3d1d573a4c5064a6594ca1a4c53c4ea987a6246648c869714f13a9e4a78ea586b20f1a751c24305b1101e1a284069d43022c0448e9f841a06f274dc3c908113a663f88e9591161c8a749c50b0b113a46033881524d64804938800d04453a3e04880f701b91e162d085988c7718ec3ed87849d1b015c05a4e8b87da3bdc20d91809d0f07cc0f781f7212d3a1620b84811ced39f691987769cf7039425e80470f2939e6020847b1cef11b473ad26f00e939ce02780b49ce3174c28d85929cdf07fc08981a69cdb18c43544e6b8d6e0b12732c117034d398e0f9838702b1398628d859d0b9a164a72ec0e7008e130c0504e5b8f9a088a72cc5ad0e81394e1e883788f37169c266425984b21e6c3cf440390da11521ffc40307fe1d02728c23704fe48241414e4d8dbe1caa725c36106f1391e26f82049c8300ec24284c300ea38f697f809e9c731ae43a04e35a53a497a3e3c7c70d511d4e03687529c63038401d807286370c6c9384e2d8b561d02715c3d30611217e11c82d310be096a714c41308d5389602e84548f6f084c04f928d0f6d388e3c9877a9bd7481c0974caba562084a64dc4c3013d320e0ad918f0eb531ce180874098c300d422b49f18e721b1244ec54502c122661029218912f06c40a8489582b64c740ce488d8ede01d2442c61f058d220e3b087e091030814202487f882611b243dc3cd03b5074602a80f7060207440594865861e219243cc61f08b121de40686d290eb1dbc23748738ede01ca437d20b00e521b620f841d0de121a6039920b0f01219e270850090cb4a54169485f8f861f4a1ccc0e5008a0bb442f439187221b8c1cc4863a4ce11b2206c0f30819217e044924a8f2b02243ca475980ce1d6240bc067102d2176071927e8ebf01a43af485781da3b9a42ac4df264d214e1898ed6909b) (ReplayFast.packedGroup 6 0x1ac7d686371fee06347de4fad94fa38d697387249513105c7a584a3093d237e23b847f09ee13e44ef806b1fda237c7fe4a7788ea13dc23f847705ce1cdc35a892109f2277c06a80d100d62a242ef8a771fda237e2ae88de94ef157417f491794ee1a5c48b4a899ffa165446e85330af9248606a80d301a201bc0358029004e17747e89011063e18dc77b90091c6a0b7c7f042e788ee11fc27b84f913be0354068806b05ce3fb47fe88df0bba14542cf81870a7d237e035847700da11fc7c584750afa06340c385411f663dd40f3810502b61e640ca88df0afe22547cf858f1ff623c620b849e91bf035406885dc91ab034401291ea918f05440c842ff8052006417f48b5839e069a173c029003211d417382ff8cee1162173c2e700470354068806b0e5a177401142e78a6e491c23f86f70ca213dc27c84fb13be034c03580270e820bfc1e982d905720acc33b82e7116a0bbc1758fd6916b244c349891c85cf01ac7e0806b004e0f4c06982d91f7e0b9c444872512420b3c54442e780d6009c1e980d305b23efc1e887e305ce0f0c47843fd8fc60dba17fc6510a7614dc1fe86f70e820bfc463844b11aa1a4c46f42ff81a2030c11985330a76277c037806d00d601840128019116a0b841e781a7249a492c05a82ff05f6131c3c292531f563dfc7d68f971f5e023418b81ed24a1494e06a80d100d606cc7d2855d0bb149360358f6d041a27044978edd9dba1c9245ac0d1018601ac01280190166069c7b543fd8dee1d0406880c300d6009400c83fd07960f3405981a7116a3dae9258f6d1e9e06d47b5524ba4963d540db8f96a49706e40d98f52916b22d4463844b0d362352923c47f00d63fcc2ae924381aa03442ef4e23813e388c097524180d6022404788ad1ebe131c7f8523d9e2e157445746b7863e0c447fb86b71fc548ee9178fee93bf19fc4ef52399e3a01d2915c06b1fde11f47fa522780d63df423e8f769cef00540038e76a44301b40358f9308fa3e327ddc06b1f7611f47da49df8782277c3a3922a93bf277c1e0921d0af627b49109238943f081c0c849df877a1d2433f872b0e1e489c8ab89df143e450a91cc57b12cd287e0378a1f2229277e2bd89dea46f14248e65235939e04a44624f759eea11fc24290869eeb01ac7bb84771ee948be23f84852275287e31a914a87531c4c1d48a1ea2af01ac807d00f22ae1224801522b80d61cac9139143201f11fc23e900ea45311fc8a14e79882639e2913c0d501a21c442ef520f8516483c0b0522380da01ac1c38f90a4430f8c4ca4a83936a0f8c541521d80de01b41c84a7f87a629fa90dd1eb03ad48662d18740a42f09dc5328378a42b01bc909c5fd0c9521de3848877239906063b8881308fe06023afc75f0445484608b811103b5482618f8222911b13fc446882aa40b032406386b29047131c3ddc41b0959128625086a90f76208a901c1ed02160582738c5a1095239c244ac1ed021606cc44a4e358d1e38d28ffc1cb076947ee2788423095d478642381bca37f1bfc38f51958e321bc28c9c74f232542460b5871920911b2e36486cb212145be2d485f0a09f0e8474d50498a36155a332c5fd0cc93a9e311862100ba3a9a530c365027a0dfa523c3d301620c1a21dc43b089200da512c70f143f1d2439549ef93de133a501c091012a09dc18449ef812202541a282690609274e1348380921302141644689907a152a267c4cf0af2133c8ca86890776249447491f713f2026c48482cf151924260488095209119963328620899f1a2426788ef924a234634b8a8c8d070bb482444cf8ad21d2447784cf079a1bcc8f0890922de27d2267ca2511de0eec26790310ab61a0c46844cf899e474c45c44cf944a23bc1dd84cf0ad21a0e06780cb0126287c2ec9202899f0eec3a48091005e006c2b491f91212280c395868313a6133c4f7809b0852115482744cf8b42133a512c8ef0776025c04985b1148e15a48fc8597144a168434189ef09f2274a523c3bb0e9223bc8ff8711146f287c51285b7146d25d604b80930b46165a477c8ef079a0eec3a4840891df15048df83bb019e032c04991fb0bb228ec86783eb12ea065c4774a3b94c228ec2dd8a4694c316cc2e18a60a407065c86751ff8cfe1caa8fdc5410e920eec81891f90e5647ec26791f30e921cac4fa84cf812e02448ff848d099d47fe04b8091005e006c339845909a91a0e3a486830e5547ee2d091f30b4227d28fcc0cf0196025c04986e10bbe166a8fbc5a72079449e118840e8da71b4c4048528a0c716bc26949f58d3a27d2344c68912221a5c34d8a6a922319dc8f34689877623e44888688921709c43114689920a0d7438186888d1741b483181b520411a2604b80950e4622248198901121621f448f86890d16449a485c0970126141c28587851215244647c91f70122024c48888b9079a050c0ef4911a062242c0cb9161111221242b7855d12224bec48451f78b5647ce8198900a3e34b4c1b850338d2a247a816d033078a40b28f7c26d060946561e68091012646528f6d2db06e140b60488093205941ae44487e3078540f604b809109a540ce04a9033207a06d40db906aa07b40cc0488095203a06cc81e51e1812e02fa8cac5a9045a07724fac69713e942e6285852aa063025c049859f206142de3f38809239d4246295906186e2)) (q (ReplayFast.packedGroup 6 0x3e242a280290032115425b924100de3f24274806111bd097601c9081030643c42f2806b1fde09748784a278dde1b8c2ab48978eca14a2086c4e900c207d42a288af01d60c441028f170ed60432439c31724bd1de62d3845488f3069c7d042ff8052006437b86f508b100e643982ff00d600e40c38ff280730bfc23c8873144e11f423a806f00da01ac2f685e90bd611dc0c3856f0f4a3f247c48ff51c7e3fb47d8861b0e8200e47ce810b0ef20c7c1888ff71cd63f8a3bcc47700d63fb423a80290032115425b924100de3f247fa861b1f8608dc078806d1f12079c26e8f1708ca1d62327c7790c9d21ce23c82ff1fd221cc2f68f1d030e15bc917825d8052006423a84590c1203a4037806d004a11fc24490ab228a44440f3861b220200fc11b827f0eda1dc43c3878b04ba084c1b688969e3b061c53bc47f21e1248623f90f490e711fc0c3914288f33fa44ef8a57144e11e452784650cae1bfc510871f111220d4490847b0aba21ca490c2ff030e3fa44ef8a5708f2293c32b86ff0e3e222441a8a2705fe01ac23b8fed0a7621ce2988a0688f30bfc7f48a270cda21cc4ef806b1242061c7fa84791fd9248652b847500d6061c29d8ff51e3a15f2439c9df08ea00a400c866d030e21cc29d857d12421162513ca7705fe289c0c3922e94ef0bfc0358a769e3b195c7b74a2785fe14ec014801908ea116403581871fde122433b914489db22243f191b285ff11d403580290032289c7bb8f750912423c5448fe9144e01ac7bb8489211e420439484ed14ae22c424280ed1eea01bc83c806105fe15742258a211e3a292217fc06b1eee12248478f7508ea0bfa276ca2700d63ddc244908f01da3dd4741908d00da416c037907909da3fa423a8029003217b42f485eb20e2079c2b7861b08b2402c83a4f1d8e021c7c444888710c220f48ae85490c32143c288803f046e3c7413f500d80d63ddc244908f1eea3b8e23a8ee2944f11fc513500b8e82182401f823704fe1db43b887870f16097412d8213042e0db417081b107ee0f527b7c659149e24845244a279fd201ac5138563116215040378f6f00da3da47b9806109ba06347b680f111bd3dc6035806f1ede0c4415c8f70847f08fc11e87609ffb1c7c3b08886944f01ac7b98a271ff706347b64a279ff601ac0368f750ade11d4913802900321164078847708fa13742bc8f691ffa11943338a269ffb01ac0378f6f00da3da453ec061115e237a513ca7d1416289c2a185470a5a1d9438f4ffb80d6490c7bd4feb94921a4c5294fe98bc6008a78dc81324d6463c938800b02b529de0c38fee91b717f431147fd8ffa224242ec08b10b921e618e920c8c9b1f8c1ba46498c9a1b7c324487390e6121c23d914490e744ec240913c8c3700a400c887882bf003c239403981a247fa011c4750046277c037806d00d600a40128019004e13ec17380391e4a3fbc88890ab22861224917914510e6420429d857d030611642a085530aa243c4304861b0c3e079c3789101007e09fc11b876b0eda48cc3c3815f04ba0e0c1b6836a90e700e4173806d215601bc88884fb020a3fac0358f1b1fdd00e6173806d00723fa4859403994ee13ec27c82e711b6061c24484f701aa034401c908d211e17642bf8ffb0026001408590670b1e422c24f887310413fee7fd827f056641d27fdc06f20f23fae3b592331cc500e653b847513be13ec27c82e711b615f4292818d090a03440618025003200f40828fe921ee454429985371c46415c01c81b1036602d486c84c70b2606a201cc06f223a00f409780390ee209fc0ec9105055644e2711c1b91c453fa653b92429f5b069c7d3cfa7217e06dc8214fa7837206cc81c4f958eca4662771c02900322a2633b845694ef150446d848505ce13ec23a806d005200640c3855d14ee11645444a7794ee1504242806d15133dd4858818d007a041454490f494ef1504244806d14ee42d4847818d007a041454490f894ef1504037806d031a29dc85190e320f200f40828a8990de20e253bc18d0c3e01b453b909b213e09fc3b987dd00da214c15c90a694ef15040f98a770ed609fc78d907494ef48cc1c3815e9243198438a9214922f1bf43a248df870e0c7475448db85ce01ac80188db09ee13ec06a80d1030e06347bb8fb511be15042ef48df80d601b47c681e7020a01bc7e6831d1e2d236e035808f011640047d088d58b1e2352456c74d2341225605884d685cf11fc23e84f709f20354068806b05ce455c7fa92430a82177423e847f00d6061c7be922122ae22540c68fba912b079c2bf8105112a056c7d387990b1e0654478900a85cf11dc23f84f709f213ec23a89df01aa0344036806b00c20b9c39b86b50d76248453b891711b6177c7f98ffd1f223fa42be8533030e06342c98f7b1f7204140f388ad2446404418a923e915b01ac04488ad098e3d9246dc4fb09f213dc23f82e70e9a1ad435d84750e6e248453b891708fa236c46f49178afe01bc036806b00c23f247e88f831faa3f1c2c783151f9e023c20b849f033605540f3818d1f55236e28d85410afe01b403589170b1e236c7ca8a891f1d245e036806b2022155c31b87190e2a488c4c048db8afe277c01480190aba115422c84d30cc23eb40f38ee30c6e26d448b820d0162236a771c06b00c23fac8068311011e105c771849e9f5b) (q (ReplayFast.packedGroup 6 0xa400c8479144211942a28a4f1cc612dc22b86610bbe455a731c02708f222c407881e709ba018418e88809bd71f0428148d58bbe3ee23cfc79f0e8122ce06a8029095e282c25b84c71166235401c80431daa0b9c0c680e705723eec0f38f4691ab3b54173802700d611f415c8f669167282c26384751daa0b9c0c6802700d600a400c88d501123d5423e84791ece22c42b7856308b222bc23286671165235650584c7096e3b54173818d004e00e40358deb1f5e3d5426e8fbb01e6398c0fa81ed1f7223547cb4e63808601ac0378fab062201843ca82ed1cc537ae50584c7096e3b54173818d0072041401380d100de01ac030802503ce3d8c7ac8f5d09ba03c423c83111bd6118c2a282131eca06c49258f6d8b1e06a27b1c1e70072010c0718f4788f21eda731c2b31f5137ae0f380ef1e2d282e0138ed5141601ac6f58f4705ce06347b88039020a11e41fc80ef03ce3df410b44638f721ed4922820508c6056a6f5ced505ce0ae47b64a0b80de01ac23b8fca929b1c9444bc50b112d24864ff8465141522d649e846512991ff61d5898a8d6f37ac3cc43ff875625da173c027007211d4036806b1daa3e24082847709ba48ac7f682e703ea15144908fe31ec60ffc45a806b1daa11d401c806d1f12041401384dd08ee3fb417381f50a8a398c3cc922b00de3f2403087fd0c363f0c11b8755082e3fc42638f5f01ce1adc78b47fd80d601b47c4806f1f9215741c8838712e50ffe0358ed508ea00e40368f89020a009c26e84771fda0b9c0fa854512423f8c7318799240e1ff49158e3f0f4a00a400c845508ae149429b861f07fe3f0c024812f036215bc8bf48b59cc61e649038ed500d6009c23b8fed007201b47c4810508ea022400192411ebe12dc45a492180d601b47c4806f1f9200a400c831101e63c5c91e9241096e1152173c7fd1daa01ac013806f00da3fcc2f682e7124201ac0368f8900de0e1c7e44e639daa01ac01c806d1f1204140378e631f913d8e02482af1f853b5623f80268ffb01ac01c811d00da064219bc1f50a8a056a013c7fd066e00e403690ab020a009c0768ed50bda3d8a76ac3370ffa00e403690ab01da041476a8f63a28607d426f806d215601bc888806107220c741c388a7247d3b563fe806d215601bc88885b100460e1c490c39112ed22d60618029003202d422a81b111690276176809c8ffb06340134073890a12248a94027866e01cc878802721da122415c90f883b307cc43c4027807201cc19b80d1004a009c0d88fad00720cdc0398027036201bc87181d90ee61f7418880eb0186006476a80b2804f01b484d810500de438c0ec876d0f0e481c01e812f0a4a01bc871847501a600a400c8027090a122449090f90c36116486f8609046e096c17082e305b243a2039c7fd03d20cdc01c80e9007a11e403948b58a4a04ba23cc5e308f11ff601281b101a200e419b84850912069c0d981b101d2030c037806d00c200647d390c7219a425486a90db016a079c26390d70572023c26d90cb03b20c44916479f81a2009445a433780d600e47f7818d1f6a0cdc2f180f11eed0cde035806d1f1a00e47f787fd031a3ed40f3810502b649143dc80f108f2084c0d881b9066e3d8a23cc5e500450cde035806d1f1a079c082815b0f3e1f7423c83371fb911e6078806b00da3e340f3810502b649143dc806f1f9a0344012808d062e3c5c27b847904250cde061801901660b84037806b1f9a0bdc7f38311066d3de60dc80e3013d1de601480190b4a1de23fec03900d63fbc3fe818d1ef13dde035806d1f1a079c082806f1f9a3ddc1098f7d8f7249147314f7980d63ed4078806d1f1a079c2f18f79248a1ee47bb82129ef301ac0368f8d020a01bc7318fcc9eef03440358025036211e60d984788f6f06e43db4e238086038c7114f758c422a26375853e8ffb01ac7f7818d1f6a1ff42f2806f00d63f340368f8d1fde0eac1c389768ffb01ac2a080d501a2177c801425d8e3e1ff4245403984ba00e40358a891fde3dce23b8fec951300e45444f7180d63ecc23b8fb49edb01ac7b68ff9090640127b6c47d1ed311dc7ff4f4788ee3f92655c2b91f5d2a260c38f7490a301b403584771f150976242825c80e732ac039482385da0282206c74b0be1097601c847f2276061c8434039881a00e412e847f08ea00a400c84550a76489a12ec47500520064544803984ba061c01c45c780de01ac0788faa8073103423f825d08fa01ac01c806d1ed2151425b84e91ee601ac7be8f7100da3da40fa80d500c206347b680f10a06209c4288f47040a171c7bc80890afe208c7a74f7384ba1034035847f007217947fd440d84ba00e47b9840d0bca0634838440d80d63ddc244908f207201b482d81f509be03b423a8061005200642068fe924e205543b787c12016115c25b8502a017187c805440d80d63ddc244908f08ea0634838900d00da416c0358f77207207d407685b100c212dc2d0840d2046131c84585931e8e14543b5861b201709fc83a440d80da416c81c81f500c20224206900aa08708dc141503980de41e4188900b857241fa7f4c0d50112023c811882321153dce0c3825c9edf1d943924f1d80da1bac36f85569cd720ec3f4837484bb01ac12e853b1ee611fc840425d8072097423a806b08fe3dcc0c18fb101e201ac0c18fb100da) (ReplayFast.packedGroup 6 0x1af2912c6611fa6192414b86c0a4431a5c34a8b3a9b130cbc3624bc789e203725cad221178e1a6c34c8b94978f2f1c34e8d88a4471a7457b4d9397a21a746c952218d2a1a4c34b8b90a42f2d1c34e8c1aa42b189c311867508a9483602a80b4a36b0d5c8da520b8d2a337a8dfc653237d48260949080a3ff0a4432550818d964202882c349220947e63508bfa9c0347e470086991b0147e634a86931afd47b634a86931b1547a634a869319cd475e34a8c10a38b04a436590f4a36b09441b7519b8846106c8b3c6770c413f4e2fe8fd29833306434a8c4ea2bb4714297515786921b128a9c6991b25454634a8ce6a27710c48cc51398d32306a88ec4f10d6544161368302a203005c4eb50f986ae1b5a87ac64d0e4543b609d8036a1d3475c39250e38bce466c38f50df8b76372a75fc5ab089a3afa506c3cb141927a600b89e8932b005c4ca49e5802e279286dc197059943660c98ea4a1af142c86ac0b1219b3aec39250cb86ae0dca863c443112942fe9818722a16b1a4c6f950b18da20dba855c3490615429e3818720a147086406e4ebb8b5e222441a8ebaa13f228c3a24ffd8bee1bfc7fe509b8fda475c96e50958846106c310424d849a090c311488386ae220c8d9508f88861992845c4250c41421e0ff8113035142063918f6791121f8c41a8f66a0ff417c29550798dae1c9283ac6670c41191633185fd0c8939ae735852aa0b719e47d650578d26314a322c70f0c8936662db85bb1b3119363268888a09f14a423b8548a08b147c378503982ce155a819c50b1d2646bc294500d8a3e05b4784500b8d262b7a804c0f31e8920061fd88010e413f2e2848fca9fff1a4c68c46d58daa1d027fdc4f10ef128363798a0c9fdb3a948da83c29fd317dc35086909fcf0d642fb87609fcb4b7438f8701186d3f8e21691989f9704a47e54fd38cce188a7e5c70123d13f1e02e84d689db13b48b04fc386ae04a48f64fbd889e09e43134fbb8cea110c2494fb983f203727dbc34b0ef137fe32b8dfe9d5301947544fb58c6a1df27d9c3a707213ebe00b89329f5b09b43144fab84da188a7d4ce6b0a613e5e00b89ce9f1b08340dd46718ce219227c3c69319f5353e3498d4e9f0719ec3144f7f8cee188a7bec1f904653de61a3830a9b5f36bc3498db09eef31143498c469ee319dc3144f67a38a14aa446c69317f1139e076888c8943139c250403981de00e2069c0e301a5060607681809cdb13ac73648d58e022352411c0451045326e0738c9a9ecb07f48224f638e961b12720c0e71c812156078885490a703bc429484d89c62132422c0691089210601d88408ed3136c3b4461b8402186a7acc0431ef122562d78894947b1d3451e4f558e2247e21d9c3c9076510060328400904b03844124f4b8e5a06b401981ab01b23bdc05f4a03879e280a7a3c69d20653b8e0a0904e9dab0adc15e86c09cef18dc3af4e738d02124a731c08b011a3a9272dc4f3065603723b2c76522c537ae38b839719571bb43254aed86de1b442944a7d8dde0e5a505d20b00e92486171849a8ebf39dc3af48df80b2054246ac5090a9922d638487010e0e3872459c47f00e521b66038d4102522bb2428c237063a0a0a3e1c0f51ce51ede28a85948f431bc4436879f8c0a00da3bec6fd22ce1d123bcc74d0d851da620a84b9093d1856124877c809b013424186150869186e277858f0bb911e61e79216880b16a41e98ee885cf090414a402780ae02ca011c6372411005e036806b002e0b9c013802308fe06347bf4023804e11fc011409d8b5e0782011c06b002e01b40378f8300460b9c013876909ba488423c82b91f0e0c4420284b7013910167719220813b22c4078806103d2220201cc1b90139008e00b8ed505ce009c3b480230071088e3bd87c304b5008e91084750bc601b40358029003206342b785631efe115430d84b71f02008c15c8f86804701ac036806f1f0608dc02484dd0622101491280230445101607884048447018491282230c56119449088af0ea20edc09188b48ed311fc42846d98b5614fa2e3c6d90daa155a231c1c501691186285852885ff142c37342818ed21d12069c0430f6d02f63e48282804711841114017804e00e41738ed5116611f40c6806f00d6005c2e38fab1f9e3f4c23c808f00460ae47e3402380d601bc0c68fab0626079c082806108c60fe410b40178072009c1738ed5141622cc23a818d020a01ac03080230ade005c7db8fbb01a6023c20b861b057211947d48faf009208dc1888e5a802f11d450580290032008c2b78455096e009c76a88b30ef2134c2b185e309ba02fc17f806b11aa151400b80bd011e022c8048fa30bd61e7a05ec0f103ce13740308880802f009c01c810505ce282c26e80230ac611d401480190ade115446a845f01e2079c2f18061017a237c3d087bd0802084c1408017024e04941db893891bf009c07884b70bc613746f548d581e229f2011c02700720b9c76a8a0b116613740c68061004615042ae80d301e211e445888de81a711d426e810501aa034c03580611f6e3eec04784170c363ea40248237002e4c447a58473249e3ef2011c02700720b9c76a88b309ba0634082806b1cc63edc7dd808f11aa008c27d81f50a8a3c5c1888caa91ab0b9c0c68ed5004e01ac06a80d11442151446a4e63804e282c23a80d501a2)))) (q (q (ReplayFast.packedGroup 6 0x481436053bb812e4eea78ec6eb0dbe18046d2855702f23c729e5c7390d7d4f268cd92c51ded4f1639693c4a78f0fac5a653c597a246529e1c7e307d60f0c5eb53c187ae2faa9b9c18d22961d0c8a6432383464dca16dc32305b5465628d9194a5ef1d0497b81dca77f0a1c2cb53bd80ba188290dc01d027e486a64dc04719354eee20d8036a42b007c01a9214a77304140ad53b7995e118464c4f119e2202fa9b4c0c526d14ed628586d2a63b4c742cc539da73a2f529d9c3d719913c7636f86eb20723c728dbd1b707854ec69308b74a75f319c2db8c6894ef29dc7d84f1da31a3c7401b53ad8b46148c0d1936727574cb42cc53678b464dec2ca84af034646326e7d3671b9e36aa9d4c1a10b294e9e38b8bd10de131c61ee8c70a74b00f403a53a387ae0b3c66353a198521184621539f87ba33f29cec2cf1c3d4e6e23e84891fdd411638c9044a6eb188c3768378a2530d8c1b2803697a30d9c8944bcf97a22f3c5a48ba30bee1c141ac86d2a25b059c0c8512986d200da867d129078a433a869d0d3078a44b26cdc8890fc60f741e193749b331d1438283dd1a590a0637e828098e30fac63844f59b32366a10cc03704324e6c27a4219806e037410c819f03b54e6e2eb81a30b3139460768e50a73329841bf8363006d37be6c284991bdd4e5e1f5939598de1a8463651f9a3f22ff29c9c6f50656119c16f84f1006a093405f84550d6a3962521ca5d148616cc51a5391833e04cc10c81d6a71f03740cf81d6a71b1c6428f83690de13ba62d48ee8a3c71c648f1538b878630a29c4cfed18b94e1e0589062a70b05ac1c8538382820e026d2cf0b0af9225e69a8d2f19ba33fc68b889723bd366e6cd85c31b494e061f58c62a6ff34542db8d1ea14706340f04225844a428a9bec1dd0306077a9bdc5a30b254de683592dca6ef11948a1537597ee2fb427c8beea6e7148c2ca4e8b8dfe378a253d1871d16129c8c548fb802e23ea9b8c251057d4dbe25c84e6a6c31c1c9b0536da62e1c7a8b7c2070b6245ba9b5d35906f1399e3838e670e894da606485e0a6cf142c2868da0a6cb081c97353638cb22fb23cfc6030f3d4d8641e850d0b86152c0a9839aa6bf10f429f4e679cce152a9aec0f11e894d6e41a92baa5b31d3496c46898d12221a9acc26104de00da9abc69325454d561dd8ec0a6a71a5c692535197921a5c709534fa5e613fa9a6c69b0d262f42942c0f32509475638191d4a4ef1a6c93b534b815a0272950d2a11c29207e1ab870d103d4d262168d6c835f16dc0d75347885a11829a2c4ef0bb14d0e2d985e6a6831b141568492a67f0ab4311533d8192177a99dc4f30bb14aee44f92baa67313bc1f6462584e2189299bc51d0de14cd659c869718154aee38385bb25754cce1e0872aa66310ec310532f913e1d12996c4ef095d4cae2149198a6531a5c5a85221a4421a7434a8ba0a44335a434b8b88a42f488490b5327803e00d422a4bb780a20b0a17fc2ff176d3c4e37a85fd1e252ede5db86950d2e2e328cfc50b233d4c9633b932384e618a2990c43f0c4d4c7e38186ff19294a9e9538df8a63b13bc2ef531b93ca005c34b88faa62f1bf438186ff19854c560a1853ea61f4c3c62185b3186d4c3e2dd85b718553c7606885dd1e394c3606485d8a613024c04881dea60f1c0c3808c64a6070c8c16c5301883612ba97ed2fd0d2a1a5c5cc52fd97a61a746ca522b85321caa6c9d22b1b2535ee38b82910bfa199c3234bb7976e1a746bd51c98a0e1b448e452f58b86245a978c5bb0ef919962228664a393472429f4a2584a24a62337c66f14494bbe20d84b2a5db1bf43818cc6a5cb43a41ba52e199721a6464452df8d362dca96dc60122cd437e2db90dea5af1a5c5a552d5810a39ca969c1431ee9200610688009ba7170c6e952d1a5ce1c8a966c60104c6188a326c72304a2193283ac5fd20e94b2e37e86ff1b214b1e2fb928ea58b13c436052c38d2a32123d0c7170f414b068cd84b2a49b0cbc92652bf8d32304295ed20915bd373e2848dce814f16bc05352bba4821d1295bcbb70d3637c295ac42d0a514abe1a48f62a55b017422c52ab8d421c143a251d586ae21f48ea52a78d2e2ee25dac6930d2e2ed260ac695182935e634a8d78a5471a6c5e952a18d2e2f2a94ec0f701654a6e93a911ca52b13c435e5061a0c214c23d1c7a310294a4e2dd8744a51f119432b928ea52310948b3528fa51e1c8a3e5c7cb110d3ea612884251f514a3e44787db0c7149663499258a5170d5c3858760a5131a5c6e2527f99f649f634b8b669db318a4311844f1db149e693c927d0d3636e293ec69724f32e7c93bc693174149d698486c4a4e719dc3625269a62e1b12827c80d10121c1c8275267953a1a5c578504f8a1216ec82752659c3e1a5c5ea52638e2e0e5a930c6971a6141fe284907f236534ce699869716ed497e59b869717f949762fe91ff8e2e47fa92bd2570d26497292bd2571649095612a90f9a1f2458292ec69b1551496e1ab92d4a4b31a5c5b752578d2e2a9a925c7472495495604c81c08ef30d3c3bc5253a412490e921924f968e1a6c627524d840e0fea72fc3511cbd47e68fc8c00a4971c4c33f9247875a1caa921c6930d2e2d0a59ecb3d0d2e3092920c69f0d7948f602a80ba953f1a5454f522d86ae0dba915c6950d2e2e5a913c7470ce6) (ReplayFast.packedGroup 6 0x1ae60b283968c8f19dc01481d10c3a10fc76c81330dda1bac323864f8236059c2be46478cee00a40e8861d087e3b642fe86df0dda17cc21289110226191c1d583948c8f191c3278cc91bfa371c70e8c5d0e160d5c9da464f87ba4ec2323d3170e46222441a8647276e0f5c44b464787ba193c9cb828083a300a42d7903d03a107861a086b10d81074601490cf0cee4b3421f80370c46078439c81d10a46068c3c28eab095249d476041d18afa191c39c813320c6074436282ad055644b2323cef709e23b5a0f0c029219e19dc966843f006e04cc2d781e10a46068c3c28eab03bd07860f0857c844b1b84371811a83c300a48678677259a10fc01b862312221bd40b381e1044a0eac1b5cbd11e09089601b8715017e10942d784d306d6059c28f8133084a0b742d78207038a046c371818b0c8e38e4163832d044a13cc81c464784a21b0419782970c8e434c35c8d3327664c5c85f46b98d722f3c1ee92608d734c5c391889310060fec9ca90f923f10dae05f851f026609440ed912d2422064c15686f10d821bec34f836b0d7231c238ac5af04a2109415586c10d3e063405f851f0266076c90881930de21bec38a836b0d720f746cc41e18a3e04cc1288029087e109448885af0cee125475593c91dee462c0ef81e1065e0ab415584f1207240340c982070df60dac90d9225273e40cc6a952258e4642fc9e1888886d74e841b5521ba7364dca8f2c44b0c41433e2279324a1470eac90e4ec1812e4eec9c880dd044a0d449f240298cee00a41e9826d069244147e986290616015c9c986c0947703d405b4a378bfe110431042db879a08b4760421d8c52188c2ff8454805300a433b91e525fa08661ee92f6838f11449924029805215bc10c9075005214ec299821d1fa60aac14b82ad04c609441a8916d08a211042fe82db0cee428c32586e30e2e4f9c90d81c702f6046c8c680371eca40c48678a3b146d486e0eb8ec70321428e2ae80288d730a041ee864f87d64eba10ec2191fa60ab415587a5005216b437a92250e81086616d864f04321804131828d06ce093a10cc6770c9e1ae4014853b0cee0d0432786b904320d448b6802908a211042d6921b214600ac0129389043a4e3a9c4c74b06a219dc1a780d923121034103832f25fa364c8e1889310060fec97bd0fd27a1428e8c690a2a4371bd4774872d258202fa35cc6290c420a5c15593dc8433193c16d8341005219dc22084512436428c9f1821902764c6c5e886b9006d486e22884410cee033c06a8bd10d721104228918d075605948f5c391052e188c8cdc6ed0dbe0e5210cc45108820b6c1a0835127c60eac90e8bd104321ae63008263051a093a10cc5ad08a215748b681e127c6110437a803722be062c9d687a525821d0435c8218a1471acc76b464f869e4bf41ee90fd278d190e0c6818b058900a601486430cee193c3144d9b82ca0e52327d1e504a23d8c6cd46438cee00a431482ab052e188436f86ed072600a49928351016e19dc31482ab055a0d041a786210bfe094496d90751b361d2c3218133231a1acc35e46438452075c0c885631d8d00a633b90a30e9600a4362452d82fa0e421b5d39d2711072e32186f0805319dc851835122da0dac01483410b52465c21283ab243a193c22a802f0bfe466c31182ad0a5a072c90d452d845214b2327c2290036014402d852d8322075c0b493e923d50dae2d486f525ed00a61a88341069e428c8cb86771dfe1bd49f5825104e6187413182ad052e0aac22a8ea706d6193c01780290de21bec2d4842527da1c54324869f0d5e08a406e840d040616c40c8811d0a5a4bf29f6c5630e354fae1a8916d0682428c21286770dea188c37286ed0dbe100c00d801900b608a40eb93e92437486c97e53e98b52068406e85cf0819486e6c991c305ff222417f9220a147428c9eb921b0cee3bfc2be83ab1b4a1b042799385051e1aca90dd21b21454f5e33b925ca437486c14b82ab270a15f290dc6770c461bb41d58eed0af9428e8518677243647949f6521b8dea19dc7e986230dca1bb436f8601080601441618295065a1b02851c34f27da4fa41a8916d068219dc77f86f51fa6188c37286ed0dbe1804201829500a2016c16290a323f61ae435993d701b24dec90d50a38d7a1ce485153e98cee1cdc36293e90cee1cdc77f834127de187414b93eb27e31c5c32553ef86824fa433b87371dfe3f4c9f5d3d71b494fa633b87370d8a19dc9f493eb08aa17fc31193ed84a2366e97e8d931b36470a9f5c35122da0d0433b85a3003e09cc0288fd3052a0b149f586b301b2486e0c6921aa7d719dc39b86bca7d31cdc3f553e79f5e27a400b90f912cd4f9603f8100a7431c8c4448835274243e49db53e38b5a050c98453e18c02099431153dfa60a4f6c323424d849a0b7a9eec6ed0dbe0e4a9edc6b105bd489635c9224a7b307e48f553d78d7a13cc35953b3a76634d297bc74b04523ba497b872d01b24f561f680bea42b180490a5337a0d6470a745c719266d22d645a8e8aa7a74814361532f86120c2c19e82de8397016c0e58455083a166261ad10320aa0ba4895452d85024e7c99787e3106a0f0c296850918694f465b993cf8d2a2d929bfcc570cae303a8dbc4410a2e14fa87ec69d0d2e33aa5e7cba31772142c5e74d9997fe4dfc8db8d988d07448434190fca79b)) (q (ReplayFast.packedGroup 6 0x25144c7896713020a0434f823e87cf295c00b806f00da01ac2dd8281114e42948728fd107ce41ea453c06d0c6e3e0487b90b3211a0f9e0748401007a282a107c7fd10f605cc1c49163002e035406885df041e16ec1f182810d3e1c041dd899511522a0c11fc06f0ce1083e3fe887b02e60eec1eb89c682e70e248b18889106a005c06a80d10bbe05cc10788af047d083e0b9838922c6222441a801701aa03442ef820f047f23ac4f6420f802e01bc03685bb0502450c88a869f14a60e444c0867112cd05ce1c49163110e1c0406a80d10bbe01bc0368061243a23344a288a7131e258414090ad22864454107832109d60f9c2a18a53047e05ca466c38922c622243f1870100de01b40358357115e271c91691f104a204740c88207134642fa457c06f0b763e4a43dc7fd127a21ec08e8a350dfa3b9a43dc87b1f6a28d243dc7fd127a005c4e888af146a0e2406a80d10bbe01ac030802500320fdc466857110f627fc50d91c3050222244488835102211842128a42919b005c4e88a35144221ee2b889ff2102285c46688e50b46089c43d48e591ca0fac4b948e581a201b40358025074e064411381a68ffb1ff484e8a2e8ffb035406885df071201bc03687fd030e25dc4ef895711ca0e444c548e5830e418c54a88e51cce0e1c4864977871241144bb47fd8712434c00b87fd140e277a3feca95077627041f187fc9ccf1424383806f00da01ac2a58e671f224294859883f09d618dc07488351cf24662869c38900da01ac0c88207213a25dc4ab88e520c7418c50848e580de01b42f38859106a473c47289c120bb0e4482e509d871241144ef50638ae227a282ec98b07c62a52822c017140f15ec5035033871227044ef8711134e16ec4e3420f9126200c10780f307f5297608285110a95268e19782be915322a4443883d111220d4037806b00c215c44d191cf0a124664091854b0a92104c1c38a5d1fa140462b389949fd70f5c4b94fb587ba269a011c4eb046e008a7c9c06d215a0e1c88a4f8b832e4bea7c0c06b200618dc8084f7b825246ca50bc1290ae227fa475c57100da01ac50b91cf023a04a40c8822711d537ae284854894bb22244438891106a20448cc85e7008203a403a876b0ea20d7c2fd876094af1a7c1404a538c6e3ed2527c3870d12458a472c06d00d604740948191044e2392108c0e904224ac403a49d78776275a524cd991fa1290e19085e709c203c40f48339040a1e2c3b58211036204a40a88f7b1b324222510c389148616ec2db8a1a940f27442dd89ec93af01bc035834f0d020b1a4d4c4451d8925de54a85bb145d25164b985bb131d199e97391de87ff04a42984389802e275c1c4856714410e267f583ff149e0e242a080d501a201bc33385fd27e225dc52e85df070e0e2448683bb07c626a2486c06f2222151488a43ffa08a295c85189771bd60ffc4a28357002e275c5038ffd14a50ffe1ff806f00d60edc162827104d2292434d890c9bd70ffc8228a5700de01ac3298a491bd6251413883b7058937ae8518977208a295c32b89d70ca6292450385410e020d5c3918889110e20d481985f30ec1281e2848571140d22c612892e48c1f1bb436f839688330d643b043ff802e3e021c4c3ff0ca20e248228a570e021c8c443883d002e275c2b88a0711aa18d4527841912ee0fac52e441980de01b41d58dea87ff005c4eb8389208a295c380806d0e3e221c41e8571140e142446a8f8108320ffc85744198c1e005c4eb8571140e411452b871f110e22c403680611f0242bc1db818d030e08fc4a2909d20ba4754074803d0246106491c4f818d02275a307c01713ae411452b806d00d63e247c983ab076e0acc246867b12ee25147c08f8b1492183c8ea438980de01b4850904514ae1c041d583b712ee0e244a247678b3e1d021c4c3570ece0e22822c57b220140e605a830aa06728847628425088a4664503500d9512189a78ed09705bd3c6e1d0837a8f9b08dc3e688508073010c01c418189ba06020f0c66d03c13b661e893829d831a048f3482381ca208a191c5a3064539d6032923e90c7019478d40238c6e218c0114e3983ce4ee26ccc485008201d241cc18108fe463c41c8013000a39d2699c34904d20b22514c3cf14512f3e28681970b0925d631092cd0875242e09487ec912f0f3c3a0471580b61152327d1a50fd908962b78c96833f49a435e41138bfa242a014c67700520f4413893750c461bb40c3837e805300a4089816387a602c413690aa822700a42d78677022624440cf8163132a005c1ee89ec833f1d2c93a86bd20ea447426641638cee00a42d7811323ee433c966843f006e19dc3a586c506a249d435e8229026610348c484f3033e058c11286b31fa617f4323c2970c95155e048809709a90e6e04980970b3107461ca82990735059e5e89044822700a42d786770226112c9694113a63600a486785af0cee4b340e886210dd61b9437685ff0226059c01b918d0126025c065828712e9044e33b81d10c4217fc37686eb259a00a486785af09ae024401b81330c9e19dc31085af022615f42ff86df0dd6155c26641d18052433c33b92cd087e074437586ed0c8e059c9dd803701261e120b3c5af02660c8c0d1811b0b32059c0b184a90bbd191e0e88029087e433c32380cb019e1c522abd18b0aad1c562ee8f1d0af9) (q (ReplayFast.packedGroup 6 0xa1e067802f1e22032c04b8091012a024c2f090310f1a3d6c7ef84bd050e177c2d0856514b512f604a80971fbe02447ad802f003615d422c84bd1fb51e362f09031012e0244017801b01260f147a98fa30f1a15d422c8f9f097b134423e84bc8f1b033c06585690bbd178606780cb0bba15842f04581812a024c2c08fa5078a3f822c0c097012a024c2c08fa3078a3f7a2c0c62b0122024c2c089cd078a3d4a2c0c84510261e348c7854509d207cc04a80931f36160490183eb0b952736315884524d613a40f98069010e0c640739270897b12f44e64a5b88fa12ec4e64a418e1e19444a74929a74624a2510c0951fb1285650a83ab142a2a5c4c683bb07c6271250aca970ca2285438b89f8942b26341f19035138927e6148864b0dda0e4a389cf5b1f7e0bb47eb463f8ca21c4c5208a8d012e4004537863f23ee28544fc8a2113d610ac7fc4a418ca21c3c1e0894e8e273f7451983c10e2528ce546869314dd2886017801b13f2116c24c903114812856017801b23ee34bc249463f952e29bc31f80cf0196025c017801b0126296c51082870bba168481889f908b628542188ff89443024c7d08097200628842dd8a411466146c2cd47138ca2253c06780cd005a1c4c35982951f9b401c3198fcc9fbb2a041e08fee8c8b02547ee80972002401c3478a8d0c8a29ea846c7391f2541ee14883490cda0eac1604ed984d23b62544c5ab08962a247784a07806614843c28a070b25419e18480f90169418e30082651de141161e7826906050dc61ad811f06e13cf679e8e4ea0830bdc9595037a5fe2092772c47f1dc940d646084ce89631cd42584f3d88fe3cf21fec86107fa1b3c30c4fd18b1e461211ec237047a0dba7dac703252e48b27cac6190d9e0dba7c9c68122ad3e061598e3e9e0749bc03c4e9b898e116a6ccc0ed1b3139de25d84e69ccf1a545974e5986820a3c16346b18d621afa4c7c0f3131d0e8e1d189b69c9b445c1c390ae8b1b1bdc1e98e58884310842c68ef698c3007c6304e4b81d609fa05dc0530175059e0b380369b371c4c9234d89810a0b0a3d0cbd10f4134be22d856b08ad08562f2821487330fe418983988ecf1bdc3968766947716dc48b404f809e28ea5c8cf11083602fa529d1990a1246a2527cb91149e294a5ccc5ad0a7d2e4e1cf8e4a972306e45294b8f9a5e0fac6364b8d89d639da5c5c0e100e92e260f480f102a92d9619582de96770e9414882c0952b2a5488d8631223d2a5631a863322a92a0e54181b703664102541d037037242f252bd02320e206d48334a53a07e06cc81a4a4f836e42ea111c04505da088c4114a498216056a521c10b033928d684b82d8945f13bc2c787ba9443400c2c0900094370e947814a1783ce0842505c41709c611b2503c201034d1bee30e86fa931f0c54952490d8bfa198c31147599d2211b400ac00f002a1d62354c6970d51240620d932c91ff37142b78e088c5b0f2c1a283028c27194c31e443987960eec96c438182920e02089c62d172e263c5c5870102262cec328843916f2196432b8b91172617f47e9825124b647fc5a844398ca210e48f38b64887310e44bb8b508873044c59d898f171618b45cb84390ca202148b188890fc623fc48083ab0c262e443298b9305220b143b2c2510785184e1d58ec5264a4b3437686df0bfe366c01b44398c5a2e5c21c8b930ca62e442228b89084a263c5c584478eca466221cc1131676281c3168b9708722d442228b910c2643e221cca070872111c47f89010e2e0a445e8890d171a2e644c78b8b0c5a2e5c9b0888722c5243621c8447120223fc5e887170dee263c5c5872d0a2a167c378856b1219281e2128b89131e2e2c3168b97114a2e624d1c227079a4d524c7c56702262cec3168b9716f219645c8865717262e6437e8fd304a2496c9eb8b5090ef136c28046fb80ba09f2316c3c10c5a15cc5c4462d8c5a15e45c7462d8ca21d1c3958711171614240898b3b0e262d441ab870f17261bec5cc85bb0af62de443b904f0c5a427a1dcc3b904e226041bc87391317393431149818dda188a4a2c3b71289044e0898b5112ae2d944bbc3e317310dee8948037026a0dea4aec74b0d79255e1e483b125b1044e0898b970ca21c4c4ae411386c20e7c08989571725044e3288113172925761d1894e92af194447f89010dfe194c32b8b9116f209c41bc837d0c4618a4966873f023a10ec222810f171223ac9748b8c928b09c496685db0c460df420f805b026a00da49ec14d1d35243632885410dd623ac49e8593173247ec486493d840219445cc85df0d5e2432350c6ff0d421d12486c6c10c920d3c5b2829107c62d42475c6eb0b2a1664211932c91cb36241fd48cd89de12b210fc21f043522be3a6834f0cee1afa454c69b1549229e3a69272873b0e748e5440b87960d2c3a6840a914b3e548e1489d83f2069a43dc0f30a011ff603192ea8f6f03cc19a85010f821f7a026c4b900990f9e271841708d508fe0fa889c841f167c3db4173a16e1fb206ad2e722c501861c480d501a2177c3fe887b02e625748b188870b760a041908faf114a20f444488350e0201bc03580610ae224e428491cf23324b442a5854914ba079c07884dd24e239d43b78a4f149105ce43d87fd01aa03442ef838902e6083c11f8187031a0eac4a283e7131d08fe1c483ab002e) (ReplayFast.packedGroup 6 0x406c18e800b0c6a2dda0f8c4dd05ae406c0c581f903fa3d3c80a902701da15140f8465d94ce3d3a17ac2f520390b5e16b8e9a893703bc0758335866a405a16bc0d720420a9414c8f4f2032392c3b987dd0cba404c0fd90171242126c80e82e105ad197681082a51d96409c32e92330fb2405c0fc8f1f066e408a32ec76b0cba392e782902905460a7480f8e4b20313c1674d80eb08de12048114ecb83fa3b2a32ec65d1e9d3b2e3ec90169d370a7c80f4a8194de40a23eccf4f01d20a7c80f88530fb22a043b7827f20310a7e14f90209d0f03b43fe4e6d82b2079c0c690168f470a84154901f0cb640a232ec2a520410a2e15c9020809b1e8c32e400d882a0132005c1f300ca0e1c005927125524ae4008828a8017002c006920e85c70c3c1714e2b8bc6085a543c5410a8a2a1a0bbc1f503d6404c80b8177152a3d3a655c4df1e652e5e0f4831304092e3e046831924e10e2e810838b20252e3623e8b7794ce40a254bc17d20252a5643d901f01e600fc03a876b243e29ec81584f309e2409c81283e70a8a2a360bd9012950f05bc809487b88fe0cd60c58f4e85c70b8c19a442189de10823efc8190fbd21c60c79020903303cc18f847f17191f7e7a782b120411ab60f181ef03e64054809858f23f91aa653590128cb70c5407986ad066a18c426e865b10e21aa232dc31501e61ab419a863108fa206c34d865a8d5b18c423e831501e613743ec87d50fbe49ac40c87c11e1e11c4356887b0a0a104420b85bb096e4094996902694f7407c18a80f308fe2e3480d8a7b15030a648104a7ba03e29ec814847f062a13740799019007e01d43b5877510321f04736869510f529ee18a80f308fe2e3480d8a6f854e4082535c17f2041299e15e90208f970d248224613a37e1f2c309468b949e1a2a52dc3dd1a4d295e1ee8cf6942b279c50a869b146529065c783d7198528ce65e8a2187ae34a250ac69b141f0f741f58c6a93df0f745c749e7939a2d341f58b76939b0f741eb8b60939731c49d949c587d631a2309c5f50c25266667e8ae502522ffa4c9c699172d26362d193a8930716bc2664969949e41b24b2c3ab1e0925560bf8e3e928703848bb4937895e4cb425980d9034e1652494c05302a1247e02b86f50dee247a492c05b02a1247e20d8e9a90ef12e443b44cf899e0c2248ad2f30a01241679e847d0912391247ec41b08b123d678b886311df004c23548d18a163b2c2c145dd8bba033c06e48bd99320f5c67f48b9994a0f5c686463f8d3a2e1a2c0c50926b614a2142c47f1ed1075e2bc85690bad033610691dc810f033445e80870e3a075c0148581108a0a1432b891b1fa6094413888f50c7e22e48e289048c7f474c34b91c5141d0a1647e869713cd075e06682850c7e075c2c0463f819a0a1431f40cd91a20334349869b123d19160a68644819b021c4688659019a1a4c4f348d191a226cc1ee8a7491a3230448a869714d519161e885ad261100b600d802d04fa133c32248bd8692075a1cec39d13dd12764a188bd126e255424c849c918f09c47e9449d812e0244049849d118e43040dc903a918f025c0488093093a41a2422c5ab0896155a347c091012a38aa267c01b005a133a322c3d320b118fe1a4858193ea3d1c08944cf869209f2142c0970122110c26840cf8e5a033c065809701264efa0bcc091012a1ce418440cd8692423482c4087810e0334925839f06c228a447740cd810e27bc4c940878ca2021c1a489f120b1021e04380cd124a021c46880cd8782492c32882850c7e492c328828502f201c4066870f0b01033632880cd249601c40678095005a0a54163864506921acc26783dd125119161ee8a868c7f272c1f589648b03032c06080910056006c049872b0af215cc39b873926fa08cc46340738ca212040394285875240d2043c2852496021a267c8450c6618c48844087810e19140eb84cf050a02545468a81124a18fc16783ab0b0118fe043864503ae249454682cf0c7e1a3c14c8a208c7f024404a82a50c7d253e10d817707212116897863522151916142924b069223ba2c0d1070c6a4492267c285010e12f6328925c850b021c3288285097a0d3c2678844897b021c142894f019e03343598581097a19124a7c2ad056e19441a786230dbe253c42247139f4e295a347c091012a1c4c3478f5705c63d72347c2e505d23f02142c2850d1e21164c683d713891a3e04380cf019a194426786b30e8e1afa2c0c0cd019e1acc01682950b023f32267c747099d12f625e8a7b0b0318d434744cf8bfa1c3c325922b11b50a160488095050a133a0ebc091012a47ba043c0870b02075c51945e18dc632aa0ebc747019a00b432883c1010a1cac0c5870f02fa061414a903503ae178432a896907ae26620ebc0910126075c4bf902d11b11e3604b80930dc23d542ce85988c7f0a6c3414087810e16062c0924b0c7e230434d89248c7f2a5c1ee89c48b03492c5374087810e18fc2c0868f819a00b414a809501263f141e28f988b0318d453386350d2629ea25ec179019a00b414a80cf012a1acc25e85810c6a17864c183eb150d16067e2868f1fa912f6066802d052a025c7c78fcf152a0e1c4c14287836a084a0ccc53b08b1021e315863f012e0244043809501262854520817f050e3a1c2c08f511f0a3e447c7831909d2105c03480e70331)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf3c756431f879e09a45c942f5812e01bc1968bc6854b025c2778f3e853f04a4468428b84024d12144c6e10dde0e52141c677128909d609491db0a61092622084510a7a4e6209cc3cf06ca04e475642418df2225a11fc3b71a6507ee1e88eb483e31e4c09741cb8b5a4c520bbc2511de1046613a814f06fd04061368fd280f7137c0fb8204801703c4723400780ae4eea002c00720360a7c438800b0202001200ac5ed047d001e535901303e6001406f887110f23d3a002d0230232001480d831110e23d3c24d81f11032001c23f84dd20561d7c31a9029002a407404a832b01ba01b480981f300f61a0445541618b1606a203dc06300f50056002901b011a13744388f4f08fe0464188849b00c601ec0f986a8800b046419788711e9e0014196902b14f6408a002c06f023221c47a781f114de40a4043848901ba0054811865b205605dc27984f1052a409c812838303ee0e2c2a2816107ce0014988877502ad005681490230c5621c47a784890232126c32d902b09e2409400a91f48233046480f415788fe01e208cc157171a046431a90228233072c4388f4f00de406c036811903b2404a0e5cb8d039640ac4388f4f063e07ec81184eb09021d7a0e5c08710e23d3c0f8832701ba07ec2789023204a47d440a92011d0a00fc80c8297203621cc17a419b890621da004c4dd08ee21fa003d0232036001c80c819b2056206432d8288800f0c4403481fb09b200240f887df205613c42799025204e023c20b8a6704821d64964820524e218d4900876b24d640a42358a870706001c0e5424183d607d4546901683370c4419784f1204a13cc8138a67011e07ec26c88711e9e00fc54a87fd03d6405a0bbc32f205613cc813806903f6136412082492032407418781770b81055e1459028823303a480b800b831a4082004c03320462a0480a800909b213a4271819b204d00260048cab03f6046453590130c82040c005901703ce3c5a005c1fb2046062c43d8f4f00160056988877508dd002e811887b002a409c0c58f4f14d6404c3208065023200240fd8cab22f20f9c356902480130464004901b204629ac809864103f6055c81586370015055e08c8009203629ac809864102060cac80e81f3070e1d8a08cc1fb204629ac80985410012406c00a902715024054081811903ce055c80b818b0bda0a0c7a7823f2056409431b84171062204c8c78e6d20410a2632e90288233408c53590130012406c0328641070e046465592710ede4ae4144863508ca40a4428800703964062144c6410012205c80d41cb856a3d3a0afc4ef02bd046600a90271502405401980db0232023c0cdd02502bf163c77b41198012406c535901300ca190493892b9023240ac19587832039046681186410c6e0a22004c015204e0024194901d065a40ac0468641064a407c24d8a6b202601940f981550336057c10287b501b6040c0f88119202e0fe478b81f30a8238ac2ec415f95024054811857f0b1e2134812411980120ca480e808d0c820c9480f849b14d6404c03281f302aa066c196902b01b600548138a81202a408c08c85410bda08fc8c290250afe213208cc009064a407c24d8a6b202607cc194901d011a11ca004ca81202a046408b8a6b2026190408180311cae39540fd800902be40ac0e58cab052a0e0c0f992a882bf057c7a79023053e29ea004c1fb1502405408c811714d6404c32081030062395c72a80091e9e062c80b81e702be40ac0e58cab052a0e0c73a415f8f46408a004d02314d6404c2a081fb0c82040c018815f03e60022141c4f31ec908fe2778fd082bf408c23f8015204e2a0480a803303e2023c001902500ea13bc2c784ad0eea176425b87c10bc613fa004c0651cea055491883832622002414a862b106100560fd9023020629ac809815f047e491400a901b03ea1514032864125522e3c80e83291955057e00a901b14d6404c0fa90230a8a19041c1829f203e408424d82a50532392c7a79019007e01d43ba82830ffa4c44315815e9c970a9c152902909023d3a00ac1fb002932ae018808d05be4072239c64108e50056535901303ea408c2a286410062005431b902b195602345b2901c995729ac809864103ea408c2a2847382063c5a00ace91002a11ca540ca81203629ac80981ed0116408c320810303f613741c38e74950307ec0c98a81195629ac80981ed0116408c3208e4b2056408415382a520523d3c3188eda9c97022c535901303da19040328193150232ac19c918f020600c4196829507060562655d02314d60094015803103e2136427584e92056409c196829501ba0da408d85230a3e4da2540ca81204613740fd862b14d6404c0f6808b2046190481082a51db63d3a141c6410eba407404687fc800f01d40038282971b0a7c80d4b779dee12bc2d0859482c305848c883e694cf11fc5c68f4e8c830c3401882df14cd072e32081ca952f07ac655427f8ed609fa533c31920392486270832124e1170604685c090c7218c23547d988de1dd419ac7c110a90b5e3e084fe83f703b4078833483e3408c0f8901303f6405c07881ff202a022c0f182d72036019c18e8203204e1f647a7847f19551f660f88a9683f311dc71441f189ba0b5c80d81e303e2405c07881f90a8a409c10090151e3e0c741c3808b1ce907e60f8901709ba03c441c8f4f05ae) (ReplayFast.packedGroup 6 0x283e5078a32964b2c9403b8e13241236e255bc1931dd51b6e37186db0dd21bbc78e4a958dda1b8c37486ef212e4f7a40bc8170b312a3608b81ac950f14342e18548950342d46fc4a7d8e061bf46524a6f9aea1a646ee4a5d87ba33b2524c137028e00da503c6931b951e860b287a081c7079407145378b5a14da4c1c70725250a1623e8284895712ac503480d80622032478c4e311e11ab63a686ac83f313740fc4119879e04624a9c5ab26bd1bee1db8ed8848f091c37d495180762e2a45ac3a7043d118e38e8462915f167c75c41ff83fe47f21dcc679077122862709284907f1c04947480d803a4eb23e3c72d2329118e37e88b4851703dc23142878b1e0a2a071c0e3050d1e7e2ae8eaa8f2707b452445a580ca07cc96441cd80ae106c263845682c3080408781cd02c1160e3708a7c8a23052c09d879e80ef316c03b85a48753160c24a8982869705940c842cd889628dc31086eb0c022e6475f90ec80ef316c03b83eb17d101de1668c0b0696311c03b84f918350b363e38c4f0cea126c90b80778f8e313c1d48c5900ee30fc1a58c47101a1a7c62d8a3b0b6e1e4c288407798b61f1c62783a918b21bf403b880d0d3e0d2c62389a3059a1d342d08eb7079620fc61992930a231d3428887ea907f146c46e8e6f1e1120363e388af189d1f1e34d8439168d1e4e62d834b188e1bf424d865108164d9438f454f84862d922a5c70f11b60a6490944a58a121c0439192d11112221c41a883d239e46642a58a5d0096079c09680f10f26129203bc5b118b61bf403b45118ca22d1c62d88a10d36222c62792dd0ce6316203bc34b0a9e15046238c5b12a2254c03b86510d02302c41f8ab714de2034408904f0bce3094104820b0ae6316414087c707d62484922851094df19444488fe514dd20fe3408c0b0cfe20fa535c3d31d6101de1a5854f188e316c4a8895315022a1c62c9163050229ac444888706422adc41a883d107e302c2b88c250a12229496891cf09c2152c0f48105009603c403b8338907f0d2c6238c5922c622444088c5b08ea00a4627904f184a050c1a58c4709f2306c2f382070d3620fa543c7470e56366c1df8be907c62ff2540c54f18b61b7c5408c25150e31643878c550af6302c2328a53084a10b43108c4e950f0d2c623895112a622948b1828125a210944448891064207a43108835209e313c89d84e126b92a0662d8a81156e0f741f58bfd17d21d34204c3cd08112a06535857318b129ae1a58c4722c60a04448869f102247047698bfc8a9f29ac2a74a7b8d3e1b02535ca6b1866316c3a6856918b249041404a6b94d629be33f8c5894d7194462d877d0d3e1de42d247c7a5ba2244408877d064213dc2f387c7171114f633d853c8d131a2438f4a67888619ec7d64a518cf620c2421c2911f6520fe53f8b46869715e41a58c588b4b0f745fe434b8696153e5fe83dd18b50d2e2a7873f0b4a169c2ce8c2518361a6462792c1242e0d2c41f454f8a9e210c1668a51183608c42b04a51896e485c34c91930dea313a421c71d0aee153c014822d189e158489c45c18dee170241fcc5b0a9e1d2c41f92dd111220d44218c1b0b4e13348b584250b26118461f4843908646642308c331cc230fa421c74b085210c46058c4f0cea1b1241fc74b0ca21b12166cab70e5a0b340cb8c3e8ac31d2c2d385f08a9f1d2c2b086bd0d8619dc1a4924e8a234734232851102b2153a2b0c56118b216c434f828118b519a622590748ac315842d8874b186615b42ba8c25181620fc33486bd18b61a7c42188331fc64664627842520e9210e3838a50907f30cc2b68c250a1215d460585b118aa1c2423291cd107e210c41a87db14ce489c7f18c4e94cf31542ba8c0b0e961a7c5358a67189d29ae2fa86550c71299e339922709e6067a203c3cb0e9a101a0ddc129037529962d084ab087e13524f0c69325bd263667f812915cd25d62ea898c8c0b181416f47d1811a1f420ccc05b033122ae3969218912f0d641b943a98cf20ea243fc69317050d761ae887c90f713742804879891e114a41cc4dd107121ce0f3821290e31bb41b483672661213637a8fbd278920c622186289033194c37f9298902f069c0d682010b25205604c82e50d05204e26b85a11dee1342204c3a708111f7e33a86228f470f5c1f58cdc8ecf139479a40cb8182032c1194763851a478a3afc3ab051e4e123acc6990d2a3852356c3cb0ecd1aa675e82770c4d19c608781a88a73014c05a45378a6e16ac29c85731b2d14e634a85370ae6387a29bc5370b5636542d28e090ae213e46b245378ce2167c29b85390b5616943568def0d2a35f42b8855d1a7e175c6ba87010b661434354871f1112221c4488849107a204497d8549268606cc23b90888d5319643548d8c8d5b16ac35686950ae234fa356c59f0a6e16ac2d286951afa36143498d8d20ea1aa4965871f111221248ad855d1ae91aa632886570c4217f46c8424984ee0922338c5ab15f61a5459842498e7e092432eca6506fd196e1ee8c648c8331c4664462b8b6e41cc2c242dd806a0b72211c423096517663a591688b831d2c4f0458b84d642aa29ec975259a3af421d932289371d341a586c489130f3c894837e89030f2478644738e6e135a220c361074205141be43d186c20e84776438b87564e121c3c3d303b50ca61488670864b)) (q (ReplayFast.packedGroup 6 0x20dc85c425987ba3e3470542238aba36ca098cb270d262cba03cc13100f23b74328873922ad06fe0b5896482bb208c924927a8263158c19d83cf00f204c461c855d1846057441990b882bb1cfc1e7833b0ac601e43df81310aba088c61c8c23032e46b4749849502ba22243d681bf013212fc26a8c16844730e4611850b084a14bc404889102bb470c625413186760f3c1e583f50f7e0f3c1e58079032e04c4106815d0aba2fc485c91af2379057610685b7180104c68ee87af106e42e4098855d17e104c62ae83ac80f30b440b583cf0446159c19d83d30d0e15041e583ab0a260964103818b0fa6161c315819721263e7417d810502ba00f43d78799231e20dc9038771026201e424384608c57300c32c86571876040461e45878e4a22243d682fb032e0fd61fa8bf485f7424c7ce81bd020a057401e80e110dd09661e9833b05a20eac289816b04460f3c1e586870a82161c31582e1149e06cc17d830121264324861810502ba012411c82588b0f0b440b5811d075606441e9833b0a26088c3438541213204140ae8799240e161a3e9c2230f7f0f3c1e583d30c572ac41ee8aba8b0f426408290bb023a0e441e2829b21ce437417d804912d204b2289ca8d1dd90fd61ee8c42875b0f7461442d18d0e0f3c111833b17c20f2c2b183d3155e2f5c5f1820d032e15745ee850b0c562faa111c55d0796088c3df8cfb0446158c19d83cb07a61efc67a8cf315ae217c47285130d921a1c1708e99032e047c09289a1134a0d641e3831905a21f5c3ab85870fa61fe44078849075a228c42c89170bce08241fa48e58d920f2c1e98ad7032e0d6467d8e990d1a0f1a42fc3cb04460f4c3df833b19e62b5c0cb856319ea217c444871d07a60f3c1e58bc690bf21242c287d78b6e33fa3dfc3cb06760f4c111812915b6142c3df83590fae094442f86510e4a222441a8461084a189c2fe8ae31ffa2b8242fc62911b6188c2128ae10be61bfc36947d787960f4c1118129266e2b9a3dfc22306760f4c1e587d70a4a04a45c58adb0a161efc2b38ad28faf15741e58223072b3e1c67b42238ace0d6419d83d30aba088c09483dd15ea2c7428587bf16520e5432b810116590e56285872520f22224128883508c2109431385fd072a3ff459647bf8cb23dbc95a43058f7e096a111c55d07a6088c1ee8b0484470cec2ae83dd1b5a2b4410683dd024a0cec1e9855d079e0b840cb8305126e1944106819707b2196411183c30fce1f8c3d887ff1d3e13e41fd80e50fad088e106819707b20d6439c82230e461b2442f87ff11c9217e3f78849078e217c2c44223841a0d6444488930f5a1fbc4018e9f078e13e41fd823904450c1610683590e4a41e4444889304a21eb43f788031d3e0f1c1fd809906092b462b183d307ba2b440948b2095a3158c2ae8a6587ba36d242fc68d10bd29760808cf68d0f0cec1e583d307ae0f3c1f5855d0d0d277e1a49272926f352457a8c0f126e3552492c9250c410c16165830482db05b408d498d8d2601da49bc1970c9f04a432749259d7a09e431448dd8aca3342343cd17180233fc4c68686902f097c13580368c83190440b8ae6909b465c492481787d62af2343d1db21710c1619783048c271bfc309464187ba0f5c56845d599ca10a466945cd9cca469c0d3433b8ace0cea1d6c68705a50e5659892091b890cee1e9873f168e0eb446e85d50ba6173432087190a361cfc1cd83ab243a0e5419d884c8e5310b413a43ad8e520eb446e83d30b9a16c4320855d126e0f3c1e5924b1b16360c57c8d6b19da307469e842d17124702394c73f07a62d1c46e85d50ba617343208719126e146c1cd83cf0796205c1d5921d072a0cec1aa8e6522f6213496587290e4622243f1836f04a20f4c39c8b25265a0c1401093d30169213690e83d30e7e12ac5e88b25015e09ac18248178e7e19041e98b4707560a441c846798d2636521d6c6410756157446e83ad0e7e0f4c5a385d50c821c6449b851b07360f3c1e5921d072a1bb4732917b0cf2109420d884d0e52205c57c82751ad5205e40b8c4519bd205e1ee8afb241235b233cc6ed0c8224dc28d873f07360f3c1e5873d0e661ce4313825118e609e45e8862114ca194433c872997de0f7460f46798cf229746cb467986aa41e21d6c73f07a6157428d83ad006617fc25588170cf23a9a1d6c3d311ba17342d889df0e7e2d1c32087190a360e6c3948bd1075a0e52394c73f07a62d1c46e86410e32146c00e8279102e11743768395265a1ca42278628988b482456a48dd8c821c641e9873f11ba30fe73790489867311455a820d17f1306e52b8dbc978f26348e189988c8315741e983cb178e306c1eb83dd15a222f409490810c82159463e8275084a10b482d8a0e98372f1c1e78c1b07ba2faa612c51b1efa08cc2ea859498370f5c5e3c3cf07962f1c5eb83eb1801193e32781ba981719e47d54bfd9ffe34725e3c3cb0ad22f1c6388d3497d310945c94bc787960f4c2ae8bc7157a48246314bc78e063b9c1f5898c964b4c141c845dd85464c141824347863a0c64883433b86760d1c2ee49378aba2c9449b8b938cee3eb249bd08d096e146c1e9873f232e205c20d8936971b109413a4373a0be0dca592c55d0d321a541e983cf0ad22c925c5cadf025233da5c4d1bb07fd2d1e2aa8e6f11b928ce6de92091651) (q (ReplayFast.packedGroup 6 0x237600b8ebc9193005c4a2437b802e0dea29ec0170a79231600b93ba9167005c89448a3802e2f4244bc01726b110ee00b843a90ff005c7a0486f802e3a22436c0171d1d0d0e00b834290c7005c8b940dd802e037201bc017006d217e00b915e855f0abc361485ba686216c3808e948cd7142438485f50da5182e0948172848f1a6412344818c16184436943bd970a0ece34b8d628713203c19ec69b10fd0c26436908084ab02c418440c3818634e4123c6931a75043698c830681a31a4c6b140c38d321a546ac406f98fa09545c3406d802e4daa035c3bb0435006600b80b1038a0cf41a685af14fe077c3e9938709524cbc01893d8802f030c00c83bd01860064036806b0ad201bc00b85730af63ebc7cb89d102e6047491a8227032101be00c857b048e0ee400c4025882610ca00cc0c3069e00644eb80c2803300642b7802480c3160c29f402581860eec00c855d004a006403080c3090209c41d9402593d2005c08e806f00d60afc12890a312ce458444487e321963ebc06882710219006633583890032030c0c183c910bd006633580c3004a00640a883cd044e217e3a6840e8cd70eec061438993d2030c037806d00d6217c1c481910afa081c1138017139e231416386512146259c381871f21c622242d887e30cd63bec7bd893290bf27a4061806f00d6216400b89cf118a0afc42f8251238a24ca42fc0c30e9e0f2489348598e9e0f34940483b8a120d720fdc14d03f61bbc5cc48339f6217947f9466b80da289a068c0c300de01ac1a280d08bc3142436945758b3e3aba295c4dd08d504364ed869b11f5030e06183ab02190e861e98302821b04341d04247802e276c34989e4838b0f4c761412d8d9a1862086c5770712030c1db85e31075034613482be8187030c123812d021a0e240e2852b13fe1c048b18891102215d4464820d01a247022bac9ff0e0201b40358575032204740a08ee7127115d6103857512723b8c1eb896e8aeb27fc8b18893100601bc03583fb065e48744b7937121f114ae2b385e0838b15c42f0412d818617842ba85711421030e1238575018601bc036905c8187030c1c4810d8aee1782061c06d00de0e4412385e10186159c7f540d1848e01bc036806b22fe426487890e11f62043485f40c380da01ac8b18509111220d4295811d143e14248b18889106a14ac8cc804b023a15042f1885901a2030c036806b106619ac6cc876d240e064411981b11c8204b40828107205e071484948598bc20db42bb883b8ace0182419c83b25a119f60f582128cd701b40358f890a8a3fba120c74b0481178690e83a08aeb48742bd83a1848e005c4b383e313d9091e4ca867d136a19ac4198251132a19f44da866b106601bc4dd85e10742091c514827124b1091e49789950cfa26d433588330aea01bc1d0806b058e0d24249824727e243e44b04833874201bc03582c48cfb15d41d0806f00da01ac1c8896110b20b14128867d0ca620cc4d748598d022652419c27121f224ba33ec06f00da39322bac99513821d1c1d0867d0aea40cc39543a1938e0e8480889a687430e841f5896087430e842a089950aee01821d9c39d0ade1574030439d87760ecc240839d0b0a0d94419935910b2244c34b8a6890b31a4c34d891c90771c04381897290670eec2c283b30dde254c5ca48258b76438a1cec3c902920e72407cd590d2e2dfa142c8b3050a4012404c44b0b563dd23fcc369037d1f9e25d88248f371e6c3e147e181320c0a3ebd30506051f4e0498fb88a5f4c3c2978c388fa313844c747bfa0aa06e487947b38e9a1afa1ffc09906150dce1ff812906e5003e47a800f10c51e6607889208d1b1c0453e4687811a0224047904c8c9f457c29f462b882618aa0b3ce8b02cd18ae03484eb24d9175639686f10a43148c290803682bf106c0af42d389c2141211dc23b062e0b4a2c3c2f91b1116161e789d2872718541c9456589e212ba0cdc0f30335156e04a8e5a8a5f312c2e18c2c8a27374c70244d5a0d61c7a25fc6f71c59121e2709008875b11ec1d643f5811a0c3c93843ad9c520104781433b8e96169c36284d301f2009a18cc675124a4f8421d402789a6009c26642fb85f6362c34e8bc885f71a6c4c94259a69a4d42111c44b172506ee1b486aa8263399c57c40998ad20f4c03c8099047204c204cc56300f20cec2b48099075a06ec1118ded032e04a448587e70f6209620ddc1bb00f215a419d8df90d2608e46f941bb832e06ea168c129217106ee1d681bb0132083432741bb8aba01e42b4809907ba371a04cc3ad00f2158c19d83d307961cfc0dd8d0f15ba347c0cb855b19ea159448581290a161f843f391ad0f6220247498eb30a5e125404c842509aa17520ddc33b07960f4c1d680790376345456d855b19e60b44688872911b90b460dd833b07960f4c03c8d150ab633cc56d83ad171a416a11cc34905f506ee2b48079079606ec2ae8cfc83770eb403c83d3079e0f2c17081bb0ad2065c57241bb8ad2142c2928ae5137e266416890b91d4a20cc41d8319235a1ecc3f485851d2606ec44b85b50b721a3410582390fa10eb62b4833b079e0f4c03c8ab91882065c1d683f5109246f42ae8c2687eb01e41e783cb07a6158c1d68bff1572312442c91c0875b0f3c2b180790676310462485b718b90bee39c9272835708040d542d18fe2) (ReplayFast.packedGroup 6 0x1b141558297097a09cc11981bf0c42109497e871d005204ca0dfc123010e1b7c2fc88dc82d305a40df480f824604ac38e802927ae12f4119875b101d21c634a86970225203e38e80290ca218a4212813325f91d6e2b1812a897b194452442898eb614a20dfc221032104ce31f8133242e4884284812915421a5c586412b837e048c043853d02ca06fc091812b13521b7c32884450c52021c4388289072e0ac47394289853639ca095c1230ca24b3409581a3869208e4136830316ca1b02099c9d91112470c97e412b8256048c0df89db097a021c29e83e50ca221c41d5880f02ca04cc2b3919b05121f7c08d82510346277497e49ed87ba2fda095c9ed037e048c043853d02ca203c1d5808513b612f41f286510ace04ac4ff8190825747ac09549ff84a20474231919b0c42109440949ed824606fc32883ab010a021c29e816523d60b2225ec4bd0245277699b852f05020f748fc49d9906a14c4910489b9d1a03e49e648138e46222441a853121ea475c03b412b82561b023dbc6e70eb7142c2848c2b0da2142c2848373160d1b9e44d85288c7f470c44486e72441176e67f8ae7238a30021f2c0851f750d560599287279908ce32892cd010e0e7c1b082710bb6188c1be85ff027a1c520dfc651024606fc11983ab0f6e0d541f2863f1a7d0f9632b8e0709f236421aac123046606fc4ed871d005219441d592cd06aa28dc04381c7006e059442f88fb1146046c3db855d08c6064c3ad83e510251ede1a4823904da0c0c98282c087cb1edc1f28d370d3a2df23dbca9d0d3a2ba21f2d1c31122204444487ad041a3a7c8e090bf09be0f9417884c50f6d1d6e11981bf13b6195c1ee875a86ab048c407835493a72bbc6a192091811203e043865106c223221aac71d024608cc0df802906aa4dfc4078657136b35249048af4901f37049048b2c86ab1c742be816b0756048c328880f0dfa1c8c44487e30e3a15f41d580210bfe08747d582511dda0d541b79216901f466c407481399961a5466c480f8c423894311475b99d21a54695412b925e481409586b28e8b48341834717810e1944325c03711ba134621f86208527204c94a84d0837f1c7409181bf052615f2317c651093512062dd91c08527021c32881d1946e112c40486210c0223ea0dfc123010e074421f844f114606fa0e8c16b0e32048c32886290c421bb40e842338e3a048c01490751fa626d402e85fd0e2e021c328857d146e192c451829313a600dc42f88fb1e961aaa0fac0c9025703641194123824615bc2404123890215dc3ad862f13fe118c3a286571a82352c091831f101d048e284865713b227741c18c0722c6221c41e90810256048c0fa84188e8b27fc3ad89db0c5e29a424086511c22375c4f69163110e45943a249ed9b6e2c8c7e58c4d063e2f1452489ec8e8b1bf43a5895d0d8a1a7c197874522de42fa534cd230cae3352317c75b0ca619646a189ff0c5e3532524c74b12ba4a6c19d4a3b8cb237fa513c6951b0d287e5e286971c1927e634c86931b1d26b68d1938c8a931a6c3498bcc890312044d689f90cae35742b88548935b0f742a489f90cae12044ed857119a9152624085491c0a276c1ee8d188a9312044ff89f90706152450f89ad18a60c7c9504a1f87ba1522508cba90d2e37624d6c6ff07ba29cc5388dbd1bba0d64840850922c604ac0918889110e21f441e81f48a9327fc4fc86570902276c4d88d29135a33dc68285bb0a9127fe4fc86570902276c2b38d5d07ba33524fcc4810eb6276c69183dd1c2127b634e8d86890327b42b384810eb6194c4fc85711b8127e6329875b0c5e378a240c3dd13b627b42b386530eb6341c4fc86fd0ca6276c3ad84810d362fec18f8b7093f315c467c49ed8eb6194c32c8d610eb6196432989db07ba335a4f4c59d0e8127965a19209173d276e32891e68a27144c6f449758a3625d2358c74d010e19441a186b101b9275e062933c93a71bdc42f88e493a31d646c644f589ea245a4e7cd19147634420a7c7350d8904f60a7813c938f333432c8cf693830d443e949bf8e6e1afa4ddc05d176d26d6148838a935f4d8c5fc49618cb225824d3cc0f0cb2314a4cccd050d2634224cacd490cb236f24c9c35904a21b5a4c7c9e108811d6e1d587170ca227e235cc2910e2e0d84967462fa2c6222441a8611233112061ac8509090104f609e80368bf30da435c45498dfe0a0496888a50d4e1a941f784c126b907d628486ff0c5e17ec2fc88d50a921d6c0fa918f02b125ce09d803692df04ec00b4441a6a62dba137c26f088125a62dd828092cb36dc6269209164524e61dd8938928b25141f5896492cf081c205406b846201aa4b2c9611ab918b6165862c92c31a4c6b2494598ee1a4c63c49398e9e449a49bc4590836461a3d1c9370f46317a49bc3d707ba31f2068c0d11ab524ce8f08588873b05241ce492f818e45f2492c2510c9d24760fb925092270474327ca7f249a071212ac3d304a90c261848c06817303e405c4017802e193a2adc0170ab51f4e00b87d28bab005c2ea4521802e14820b3c01702cd205e00b881691f7005c5244319802e0c623d0c0170f41144600b8510859b005c16648f5802e397a124c017049121c600b88708913005c24446a9802e1aa2141c01705050a9600b82a4800f005c003436b802e0daa472c017274d)))) (q (q (ReplayFast.packedGroup 6 0x1b5c14484f48f0b044c0378f930e720d2432886c110c602bc04282c304be1cdc04384ab102e1e142638e7285871f5c161486386920c2c183825f27b5202632989f88f67007c12f903886130c641e783088dcf30049048cfe8daf1b9c36b430984ee0c2409a837e8caf27bc52044378ace01ba099d25724a649e2089c11302664bf2184c6ed06c60d9421d8ec4822710dc0898133826601bc3288443010a124a099c3090266195a38bc123141e194c4f74665824632f43298cc28caf195c32992a08caf15247084133886e048c099435580aa0d5221bc06f02460c2432883bb010a0b9e1a782c9058e0b9c19687b2861301bc1848665086d193687c8bf68c7f1bd4456462f8ba223d2184c309086e41d47e9842504a209c431f92fc886f0c245ca43e1886e39ca184c30900de423c0918a14826704cc4c743099d8201ba099c3e300f301e45ac869316b901e634b869b197101be0378079010e194413886230dda232203cc9ff00f201bc0998123044719440dfc7cb04d20d243ae83b7058104ce03c81330cae06fa099c86300de021c32890cf259a1c5c1b288c880df0f8418480790ca201bc6048653180e04cc5c9844b12c208e2099c3e1266a01be1f081230e3a2a5418480790ca201bc11183e113fd01be1f089cf00de04cc37f864c82670f8403c813287c30c2403c871d0cb2195c1f08c4d0052196432b8c4d0ca2088c32b896487c3195c32c80790e3a0f8440480291c1a195c32c81230e3a00a465b87030e4622243f18a270cae19640918cb7069246d40e243e186122024534807907c21944111c22304730d2411c8b9304da226c18543e185c2195c11586590246298c65b8b2314760f84317480990c601e432b89950e0606fc326c3090ca2112c404811d0c99265632b899490c7195c32c8079143d0c264318a9d0611258638e8c090ca600a4603430992c2218c03c81230612350c63a86531a82277c3a68d4907c633323a2c74506050c264b0886300f2048c32889d30ca60d241848239138d2a86094906094d31d2c328915690c7258432b865900f2194443183d3156229a45508c4c95630f4c32b86590ca236dc550c34904da071418580ab043929a638e802907a6195c32c8079024632dc70687030e4622243f19081245a1a5408e82510032361a317c62f14d1218e4b080790246194443182390692271e13691050eba0b040c782c2932b048c4e3496192c24cd44b08995153b048c38e8a95805225124d7cc790d2e2d3a4cac961135e13b49338129132926be0918c7524122afa4b0c07912c226bc546c71d00512886695869716e1271e65f869716b526be32b8659143d258632b807912c2259603b86971689258603c88630cae048c4b0891112ca13b409483d715c1259603c83d719f1258664a92091595218e32b865912c901e603c810112c227fa133c26710bd146628c886280f3271c4b0865100f226bc4e7c9cf16f21a545c149cf8d2e1a7469d49c792c20e224d7c5fd23c90e06138838087c31c0c10683df07c242fc27d84f724a125864b08101135d245e48b89cf07c6271a4edc5ab09a5271e86f8cb080e701cc23e84831ff126be4d789c693b3194436049af8c5e25864d78fd304e226bc7e982510ca201e42fe91e512c2048c4d789db0ca201e42fe91e513b2044e1ee811293b3322c34e8b60938f048c32c8a0e935f276432c89af0d2e0fac70a49af87d62f2a46dc32304e50dce3918889106a1f8c2fe862111b610941288aec80f301e408080791fa609c41b946d7985243e464c448198c63244561848119190dce4ed80791fa60dcc1288123167a43e463183dd19310dce03c88c706e518fe36b86d10c7d1b9e3468723111220d48cc86e719491b5e8e186d7242d0dce03c89db0e3a00a47e9825120ea10940918373135e176e1eb85da8dcf1b9c87c8509186d26be1f190f924bd269e34b8076932b351434b8b7a92c343e490b47858a4206943c2437392c201dc1b98acc92c31a5c59a8a9906e70d641b94441825242da03cc123128a288422081230c5e01e4649899507c6271a03cc44100f219444b08a8d134d01e603c8441144218bc4d781230d1a19441a4872311222a5482783e31ec6346254ac3e31a0926be0918651193e0d244d79162951b0f3c53e49af9122413c7b18cb0935326a465e4079888201e44d7865114fb1be413483b70f962a541bc49af888226bc4ca89a712c3048c4b08cbd0692482459490f904a207144e849af9442110453e83e308820d24510862f14fa33dc4d78d25238622243f18f7b15be43e412881c522a129f603c812317ca324c65c920923862b2444487e30d2a4204642811d003202c412890b11d75288632c89ff82462512220c123128a19642208cbd13b628824ecc65902462762037c441134e4a84091865900dd110609189ff13b60cf42208c7693ff048c32c89db13b211061f1844093b32d6434b8cb893530f7463548718472441242cc71d0af9044e87e81130d2a2dca326c64d0c51203e2d4874f23411d6e2f9908a8bf314842c944bd874a0d1442c427384e6098c01b413d86c2052478d412b8bfe180409e4123825615dc09142978b3a17442f84123825615bc091423387aa17020dfc8711b1e1a745e641339abe1a5c5c04123824604ac3a589df024604ac38e802927ae1d2c3ad880f0ca2) (ReplayFast.packedGroup 6 0x82c315427f8e061c841448888823f0c640a6806f04fe0ec4381871f110e20f444787db111220d408f8bf317da2fc48cc8385084a41d45fd411f8c121c0c38f8887107a223c3ed88890fc646cc916825100921a5c7e9843b1ef6047c6668cf1134a33e42fb8465060a4a2a21dcad315b22b5c1c28ae0876309fc1d8869517de1a5c2258b93166d0ec6304806f0e061c7c44787db11121f8c44391b3245a04741288a891fa646cc02486970d2a332c4ce8ce119d22b542fb84652516047c182c63d0a1e3d3411e830484ff10ec446806f0e0647a438f88890fc6263c8d988870b5645943498bfd1a0a2b7c66a811f076209fa252c5bb1a510ec61a4866d1a5229ec4c1427f93621c0c38f88890fc648b48d98049111e1f6c4438d230c7217dc232928b084a18f4287825d1e9a13ec13f4319829a01bc25286750ae20f94381871f11120ec43f1870306ae482c18c8f7b15b112960a685710877223434992bd19ed0ea621f88b2829b053411f83738aee2a3218cc8350a1246643ad887c847f1a4c1f58d28829b0534546864c829b19340378703029a1c7c444823f19ea340c284869519ca423c68d82898bee0d7211fc64d00de1c0c0a6871f11120c648478289218e1a5c510823f16d10c66326806f0e06053438f8889106a06c41d4920b0d2a1c6c670899f0cea0c6428485cd06e604e429784a486e71c0c1ab83730fad04e6501827702720c9437683630876189a3ebcffd19d11936037814d23d21a4c67b8d050a12435492c43a9823a05042768bf1239e2fca0a6c7b702860ea43eb844b15120534128864c875301bc381871f111221240a187d708962a240e5814d0aea094428390f917ea2fcc2d983a88faf1c7434a871b133e1e123e6c5152756083a3dbc693141d1ece34992c284831cb42ce82408297431c014413b829604ec46e47858b5a00a433a8083063211149f0827912dd1b6e44a88c5270d0d36063834d0db60c0a3aec3e31b191d161b281bf04e204ac38dc697279d1c5e4f68c4a8df711ec7fa41bf8cee06fa1c2c5090e060e1236bc46511a91a8e33d8271106119961388f70870b17dc7fe84650c7a0e1446a463997f2348c2fb866488d317dc35184690c711afe2d68627201a4b6c2ff814b12e51ae634b8b688d5f1a4c68246a988963dc2332c8890fc6221c8e4928a8ca71a5499446458d3a2d72095cef1108a04ac5444119879e298428986270dda04620fdc67b03f500661e980188c4b1d2c36142d381e60b4a2edc707150d08560788214879303a441c438187920e020a6c6450299020e33a80828957168425545cd80662032268c5ff09a1145e28b89528b17019c3e64487862a121a2a5c6630a95161e19788148a7b03bc5cb400b83d6002a10ac1eb04290b3642282cc8493280c124451394061aa227accb90d362d7221bc3d51d6d0ec634a8bee873b44f423b914487030ec41c0839c86fb02bc2c5436586ca0f3c3368a7c86f702a47bc4365918e1ae44ab8a1480db0edc459806c84cf050c2d6838680db0dec018806c83f709c41b283b706fa04d429e414d829a07ec5cc827b04cd0d96376836306ca10ec31243e185fa2a12196c723217e222419787ad24aa0c2a144c3eb19fd078608e857482270f2c1a28938814b324c5f292091591020e222862880df01bc2b881130ca2020c05281e1270e0d2452386c1258a119a0f0c0a50106044c32880b107a60d2443186c0814b044c05286fb0105043686f8512814b044c04183d300de048c32883490446078406380a5021a0c2a111c349020209b411141e18226020c328806f06920f4c091849b03c2088c12887170512315c3298c5283c3044c1a486510d821a7c36287370936020c055806f255e0f4c04381e10d5e03741f0825f065a06842908599095e106c96a432d865a01dc82b828113da16dc1ee8bf4865b01bc2b3812304a21a3483587228513048c40483c30fd2224c39187030dfe32da11fc5f71075088e6c4875d060502ae1e980ab0b15020e089865104460d344f886c1010602a4185854f060d020e111811300de19441a689f1010608fc13482c2847f19440378113086e088c1a689f10936048c2b3868d0f0a0f82111c23f02460a24089865100de0d247c992c50d821cdc26684d30d5e1094111806f0ca2044c1a486c10d5e423421b812309360cb418182510e2e159c36b432d8eba161a11fc1130ca201bc144849b01b6048c1a492af086e423436286c10f66021439b869f0d5e13cc2788295047e39cc6c48567084a26ec22d841d04a2164c19686d68513044c0378651051210de0808a6704710f863eb8d88865b048c3468723110e459448b84f50c221eda144c1130ca201bc042823f255e1c7476083490246021c21b82890b9a1c6c19682c30f661d14128826b08ce0b7c35f89bf01ae1cbc39a85df07c227742ed8664865b1944037811302461a34042823f06924f2c359832d0f0a36222e6c11305120d242e687b30e8a4f6c4ec478584a2048c3208a0f0d32184434988131ad204a403b45cd822642340374289886e044c328806f010a08fc760834902463e4c39c82c304a20a2473984250e2e1b5a1f0c5210b9a1652144c437010e078406e806f010a0f84328811306923e4c39c82c304a21b0434f873702461a3411f92af0f0a1c8c4448887106a459477b84cd084a)) (q (ReplayFast.packedGroup 6 0x47c03b412780da02746448699197209dc322411f80de1c0438f85090832221a04ec09d0ac6047a090c3b70241047e04e811f024e0e1409b4139a3ee088209bc06d024e04dc34b813915322d4c59a8fcb16a904e608f8325013904de04e8373023d049e2b7809c82430f3c1838a0304ee11e41bc814507510276036806f0272027408f81210d2e23e40df4121847e0f3c1838277023a050409a81450a2610943928889106a14c46318c91158608341968fd3263d047e0368693135102961068f8d023e06f204ec0a5013a04e40368121024e1a5c5ab412797c6324438e920902962b1a090c09d014a048409c806d0e3a1a5c5a98b3524120ec454c412182420b8404e80a5027201b403787251122224c4088803024e04dc0bb892b125a2abc10691c104460fec26f8bd909f60c4c48e417780de01b409c809d014a048409b8177241219020bbc127026e1c9444988031122204444487ad05c212dc4b689711586088c10691c118ea0fec18981f70b62137c27d930b251a111c09287951d3e064c7a48197191d04de38e814a824f1c745eb8c6324120ec455e4121813a029409c806d00de1c743928889110e20d4093812119222f8c64e8fcb07622b1a093c69700da02740528b53166a2d5428491990e02109483a8fe716b504863928893100622444088887107a222441a84b7024e0b3409b892b125a2f745ef8aaf239e466410691c1024210941fd84df0b7a41d418980f317ce39d436b8f44826f0b3409b8c8d24122b1209bc2cd0e4a22444088889106a04dc5f49198826f120464c412797ae318c63292090a12435455e40a5813a04e4036806f0e4a222444987e310061a4c03c8c6b17ca029464990d521021b4408e892506dd02760368139013a211422585ab00de1a5c1448be316ae418c093811d026e051c97288dd02ed0a26037806d0e4a22444088887107a223c3ed88890fc604e404e8697089615742d58289166a2d545a688f704fe41d48e4870107ca2a645ad8801135e0dc48e085f708d24a3c23283150b7a153427d8e74851301bc03687251122204444487e30f5a221c09c8845089615742d5906306320cec093811d026e051c14488dd17be22c47784127824e4032144c701108a16ac08e8137028e14d446e8ef104a243d4557820d0512216c5f0433b80da2f5c98391c920ea3f9c63643198896225204ec13900da01bc349869700f231ac658809d0aba327a04ec97d12f61c9444888110e02027456491c110020c4c26f85bd0b890276058814307a6027465e82071e0104e6037806d06760fcc21d871d0e4a1a54329888918fe0f3c13b883506320dfc90a86ed069a4cbc31381391d1910ee38e86950ca631fc5ed92091582114421d8c8088a31c944448835110e1c042849199084a41d47f38c8687e701b4329806d06760fcc08044478e4a22243d692e5104607021f9c71d0d2e1a544b5878516a10cee03687b284932aa40948ba0838b2aa409481c4847f21140a48248838b15bc5d0406d87ae01b20a6ca890896418c093c279002d01b60368a92823f049c050406d838a01b434b89cc80db047c0a687b7013201b40a681c500de1edc08f823f0e3a052c381872111121f8c3208f7b07c64f0211fc55d07c622f20e2c1c50d2e279a0e2c11f029a071404c823f00db280c1838145026a144c21f806c860f09dc1bf83070dda4c8218cc11d028a0c62183c27714060dfc24486ed1f790a0e85c8461023a109432e41c5823e01bc0e2855d05061c0c38f88890fc60cea141c14d05060b3638e83b08507263c0e2c71d038a047c0a683b10aba0fac3738ae6838b0b34037811f029a071414142cd8aba047a0e2c55d038a1a4c68890d719ed071604c80950e0625d4738886f038a094439088890fc61a4c9168bf8812b025404884cf060d05360a683f3088d0536166810102990b3608f814d0aba088c166414d829a111e38d8447020247a209cc141027200a2223c11f23d21c7421dc02904470264111411982920462182c3b7060a1ba451443f38d2e1a544bb42238cea088a1f8c577005108e657e8aff08ca2baa080c1010cee08e21d8c3e500510b36136867701560872144d1c1156e3e3213fc6770599047e1eb811e829b1a4c34a875c823f09fc08f8289029a0e1613881bf0aee3dc400d802f23ee11520a6c289023e0534381806f0e4222243f1832504fe0cee34b8384844319dc268833b12ba3d8c27888f51dee08842e88560870b2cdc54d8f7b16cd0c963a589de860b1be41e7858504d20d2451485d9028a0c2c1a680b485131a4c682827f19ee01bc381871f111220d48e7811d060a0a244c7430584fe053403782838e061c8444487e30d262fe456f8f7b19ed09fe2b7811e837f0a0c13886ed1efd047e13f811f0e0601bc38f888f110e1f6c41e83050e8a06fc35c869716ce2d8c2238385084a41d45104319826a14c42128512837f0c1408f82771fa606fa184c44b0ae90926225812b0a2e146436c41198492280c13b8119064a46dc22888b2860b1abc182806f0e0609fc38f8887107a222441a869317fa335467b9199094a11dc6f54305823e263c0a48289876e161213fc27f023e0a241f2871a8513280c184427f88ea0534381806f0e42221c8b2883d0ae2402c3498bfd1a0a26c467b84470a1209fc2528d2925a237ac4c183f307e2) (q (ReplayFast.packedGroup 6 0xbfe17f8724865f2a3404e4285813a16a4488871d00520f8413f874b0cea0f4c19786bd033e13cc206855f040e118c85f92f684bb1c0437f8a2a8433014c142409d8772020c488806f099e086412e84630e3e224440884a509ea36546c28d9119de27ec4fe8afb1a7e1a5c04e91c1100207dc45044f58d2a359427c8e0884bb086426783b9010624441cf8383025601bc7b884630e3e223c3ed88890fc6109427a8d95183e35d46c88cef1a7e0f0c2fb846507b218f4728825c89eb178c292869511fd086608089110431133e2ae83b8894b35d46ea84f91aa11226286841887730404095806f2442485c1e883b90d2e488a09dc6eb02762e62203c3a5080d12060c8816b0af911ee98293dd0c4511e62ef84f30d85111e1d3894e849b093416f867b264e4b6a21dc12b242d0fce041802887c31bd477486e506c90f4609486cb1ece1c7a1dcca9f15510ede8748f7a873f2444036437fa06e38c21bcc73f06150dce246857c850b0a1429c80c705bd0d963ef802884431d2c11043618e9e088218fcb590d3a3212184c59d0b29026e6b5809b17450b3e3808688853723742ea42838e6e23aa13fc6751ec508ee062930c828b1e0c941823a826b04d40a2803684e31f0c039423f80aa0f8208fc11d023d05260a48ca30e1233020a4c70b0e1a378208fc309023d04ae1b2812b24960fca095c12b1dc60fca095c27f07e60c7c095825907e608fc0a4831f0d4619dc524857c847f0fcc0a4823f063e09c213fc3d107e509c6095825884df007c059426985360e42130cda11b7e11946a34149876e09a492583b704d20c7c0a483b704d20c7c09583b91b2507ee1678e1282af26041bf414985f604ae095831f04fd04ae1b2826104e2052409586a304fe0d841cf8e5307a219dc524885882930984332826104e209fc1cf8efd0292055c02d837282af0b1c0fd403f807e055a130c36504c20f4413f426186f215bc4ab827f076e0de45ca812308c61c7c443916504c240c44c7843b1236114453a810d255509860a48efd04c2472c39c851704de16ac49e836112ae217c44b81650d560a0c90280271efa13c40c882b5033d0de65ca827f1dc609bc22385a70aee11a41bc83e586a20f92234c0b301f20f92223c71d088e15f2228c3dd1c29111e4ab827f0246118c38f8889106a263c93c843b25aa10948cc8a1088771a4c34d840f87ba2f4a1d4c3a907090fce1db826886330c641ee89c487cb481431243a9a3da454a1c2d1ed1c250de68c088fd004d0dce33b821c869b2c242328b22859f0b3c5e4433b80da364a093c1271b850cb63498df8863334841eb8cb4855f22e41f5865a850b419c1814269850a161413483490f964c140c282be85130a241578dba860f01b44e54305917a0f749c0428592ae0a141dc8a14858f27d48f942af885210b46c54289885610b46b5428592ae09fc4e54283855e1af213fc95700d908962cd929516ed088e38791c684431cb44f441e1a606185416341dda5f237d20dfd31d0b2905de113840e82731cc439680bf172204e2002c7131ed611ec541800502ee06d48324177a0de11ec838415f8b5a16bc229414382863f220a5c14b0c6618d48a3414ba22218c488c414388fe44420a0c05b08b104e626b83ec826f00f401d800480e701cc142412da73604b2090c121247504b67fa847f2289049e1678ba2824348bc7b9411f9512211422585ab236e135c02a801720c602cc0648ef72339046628a87cd08361662052c6ff0e02341a04ec701258d01b604e806d02323224093812d014a047c09081388233049c096806d014a0274663806f25ba222434e883516ba04641e782770482325c1418cac825b01b409380a5023e0c1403c412780da0274052811f159a01dc9048224814b01b404e80a5024e26240df4127814a049c036809d18de047c5668cb3041a01bc03b9209192e157422586a91942094442d92e503c232b2052c06d00f201b404e8cb318de047c566820d024e32e40968c97096e0b841068985130e01bc39288891122224c3d688351022200c2f383fb09be07dc18980f300f605543bb88270f8a02940cb83dd0a023f8c2e5412d996601bc2ae8ca10e0204dc8714127813a01b46448645023e0404093411f8e3a047c1f8812d023e16a4114806d013a13d41e980b10ac246040ee815f270d04b608f8563013a01b4644811f198e01bc650856f192e4b744448835265615dc63c4127813a01b4970411f80da027438e811f028632240938c7900520274036855d192e01bc65c814b085a050466392dd1112218441a869b256a2d74366801904a21862093c09d00da050c64483e5013a01b40a18c89023e157464b806f1972052c0a08cc725ba222443081270162225400c8ebb084a0944096414b80da02742ae8c9700de01dc27a908121aa047497686d1144a00620a1c06d013a1c7434c8cb90052047c036809d0d3232e41118644823f02740368ca10e0201bc659871f1122047c63c8143192e413c6634143813a01b4650811f18f232cc0a184f91912052c5ae869b04fe32e20a5c70100de29fc6638207104904de2dd8cc6823f01b404e811f0ae2325a08fc70100da0274037871f111220d48cc8425023e2254093cb5d0d360f9465c411f80da0274380806f0e3e222441a9199084a322434c8cb90cea3b1431485f3024e) (ReplayFast.packedGroup 6 0x43ea001c003095f1dd43e084ae8007137c01c80df00061412257c03909be1972001c0f721c203d47e4803901be000c07c910d01920c541879119220e19ec257803516c919ee07a8fc9098e19ea347c4df0072199441586898ede254233dcd99221d000e031882b104e1dbc005800300e9199601c865d81be141232dcfc90076137c01c8e768cb30b8417682e521f63a8c8834653a0ee043c889403988ea050c888847708fa443c01c91168c9b079c325403981fa443403484dd01f6438407a9047011200e429e87768c9705f48504645819212dc25d9301222500e60288645096e12ec889841b0072115429d90768c8b208c15a90fa8073066401c861f21f5043e0d881b5218a043c7b6445792a23f220ccc457033212dc7ac90768c8319d401441df83be0b2c86c461b86b21c9476e90790c36224a31bc26d019d07be0f481ef217518c62d783d31d620ec2317c50b0252220a30dc2511006244a301c6031a5a0f7470e460fa7aa1d0209dc0290cea04ea301ce190d26244470745bd81d22262275c58f119912b60db8043020e022c03484eb062a0ce498587a9251a067404f857f096e12b22c8c69d169114ce29984588637023418d45219fee11fc8a340238a420aec15082ad0296440c88b8023229914867fb86310c6e3fd41518fc8896715fc2eb44499f923ec47f88ff310663f64033808f03d603c418b8898876b16f45a443099af601b2093c70f024d0a0e41a87e3094909e613c8ccf069e353c4538d4a84f30f746a842658cfe126a0d2c72125ba1bfc6b040d9a12a12cc84a80d90aca1b0206cc34f01b20a0c184861b212a025c46d81a4834f09e41328036834b03641419095012e06941da8e6f212a0c2425781f5034d0fce09b8074834f0ab4155819081b342543118629019e18048fd84af244e3b5c06480d907e6148206cc62323f6425425780d91dae489c300862905061644184861b0892465c01481a68893033c064862908924d9c290ce8d265e364a141c2830a42188a141d0950dd64cb414182248a470fac5af45218a4242542b24521a12a025c35e84af0e6e13bc2ca852304e50c2604b874b0d8a1af493a84f123f6188431187bb00ba0c242ce858f13821032184c62f0612098c29041a5834a09ca2acc0f724191446034808f09c649c20eec6b50e8100b60ee85190cda47fc09586090a2200b43478b948a231bac2d685110a7e180c28c86090c1e115c697855906521a7c34986991b0235cc4b48d948c1f18240558b9483bb14642d681dd0dd6183c2ab85111731183e28c81dd0dd63afc30186e505221bdc1d5860f22ea1e820eec66d23fd04360ee810d1bb909f698192e28487090c095827c8c7b110c014463989b612e442b463588ee21ea319c0f324a23d1417084b7009d13a6919921f0a8a13a4477833683bb04340ee462ba0a211fc7af460580c601a47f741f383e61ff22fcd2291fe5020e52880828bef020c2eec44b0c51049e331872a81372c0c13081270136412a1a5cd47000a2c0a0b6c34b006d04ee222813b0c41059e451803702ce3d2c0b643698e5a1684506416d86d205b205cd2b3017248f416444cf8cee4b34867864a85eb04a476784ce81af035c17a45d58d52033a2e2cb290b8a314a21fc43f089e228a2e2c1291b7904fe1e9856f045202c409f8937230116f65d181291555167e2168c108b33142438486d28b2f1c1423285bb14a50b0e1619348837f167c0df458581ba3fec01341bf8a2a06fa2afc29124c515362e18bce8a6b1254013451f86ce1d8a0b6c51f02d914c6302930527e1017e03e805e81af035c06c86b2828f05940dd8f7d0321017e0578147089a017a297c303260a0afa28cc4f500d911be770846e815b16bc0568fc68947128c5054513830a062c53f437f9fea0dfc82a42cf8b760b3a0bbc34502ed13ee36e86d4827f04fc9a54177879a0eec0bb44f593460d72267c197233d0d761ae806c88c717d441f435d86ba19643048ec112890d76095869308c6133c27a8077198e4bb43908fb5111218342ae835d1bca1ab42868dfa89eb01dc2318dc507a22cc2267d2a308c71a4c095807709ea118c26783eb0e9a0f2c9048c970d5a12fc86d8cac89eb0fac56644cf8c120fac03c447b8d3e1de2231c12b00de263434c812504a21a4c7da8c88824b033c09283ef1b1a0f84067812507de10661ee8ce687df033c1f081250d2a34941ee875884330864997412582561a643498d9509ea133c34c846307c211ec27d812325ba22243f18371110e45943f786fd07ba426c1e18e6313363394092860d04a610642ae8ce1130616ec28783ef01aa1d5c3cc44fb87ba2fba27ac56f099f04ac34c84cf131a1a4c9048d68899f1a4c57b44a582520dd430b915c88f70f7456a446387c201b2179c4532279070617981c0886315745d443e1819e10e45ca43b98d0224221cec12b13190d961a7866d167504662cf8118867f0cfc51a432f81e22a5a195c29d0bb9087e1dd821e85ff08bc10d42c3886210ac6a4429b80e6063c1ce42858126025c2cb424d879a22aa067cfd30105027646285f881070274197808307a6033c22293e30d7d033e04e832f010619d41e9839f069221c4161824d08f60cac76a4083865e020c1978f830e3a0a141978449084a02740378365242a1bb436f82ff0dea17342d180cf0535))))) (q (q (q (ReplayFast.packedGroup 6 0x151488a804d8ce6489c3a384f3024e067a01fc185007e3f22022c18321c100fe2a09111030643841e4803e804b011429d910f008e14940c28fc9008236643b68789004a4442023c485030a3f22022c53b0982443a01fc175214100e60738915013d002e0bd90a08007444488c814b009a3c3a000c001093e411a000c047222a000c87085e509be00e406f8089098a13fc4148827105a4a343c5803f042a027c00080450076002c87d8fc9055a443419880a2807f020483b800321c2016406281b1036a00fa040c047222a000c87085e509be00e406f8043037203048878645269e027a001c00301920314063886d01fe411c88682e501021dec06280c7019221b482380fb1f9200ec02c80df1cba1f9c050910f222612dc3dd4081818a031c064886d208e03ec1218fc880b315fc04080a7218a02ec82381b5036e438483b80fb01fe03d402c82be81eb000c2bf8081014e431405d9047036e41dc0888047041e054205dc04700061bbc2bf80a70b2a168439f820f218a02040d880f721c206cc83b8111017624a41bb83630431029e04081b10006031473240818072020482380a721c203ec7e480f502f642840878a4301fa4312087c6890f4d03f607f910d01f63f2401c833f108103d602381f722290306261934f1935029e023911503d6179406f8213008e445401c83350f790206023911509be00e406f80f501f203dc7e4910d21c2018c2f2821b07f20c4c10a87b5065e01ec2bb89aa808f00e406090e103d2045488780811f923664020876d251a011c64d8210808f011c823811503fe443a023c115221e03040408fc91b321dac402804721c2000c06281b5021e43148898117035215fc3b44081808e03048708003018a03d4823816f01fa011c0608039010207ca023c115221e0304870823b218a091407e80f5221a411c02384c3014e086c1fc83131336153c42e424583620454122910e8423084482380f907f2443211dc1b1022a443c11d82459f9239040ff9046847706c408a910f0182438406f80fd01ea44348238c9b067e1dfc3ee83f90665045608a807f1f9107ce88690e10436125a0b7c1b51cca4312087c1b9021d045606090e1022a42840f3807100c6000c06f911109ba08ec07c910d08ae1dbc1fa9107049605bc047808b2226431408b800682df01c406090e1222208ec07c910d09ba018c29e876b095904560388063018243840f980030072037c062811502de0d9c0ba9077007a01d4888876b09ba08ec07c8007221a444c047853c81830bb488780c10192031c43f910d018a21b482380fb1f92091425b84bb1202444a122c03912a21db49468003018e250c41182e104890bb606280c7019221b482380fb1f92030443f910d00060be4172c2e105da091617290fb220e091416c42f989860be219fc0030dc61bbc0638ef305c20b9419f41f383e6153e26e9110867f0cfc88344ad9f92115e01c879682a306c4095815083e7030406480c7095a438443f910d0626115c82380fb1f9200ec044803901be15540f990a0895b150401c80df03d20e5c7e480fd221a0c4c2aa9111001e428222bc0f501ee3f24870839788ae4442169c4db2225043e0879076807f19c48624003a222127c823803f0006443c03484dd098603ec87080fd221a022401c80df062607a47a24003807e03ec87080fd221a127c82391110006037c0648051091e0e5c25b84bb2226106c2758455218a14ec0f29077095a0b4c88c4397807e03f4886849f208e444426e803901be0e5c87d891510450e5e01f849f208e444400180391de63bd41cb80fb21c2137401c80df13ae178c27f8829251a3d640c29076872f123c2a985550aa20e5c378861d128900fe24f9047222213747e4803f096e000c24f90470976444c2618901221d08ee8238fc90076137401c80df0486115c3bd87b9104220ac257910f047613fc07184b70976139e8628a2f222508ee2f1823b0afe131406f80c51eb2027c4788652895f13742618500893f00e407a80f71f9243843cb80f721c203e488687730fba214a22bc5410aaa0f24850432f87f214f410d899683ff03d47e491110072037c02080750ed61dd43e0921f03f2150407b90e101f2443426e80690072037c43b85052226178c14390c5011614f201fc03901be3c9c4a840038006444406280c7019244542f290e110da411c01f911303fe031406380c90bca4384436904701fe443432c80c5018e03242f290e110da411c07d8fc905f300e44a1403f8bca438407f910d018a031c064886d208e03ec7e484df0072105c25d803f0fce1dec3bb926b100a0f9c2d9849e807f031c32c4003a22a44440019047007e438407d82f90cb6444a17cc0fb1f9200ec26f803909ce07fe06484b709864c04887403f811201a401c832f007e137c01c868f1f9203f4886830f220e1994415882924d6065494682f92226105c25d83e70ece127c2a290c50afe07fc85042f985a6208c2a790fa85a712dc26185650836443a01fd119007e443407e8fc901fe438401c88551056090e01c8688807f02240348039062a0b4c197882b21c21dbc07d84568007444488a8003222603d47e491150072090c01f910e8487137c020936e807f444c04780f721c203e48868069007200fc883830f065d00fe02b80f901ea12bc01f82f9110a090a01fcfc9007e) (ReplayFast.packedGroup 6 0x9414383870b460fb200ac4dd000e443c2098069002a02842d8800b21c203c40129077009612546cc8e790ed6487c0c481f90e12028c2f18287218a022c08381e503661e440ce875122b214341ac85fb2355028e003910f1b321dc43c584dd00d2028400590e101e2025c01290770002028c06e830d016a43142c783ec816b022c0f281b30b79028600590e101e2001c887809fa22a07ac2f2807b042606c43e18fc9090a1f6203dd111000e443c3dc876f1b323f249359115008b03240fc4015800e443c008c4772221002e88880110015004e25b8f42802313740088013000e443c0c58fc91b321dac919876f01da018c0008337222a17b414382a5218a0c3404581ed24e1004e0129077020a002a008c007221e00443b58d9900a500462a08007221e487c0fc9110800f009483b8007208e004c888803901ce06e40db90e1218a062c7e4814307e61dac0bd90a109d2005488a40078836131c02b8011000e15c422d40078022123400084c722da4f84003804500ae000426380b509de0c8c9774045898e4c02008c001098e45b402b80b5083611540e686090a4a009483b80451f9200f40d8911105c2025c23f80ed00ea1db49038787025e040c00881a704b643ea022c0570002131c05a841b012e123c22a81cd0ae604ea01dc56f08a500e6073802520ee010c01d80450a82444401c910f0316004c870817d2226428425d8e391cfa027a01cc4dd00710116022911080b3062c8704045804a41dc02184dd008a443c01cc4c308ee00e2022c4dd0076009483b8043031643840be90a1020a079c0229113097600e40698e2308fa178c29291170cfe0dca022c02520ee00ec0be90a1020a062c870848f00a2010c20d804508fa445c33b819908b21dec29281f0808b106c26e802520ee010c01c8045096e4cb488a403b804a41dc0218fc90286131405040138836150404b80010112016423a848f091a44447e48605222e03b44a884dd01021dac415921f08d611c4009814b01c213c48508555222a00ec870807b0ea5016606f8fc90aba016206fc0e701be444426e802520ee010c20d854100ea1dac3ba921f0f8211ac00980e12142155488a803b01c6438201dc02520ee06e42f2803a81c7150420d911101be039c0129077008601d43ba87c109ba1dac90f846b00260384005407b861a01ea070c181231e13743c98337218a44546bb84ea80b33aac82380df0836444426e854100a2115425b802520ee062c0be90e121423d640f380590eed037e20d8541004a41dc23a814300a21e7c0c5855d08aa411c870817d096e3d64850877b248a38e2063c327221a03bc3ce40c5a142041419b400380060aec15a911104f2032488a86250bc6137487d910d01e60004282882f105a1f743c582e30146156c8834003884a444426e911708fa09e40628411018e032488a84f3029619240018d43114a3582064c5450c95031e26e911708fa031420d841f222e021c2f1874b018e114c25b85a71ec613f4269818b069223d441692b321c2078c3c581b101e2084a063d33f0d89031688b80510bc6116422a8609096e13f4060c82b103601bc32f40a3804a41dc10181fd0402428487090c5036621ca029c18b1f9100fe6cc8ee10c71009601281851f92178c88880a302861374076803f221e14ec02984b709fe02044154053807e443c0768053004a178c0008e8d0e2a411c20d895122261dd425d82d6814715dc012403f80a600942f1803f1b323b8442b40539dea3bcc01280a3208e000402980c10146411c01281d31de63bd42ec40c1880a02da05dc4b7098e0b4c27f40a3804a06c42f180a3221e06147e480bb21c2050c01dc0e112a200ec3b891150f1619f205dc1850386431405d8171214102ee7e480e100c6022405d854f014d02ee7e4876b02862542053c1ed246608141f48780814706140d88e411f9102864a880e11c79016e27980dc80b3487c919846b0026056a01dc0f1007625443b68771251a1e2c04f8f3901c612dc273404181e211ba012d111030643840ba90a103ce06147e4806301e200942b3847509ba0f242a291150082016c2468059218a022c040877b24e20c4c88680a1208e00ec0da84c5013d02860c280250082123488b857b058a0bf411f844300de0962040c8751f91016688b8fc900c6009423a82870402444c43a8047810e1374000882b0a220c3406e84f32232219c18d8315096e12ec883910d1e86411a020c1752142060c87081851f920f242a2911509ba03c4012856708ea00048878493008236642098e790ca21dac3b687750ede48cc3e084af208e011c86281c902c20a1c2668538808f0f242a1854703ce018c078808b02161e043aa835f0bf6248431d404581e2179427487b510e500960128044807f000425b85390986411a012c025000206147e480e9007e443c0238d990eea1f0402c8539096e18d48884059a21e36643ba87c101d2411c2579110804b06147e48025007e443c0d880591c82411a02ccef503a607547584025804a06147e4818321c215f401f910f008e010407480750eea1f041cb8855222900fe02c84b7004a00fc0c190e102ea42840c28fc901d215f4888814309ba0f242a291150102050420d81d7222615fc478880523a10206026857c80b306147e48025007e060c8708175214215f488884530792)) (q (ReplayFast.packedGroup 6 0xe43a585f10e7e006c0988101002a011413a809a803f4ef4311401b8042006c00f827b026a055a023c57700461bd433b80470c4618a437286ed0dbe01442b78402808f19dc1568f62808b164460e4041a106421483680c110a900962bb80410cee1d2c01240418e9617a401186770d8a0d2435e84f323ce04ac37a802907aa183a011c0390ac21d2c011803f8ce60096913804d24ea13cc2a586b280471d2c0118641005218f49a08830804700947e9874b007e008c19290cf016500fe01280390e9615847e985a709a613bc33b819e804b00e42b091f70b4e1bd43a5803f0e6600942699181094e106c21084ef0c3a187c02e82971ec6067c1a188e5060d009601f85a70e960c04012403f807215842d386f50e96088425389df004b4a1c01286c4807304ac11882290e9617bc0c5818d064a1e9421b40258c3e198426b805508d1008e07c93d2802b09f416c4013832e47041068e9f1d2616d42dc83fb07b20bc473d401182c618da007cb0f08ca2bca006c6eb0c3a14fa005c5af07a602c40ef8254800f18b475240038006299467a40038e9a000c5ce89df1b5d000e34b8db080030004870817b00163f240018143004a41dc01e80072226444427180ed1e51000e00190a08017000402c4003896e001c889800121c212ec25c9047221e015c14590c5000603b40294003804a41dc00391132222138c034800121c2023c0c58fc9028600f403a80a70ed5000601290770002000c0f5801501e21794823800b221e003c25b8e8d0362084c3dc924522220034062400f801e000c2f280f1000e444c27281eb011e220400890a100260036888800d02fa050a006c0072226105c3b7926b01e2009483b852b001a4e947e44013800617940788007222620ac8c14011804a41dc08280030bca03c4003911309ca07ac281882b105a49143c5815907be085a005c00b002a411c00185e5000e444c27281eb004a41dc20a84b9007e3f24008812b0096109407884ff105620b4405878b0866084c09481b10f363012005d11108ea004c005910e8027001c88984170006179407884e5097200fc27f8fc910560034935852a801711d400a90470006179407881eb0002123c04087b91056002c109400d8192000a005c1b101763a32001c0072226444403484e30006050c23e9117057644340039113011e0026429853d0fa9000e0129077222a000c7e4803d01d201d43b59233000e444c88884e300d2023c00490a1020a079c0ac83e90409002688a800d002a411c02b9111004a41dc0018fc9007a03a403a876b0eea1f043b7820303d20244003911309c601a40478001040a0c3418980dd221a13cc88c831b220e004c2804003801a002c0049111004a41dc00080710c9a00548238003004606c40d98e8d218a12dc10080072226175c2ef857f09e623c401c84a2800715bc0014023802a411c0788009001a193402880710016001c8899111082e138c0348207011e01048628201008a13cc88c804f221a0aec0119117141649ac023404f862a18ca022c09101e201c40039113082e138c034808f00020374186815506724c443c5846d018e008c319910c80830244000817d00a200940c980411d1a02dc1c3826702be465c2be88dd18150106265804103e60f1482091068083064c01281db079a0e443d14039800e444c20b8069011e4464011848722190056012801520ed003600391130016443c01c800d105203c443b4039a21e001c889911109c6009483b85e301e212e401f84ff1f9220a4416928d0f163d64823879b036205f443990a0801b001c889819509661da2005d111000e444c012800d20ed002688880072226009483b8475001615dc004800d8a8215541f3804f2141002e23a80072226444420b84e300d2009483b8001091e12347e4911701e200f403a80810ed6487c919846d029607a45c791070ab6080410190c52142041c0d98a1707ae0562004d10f000e444c88880f1097200242488fc91b321dd43e086348013443c0039113097203c423a9111222e124c00590c5040218d4415882924d606540048769029615fc99d400b800e444c25c80f1004a41dc025841700d2023c08381b30072411c020819b10ce002c886911921f60c9c0068807078a1d44883823505ee0b62020c4b90096105c415880b0c2210d2005c0072226066c156910c800f009483b800b21c2001c8238015837200e2003c0072221003e0328063214205f47e440078016438400a84b7000e443c00790c501160794020804500020c341a38313221a0bdc13782d8808b002c870800f218a07940458015096e001c887889500820c841a385c92231010623b84dd00d24d72007c04100f60054003910f08ee137400590e101e2132404b80011de63bd410080dd061a01140e787410bd60a1c2a085552142079c00740458082163c0d54041802a001c887847709ba002c87080f1096e44542f284ff1056010493580451f9101ee00a8007221e11dc26e800b21c203c425b802520ee13bc254911500f607ac2f2821309fe06c40d98827218a13a484390a0802b002c8708007221e03c400a84ef013d005600590e1000e443c0129077014200542a085552222428426e84771c52013e8c88e38802b4444050800b004a00547e487c3009e028c2f483870b1e4ce2051c0151f92013c3e180a10016) (q (ReplayFast.packedGroup 6 0x3a4a07ace631261037606080d301ba04ac45d8e630fe21f9407a88cb01f222fc91680fb0ad2233a07dc251106e142440f91990be61834212862711ad03e673187f1106e0304069808b011a15a41d78fed119e466430b89b711ad03d62b980c081bb03042b980dd0116022450c80f90fea1ec475980f481f3037473180f481ef04ac49d40f58256257a074c0c101a603240458089118624c473187f50f623acc2b989a481c315e406040dd819203741ee89bc81bb030406480dd01c20f7449883eb074603a2070c3dd0d2626c206ece6301c2023c04687f30fea1fec3d886931fd208ac06e80f501ed037606080c901ba26c47508241149503de06980c9126202ec4a48005005d03d606080c90116022475980f513622824750856d149503d6060808b011a24341288fec81c3034c06483dd1185037613b890c8183034c47380c91386030452c8ea10f564a7c06e40d3819203844e1812b12b2034c491808b011a398c07a8fed0fde047412887ff0c9e27dc34a8a8a81a7034c070c0c901c2492c07b83eb12c503de1ee80e1a4960382074c3dd12c503864e483d713210326064857901920306060800514d90326047808b019203840748a3f01ee284c749884f0fee037673180dc81ef038406480e9147e023c07b915b0aba28c207bc0c901c203a41c080df12b103a609580e881eb3bbc73140e981d225042b98a050af627542b48a1d148a413c3fa8e6281d315cc2bd83bf0ad21d24073884f0fee398c073884b103a20dc49f8935127614342d992b5246e2524093822a81cf022c0478e9322b62802070c0c914b228e42b48a230a1a022c047812b0b1200e406fc84f0fee398a064c0c901be04ac047808d01c200e452f8a551cc61fcc3fd8fe90d2608ac0078a4a81c3039c0708a910d2e1a54493836913f9039e045808901ce0da492192571cc61fd43d88eb30ae649e2073c26517290386339849b01c1038e34b88e081c319cc3a480e10d2e01dc73187ef257615a451640e18ce61d244798e630fde4aec2b4890681bf0f343a486f31155032639680c911ce168c54586930c7e29b2064c0c901bb04ac4ac40c98192248c069c6971515032606386ad1425031e04580891d6603163d5929f1cc503063498a8a817f117c25040bb9d4222ea05cd3130615025604c812b012902de3a6858c816b3cbc15884b481670ac413440a79cfe3a043a0405b83fa016a051c45900ae0c2a050c7e10165027e3498dde813b04ac618409b8d3235b204bcbe502522b22043cddd07ba3412041c7470cfe455a040ca790a5101ee8ae811d003209447ca407582461c82039c1230e4901ae349804e80cb1c0438f889110223c0497881e90d4e1a949ae403d883a14ca00dc03d003501767e98082804b21140124059908a074202ac3ab0a3d014e142809c809f0014021404b8096010c925804d009e41d47b8825100aa014c5c2405580de41ac0d24053a4960eca027d24b0052013448889cf0896013c4da8d66809f013c1ee8ad2809f0f7466d92091999013633b92cd0345012e02189af004201040368c7a808f048c96e40458e8e19fc3f54043928a010c66a84070711010e1ee8d5c80831d344ef402f8e2e1d3401789df1eed00e633f874722ae00be4d38b40804b16ac0a6402387a2000a010c6730e8e455a00fc3ab1e59006e021804b1ec1005625b83ee801f17f4331870f08ba1d1c9098299024d001633b800f04fe006c7e985fd000a1b843234005807200142ce800f04fe1d2c2f885cf052e0e6c47a400f800a16740118015001e164c2e785d107361d2c47a9272801f4254007401b800a167401c874b0be2173c0cf40158a2a3bfa007c0050b3a008c01c932d0819001633b800500461b7c00783bb0029003e00286df0c42008c2b78577003e11540179197264e3a9c31186e30dba3bfc2bc8047004a00e40078f13005204ac13681e11cb20f9405c88df0d0e06440b49087071e0374345800109b20c740f78449025a04dc743400f8046001436f8623001e01b42bc826d1b250016002800f869e01aa002c00f000a008c00ac6230af2006a007c005004615bc2bb8ea7017e1bd401280230aee15bc77f8005008e00e431091970256188c2bc801f08aa0fc446f8191210e09b499381e11d4e02e4343802f0c121bc400793d71cb205a41c6868b07ca03740f7834709b204b40208449007a3a1a007c023007201b43458130800b15e42bb80290ade008c2bb8015043a15e40238039001e001484381910776006e13683ab0675003e0c381750dca008c37a86ed0ade15dc00a84030bfa108c0238025001e01bc7fa91492296451489e90af09ca15141d6400f830e04742b780230aee087412885630af2373c0078e6b1b56370c6b5826109324502007c5790aee01340238072800b15bc0118577002a087412886e50dea1bb420185fd0ac6108c30085ff0be63bfc2bc80470072006c0108037037601b43018149008a0134138800506962cbc58d8af9001e1264214914e809b04ac6064045808a351c6a98af30c5e31ea022c271000a0d2c57c8acf161e10a41ab8598804317f4010825d0256127404384d4804302444f5800511d1006e37685fd0c0217fc77f801b006e2304163401b823606ec0bf82e6802b4c942bc85770052008c02e80cf00ae15dc2b784250bfa158c3008579004a) (ReplayFast.packedGroup 6 0x324a061c2a71c7d01ee00f8f191d9a0e64734404f88fe010a00fc01f008601ec027890480f70adc79282b70576007c021847d1e59013e02782b91e49013e00f804308fe01ec0278e4f056e3cb203dc01f08fa010a00fc681003d013e15c82bb1c7d007e1a7804f00da01bc00f406b8096010a027c3490de61bd412c404b88fe3c92021c04b009e0994021404f8f46492c021404b8086003c1c4404783ce042a021c0d10086013c02386090a3201cc444869b01861a4c08a8af1050615bc6a24047825601ac03b404380f6011c0218383025603e434b804b167103e60258076808703441cf804280f7011c0268042808f034428c812b00e62224443889122ca204412384b7067a1a4c4f18d571aca01dc0238af1050635142ae827913063c0403a84e10642082c07c40478a3204ac03b84b700e6222441a87e310c201bc05880471a8a420403d90cc808f35944f1806f0aba00b413c80471abd045e2dd896701a901ee293807a822b1d2c09f8b8707ba10245b140d1877a013406840f1805e008c58f40d9a1f20c7a051d2ad0145022e1dd808a807f01bc921807924ae0edc93c40218d02126a007c00f0e8e00fa007c5690af6045c1a7812b00421d1c33986f502361cb400782ab0e561e3406c91b1099e0c8c1ea40d98ce61d1c08b800f05561cac36f91670dc2049c08d924b06a20d3c0958005022a0364078937b1d8e3df44268190801f045c3398127259a0d04925800f052a0f0416241278e8e19cc15682b71315046e3a3867326661b7c8b38425022e117415685732496003c1a78005055e1e8c18286570632403c2cb85b30101045e3a386730d89045606c88ae82231f8c48540f1844a42542cd40e780e64db204fc3c3005d0276354857c802701cc4498803112220444448849106a1f8c3d6808f27160f0c0178c011576256c0098460804b00940788d70804b027404f8dd701ce058c58580251b3a044490487470c05044604f8dd713be039a012c09f1bae039c01287e9112604542ee811113bd045604f8dd704da039a088c6510e4e1c94301402581ce027c6eb8025021f04743f640e781ce2eaa078c6951bbd039e34b8dde817b49fc05e8f8704da33da05ec10f000633fc05e85bb19e216dc679872d0b62044467e8f8700da33dc38c80cf1e9218c461f40bd822233f405e8cf919fe043c00189a102560d245f8811519e225a48b180d50d3e1a9c352888901e207a43f180e70d824804340867707860fac8218ccd19ee11943094115822204ac5f8834919fa33fc087800323860a0444488910d3e1f8c40886c10bce0c1434082070fda0eac9c2811d05521202088c08324fd043e0028394817b33ec93e869314b9019607b80bc808f011c0324009808e0022085c0471905040e02385a48203011c29e40ff808e1f4207ec0470b1503ee0238ea881f3011c7a240f7808e1d5207ac0470ea103a6023815481cf011c96440e3808e4942070d13d0df6451206fc44d10bd016633b805881bb10ac2cf40d388823dea064cb9b24122a8a062c0c51b4d031e58c92091b5103169048b1481831a6c61d40bb84da0172047c08f1bfa02042bd8d54811f02ec04780c51775023e0478df5018236b4063816324122c72063c08f0c6e37d2047c71d011e36b4060c0810ae23552040c0c11bfa031c0408df4818f03046fe83c10256310c2b9924b0ad2088c6d68caf1ba237dc21683570cd502062b48dd1078204ac62185732496471c6d68caf0dbe14248b38f7f084a094404040c1818a03045dd40c58d2e37ea060c12b1886031c58e92091b5a031406040c78e3a11d401480c0818b09b42ea40c19bea1a4c6fd408f9bfa023c34c8d7c811f149438e80c10256023a060c51902461a6c5dd87250162222475d88610fc620d436486d10182310c03d8617253103067718518817704ac621408f9b5a2c746218129210237f2046c6830b0e0ba487f408b86a60bfa044c11d001501d610485bf0bcd011e023869300ea2224062407582561fbc0634047808e01d41ee8a9080eb02ec037807510d6222c39240758176011c1fb806d0116023404486c70d9e01d444487ef078d022605d804707ee01b4044822b011e0234348869f018229cc1ee8046818302ec02383f70611022605d8047011e023437f8fe900ea29cc44486970d2a00143d6892713fa297c0b18ea111d9011e05d8089019201bc02380d3214e25f2023c0bb0112030427a8693008e2a42069c0bb0112011c53980c992220302044c0c1011222243f7812b01921fbc34980c68193398c4a4408982561bd400288890fde398c017874d10921eb4045808f0112257c7688941049a22ec0de8207081623cc34b80c79cc601da060c0c501822222062c0bb00de1c92060c7ef025603d205dc12b01d2031c05d80c1025623ca060c0c9018e02ec070890f1d421ebc3f280c101ba23dc7bd8573120502ee070812b0182034c062802f01761d1c33f87ad0ad2257c95d893e818b03041e080e10192031406f8573238e0d5c34d80030dbe2a849488a4a818b03240628ea081bf492c4bc40dda4960302064c0d3018e038c45b40c7818215cc070812b01ba034c064808b011e02240638941126222ec01780f70a16083449940c781be038406080dd019215a40638a050006269407388471d41037e06e80d30116023c46988cb01be)))) (q (q (ReplayFast.packedGroup 6 0x39c43598778820b157470b80391c0602b406a8d271b760bd44d18b2682070354693816b108504062d0825901930f2c06440f99c2e03ae1f58cba81b300e417d85610b4e16c42b1829f26d214d206ac3dd1c2d034670b8a5b0e5a168c1e680c98e9a022a031cd27097a349c3a783cd0b52018c27d81fb074a1ba41c98f068173159c02140ad82563142052c0b1013202e418585af0aba02b4269889502721b6c20d92ad06520292008c999001e342c0958bf301a20044040807311121f8c0648765024903264cc80c91a160344040807311121f8c0958bf300221754128811f06e903260958bf300222b640648d0a8023034400880291a09004600880d511121fbc3f1812b17e61a6c0448b688023338468586990d3a004468240d581a2342c069c073010103460688d0b01a63414037812b17e6343434d92dd16d222243f187ef0d323384044c3c30fda094404440d39a1602ec5b486971a11034656c812b17e6342c2b880c9a41202f2063c71d027500460088b68803f007c0ee40c5803e059a061c01f0441030600f8360814f007c45540a5803e26b2051c01f0809025e00f9170811f007c3e3408b803e1d02040c06d1222009a03cc2c30085009e013806c80c7007c4074027807e15bc27a84392542009c03c80430872023c4d185a107d613d465e8cb1193e16ec1dd806280f3157401fc9570872268c01f4063869e13d465e86fd12fe022c10d821f040e1614871866701b61ac465b402789ea018c03c89a3004e28cc04080390b6e11ec14040278ac6023c11889a309ea01e44ab843900c6009c2e283eb012d009e2d3803909ea15842d89369004e125446884ed192501e62b7855d09ea268c21c868d00f2043401c87231112212405191b9032e495a051c3eb1bb9023e4d1812504a213d421c80d900c5020627a8cb1163e3f0c001406b845a102a031c95709ea314c1f58be480730204031808f00720fac6334039a496023c040806b00da029434b80c10072029c035807311121f8c06183c30fda094408e8019019e028a061c0c10256029c05280391876058c60a40c18d260292053c08107ba2daa052c08107ba344a051c06b007201bc6f892dd21364de4444811d04a21fbc0058d788103268c01c407b885a010a01cc08f07ba01ec2b98039017a00e40408c6700722b6c0958bf5025201ec83f85691a010206925807b8072018c68a803902562fd456d9209017a344c03786950d26338c68886770aba19a42fb80a504a21352035ca811bf21a5c0268bb880c70f7404740398072018c0358bb30d3624446f4406380d6018c0028bb480c701ac00292b6807300e4040807b011e048c03180a3014e018c061808f0b76010450340a78186178c6e680630072020403d808f0246028e3be869f1f6d018e060812b00c6029c05140c18186020403d808f007204ac06080c5035e2e9c06a8207143503160618039010201ec0398891102222243f7808f02461a6c58a8dcb06b2426c9bc8f0103660bac1e340c181822cfa061c12b018601dc34986971876010459f40c38aba028a053c08100f6023c37e80390246135412886a90249028e040807b018e1a4c34b80a300820322051c081018a01ea040d24b007101ee953806b880e00e6488803906ba32a41f5808e8073244401c8df300720cb2031c9a7167d00e62bc857b008604ac2b983bf0ad200e40318c2b1842003c3378c3b187a10b42cb808080c7003c031806b0ad2372c65480d3162901ae2b9800f1b4d018e2b980630d3609945cd40638072023c2b483bf0af6010c2168729160e165c3378b16807315cc2b4812b00722c4c653800301a6372202bc67514a2423c22184d106aa11cc149404f8eb219e46c640478256314a00fc047003d012e188815c808f063c025401f8096021400f804f1e5a3c94379804300961bdc034857d02fa150474b804708ee3c82023c04b0e761bd439e87350dee014422c8411030a0ad4154818b014e3b7c0008ec9009208dc0828046809f010c23e8f24803f3c9400f814f009612440218f1501e6178c37a86f700d2137423b8f2110f2062c25b8ec900d6140a025c04b003e12c2025c04f1c8a010c02584771c85012e027804b12aa389a025c6f50dee114c0278e4500d2007c71d873500f6018c02b891f0d8611640688f81018638bc72484db003e38ec02582dd1c6e0b8c3ee81028097012c00f873d05c20dec18180e303c6156a031c04f1c421bd437b8453096e007c71d873b0e7a134c20d92ad0146018c717407b803e053a031c15d06220c3c71986151c6d013e021804f090a010c37a86f708a6042a027c043009e12140858042809f013c00f8f1901d61bdc02586f3029e018c2be85551d3a01ec0ec8ef880f70a9c79240638dee1bd4021804b0bda3b340318f370836247c0a092ad1cd23a0c77281b900f5018e02585ed1d9a178c00f8f1901d612dc03184db230601ae0808826809701ac71f806b009605fc713406b81f2171c2b3817f00d503e600f814f0d02012c39a873b0de61bdc07c8e270afa05ec2f840f980861cec39a86f30dee15f42f8817b08fe3a72025c01f0962010c07c811b00961cec39a86f30dee045208dc0f9003e12c439d87350de61bdc71f81158afa06342f8410b9e6211fc72140f982a6171a061c311018638ca068c01f01da03cc71d4097812e) (ReplayFast.packedGroup 6 0x6605f80948017025400580210085002e0398889106a1f8c4308123000e04ac1f082510032186448c800a80330f0c06e400b87fa4afa003c39d0a3201cc44487ef0fc6025404480190d26002c003839d0a3201cc44487e3012a182425588e3161a0f0c3f6809904a2047402a837d20f6181c06240198d26001c2d0872d073a14640398889012a00642ae82830062371200cc39d0d26002c0038519024602541e88d9f0d5a00441ee8de480171a4c1ce851900e622243f187ed0a3201cc444839d0fc60f0c08e801d00160254128801916610076005851900e6222441a80b900863f8c003839d0fde1f8c04a869301122c041ee86ad15c5002e28c8073111220d405c80431fc6001c2d0872d073a1f8c04a800b0062043c00e403187ba032405e401d8016001c349809507ba1ab428c812300e622241ce80070aea10941fe82510172010c4488811012a26e41d5834920f615bc6958d1d08ca118c03a80ff2265002e349851900e622243f1839d07860d6438088870c1a1d84287851900e622243f1839d0786094c12b825106e202e40218383012a2a3c83d80f71c361f2423288510c25001e1ce851900e622243f1888700720f0c003860d0135001e003801d0a3202542ae839d00e622243f183c304a200c41ee869300163422018c55d0d26379200ec51900e622243f1839d0fda047400388350172010c01c93470c1200746d183ab02d6004c0c8401d8a3201cc4448039012a20d405c8043268e0f7421c80bc80170e940594007830a002c28c80b9000e00cc304801d08b2048c02183ab02ca0a6c015c2a90721002e28c8007003a00ac018839d00e622243f78123012a0b8406a84250d260ff412883ab02ca0e4415082a901a1001e03880390172010c1ce851900e6223c3e7888902461824032842500a21a4c1fe8007006a11642ae848b073a095c05c80430a320254146836704a201cc44487ef0fc6002c3f680a1049e1b7c96740a1851a0e0c16582d51d4a041c0cb8b0d08ca117c59580fd0a620af400040078a32048c0398889073a0ff41288693106a02e40218039268e1fbc04a800b0142371458083dd032e001c05e40a18b56145c81e803680cb14640398889073a1f8c3b2809501d202c40d680950a320e0c091807311121f8c1ce80b900860eac075803900ca4c142964067a60a0e2a032c51901720eac04a80a9016202bc0398889106a010c9a3839d0fc6048c1c182e1014203b4154800100ce08f4077912320fa44848648427085e0c44083806481df1a4c0a240ed8756421486882c105220a340c580d521e645140d9823881d70bdc15082bb0002440c89e908521a244ac033823d04ae109c083831700c903a604a84d706920de206ac5ab0aae005a068c3ab0592440c89b807d030a062c129885f0a2e43cc01b80ef0376219486c40b98a32025405c8251017f0d241d583b881730e7428c906b00e502ce1a283cb0a5d025604a84f500e6222434993570d3602cc09583a5069e1d343f18077177e1fb41e189a3116a0924128857106ca010c2a4855d175a11e42dd9376816704ac1d2807311121f8c16d8077038a1fb204dc7010911025634d89e10d26103a02dc887107a4594444884925ea170c190850d0bb6473405f91588047135c95981208027158c009401b86f60492009c09b00b602e4095855d00e6224440888890fc6081c00d80390046094404f89f30025008e05c83ab0046062c1a480990a5d006e04d805b01a202540118099017204ac2ae8123003604941bd85a11849006e3fc889d02d60eac1c188df102e02cc14e8567095642bc8428ff521a21564229801b01da21a2068c38b0171016e05c80550046026c02d826b068a049405783fe80b702e41d3809502d6016c019836a80b702e404a8023006e1474117875f1e16016c7db4095812a008e095855d017201cc44487ad0136081c01185b1212200e406a80d101b216dc0178003163e04a40e040d99466314a06ac073111220d434d80d50b6e2ab45a582d11749035634d8073111220d43f1802f000612945524023840e026c05c855d004503464f28aa68047048c71a802f004622a407840c18ae2009a04dc09b0173159c013409b813602e2052c467014a35a205ccee3045200bc03988890fde1f8c11380b90d361a64068808919ca0f746c240b98452026c11380c08137081c2ae82271dc6026c03988931006222441a87ef0fc6048c2a08e3509be02e406a8c5314e234a484083fb023a03cc18981f701d21f142e584610786130412882ef1b1a002c5e540d5840e01cc4488811024638d42d889f3212200e205cc55d0452048c1038e350b621c7405c851b0ace369205cc073111220d401c93470171026e05e80d51836048c1ee8c290c36026a06ad277183503465e183dd16d9030668c83dd1c0902b6397817680c7034405680d51c2e018c07540ad815a15bc06840ad81a2035469380ad04622c9c6dd80c102260362060c0d101aa349c08180c081a3096470b80eb01aa349c1e580f901a2175c01c8e031c2e376c2dd83a71e5604046dd874d097e0e12080c0d51a4e0e9c0568e1705ea2c9c1138a3c81a303e46ed80ad01aa349c0688b2702021ab43058dba82030bec06a8d270e5a0402081c3cb04b103e607c810301aa349c2b38043015a1d7c08280d1164e15746dd82750512)) (q (ReplayFast.packedGroup 6 0x19dc09183ab0032001c004923d20aa006c79d835b06ea010c51b838304c6071c00e852510be09cc0b281bb215e00f487981f5125e1f4c03f812c807b06e435b84008077002400b403182460eac842401b8012008403988890fc6094408e8375002f001c21d400980b2002a003c0090032049413682510256001a004c017001615bc00c80330ae20024136825f04a201cc44487e300860b840958003013e00c400d819300760f0c55a403b825601cc44487e3013e224c40187ad0786007400180190256251c5fc8c3307f63a7c072831307b613dc0714031801600cc03988890fc61eb400c801d0256000c08e88fb06ea12ac5fc8ab5019a00e200dc00904d6097c005801710be00cc28b81bb102d005e005856f00660eac004826d04a201cc44487e30032007409580030126024446c894b06ea032c5274009801616ac81e805f003600c400482a10546005a018c00b00660eac2b880430a76061409040098016006c2b780090d8a002c28b8033051a217c154803101520caa00dc00b00660eac1a4852d057d005e00580330ae2010c1d5812c8013002c2b88017089a013401e853b006605e421e842500321ce400d872f00e6223c3e7812300860d242e083ab006201c40c5817d091601a401590f309ba002489b402b801600ac01940318756006400e82bf051a051c01b401782f2002c0198571008616ac00b83ab02420aa40c2817d00c1005e0058033024615c402185ab0756017c070818502fa14fc00b802d851a160a00cc03f0d2e00ec018802d010201cc44487ef0fc60074095800300322fe40448b6e803300ec00183dd179600b400e803b003200c201fc03b000600742288d2480770b34018c03b0062173400585150e5a00b42d6812b007e15741a480ab0146072c630811900a606842ef80db05be0e841288006807f2e5401dc031001640c40634031805a1c740148039001600b400e80030aba2744018869507ba3492018c08100e6010c00180311add00b62b8800a804f15ac040401d934600b401c8021003a01cc44487e3122200d41b283a5069e1d34013800b116a157423c81bf115e39bc3bc920501ae0e4201ac12b04a20f0c921402d804e00841d2801d005a4acc488857f0016000c2b880430aba04342eb85f8805b00d400e8003122200b45534035804e00840398889109200740058003005a24445de8f8b086100b64888021074a0d3c2bf80270016000c2ae810d0bae44d41789052804f15bc005401d803a0086019800a803b0f2c1a283a5003a0944181852f260a111a00ec113009a01cc44487e3001615740958003013e0f0c6178117008d002e024804d0092002c00e802700e622243f187ef011200840138073111220d43f183ab0092002c01f802d0a521b4402d836e805b013c0248027007600fc0108035023a00b41d580850322000c02e81530a4e159c09184c1059e35ba02ec07311121f8c1d5812b013e016e1a48251077101461ee8010809f000c4e8402d804e00fc2b3803b00e6224440882070982000c6c6802d1afd00fe021803b004e01cc0018021003a00fc1288891009238044e8834913460e848278067010d00fe03988890fc60f0c005403b803a009c01d804907561e94051403b803a009c01083ab0aee010c024806b0006144c01d803f085210646c6403f9e46028a013c06d134600760138021003a04ac00180d8803b01bc005800307a20072013c00300de0084024800b0256036496e88890fc600fc48580268043012402680031b7a295c01080490796044c42c801326a900860248021009202ec0018cf70006012405d83dd1b790126037805100e622243f1800b0eca01247b8804900ba033c027871d013a0124067805b084a253401c85a100e6222441a85290a0e0e6c21f844f011e1fe446e405b80b64a245d2405b8092244402ac3dd017901461cf8048809f0014024c04900064a844d183dd131d01260958132806b4204005c035009204ac0018035009e10e40054035809a04ac4888034809f04ac03b92d70006013402340498256490a01ac0770d2e2cdc1ee8b4a806715c40404031910e4594444884900b6170c8ac868525e900b67808d6e804f000c203801d87ba2b7a00cc02700e622243f787e30256000c0448c5300170f745fc400780de000c60c9379009d000e34c801d0006001c04a801907a615740168031001633bc6708ce925ba221c8b280330b8233942dd86a119d500ce3968ceb0072170c3504031815a02da00cc35d000e000c04a801d00621ab4095803906ba01cc4448849000615740038019183e304c2a68ab280630494128812319de4de45f783cf027900761ee800b000e000c2ae8525073a0d6400c81b113f635d4016870101ce36448ec88870bea2064024876104a6143c08480f50f1e04ba00cc00706ba04944c980728017048c28c40038a3204ac00180731112094434987e3078601da001c00b00e6222441a80190086000c01c9347017a001c34c83dd1ad9000e38e8095000e04941e980c3003a000c00c80430c12114c091834907560c0c0188693227a19b42be909109f2174c05240318016007405e800700320f7403c401d8e3a182404a81230032001c229812507a6030c0538043085a01cc44488351fc60e0c1a483ab227a44c435a857d227e05ac00984e1062a03cc85480fb21dd) (q (ReplayFast.packedGroup 5 0x15a4000401786ae1c2c03d85f50bc10056925800080271c143838024801f15ec000400d808a0002005c5730001002633f8000800f020c0004005801e0006015800d001200040038001009a00c2000c00d009a012c1b680050762000402b803b002a002c34b8027006e00b4088889f002600cc7e98fa920e9004e00992ab0b62369401a401580760ec402580050082009c01182f5005900060058697002a00040b1801f07ba0082000c0150256000400b80510039005e00b80550035005e305801707ba006200ac95700161a5c01e8015004e00047608029006e05ca025c12b0001012603d866a8087120c021404788ca010a01cc5a30071004e28d80388003002c34b86930026013400040418d2e002a01fc579000a003201ec041001b0034005402b80160134006c6930001002e006800b07ba00aa000c00100c500ee0009264806f00041da40358002148a019c0010c0500c600083a8805b0004555402b800234c2013c0011745008e0008bc0804300045ba401f80022f5200ec0011bcd006e0008dc680330004572401780022cca00ac001175d004e0008b48801b000470f400b8002002c70f83eb080e3312005c00112220962004c059000f00046c940038caa010a000c00b0032002409286a9001600640048125006616ac003801d02560eac00087a500060afc00b82c48007002c00c8009024a0034226843d0002004c01983ab0b560a3481e88fb02d9000600580190012049401983ab00fa06140be80010db200b406a400182fa002c00c8009024a00cc1d5807d030a145c2b780011146157c2ae8007256601c4009857101a6223c3e781230086000c212848b069a00ac3df80308003004c0008019003a000c46c89b3041a2932009c18b0016006400481250b56001c01983ab003a04ac3d2801500260afc00bc6bb07aa022a009c01500160064004812500660eac3d285ab002615c4003800d089a4a7421e8043003a04ac001828d051e0a8c81e88fb0ade037c01b81bb13b60a1c31585f907aa0b6400f808d0a421d0c5e5401580160064004812500660eac003800d089a4a7409180150c860dfc30a8c34801b00640048125001616ac01983ab0ae2010c00380228003002c01983ab0012437400580190066048c8798571008600540038a7725660aa415d903f21d6012c0004009800e006400e800b0256002400682b3056a1e94119400d80120034091812b000e006400e800b016a08ca006c02700150026005800901820024003807311121f8c01a400984a2002c01081230012006c01d9167001a14dc9bc80168077002400382c700161114010825100e622243f1803b06de) (ReplayFast.packedGroup 4 0x118015000a007400f801b0032004c007803f000200440038003006600b400b8026800700340014007825600bc01580290b76011c03d8a52800304ac01880011319000e0048034800300c400d803f00021a6c1f1800716ad0006007801d006201ec00d80090032002c00f8035004a000c1798031001e007403d801b0032002401a86930d36000436e8021175a328404b835715422c3201ac0210b0100c600e801f00360064009800f007e002c0188c9f196e32c402385bb006e294a018c3e300350076005801b07ba00c200dc041001e00f400d801d000600840048001006a002c6d18ca500f60d5c34d8f2f176229bc04b8aa11621007600c8ddc8037002c00d8cbd0d26331a00dc00f0036010401f800f20fe04a41ab803d008e1c2400480010dba01245949145003a00e401d92a0803b00740218a52808304ac4c68c52807b007c70886931c3500762d9801c806f00dc006c07b001900068e38000807729ac000400d801a283a01bc00d060900d638880008067003468d4011801a0042018c00d017900b60068d18805700345fd4029801a2fe2013c00d18d1008e1e0800080431d1c000401f8446000200ec00d0002492c18c401b9b7a000433f82231b82011c00191448033)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35663 : (runProg 6 (evenMask 217) (s35663,get4 s35663 0) p35663).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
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
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h28 h29 h30 h31 h40 h46 h54 h64 h76 h84 h93 h99 h104 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s35663 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3616,(R Z6863 u99 99),(R u1 Z3 1)⟩,⟨(R u71 Z746 71),Z4555,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1649,(R Z5351 u127 127),Z1649,Z1649⟩,⟨(R u121 Z2542 121),(R Z5839 u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u76 Z185 76),Z3839,(R (R Z7130 u28 28) u99 99),(R u76 Z185 76)⟩,⟨Z928,Z4704,Z928,Z928⟩,⟨Z1828,Z5455,Z1828,Z1828⟩,⟨(R u120 (R u84 Z2711 84) 120),(R Z6132 u28 28),(R u120 (R u84 Z2711 84) 120),(R u120 (R u84 Z2711 84) 120)⟩⟩,⟨⟨(R Z386 u104 104),Z4212,(R (R Z7524 u28 28) u99 99),(R Z386 u104 104)⟩,⟨Z1119,(R Z5017 u117 117),Z1119,Z1119⟩,⟨(R (R u40 Z2053 40) u56 56),Z5617,(R (R u40 Z2053 40) u56 56),(R (R u40 Z2053 40) u56 56)⟩,⟨(R u57 Z3021 57),Z6444,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z584 76),Z4350,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1340,Z5253,Z1340,Z1340⟩,⟨Z2310,(R Z5734 u117 117),Z2310,Z2310⟩,⟨Z3380,Z6750,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3665,(R Z6891 u28 28),(R u65 Z23 65)⟩,⟨(R u76 Z791 76),Z4594,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1703 65),Z5374,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2607 u118 118),Z5954,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨Z270,Z3883,(R Z7217 u28 28),Z270⟩,⟨(R u84 Z1002 84),Z4928,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1894,(R Z5477 u117 117),Z1894,Z1894⟩,⟨Z2836,Z6212,Z2836,Z2836⟩⟩,⟨⟨Z447,Z4246,(R Z7633 u28 28),Z447⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z5041 u127 127),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R u121 Z2126 121),(R Z5637 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6538 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z629,Z4429,Z629,Z629⟩,⟨(R u76 Z1423 76),(R Z5273 u117 117),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u126 Z2382 126),Z5759,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3430,(R Z6772 u99 99),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3719,Z6938,(R u1 Z39 1)⟩,⟨(R u65 Z840 65),Z4644,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1746,Z5395,Z1746,Z1746⟩,⟨Z2652,(R Z5992 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z318 71),Z4064,Z7301,(R u71 Z318 71)⟩,⟨(R u84 Z1018 84),Z4955,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u54 (R u40 Z1936 40) 54),Z5501,(R u54 (R u40 Z1936 40) 54),(R u54 (R u40 Z1936 40) 54)⟩,⟨(R u120 (R (R Z2927 u104 104) u118 118) 120),Z6296,(R u120 (R (R Z2927 u104 104) u118 118) 120),(R u120 (R (R Z2927 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u76 Z478 76),Z4283,(R (R Z7748 u28 28) u99 99),(R u76 Z478 76)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5201,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨Z2189,Z5666,Z2189,Z2189⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z6652 u99 99),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4462,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5296,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2412,(R Z5782 u127 127),Z2412,Z2412⟩,⟨Z3489,Z6795,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z88,Z3776,Z7056,Z88⟩,⟨(R u84 Z892 84),(R Z4672 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1768,Z5432,Z1768,Z1768⟩,⟨(R u120 Z2693 120),Z6052,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4107 u117 117),(R Z7413 u28 28),(R u7 Z335 7)⟩,⟨Z1076,Z4986,Z1076,Z1076⟩,⟨(R u40 (R u7 Z1987 7) 40),Z5599,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u121 Z2956 121),(R Z6364 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z519,Z4318,Z519,Z519⟩,⟨(R u121 Z1265 121),(R Z5221 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2274 108),(R Z5701 u127 127),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3327,Z6723,Z3327,Z3327⟩⟩,⟨⟨Z704,Z4495,Z704,Z704⟩,⟨(R u31 Z1559 31),Z5319,(R u31 Z1559 31),(R u31 Z1559 31)⟩,⟨(R Z2453 u127 127),Z5809,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3563,Z6826,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3633,Z6871,(R u1 Z7 1)⟩,⟨Z762,Z4567,Z762,Z762⟩,⟨(R Z1655 u95 95),Z5358,(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨Z2560,(R (R Z5849 u117 117) u127 127),Z2560,Z2560⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3859,Z7149,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z942 u20 20),(R Z4714 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u40 Z1837 40),(R Z5460 u117 117),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u54 Z2725 54),Z6168,(R u54 Z2725 54),(R u54 Z2725 54)⟩⟩,⟨⟨(R u1 Z396 1),Z4220,(R Z7571 u99 99),(R u1 Z396 1)⟩,⟨(R Z1127 u118 118),Z5023,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u57 Z2086 57),(R Z5621 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3032 57),Z6464,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4356 u117 117),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1365 u28 28),Z5258,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5739 u117 117),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3386,(R Z6754 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3690,Z6899,(R u65 Z27 65)⟩,⟨(R u76 Z797 76),Z4603,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1723,(R Z5381 u127 127),Z1723,Z1723⟩,⟨(R Z2612 u118 118),Z5964,(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨Z289,Z3923,(R Z7249 u28 28),Z289⟩,⟨(R u84 Z1006 84),(R Z4933 u117 117),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1899,Z5482,Z1899,Z1899⟩,⟨(R Z2848 u56 56),Z6236,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z459,(R Z4252 u127 127),(R Z7649 u28 28),Z459⟩,⟨(R u71 Z1167 71),(R Z5046 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5642 u127 127),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u108 Z3117 108),(R Z6548 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z647,Z4442,Z647,Z647⟩,⟨Z1427,Z5279,Z1427,Z1427⟩,⟨(R u126 Z2390 126),(R Z5764 u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3446,Z6779,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3735,(R Z6972 u28 28),(R u1 Z43 1)⟩,⟨(R u65 Z849 65),Z4650,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1754,Z5401,Z1754,Z1754⟩,⟨(R Z2662 u99 99),Z6006,(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨(R u71 Z322 71),Z4082,(R Z7333 u28 28),(R u71 Z322 71)⟩,⟨(R u84 Z1022 84),Z4960,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1959,(R Z5508 u127 127),Z1959,Z1959⟩,⟨(R u57 Z2940 57),(R Z6310 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z482 76),Z4291,(R Z7757 u28 28),(R u76 Z482 76)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5206,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R Z2210 u44 44),(R Z5671 u127 127),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 Z3303 126),Z6704,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z683,(R Z4467 u127 127),Z683,Z683⟩,⟨(R u126 Z1539 126),Z5301,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2425,Z5789,Z2425,Z2425⟩,⟨Z3500,(R Z6808 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3799,Z7062,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z901 84),(R Z4678 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1782,Z5436,Z1782,Z1782⟩,⟨(R u120 Z2697 120),(R Z6074 u99 99),(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u7 Z339 7),Z4116,(R Z7427 u99 99),(R u7 Z339 7)⟩,⟨Z1082,Z4991,Z1082,Z1082⟩,⟨(R u7 Z1995 7),Z5603,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2960 121),Z6380,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z525 76),Z4324,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u121 Z1277 121),Z5238,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z5713 u117 117),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3341,Z6731,Z3341,Z3341⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z4506,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨(R u31 (R u29 Z1564 29) 31),(R Z5323 u117 117),(R u31 (R u29 Z1564 29) 31),(R u31 (R u29 Z1564 29) 31)⟩,⟨(R u108 Z2481 108),Z5817,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3570,Z6836,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3645,Z6882,(R u1 Z15 1)⟩,⟨(R Z779 u12 12),Z4582,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1659,Z5363,Z1659,Z1659⟩,⟨(R u54 Z2572 54),(R Z5856 u127 127),(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3863,Z7173,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z952 84),(R (R Z4719 u117 117) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u108 Z1864 108),Z5466,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2745 u61 61),Z6184,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u65 Z421 65),Z4228,(R (R Z7590 u28 28) u99 99),(R u65 Z421 65)⟩,⟨(R u7 Z1135 7),(R Z5028 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2099 57),Z5626,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3047 121),Z6488,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4367 u127 127),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1388 u95 95),Z5262,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2339,(R Z5746 u127 127),Z2339,Z2339⟩,⟨Z3413,Z6761,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3696,Z6919,(R u65 Z31 65)⟩,⟨(R u76 Z803 76),Z4615,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1729,Z5385,Z1729,Z1729⟩,⟨Z2619,Z5976,Z2619,Z2619⟩⟩,⟨⟨Z293,Z3947,(R Z7265 u99 99),Z293⟩,⟨(R u84 Z1010 84),Z4939,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1921 u117 117),Z5488,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u120 Z2858 120),Z6252,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R Z464 u12 12),Z4263,(R Z7689 u28 28),(R Z464 u12 12)⟩,⟨Z1184,(R (R Z5053 u117 117) u127 127),Z1184,Z1184⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5648 u117 117),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3198 126),(R Z6602 u99 99),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z652,Z4447,Z652,Z652⟩,⟨(R u84 Z1431 84),(R Z5284 u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2401,(R Z5770 u117 117),Z2401,Z2401⟩,⟨Z3456,(R Z6783 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3750,(R (R Z6994 u28 28) u99 99),(R u65 Z65 65)⟩,⟨Z864,Z4655,Z864,Z864⟩,⟨Z1758,Z5406,Z1758,Z1758⟩,⟨Z2666,Z6024,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z327 71),Z4088,(R Z7360 u28 28),(R u71 Z327 71)⟩,⟨(R u29 Z1041 29),(R Z4965 u127 127),(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨(R (R Z1973 u104 104) u118 118),Z5590,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u57 Z2947 57),Z6328,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z491,(R Z4297 u117 117),(R Z7800 u99 99),Z491⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5211,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u108 Z2216 108),(R Z5679 u127 127),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3317,Z6714,Z3317,Z3317⟩⟩,⟨⟨Z692,Z4478,Z692,Z692⟩,⟨(R u126 Z1545 126),(R Z5308 u117 117),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2431,(R Z5795 u127 127),Z2431,Z2431⟩,⟨Z3519,Z6815,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z141,Z3821,(R Z7075 u99 99),Z141⟩,⟨(R u84 Z905 84),(R Z4689 u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1790,Z5441,Z1790,Z1790⟩,⟨(R u84 Z2702 84),Z6100,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z4190,(R (R Z7446 u28 28) u99 99),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u54 Z1092 54),(R Z4998 u117 117),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u71 Z2019 71),Z5608,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2964 121),Z6408,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u76 Z573 76),Z4331,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5242,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5720,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3355,Z6737,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z720 7),Z4524,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u31 Z1571 31),Z5342,(R u31 Z1571 31),(R u31 Z1571 31)⟩,⟨(R Z2504 u104 104),(R Z5824 u117 117),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3593,(R Z6842 u28 28),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3656,Z6887,(R u65 Z19 65)⟩,⟨(R u76 Z785 76),(R Z4587 u127 127),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u1 Z1675 1),Z5367,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2584 u58 58),(R Z5864 u117 117),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨Z247,Z3875,(R Z7192 u28 28),Z247⟩,⟨(R u84 Z998 84),Z4922,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1879,(R Z5472 u127 127),Z1879,Z1879⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z6196 u28 28),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u65 Z431 65),Z4235,(R Z7596 u28 28),(R u65 Z431 65)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R Z5032 u117 117),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R u121 Z2119 121),Z5632,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3060 121),(R Z6506 u99 99),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u29 Z615 29),Z4424,(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R Z1392 u95 95),(R Z5267 u127 127),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2346,Z5753,Z2346,Z2346⟩,⟨Z3424,Z6766,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z35,Z3713,(R Z6925 u99 99),Z35⟩,⟨(R u1 Z817 1),Z4623,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1740,Z5390,Z1740,Z1740⟩,⟨Z2634,Z5984,Z2634,Z2634⟩⟩,⟨⟨Z297,Z4056,Z7295,Z297⟩,⟨(R u84 Z1014 84),Z4950,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u40 Z1925 40),(R Z5495 u117 117),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u120 Z2913 120),Z6272,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨Z472,Z4274,(R Z7715 u99 99),Z472⟩,⟨(R (R Z1207 u20 20) u56 56),Z5196,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u108 Z2175 108),Z5657,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u126 Z3203 126),(R Z6632 u99 99),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z663,(R Z4453 u117 117),Z663,Z663⟩,⟨(R u84 Z1435 84),Z5290,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2405,(R Z5775 u117 117),Z2405,Z2405⟩,⟨Z3471,Z6790,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,Z7037,(R u65 Z69 65)⟩,⟨(R Z885 u20 20),Z4667,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1762,(R Z5413 u117 117),Z1762,Z1762⟩,⟨Z2680,Z6036,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z331 71),Z4100,(R Z7380 u99 99),(R u71 Z331 71)⟩,⟨(R Z1072 u117 117),Z4982,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1977,(R Z5594 u117 117),Z1977,Z1977⟩,⟨(R u121 Z2952 121),Z6352,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z514 u12 12),Z4307,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u57 (R u29 Z1242 29) 57),Z5216,(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨(R u108 Z2270 108),(R Z5694 u117 117),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3322,Z6718,Z3322,Z3322⟩⟩,⟨⟨Z700,Z4489,Z700,Z700⟩,⟨(R u31 (R u29 Z1555 29) 31),Z5315,(R u31 (R u29 Z1555 29) 31),(R u31 (R u29 Z1555 29) 31)⟩,⟨Z2449,(R Z5803 u117 117),Z2449,Z2449⟩,⟨Z3547,(R Z6819 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3830,(R Z7100 u99 99),(R (R Z165 u12 12) u20 20)⟩,⟨Z909,(R Z4695 u117 117),Z909,Z909⟩,⟨Z1821,(R Z5450 u117 117),Z1821,Z1821⟩,⟨(R u84 Z2707 84),Z6120,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u71 Z363 71),Z4196,(R Z7472 u99 99),(R u71 Z363 71)⟩,⟨Z1108,Z5010,Z1108,Z1108⟩,⟨(R u40 Z2041 40),Z5612,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6422 u99 99),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 Z578 76),Z4343,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1336,Z5247,Z1336,Z1336⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5726,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3373,Z6742,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z733 71),Z4548,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u31 Z1614 31),Z5346,(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R u57 Z2521 57),(R Z5833 u117 117),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3609,(R Z6856 u99 99),Z3609,Z3609⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3619,(R Z6866 u99 99),(R u1 Z4 1)⟩,⟨(R u71 Z749 71),Z4556,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1652,Z5355,Z1652,Z1652⟩,⟨(R u121 Z2547 121),Z5841,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u84 Z186 84),Z3840,(R Z7134 u28 28),(R u84 Z186 84)⟩,⟨(R Z938 u20 20),(R Z4706 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u40 Z1830 40),Z5456,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u84 Z2712 84),(R Z6142 u99 99),(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨Z387,Z4215,(R Z7529 u28 28),Z387⟩,⟨(R Z1124 u118 118),Z5019,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R u40 Z2054 40) u56 56),Z5618,(R (R u40 Z2054 40) u56 56),(R (R u40 Z2054 40) u56 56)⟩,⟨(R u57 Z3022 57),Z6448,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z4352,(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1341,(R Z5254 u117 117),Z1341,Z1341⟩,⟨(R (R Z2316 u46 46) u61 61),Z5736,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3382,Z6751,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3668,(R Z6894 u99 99),(R u65 Z24 65)⟩,⟨Z794,Z4595,Z794,Z794⟩,⟨(R u65 Z1704 65),Z5375,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2608 u118 118),Z5956,(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨Z271,Z3885,(R Z7220 u99 99),Z271⟩,⟨(R u84 Z1003 84),Z4929,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1895,Z5479,Z1895,Z1895⟩,⟨Z2837,Z6224,Z2837,Z2837⟩⟩,⟨⟨Z450,Z4247,(R Z7644 u28 28),Z450⟩,⟨(R u71 Z1158 71),Z5042,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2128 121),Z5638,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6540 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z632,Z4430,Z632,Z632⟩,⟨Z1424,Z5275,Z1424,Z1424⟩,⟨(R u126 Z2384 126),(R Z5760 u127 127),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3441,Z6773,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3721,(R Z6939 u99 99),(R u1 Z40 1)⟩,⟨(R u65 Z843 65),(R Z4646 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1750,(R Z5396 u127 127),Z1750,Z1750⟩,⟨Z2657,Z5998,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z319 71),Z4071,(R Z7310 u28 28),(R u71 Z319 71)⟩,⟨(R u84 Z1019 84),Z4956,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u40 Z1937 40),(R Z5502 u127 127),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),Z6300,(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u76 Z479 76),Z4284,(R (R Z7751 u28 28) u99 99),(R u76 Z479 76)⟩,⟨(R u120 Z1217 120),Z5202,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2204,Z5667,Z2204,Z2204⟩,⟨(R u31 Z3231 31),Z6664,(R u31 Z3231 31),(R u31 Z3231 31)⟩⟩,⟨⟨Z679,Z4463,Z679,Z679⟩,⟨(R u31 (R u29 Z1458 29) 31),(R Z5297 u127 127),(R u31 (R u29 Z1458 29) 31),(R u31 (R u29 Z1458 29) 31)⟩,⟨Z2413,(R Z5784 u117 117),Z2413,Z2413⟩,⟨Z3491,(R Z6796 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3784,(R Z7058 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z894 84),Z4673,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1770,Z5433,Z1770,Z1770⟩,⟨Z2694,Z6056,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z336 7),(R Z4108 u117 117),(R Z7416 u99 99),(R u7 Z336 7)⟩,⟨Z1077,(R Z4987 u117 117),Z1077,Z1077⟩,⟨(R u7 Z1990 7),Z5600,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2957 121),Z6372,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z520 76),Z4319,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u121 Z1270 121),Z5235,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z5703 u117 117),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3328,(R Z6724 u99 99),Z3328,Z3328⟩⟩,⟨⟨Z705,(R Z4497 u117 117),Z705,Z705⟩,⟨(R u31 Z1560 31),Z5320,(R u31 Z1560 31),(R u31 Z1560 31)⟩,⟨Z2454,(R Z5810 u127 127),Z2454,Z2454⟩,⟨Z3564,(R Z6829 u28 28),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3635,Z6872,(R u1 Z12 1)⟩,⟨Z773,Z4570,Z773,Z773⟩,⟨(R Z1656 u95 95),(R Z5359 u117 117),(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨(R u54 Z2561 54),(R Z5852 u127 127),(R u54 Z2561 54),(R u54 Z2561 54)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3860,(R Z7152 u99 99),(R u7 (R u1 Z205 1) 7)⟩,⟨Z943,(R Z4715 u117 117),Z943,Z943⟩,⟨(R Z1842 u44 44),(R Z5463 u127 127),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u54 Z2726 54),Z6172,(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨(R u1 Z398 1),Z4224,Z7577,(R u1 Z398 1)⟩,⟨(R Z1128 u118 118),Z5024,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u57 Z2089 57),Z5623,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3033 57),(R Z6468 u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z4362,(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1375,Z5259,Z1375,Z1375⟩,⟨Z2325,Z5741,Z2325,Z2325⟩,⟨Z3388,Z6756,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3691,Z6900,(R u65 Z28 65)⟩,⟨Z799,Z4604,Z799,Z799⟩,⟨Z1724,Z5382,Z1724,Z1724⟩,⟨Z2613,Z5968,Z2613,Z2613⟩⟩,⟨⟨Z290,Z3927,(R (R Z7250 u28 28) u99 99),Z290⟩,⟨(R u84 Z1007 84),Z4935,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1902,Z5483,Z1902,Z1902⟩,⟨(R Z2849 u56 56),Z6240,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z460,Z4253,(R Z7650 u28 28),Z460⟩,⟨(R u71 Z1171 71),(R Z5047 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5643 u117 117),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3119,(R Z6560 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R Z649 u93 93),Z4443,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5280,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u126 Z2391 126),Z5766,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3451,Z6780,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3737,(R Z6975 u99 99),(R u1 Z44 1)⟩,⟨(R u65 Z854 65),Z4651,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1755,(R Z5402 u127 127),Z1755,Z1755⟩,⟨(R Z2663 u99 99),Z6008,(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨(R u71 Z324 71),Z4083,(R Z7346 u99 99),(R u71 Z324 71)⟩,⟨Z1023,Z4961,Z1023,Z1023⟩,⟨Z1968,Z5587,Z1968,Z1968⟩,⟨(R u57 Z2941 57),(R Z6312 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z484,Z4292,(R Z7766 u28 28),Z484⟩,⟨(R u120 Z1223 120),(R Z5207 u127 127),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2212 u44 44),Z5674,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6708,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z684,(R Z4468 u127 127),Z684,Z684⟩,⟨(R u126 Z1541 126),(R Z5302 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2427,Z5790,Z2427,Z2427⟩,⟨Z3501,Z6810,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3805,Z7070,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z902 84),(R Z4680 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1787,Z5437,Z1787,Z1787⟩,⟨(R u120 Z2698 120),(R Z6076 u99 99),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4118 u127 127),(R Z7434 u28 28),(R u7 Z340 7)⟩,⟨(R u54 Z1083 54),Z4992,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u7 Z1996 7),(R Z5604 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2961 121),Z6392,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z529 76),Z4328,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1282 u93 93),Z5239,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 Z2279 108),Z5715,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3351,Z6732,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z714 7),Z4508,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u31 (R u29 Z1566 29) 31),(R Z5326 u127 127),(R u31 (R u29 Z1566 29) 31),(R u31 (R u29 Z1566 29) 31)⟩,⟨(R u108 Z2486 108),(R Z5819 u117 117),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3579,Z6838,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3647,Z6884,(R u1 Z16 1)⟩,⟨(R Z780 u12 12),Z4583,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u1 Z1663 1),Z5364,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u54 Z2573 54),(R Z5858 u117 117),(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3864,(R Z7178 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z958,(R (R Z4720 u117 117) u127 127),Z958,Z958⟩,⟨(R (R Z1867 u99 99) u104 104),Z5467,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6188,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4230,(R Z7591 u28 28),(R u65 Z424 65)⟩,⟨(R u31 (R u7 Z1137 7) 31),Z5029,(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R u57 Z2100 57),(R Z5628 u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3048 121),Z6492,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z599,(R Z4368 u127 127),Z599,Z599⟩,⟨(R Z1389 u95 95),Z5263,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2342,(R Z5748 u117 117),Z2342,Z2342⟩,⟨Z3415,Z6762,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3707,Z6920,(R u65 Z32 65)⟩,⟨Z808,Z4616,Z808,Z808⟩,⟨Z1734,(R Z5386 u117 117),Z1734,Z1734⟩,⟨Z2620,Z5978,Z2620,Z2620⟩⟩,⟨⟨Z294,Z3955,(R Z7275 u99 99),Z294⟩,⟨(R u84 Z1011 84),Z4941,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R Z1922 u117 117),(R Z5490 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6256 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u76 Z467 76),Z4266,(R (R Z7690 u28 28) u99 99),(R u76 Z467 76)⟩,⟨(R Z1203 u20 20),(R Z5056 u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 Z2164 108),(R (R Z5649 u117 117) u127 127),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 Z3199 126),Z6620,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z653,Z4448,Z653,Z653⟩,⟨(R u76 Z1432 76),Z5285,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2402,Z5772,Z2402,Z2402⟩,⟨Z3458,Z6785,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3754,(R Z6998 u28 28),(R u65 Z66 65)⟩,⟨Z873,(R Z4658 u117 117),Z873,Z873⟩,⟨Z1759,(R Z5407 u127 127),Z1759,Z1759⟩,⟨Z2668,Z6028,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z328 71),Z4091,(R Z7361 u28 28),(R u71 Z328 71)⟩,⟨Z1046,Z4979,Z1046,Z1046⟩,⟨(R (R Z1974 u104 104) u118 118),Z5591,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6340,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z493,(R Z4299 u117 117),(R Z7801 u99 99),Z493⟩,⟨(R u120 Z1228 120),Z5212,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u108 Z2221 108),Z5685,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3318,Z6715,Z3318,Z3318⟩⟩,⟨⟨Z695,Z4480,Z695,Z695⟩,⟨(R u126 Z1546 126),(R (R Z5309 u117 117) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2438,Z5796,Z2438,Z2438⟩,⟨Z3521,Z6816,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3823,Z7076,(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z906 84),(R Z4691 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1791,(R Z5442 u127 127),Z1791,Z1791⟩,⟨(R u120 Z2703 120),Z6104,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z4191,(R Z7451 u28 28),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u54 Z1095 54),Z5000,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u71 Z2023 71),Z5609,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6410 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z575 76),Z4334,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5243 u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z5721 u117 117),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3357,(R Z6738 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z4535,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R u31 Z1572 31),Z5343,(R u31 Z1572 31),(R u31 Z1572 31)⟩,⟨Z2507,Z5826,Z2507,Z2507⟩,⟨Z3594,(R Z6845 u28 28),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3658,Z6888,(R u65 Z20 65)⟩,⟨Z787,Z4590,Z787,Z787⟩,⟨(R u65 Z1692 65),(R Z5369 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2589,(R (R Z5865 u117 117) u127 127),Z2589,Z2589⟩⟩,⟨⟨Z267,Z3880,(R Z7195 u99 99),Z267⟩,⟨(R u84 Z999 84),Z4924,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1885,Z5473,Z1885,Z1885⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6204,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z436,Z4236,(R Z7612 u99 99),Z436⟩,⟨(R u7 Z1145 7),Z5034,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2121 121),Z5633,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z3069 u127 127),(R Z6508 u99 99),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u29 Z618 29),Z4425,(R u29 Z618 29),(R u29 Z618 29)⟩,⟨(R Z1393 u95 95),Z5269,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2347,Z5754,Z2347,Z2347⟩,⟨Z3425,Z6767,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3715,Z6926,(R u1 Z36 1)⟩,⟨(R u1 Z823 1),Z4624,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1741,Z5391,Z1741,Z1741⟩,⟨Z2635,Z5986,Z2635,Z2635⟩⟩,⟨⟨Z298,Z4059,(R Z7297 u28 28),Z298⟩,⟨(R u84 Z1015 84),(R Z4951 u127 127),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u40 Z1928 40),Z5497,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u120 Z2922 120),Z6284,(R u120 Z2922 120),(R u120 Z2922 120)⟩⟩,⟨⟨Z473,Z4275,(R (R Z7741 u28 28) u99 99),Z473⟩,⟨(R u84 Z1209 84),Z5197,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u108 Z2177 108),(R Z5659 u117 117),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 Z3205 126),(R Z6644 u99 99),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4454 u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z5291 u127 127),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2407,Z5777,Z2407,Z2407⟩,⟨Z3472,Z6791,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,(R Z7046 u99 99),(R u65 Z70 65)⟩,⟨(R Z887 u20 20),Z4668,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1763,(R (R Z5414 u117 117) u127 127),Z1763,Z1763⟩,⟨(R (R Z2689 u20 20) u56 56),Z6040,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z332 71),Z4102,(R Z7381 u99 99),(R u71 Z332 71)⟩,⟨(R (R Z1073 u93 93) u117 117),Z4983,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z5596,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u121 Z2953 121),Z6356,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4309 u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u57 Z1245 57),Z5217,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 Z2271 108),Z5696,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3323,Z6719,Z3323,Z3323⟩⟩,⟨⟨Z701,Z4490,Z701,Z701⟩,⟨(R u31 (R u29 Z1556 29) 31),Z5316,(R u31 (R u29 Z1556 29) 31),(R u31 (R u29 Z1556 29) 31)⟩,⟨(R Z2450 u127 127),Z5805,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3548,Z6821,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3833,Z7104,(R (R Z166 u12 12) u20 20)⟩,⟨Z910,(R Z4696 u117 117),Z910,Z910⟩,⟨Z1822,Z5452,Z1822,Z1822⟩,⟨(R u84 Z2708 84),Z6124,(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R u71 Z365 71),Z4206,(R Z7491 u28 28),(R u71 Z365 71)⟩,⟨Z1110,(R Z5011 u127 127),Z1110,Z1110⟩,⟨(R u40 Z2048 40),(R Z5613 u117 117),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z3018,(R Z6424 u99 99),Z3018,Z3018⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z4345,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1337,Z5248,Z1337,Z1337⟩,⟨(R u108 (R u76 Z2288 76) 108),(R Z5728 u117 117),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3375,Z6745,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z736 71),(R Z4549 u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5347,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2522 57),(R (R Z5834 u117 117) u127 127),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3610,Z6857,Z3610,Z3610⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,(R Z6867 u99 99),(R u1 Z5 1)⟩,⟨(R Z754 u95 95),Z4559,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R Z1653 u95 95),Z5356,(R Z1653 u95 95),(R Z1653 u95 95)⟩,⟨(R u121 Z2548 121),(R Z5842 u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3854,(R Z7135 u28 28),(R u84 (R u76 Z187 76) 84)⟩,⟨(R Z940 u20 20),(R Z4707 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u40 Z1831 40),Z5458,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u54 Z2722 54),(R Z6144 u99 99),(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u1 Z389 1),Z4216,(R Z7549 u99 99),(R u1 Z389 1)⟩,⟨(R Z1125 u118 118),(R Z5020 u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R u40 Z2055 40) u56 56),Z5619,(R (R u40 Z2055 40) u56 56),(R (R u40 Z2055 40) u56 56)⟩,⟨(R u57 Z3029 57),Z6452,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z4353 u117 117),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1355,Z5256,Z1355,Z1355⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5737 u127 127),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3384,Z6752,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3670,Z6895,(R u65 Z25 65)⟩,⟨(R u76 Z795 76),Z4596,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1712,(R Z5378 u117 117),Z1712,Z1712⟩,⟨Z2610,Z5960,Z2610,Z2610⟩⟩,⟨⟨Z287,Z3911,Z7224,Z287⟩,⟨(R u84 Z1004 84),Z4930,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1897,(R Z5480 u127 127),Z1897,Z1897⟩,⟨Z2842,Z6228,Z2842,Z2842⟩⟩,⟨⟨Z457,Z4248,(R (R Z7645 u28 28) u99 99),Z457⟩,⟨(R u71 Z1161 71),(R Z5043 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2136,(R Z5639 u117 117),Z2136,Z2136⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z6542 u28 28) u99 99),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z638,Z4431,Z638,Z638⟩,⟨(R u84 Z1425 84),(R Z5276 u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u126 Z2386 126),Z5761,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3443,Z6776,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3722,Z6940,(R u1 Z41 1)⟩,⟨(R u65 Z845 65),(R Z4647 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1752,Z5397,Z1752,Z1752⟩,⟨(R Z2660 u99 99),(R Z6002 u99 99),(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨(R u71 Z320 71),Z4074,(R Z7322 u28 28),(R u71 Z320 71)⟩,⟨(R u84 Z1020 84),Z4957,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u54 (R u40 Z1940 40) 54),(R Z5504 u117 117),(R u54 (R u40 Z1940 40) 54),(R u54 (R u40 Z1940 40) 54)⟩,⟨(R u120 (R (R Z2930 u104 104) u118 118) 120),Z6304,(R u120 (R (R Z2930 u104 104) u118 118) 120),(R u120 (R (R Z2930 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u76 Z480 76),Z4286,(R (R Z7752 u28 28) u99 99),(R u76 Z480 76)⟩,⟨(R u84 Z1219 84),Z5203,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2207,(R Z5668 u117 117),Z2207,Z2207⟩,⟨(R (R Z3232 u61 61) u64 64),Z6668,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z680,Z4464,Z680,Z680⟩,⟨(R u31 (R u29 Z1461 29) 31),Z5298,(R u31 (R u29 Z1461 29) 31),(R u31 (R u29 Z1461 29) 31)⟩,⟨Z2418,(R (R Z5785 u117 117) u127 127),Z2418,Z2418⟩,⟨Z3495,Z6806,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3789,Z7060,(R u7 (R u1 Z99 1) 7)⟩,⟨Z897,Z4675,Z897,Z897⟩,⟨Z1773,Z5434,Z1773,Z1773⟩,⟨Z2695,Z6060,Z2695,Z2695⟩⟩,⟨⟨(R u7 Z337 7),Z4114,Z7420,(R u7 Z337 7)⟩,⟨Z1079,Z4989,Z1079,Z1079⟩,⟨(R u7 Z1992 7),Z5601,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2958 121),(R Z6374 u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z522 76),Z4320,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u121 Z1271 121),Z5236,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2276 108),(R (R Z5704 u117 117) u127 127),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3337,Z6728,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z707 7),(R Z4498 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u31 Z1562 31),Z5321,(R u31 Z1562 31),(R u31 Z1562 31)⟩,⟨(R u40 Z2463 40),(R (R Z5813 u117 117) u127 127),(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3566,Z6831,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3642,Z6873,(R u1 Z13 1)⟩,⟨Z774,Z4571,Z774,Z774⟩,⟨(R Z1657 u95 95),Z5361,(R Z1657 u95 95),(R Z1657 u95 95)⟩,⟨(R u54 Z2567 54),(R Z5853 u117 117),(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3861,(R Z7155 u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z945 84),(R Z4716 u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u108 Z1858 108),Z5464,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u54 Z2729 54),Z6176,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u65 Z415 65),Z4226,(R Z7578 u28 28),(R u65 Z415 65)⟩,⟨Z1129,(R Z5025 u117 117),Z1129,Z1129⟩,⟨(R u57 Z2095 57),(R Z5624 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3034 57),Z6472,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z4364,(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1381,Z5260,Z1381,Z1381⟩,⟨Z2332,(R Z5742 u127 127),Z2332,Z2332⟩,⟨Z3390,(R Z6757 u99 99),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3692,Z6901,(R u65 Z29 65)⟩,⟨Z800,(R Z4607 u117 117),Z800,Z800⟩,⟨Z1726,Z5383,Z1726,Z1726⟩,⟨Z2614,Z5972,Z2614,Z2614⟩⟩,⟨⟨Z291,Z3931,(R Z7254 u28 28),Z291⟩,⟨(R u84 Z1008 84),(R Z4936 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1919,(R Z5484 u117 117),Z1919,Z1919⟩,⟨(R Z2850 u56 56),Z6244,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R Z461 u12 12),Z4255,(R Z7651 u28 28),(R Z461 u12 12)⟩,⟨(R u71 Z1174 71),(R Z5050 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2160 u44 44) u58 58),Z5645,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6562 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z650 u93 93),Z4445,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u84 Z1429 84),(R Z5281 u117 117),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u126 Z2393 126),(R Z5767 u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3452,Z6781,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3739,Z6976,(R u1 Z45 1)⟩,⟨(R u65 Z856 65),Z4652,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1756,Z5403,Z1756,Z1756⟩,⟨(R Z2664 u99 99),Z6020,(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨(R u71 Z325 71),Z4086,(R (R Z7355 u28 28) u99 99),(R u71 Z325 71)⟩,⟨(R u29 Z1025 29),(R Z4962 u117 117),(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5588,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u57 Z2945 57),(R Z6322 u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z485,Z4294,(R Z7768 u28 28),Z485⟩,⟨(R u120 Z1224 120),Z5209,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2213 u44 44),Z5675,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6712,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z685,Z4472,Z685,Z685⟩,⟨(R u126 Z1542 126),(R Z5303 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2428,(R Z5792 u117 117),Z2428,Z2428⟩,⟨Z3503,(R Z6811 u99 99),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3806,(R Z7072 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z903 84),Z4687,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1788,Z5438,Z1788,Z1788⟩,⟨(R u120 (R u84 Z2699 84) 120),Z6080,(R u120 (R u84 Z2699 84) 120),(R u120 (R u84 Z2699 84) 120)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z4119 u127 127),(R Z7437 u99 99),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1088,Z4996,Z1088,Z1088⟩,⟨(R u7 Z1997 7),Z5606,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2962 121),Z6400,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z535,Z4329,Z535,Z535⟩,⟨Z1288,Z5240,Z1288,Z1288⟩,⟨(R u108 Z2280 108),(R Z5716 u127 127),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3352,Z6733,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z716 7),(R Z4510 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u31 (R u29 Z1568 29) 31),Z5340,(R u31 (R u29 Z1568 29) 31),(R u31 (R u29 Z1568 29) 31)⟩,⟨(R u108 Z2487 108),Z5821,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3589,(R Z6840 u28 28),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3649,Z6885,(R u1 Z17 1)⟩,⟨Z782,Z4584,Z782,Z782⟩,⟨(R u1 Z1666 1),Z5365,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2576,(R (R Z5859 u117 117) u127 127),Z2576,Z2576⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3866,(R Z7181 u99 99),(R u71 (R u65 Z232 65) 71)⟩,⟨Z969,(R Z4730 u127 127),Z969,Z969⟩,⟨Z1871,Z5468,Z1871,Z1871⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6192,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u65 Z427 65),Z4232,(R Z7594 u28 28),(R u65 Z427 65)⟩,⟨(R u7 Z1139 7),Z5030,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2115 121),Z5630,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3058 121),(R Z6494 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z606,Z4422,Z606,Z606⟩,⟨(R Z1390 u95 95),(R Z5264 u117 117),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2344,(R (R Z5749 u117 117) u127 127),Z2344,Z2344⟩,⟨Z3417,Z6763,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3708,(R Z6922 u28 28),(R u65 Z33 65)⟩,⟨Z811,(R Z4618 u127 127),Z811,Z811⟩,⟨Z1735,Z5388,Z1735,Z1735⟩,⟨Z2623,Z5980,Z2623,Z2623⟩⟩,⟨⟨Z295,Z4054,(R Z7276 u99 99),Z295⟩,⟨(R u84 Z1012 84),Z4946,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z1923 u117 117),(R Z5493 u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u120 Z2909 120),Z6264,(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u76 Z469 76),Z4267,(R Z7694 u28 28),(R u76 Z469 76)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5193,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u108 Z2166 108),(R Z5652 u127 127),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u126 Z3200 126),Z6628,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z654,Z4450,Z654,Z654⟩,⟨Z1433,Z5286,Z1433,Z1433⟩,⟨Z2403,(R Z5773 u127 127),Z2403,Z2403⟩,⟨Z3469,(R Z6786 u99 99),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,(R Z6999 u28 28),(R u65 Z67 65)⟩,⟨Z882,(R Z4659 u117 117),Z882,Z882⟩,⟨Z1760,(R Z5408 u117 117),Z1760,Z1760⟩,⟨Z2669,Z6030,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z329 71),Z4098,(R Z7370 u99 99),(R u71 Z329 71)⟩,⟨Z1050,Z4980,Z1050,Z1050⟩,⟨(R Z1975 u118 118),Z5592,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2949 121),Z6344,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z509,(R Z4300 u117 117),(R Z7822 u99 99),Z509⟩,⟨Z1235,Z5213,Z1235,Z1235⟩,⟨(R u108 Z2222 108),(R Z5686 u127 127),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3319,Z6716,Z3319,Z3319⟩⟩,⟨⟨Z696,Z4483,Z696,Z696⟩,⟨(R Z1547 u93 93),(R Z5312 u127 127),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2440,(R Z5801 u127 127),Z2440,Z2440⟩,⟨Z3545,Z6817,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3824,(R Z7088 u99 99),(R Z163 u12 12)⟩,⟨Z907,(R Z4692 u127 127),Z907,Z907⟩,⟨Z1818,Z5444,Z1818,Z1818⟩,⟨(R u120 Z2704 120),Z6112,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u71 Z361 71),Z4192,(R Z7461 u99 99),(R u71 Z361 71)⟩,⟨Z1103,(R Z5001 u127 127),Z1103,Z1103⟩,⟨(R (R Z2024 u99 99) u104 104),Z5610,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6412 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z4340,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5245,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2285 108),(R Z5724 u127 127),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3359,Z6740,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z723 7),(R Z4540 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u31 Z1578 31),Z5344,(R u31 Z1578 31),(R u31 Z1578 31)⟩,⟨(R u57 Z2509 57),(R Z5827 u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3595,(R Z6846 u28 28),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,Z6889,(R u65 Z21 65)⟩,⟨Z788,Z4591,Z788,Z788⟩,⟨(R u65 Z1694 65),Z5371,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2596,(R Z5868 u127 127),Z2596,Z2596⟩⟩,⟨⟨Z268,Z3881,Z7200,Z268⟩,⟨(R u84 Z1000 84),Z4925,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1888,Z5474,Z1888,Z1888⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z6206 u99 99),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z440,(R Z4238 u117 117),(R Z7615 u99 99),Z440⟩,⟨(R u31 (R u7 Z1146 7) 31),(R Z5035 u127 127),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R u121 Z2123 121),(R Z5634 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3071,Z6512,Z3071,Z3071⟩⟩,⟨⟨Z621,Z4427,Z621,Z621⟩,⟨Z1421,Z5270,Z1421,Z1421⟩,⟨(R u126 Z2377 126),Z5756,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3427,(R Z6769 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3716,Z6934,(R u1 Z37 1)⟩,⟨(R u1 Z825 1),Z4631,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1743,Z5392,Z1743,Z1743⟩,⟨Z2637,Z5988,Z2637,Z2637⟩⟩,⟨⟨(R u7 Z309 7),Z4060,Z7299,(R u7 Z309 7)⟩,⟨(R u84 Z1016 84),Z4953,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1931,(R Z5498 u127 127),Z1931,Z1931⟩,⟨(R u120 (R (R Z2925 u104 104) u118 118) 120),Z6288,(R u120 (R (R Z2925 u104 104) u118 118) 120),(R u120 (R (R Z2925 u104 104) u118 118) 120)⟩⟩,⟨⟨Z476,Z4278,(R Z7746 u28 28),Z476⟩,⟨(R u120 Z1212 120),Z5198,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2180,Z5661,Z2180,Z2180⟩,⟨(R u126 Z3206 126),(R Z6646 u99 99),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4455 u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u84 Z1438 84),Z5292,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2408,(R Z5778 u127 127),Z2408,Z2408⟩,⟨Z3475,Z6792,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3762,Z7051,(R u65 Z71 65)⟩,⟨(R Z888 u20 20),(R Z4670 u127 127),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1764,(R Z5417 u127 127),Z1764,Z1764⟩,⟨(R (R Z2691 u20 20) u56 56),Z6044,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z333 71),Z4103,(R Z7401 u28 28),(R u71 Z333 71)⟩,⟨(R (R Z1074 u93 93) u117 117),Z4984,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z5597 u127 127),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u121 Z2954 121),Z6360,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4310 u127 127),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R Z5218 u117 117),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z5697 u127 127),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3325,Z6720,Z3325,Z3325⟩⟩,⟨⟨Z702,Z4491,Z702,Z702⟩,⟨(R u31 (R u29 Z1557 29) 31),Z5317,(R u31 (R u29 Z1557 29) 31),(R u31 (R u29 Z1557 29) 31)⟩,⟨(R Z2451 u127 127),(R Z5806 u127 127),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3550,(R Z6822 u99 99),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z3835,(R Z7108 u28 28),(R u84 (R u76 Z181 76) 84)⟩,⟨Z915,Z4702,Z915,Z915⟩,⟨(R u40 Z1824 40),(R Z5453 u127 127),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u120 Z2709 120),Z6128,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u71 Z366 71),Z4208,(R Z7502 u28 28),(R u71 Z366 71)⟩,⟨Z1114,Z5012,Z1114,Z1114⟩,⟨(R (R u40 Z2051 40) u56 56),Z5615,(R (R u40 Z2051 40) u56 56),(R (R u40 Z2051 40) u56 56)⟩,⟨(R u57 Z3019 57),Z6428,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z4347,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1338,Z5251,Z1338,Z1338⟩,⟨(R u108 Z2289 108),(R Z5731 u127 127),(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3376,Z6746,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z740 71),(R Z4551 u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1644,(R Z5348 u117 117),Z1644,Z1644⟩,⟨(R u121 Z2535 121),(R Z5837 u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3613,Z6860,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3632,(R Z6868 u99 99),(R u1 Z6 1)⟩,⟨Z758,Z4562,Z758,Z758⟩,⟨(R Z1654 u95 95),Z5357,(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨(R Z2556 u117 117),(R Z5846 u127 127),(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨Z194,Z3858,(R Z7145 u99 99),Z194⟩,⟨(R Z941 u20 20),(R Z4708 u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1834,Z5459,Z1834,Z1834⟩,⟨(R u54 Z2723 54),Z6148,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨(R u1 Z392 1),Z4219,(R Z7568 u28 28),(R u1 Z392 1)⟩,⟨(R Z1126 u118 118),Z5021,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2083,Z5620,Z2083,Z2083⟩,⟨(R u57 Z3030 57),(R Z6456 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z4355 u117 117),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨(R u31 Z1358 31),(R Z5257 u127 127),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5738,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3385,Z6753,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3689,Z6898,(R u65 Z26 65)⟩,⟨(R u76 Z796 76),Z4602,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1715,Z5380,Z1715,Z1715⟩,⟨(R Z2611 u118 118),Z5962,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨Z288,Z3915,(R Z7241 u99 99),Z288⟩,⟨(R u84 Z1005 84),Z4931,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1898,Z5481,Z1898,Z1898⟩,⟨Z2843,Z6232,Z2843,Z2843⟩⟩,⟨⟨Z458,(R Z4251 u127 127),(R Z7646 u28 28),Z458⟩,⟨(R u71 Z1165 71),Z5045,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2145,Z5641,Z2145,Z2145⟩,⟨(R u108 Z3114 108),(R (R Z6544 u28 28) u99 99),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R Z646 u93 93),Z4434,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u76 Z1426 76),Z5277,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 Z2388 126),Z5762,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3445,Z6777,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,(R Z6961 u28 28),(R u1 Z42 1)⟩,⟨(R u65 Z847 65),(R Z4648 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1753,(R Z5399 u117 117),Z1753,Z1753⟩,⟨Z2661,(R Z6004 u99 99),Z2661,Z2661⟩⟩,⟨⟨(R u71 Z321 71),Z4078,(R Z7325 u99 99),(R u71 Z321 71)⟩,⟨(R u84 Z1021 84),Z4959,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1957,(R (R Z5505 u117 117) u127 127),Z1957,Z1957⟩,⟨(R u57 Z2939 57),Z6308,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z481 76),Z4289,(R (R Z7753 u28 28) u99 99),(R u76 Z481 76)⟩,⟨(R u84 Z1220 84),(R Z5204 u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2209,Z5670,Z2209,Z2209⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6672,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z681,(R Z4466 u127 127),Z681,Z681⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),(R Z5299 u117 117),(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨Z2423,(R Z5788 u127 127),Z2423,Z2423⟩,⟨Z3498,Z6807,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3795,(R Z7061 u99 99),(R u7 (R u1 Z100 1) 7)⟩,⟨Z899,Z4676,Z899,Z899⟩,⟨Z1779,Z5435,Z1779,Z1779⟩,⟨(R u84 Z2696 84),(R Z6064 u28 28),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4115,(R Z7424 u28 28),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u54 Z1080 54),(R Z4990 u127 127),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u7 Z1993 7),Z5602,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2959 121),(R Z6376 u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z523 76),Z4322,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u121 Z1276 121),Z5237,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u76 Z2277 76) 108),(R Z5707 u127 127),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z3339,Z6729,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z710 7),(R Z4500 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u31 Z1563 31),Z5322,(R u31 Z1563 31),(R u31 Z1563 31)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z5816 u127 127),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3569,(R Z6832 u99 99),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3644,Z6881,(R u1 Z14 1)⟩,⟨Z778,(R Z4576 u117 117),Z778,Z778⟩,⟨Z1658,(R Z5362 u127 127),Z1658,Z1658⟩,⟨Z2570,Z5855,Z2570,Z2570⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3862,(R Z7156 u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z948 84),(R (R Z4717 u117 117) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u108 Z1859 108),Z5465,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2735,Z6180,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z418 65),Z4227,(R Z7589 u28 28),(R u65 Z418 65)⟩,⟨(R u7 Z1132 7),Z5027,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2097 57),Z5625,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3046 121),Z6484,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z4366 u127 127),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1387,Z5261,Z1387,Z1387⟩,⟨Z2336,(R Z5743 u117 117),Z2336,Z2336⟩,⟨Z3412,Z6758,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3694,(R Z6907 u28 28),(R u65 Z30 65)⟩,⟨(R u76 Z801 76),Z4614,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1728,Z5384,Z1728,Z1728⟩,⟨Z2616,Z5974,Z2616,Z2616⟩⟩,⟨⟨Z292,Z3939,(R Z7255 u28 28),Z292⟩,⟨(R u84 Z1009 84),Z4937,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1920 u117 117),(R Z5487 u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u120 Z2857 120),Z6248,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R Z462 u12 12),Z4262,(R Z7672 u99 99),(R Z462 u12 12)⟩,⟨Z1182,(R Z5052 u117 117),Z1182,Z1182⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5646 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3195 126),(R Z6564 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z651 u93 93),Z4446,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u76 Z1430 76),Z5283,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 Z2394 126),Z5768,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3454,Z6782,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3741,(R Z6993 u28 28),(R u65 Z62 65)⟩,⟨Z859,Z4654,Z859,Z859⟩,⟨Z1757,(R Z5404 u117 117),Z1757,Z1757⟩,⟨(R Z2665 u99 99),Z6022,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u71 Z326 71),Z4087,(R Z7359 u28 28),(R u71 Z326 71)⟩,⟨(R u29 Z1032 29),Z4964,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R Z1972 u104 104),Z5589,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z2946 57),(R Z6324 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z486,Z4295,(R Z7797 u99 99),Z486⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5210,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R Z2214 u44 44),(R Z5676 u117 117),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u126 Z3306 126),Z6713,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z686,Z4474,Z686,Z686⟩,⟨(R u126 Z1544 126),Z5305,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2429,Z5794,Z2429,Z2429⟩,⟨Z3505,Z6812,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3818,Z7074,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z904 84),Z4688,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1789,(R Z5439 u117 117),Z1789,Z1789⟩,⟨(R u84 Z2701 84),Z6092,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4120 u127 127),(R Z7445 u28 28),(R u7 Z342 7)⟩,⟨(R u54 Z1089 54),Z4997,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u71 Z2018 71),(R Z5607 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2963 121),Z6404,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z545,Z4330,Z545,Z545⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5241,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5719,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3353,Z6735,Z3353,Z3353⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z4520,(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨(R u31 (R u29 Z1569 29) 31),Z5341,(R u31 (R u29 Z1569 29) 31),(R u31 (R u29 Z1569 29) 31)⟩,⟨(R u108 Z2493 108),(R Z5822 u127 127),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3591,(R (R Z6841 u28 28) u99 99),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,Z6886,(R u1 Z18 1)⟩,⟨(R Z783 u12 12),(R Z4586 u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u1 Z1672 1),Z5366,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u54 Z2579 54),(R Z5862 u127 127),(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3868,Z7185,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z997 84),(R Z4732 u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1876,(R Z5469 u117 117),Z1876,Z1876⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z6194 u28 28),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4234,(R Z7595 u28 28),(R u65 Z430 65)⟩,⟨(R u7 Z1141 7),Z5031,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2117 121),(R Z5631 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3059 121),(R Z6496 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u29 Z609 29),Z4423,(R u29 Z609 29),(R u29 Z609 29)⟩,⟨Z1391,Z5266,Z1391,Z1391⟩,⟨Z2345,(R Z5752 u127 127),Z2345,Z2345⟩,⟨Z3422,Z6764,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3710,Z6924,(R u65 Z34 65)⟩,⟨(R u1 Z814 1),(R Z4620 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1739,(R Z5389 u127 127),Z1739,Z1739⟩,⟨Z2632,Z5982,Z2632,Z2632⟩⟩,⟨⟨Z296,Z4055,Z7294,Z296⟩,⟨(R u84 Z1013 84),(R Z4948 u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1924,Z5494,Z1924,Z1924⟩,⟨(R u120 Z2911 120),(R Z6268 u99 99),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u76 Z470 76),Z4272,(R Z7695 u28 28),(R u76 Z470 76)⟩,⟨(R Z1206 u56 56),Z5195,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u108 Z2173 108),Z5656,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u126 Z3202 126),(R Z6630 u99 99),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z657,Z4451,Z657,Z657⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z5288 u117 117),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2404,Z5774,Z2404,Z2404⟩,⟨Z3470,Z6787,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3757,(R Z7019 u99 99),(R u65 Z68 65)⟩,⟨Z884,Z4666,Z884,Z884⟩,⟨Z1761,(R Z5411 u127 127),Z1761,Z1761⟩,⟨Z2674,Z6032,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z330 71),Z4099,(R Z7377 u99 99),(R u71 Z330 71)⟩,⟨(R Z1070 u93 93),Z4981,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R (R Z1976 u104 104) u118 118),Z5593,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u121 Z2950 121),Z6348,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z512,Z4306,(R Z7830 u99 99),Z512⟩,⟨(R u57 Z1239 57),Z5215,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2241 u99 99),(R Z5689 u117 117),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3321,Z6717,Z3321,Z3321⟩⟩,⟨⟨Z699,Z4486,Z699,Z699⟩,⟨(R u31 (R u29 Z1554 29) 31),Z5314,(R u31 (R u29 Z1554 29) 31),(R u31 (R u29 Z1554 29) 31)⟩,⟨(R Z2448 u127 127),Z5802,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3546,Z6818,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3825,(R Z7097 u28 28),(R Z164 u20 20)⟩,⟨Z908,(R Z4694 u117 117),Z908,Z908⟩,⟨(R u40 Z1819 40),Z5448,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u120 (R u84 Z2705 84) 120),Z6116,(R u120 (R u84 Z2705 84) 120),(R u120 (R u84 Z2705 84) 120)⟩⟩,⟨⟨(R u71 Z362 71),Z4195,(R Z7471 u99 99),(R u71 Z362 71)⟩,⟨Z1105,(R Z5008 u117 117),Z1105,Z1105⟩,⟨(R u40 Z2035 40),Z5611,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6420,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z577 76),Z4342,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1322,(R Z5246 u127 127),Z1322,Z1322⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5725,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3372,(R Z6741 u99 99),Z3372,Z3372⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z4547,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨Z1606,Z5345,Z1606,Z1606⟩,⟨(R u57 Z2518 57),(R Z5831 u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3596,(R Z6847 u28 28),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3663,Z6890,(R u65 Z22 65)⟩,⟨(R u76 Z790 76),Z4592,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1695 65),(R Z5372 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2602,(R (R Z5871 u117 117) u127 127),Z2602,Z2602⟩⟩,⟨⟨Z269,Z3882,(R Z7208 u99 99),Z269⟩,⟨(R u84 Z1001 84),Z4926,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1893,Z5475,Z1893,Z1893⟩,⟨Z2825,(R Z6208 u99 99),Z2825,Z2825⟩⟩,⟨⟨Z446,(R Z4240 u117 117),Z7622,Z446⟩,⟨(R u7 Z1148 7),Z5036,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2125 121),Z5636,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6524,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z626,Z4428,Z626,Z626⟩,⟨(R u84 Z1422 84),Z5271,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u126 Z2380 126),(R Z5757 u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3428,Z6771,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3718,(R Z6936 u28 28),(R u1 Z38 1)⟩,⟨(R u1 Z827 1),Z4643,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1744,(R Z5393 u117 117),Z1744,Z1744⟩,⟨Z2646,(R Z5990 u28 28),Z2646,Z2646⟩⟩,⟨⟨(R u7 Z317 7),Z4063,(R Z7300 u99 99),(R u7 Z317 7)⟩,⟨(R u84 Z1017 84),Z4954,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u54 Z1934 54),(R Z5499 u117 117),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u120 (R Z2926 u118 118) 120),Z6292,(R u120 (R Z2926 u118 118) 120),(R u120 (R Z2926 u118 118) 120)⟩⟩,⟨⟨(R u76 Z477 76),Z4279,(R Z7747 u28 28),(R u76 Z477 76)⟩,⟨(R u84 Z1213 84),Z5200,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2187,(R Z5662 u127 127),Z2187,Z2187⟩,⟨(R u126 Z3209 126),(R Z6648 u99 99),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4461,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u76 Z1439 76),(R Z5294 u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2411,Z5781,Z2411,Z2411⟩,⟨Z3488,Z6794,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z87,Z3763,Z7055,Z87⟩,⟨(R u84 Z891 84),(R Z4671 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1767,Z5431,Z1767,Z1767⟩,⟨(R (R Z2692 u20 20) u56 56),Z6048,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨Z334,(R Z4106 u117 117),(R Z7404 u99 99),Z334⟩,⟨(R (R Z1075 u93 93) u117 117),Z4985,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5598,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u121 Z2955 121),(R Z6362 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4311 u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u57 Z1250 57),Z5220,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 Z2273 108),(R Z5698 u117 117),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3326,(R Z6721 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z703,Z4494,Z703,Z703⟩,⟨(R u31 Z1558 31),Z5318,(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨(R Z2452 u127 127),(R Z5807 u117 117),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3551,Z6823,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z3837,(R Z7121 u99 99),(R u84 (R u76 Z184 76) 84)⟩,⟨Z917,Z4703,Z917,Z917⟩,⟨(R u40 Z1825 40),Z5454,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u120 (R u84 Z2710 84) 120),(R Z6130 u28 28),(R u120 (R u84 Z2710 84) 120),(R u120 (R u84 Z2710 84) 120)⟩⟩,⟨⟨(R u71 Z368 71),Z4210,(R Z7512 u28 28),(R u71 Z368 71)⟩,⟨Z1116,Z5016,Z1116,Z1116⟩,⟨(R u40 Z2052 40),(R Z5616 u127 127),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u57 Z3020 57),Z6440,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z4348,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1339,Z5252,Z1339,Z1339⟩,⟨Z2295,Z5732,Z2295,Z2295⟩,⟨Z3378,Z6749,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z742 71),Z4554,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1646,Z5350,Z1646,Z1646⟩,⟨(R u121 Z2541 121),Z5838,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3615,Z6861,Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35663 ok35663)
