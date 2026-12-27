import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s38525 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3277119) (lf 155653) (lf 155653)) (node (lf 55528088969221) (lf 8855211866882985787432) (lf 55528088969221) (lf 55528088969221)) (node (lf 14161600707) (lf 9150539935839179931724) (lf 14161600707) (lf 14161600707)) (node (lf 53332690018385) (lf 8191075026037589147668) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1400971) (lf 3482023) (lf 1400971) (lf 1400971)) (node (lf 1044931881915941000) (lf 98967589961772) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1053954476615417994) (lf 1080987063388242016) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 8121098345) (lf 8560226081394077073430) (lf 8121098345) (lf 8121098345))) (node (node (lf 10134659219) (lf 100067638829110) (lf 10134659219) (lf 10134659219)) (node (lf 16040452263) (lf 1080963978207559734) (lf 16040452263) (lf 16040452263)) (node (lf 132505178579089) (lf 8559964864919107715080) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507057660081) (lf 7969786164642314584102) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 18143888187405) (lf 136347495645191) (lf 18143888187405) (lf 18143888187405)) (node (lf 135802505322647) (lf 8634031089679745056822) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798002144061472918) (lf 8191264170624869285896) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3227907) (lf 8191291225207982391364) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1204363) (lf 3375437) (lf 1204363) (lf 1204363)) (node (lf 810742502202318980) (lf 7896026211044618059816) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 112163408068740) (lf 9150639015030982262860) (lf 112163408068740) (lf 112163408068740)) (node (lf 1013431976714764496) (lf 8560226080294565445652) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 7527046280383705464964) (lf 3375485) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1417261) (lf 7822284272944942678060) (lf 1417261) (lf 1417261)) (node (lf 121509793849485) (lf 1103496267847827476) (lf 121509793849485) (lf 121509793849485)) (node (lf 1630361895557480490) (lf 8191264180520473935898) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 99516339626117) (lf 12080414731) (lf 99516339626117) (lf 99516339626117)) (node (lf 132504104607919) (lf 1053954475071193164) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430134467) (lf 8191075019440519381000) (lf 14430134467) (lf 14430134467)) (node (lf 2007219) (lf 8191264187117543702566) (lf 2007219) (lf 2007219))) (node (node (lf 990878240020267148) (lf 756690506016423964) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 991273) (lf 8855446061760190873654) (lf 991273) (lf 991273)) (node (lf 8120901717) (lf 6051198665889813790732) (lf 8120901717) (lf 8120901717)) (node (lf 3293455) (lf 8781695132953935151192) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11074084997) (lf 3391835) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663461) (lf 7896125290236420390952) (lf 26940786663461) (lf 26940786663461)) (node (lf 7047094343) (lf 9150593983432754987092) (lf 7047094343) (lf 7047094343)) (node (lf 13134604255219359170596) (lf 8191093041535610290198) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 1695883) (lf 98966515712011) (lf 1695883) (lf 1695883)) (node (lf 97318390292645) (lf 954857685043019820) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449747535) (lf 5460866824533992112136) (lf 7449747535) (lf 7449747535)) (node (lf 1957999) (lf 7969876233336327274528) (lf 1957999) (lf 1957999))) (node (node (lf 100065692762246) (lf 100064618643510) (lf 100065692762246) (lf 100065692762246)) (node (lf 8855301943827363070096) (lf 123157382692954) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 9003002018649834406084) (lf 7674593206973476683784) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 991351) (lf 7674755355251759988778) (lf 991351) (lf 991351))) (node (node (lf 53330676293661) (lf 98966516219932) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362592311) (lf 7896161332227578953792) (lf 4362592311) (lf 4362592311)) (node (lf 136354476007636) (lf 7969669056758351577100) (lf 136354476007636) (lf 136354476007636)) (lf 3277089))) (node (node (node (lf 1122313) (lf 3506533) (lf 1122313) (lf 1122313)) (node (lf 7046766601) (lf 1008898681950912552) (lf 7046766601) (lf 7046766601)) (node (lf 12101532535097922191368) (lf 1080981565830103126) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 16577847463) (lf 7453340372176197894166) (lf 16577847463) (lf 16577847463))) (node (node (lf 9731940489) (lf 92368037167144) (lf 9731940489) (lf 9731940489)) (node (lf 4228259887) (lf 1008900881242652716) (lf 4228259887) (lf 4228259887)) (node (lf 16040845519) (lf 7674512142180183867400) (lf 16040845519) (lf 16040845519)) (node (lf 62129856913489) (lf 7453250307880231714852) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 729109) (lf 112159246549068) (lf 729109) (lf 729109)) (node (lf 1098977826827436180) (lf 7822284278442500816950) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122610110881991) (lf 7453340364479616499720) (lf 122610110881991) (lf 122610110881991)) (node (lf 136905708437736) (lf 8781623053369664536624) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 2885984291) (lf 9150449837458353291292) (lf 2885984291) (lf 2885984291)) (node (lf 11806208975238779502624) (lf 1080969471202115648) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 53332690034775) (lf 7453376395475658784780) (lf 53332690034775) (lf 53332690034775)) (lf 3391789)))) (node (node (node (node (lf 548875) (lf 3522881) (lf 548875) (lf 548875)) (node (lf 95119098552483) (lf 918833291304992808) (lf 95119098552483) (lf 95119098552483)) (node (lf 8338874188302428700867) (lf 8855401037858544992332) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1585320401457315920) (lf 7453277320681902964756) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 80999653353768227677749252) (lf 3391859) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90068884478223274941366282) (lf 1080962878159061036) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921869) (lf 9150666047623862812768) (lf 44535388921869) (lf 44535388921869)) (node (lf 13282196226605860028456) (lf 8781695096670051434518) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 10403111059) (lf 105565196386315) (lf 10403111059) (lf 10403111059)) (node (lf 62125695672361) (lf 963875885453852736) (lf 62125695672361) (lf 62125695672361)) (node (lf 1080978823360118928) (lf 7969687068957837836296) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1085498367919390896) (lf 7969849215037097885734) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10478020867438799912972) (lf 131950455947364) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1107986125593821334) (lf 8265105215404137693238) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 5973401685) (lf 8191291192222633558024) (lf 5973401685) (lf 5973401685)) (node (lf 3318163) (lf 8781695121958818873412) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597587) (lf 3490125) (lf 1597587) (lf 1597587)) (node (lf 10846928735012546469894) (lf 8855256902879259574312) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 47834057990211) (lf 963886875201421396) (lf 47834057990211) (lf 47834057990211)) (node (lf 1013430876934635680) (lf 7969687076654419230742) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 253969) (lf 3473789) (lf 253969) (lf 253969)) (node (lf 33538124898341) (lf 864785693166534700) (lf 33538124898341) (lf 33538124898341)) (node (lf 130306155323533) (lf 1103473178237517846) (lf 130306155323533) (lf 130306155323533)) (node (lf 1071986469458690250) (lf 6493992592248802672672) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 810733704834072708) (lf 128654940913675) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 106114751766673) (lf 116560312877140) (lf 106114751766673) (lf 106114751766673)) (node (lf 46734814781461) (lf 6493992579054663139336) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859795) (lf 8560226090190170095654) (lf 1859795) (lf 1859795))) (node (node (lf 4228128799) (lf 7527046286976412385308) (lf 4228128799) (lf 4228128799)) (node (lf 12819194011) (lf 1116992771199893558) (lf 12819194011) (lf 12819194011)) (node (lf 794713) (lf 7010429357724455305228) (lf 794713) (lf 794713)) (lf 3277079))) (node (node (node (lf 13221601413) (lf 3277151) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663433) (lf 8633995053186144632872) (lf 26940786663433) (lf 26940786663433)) (node (lf 7047012361) (lf 9150639019429028773972) (lf 7047012361) (lf 7047012361)) (node (lf 15638225095) (lf 7305658333195195957270) (lf 15638225095) (lf 15638225095))) (node (node (lf 927837190414745734) (lf 1008892087766876188) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 97318390243469) (lf 8855392013067104190508) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989319) (lf 6051162634893771505672) (lf 6375989319) (lf 6375989319)) (node (lf 7449960527) (lf 7674737335355692335136) (lf 7449960527) (lf 7449960527))) (node (node (lf 2214780949) (lf 918839886160166976) (lf 2214780949) (lf 2214780949)) (node (lf 12282405043) (lf 136351522422874) (lf 12282405043) (lf 12282405043)) (node (lf 9003002018649834291348) (lf 8781397851398063046664) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 974903) (lf 7453340386469849055280) (lf 974903) (lf 974903))) (node (node (lf 87046201075363972919820304) (lf 1080962877085319196) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115691372719) (lf 8634031095177303195712) (lf 106115691372719) (lf 106115691372719)) (node (lf 1558297154224275482) (lf 7231817308207136849932) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3211559))) (node (node (node (lf 756683911430455428) (lf 3391851) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 128104447402149) (lf 1008898682219397160) (lf 128104447402149) (lf 128104447402149)) (node (lf 58829979623499) (lf 9150666042126304673878) (lf 58829979623499) (lf 58829979623499)) (node (lf 1108016365787955366) (lf 7453367393773962166294) (lf 1108016365787955366) (lf 1108016365787955366))) (node (node (lf 10805715081) (lf 1053934681110429736) (lf 10805715081) (lf 10805715081)) (node (lf 7449468971) (lf 1080958476085919788) (lf 7449468971) (lf 7449468971)) (node (lf 7583965263) (lf 5682272789415183171592) (lf 7583965263) (lf 7583965263)) (node (lf 1657386792662138960) (lf 7453340379872779288612) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 729097) (lf 1117004866834595916) (lf 729097) (lf 729097)) (node (lf 3691405335) (lf 864791190724673590) (lf 3691405335) (lf 3691405335)) (node (lf 119311441649815) (lf 7969876220142187741192) (lf 119311441649815) (lf 119311441649815)) (node (lf 958525) (lf 7453376422963449479230) (lf 958525) (lf 958525))) (node (node (lf 11476967587) (lf 8634085118581622439964) (lf 11476967587) (lf 11476967587)) (node (lf 12953567392) (lf 8855446067257749012544) (lf 12953567392) (lf 12953567392)) (node (lf 6510338127) (lf 8560226075896518934540) (lf 6510338127) (lf 6510338127)) (lf 3178801)))) (node (node (node (node (lf 1106053) (lf 3293511) (lf 1106053) (lf 1106053)) (node (lf 95119098552453) (lf 1008905283852566568) (lf 95119098552453) (lf 95119098552453)) (node (lf 6778626117) (lf 1053954470105006156) (lf 6778626117) (lf 6778626117)) (node (lf 123710025212121) (lf 7674728321559367811092) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 112710479126669) (lf 3375481) (lf 112710479126669) (lf 112710479126669)) (node (lf 129204361732267) (lf 7822239236948668891180) (lf 129204361732267) (lf 129204361732267)) (node (lf 1495239061920104460) (lf 9150666053121420951658) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 136905372803241) (lf 7453232287984164061210) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 14161240211) (lf 116560312827911) (lf 14161240211) (lf 14161240211)) (node (lf 91882494649641645491191848) (lf 1053947878001426496) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1728595) (lf 6272613635771236352008) (lf 1728595) (lf 1728595)) (node (lf 958547) (lf 7674728331454972461094) (lf 958547) (lf 958547))) (node (node (lf 121506572230805) (lf 1117021359777448042) (lf 121506572230805) (lf 121506572230805)) (node (lf 532535) (lf 9150548930943806783542) (lf 532535) (lf 532535)) (node (lf 66526963769431) (lf 8560262102494514708488) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178765) (lf 8560262136579375169606) (lf 3178765) (lf 3178765)))) (node (node (node (lf 872488965) (lf 3424597) (lf 872488965) (lf 872488965)) (node (lf 11745435815) (lf 7896071247040891846696) (lf 11745435815) (lf 11745435815)) (node (lf 14430036163) (lf 1008922871206723668) (lf 14430036163) (lf 14430036163)) (node (lf 6778806307) (lf 7231844335302459260950) (lf 6778806307) (lf 6778806307))) (node (node (lf 647199) (lf 3383707) (lf 647199) (lf 647199)) (node (lf 26941055082509) (lf 7822338316140471222316) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707800064226900869260) (lf 1103503965637296166) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1071985919098699946) (lf 7453277327278972731424) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 7822230220957683957892) (lf 136351522545784) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132504104607913) (lf 1080980470881976404) (lf 132504104607913) (lf 132504104607913)) (node (lf 12544308434414017740820) (lf 7674584199774221926408) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007157) (lf 8560145027595900534826) (lf 2007157) (lf 2007157))) (node (node (lf 6375596059) (lf 774704904525938716) (lf 6375596059) (lf 6375596059)) (node (lf 12752076954) (lf 7822338327135587500096) (lf 12752076954) (lf 12752076954)) (node (lf 136903762043093) (lf 7674512144379207122956) (lf 136903762043093) (lf 136903762043093)) (lf 3277083))) (node (node (node (lf 73735) (lf 3440993) (lf 73735) (lf 73735)) (node (lf 57727112241161) (lf 8265096200508301541416) (lf 57727112241161) (lf 57727112241161)) (node (lf 7047159877) (lf 1053959967663145046) (lf 7047159877) (lf 7047159877)) (node (lf 16040927399) (lf 8781397859094644441110) (lf 16040927399) (lf 16040927399))) (node (node (lf 3288473613) (lf 98967321927720) (lf 3288473613) (lf 3288473613)) (node (lf 792728653582860428) (lf 8634040091381441675308) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027448519) (lf 7674476113383164837896) (lf 14027448519) (lf 14027448519)) (node (lf 132507192090831) (lf 8191264183819008819232) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 270359) (lf 105559156588555) (lf 270359) (lf 270359)) (node (lf 1499315) (lf 1117015864970772576) (lf 1499315) (lf 1499315)) (node (lf 47834326425623) (lf 7969759126551875895304) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130743) (lf 7674728336952530599984) (lf 16712130743) (lf 16712130743))) (node (node (lf 123708011454609) (lf 9150404801462079504412) (lf 123708011454609) (lf 123708011454609)) (node (lf 4362592317) (lf 8265105220901695832128) (lf 4362592317) (lf 4362592317)) (node (lf 15101305045) (lf 6051252709085342334988) (lf 15101305045) (lf 15101305045)) (lf 3326247))) (node (node (node (lf 92368641532038) (lf 3539307) (lf 92368641532038) (lf 92368641532038)) (node (lf 97318121808009) (lf 1116985074618499112) (lf 97318121808009) (lf 97318121808009)) (node (lf 99740291233317385788735498) (lf 1117015860944044122) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1108016365385072806) (lf 7674737329858134196246) (lf 1108016365385072806) (lf 1108016365385072806))) (node (node (lf 14027071633) (lf 98967589584903) (lf 14027071633) (lf 14027071633)) (node (lf 11879702699) (lf 864791196093382710) (lf 11879702699) (lf 11879702699)) (node (lf 62128917192781) (lf 6493929528659879837704) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192107241) (lf 7674737337554715590692) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10537361555) (lf 1117009264881107028) (lf 10537361555) (lf 10537361555)) (node (lf 34638307680295) (lf 7896125297933001785398) (lf 34638307680295) (lf 34638307680295)) (node (lf 118211661586583) (lf 7453376393276635529224) (lf 118211661586583) (lf 118211661586583)) (node (lf 1941725) (lf 8560199081786545356862) (lf 1941725) (lf 1941725))) (node (node (lf 12013854883) (lf 810742502201327656) (lf 12013854883) (lf 12013854883)) (node (lf 4765294659) (lf 1116998268758032448) (lf 4765294659) (lf 4765294659)) (node (lf 6376087583) (lf 7674521155976508391444) (lf 6376087583) (lf 6376087583)) (lf 3309873)))) (node (node (node (node (lf 1597573) (lf 3457353) (lf 1597573) (lf 1597573)) (node (lf 810742502202319010) (lf 1116991674909655080) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 117111747289283) (lf 8634085144969901506636) (lf 117111747289283) (lf 117111747289283)) (node (lf 123709890961617) (lf 7674755343157132083220) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 112711552835717) (lf 3473785) (lf 112711552835717) (lf 112711552835717)) (node (lf 11745452195) (lf 819749696892747820) (lf 11745452195) (lf 11745452195)) (node (lf 121510062301387) (lf 1103466580496564236) (lf 121510062301387) (lf 121510062301387)) (node (lf 61030076604459) (lf 7453367395972985421850) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10182981046450943836164) (lf 12080701530) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106114751783085) (lf 963882482523619404) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107586579) (lf 7305631303900850290696) (lf 6107586579) (lf 6107586579)) (node (lf 13651122103079349665842) (lf 7969885243834116915238) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 121506572181645) (lf 810740302372732956) (lf 121506572181645) (lf 121506572181645)) (node (lf 991287) (lf 1080963973643976758) (lf 991287) (lf 991287)) (node (lf 8120901719) (lf 8781695088973470040072) (lf 8120901719) (lf 8120901719)) (node (lf 3162383) (lf 8781623070961850581072) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630618117) (lf 3408215) (lf 4630618117) (lf 4630618117)) (node (lf 12282290339) (lf 8633941009990616088616) (lf 12282290339) (lf 12282290339)) (node (lf 5973270597) (lf 1117009263874228308) (lf 5973270597) (lf 5973270597)) (node (lf 15772442819) (lf 7969714098252183502870) (lf 15772442819) (lf 15772442819))) (node (node (lf 1187975) (lf 3506559) (lf 1187975) (lf 1187975)) (node (lf 11068262641749675245580) (lf 918828888695078956) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1695823) (lf 1103509465208782916) (lf 1695823) (lf 1695823)) (node (lf 16175177933) (lf 8191210140623480274976) (lf 16175177933) (lf 16175177933))) (node (node (lf 5838725143) (lf 918834388602028086) (lf 5838725143) (lf 5838725143)) (node (lf 8855301943827497320616) (lf 117659824586838) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 117112149942421) (lf 7010510420318724866056) (lf 117112149942421) (lf 117112149942421)) (node (lf 2040053) (lf 8560172049193664806954) (lf 2040053) (lf 2040053))) (node (node (lf 1318945) (lf 864790094971142172) (lf 1318945) (lf 1318945)) (node (lf 4362575901) (lf 918839883811356736) (lf 4362575901) (lf 4362575901)) (node (lf 123159866687700) (lf 8781316788803793485836) (lf 123159866687700) (lf 123159866687700)) (lf 3391773))) (node (node (node (lf 1122439) (lf 3375461) (lf 1122439) (lf 1122439)) (node (lf 7046766629) (lf 9150539916047970631720) (lf 7046766629) (lf 7046766629)) (node (lf 5973352457) (lf 8634085150467459645526) (lf 5973352457) (lf 5973352457)) (node (lf 16040878279) (lf 7453277321781414592534) (lf 16040878279) (lf 16040878279))) (node (node (lf 5435957257) (lf 918826692289069096) (lf 5435957257) (lf 5435957257)) (node (lf 1062946280693858444) (lf 94564711612460) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14966972619) (lf 5903624711100845686792) (lf 14966972619) (lf 14966972619)) (node (lf 16040943823) (lf 8781650066171335786528) (lf 16040943823) (lf 16040943823))) (node (node (lf 2214764553) (lf 1116998269764829248) (lf 2214764553) (lf 2214764553)) (node (lf 1466515) (lf 1080992565509881962) (lf 1466515) (lf 1466515)) (node (lf 103367511432038389123694614) (lf 7453277314084833198088) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2039929) (lf 7969903263730184568880) (lf 2039929) (lf 2039929))) (node (node (lf 1008911880453062800) (lf 8265006121918684200988) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 35738356162593) (lf 9150548936441364922432) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832803997) (lf 7453232280287582666764) (lf 14832803997) (lf 14832803997)) (lf 3195179))) (node (node (node (lf 352267) (lf 3375473) (lf 352267) (lf 352267)) (node (lf 792726454291169416) (lf 864790096044884012) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 129206509461699) (lf 1080992560946430042) (lf 129206509461699) (lf 129206509461699)) (node (lf 62129454227497) (lf 7969903249436533407766) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1812111379) (lf 864785695515344940) (lf 1812111379) (lf 1812111379)) (node (lf 11745452199) (lf 100067638460470) (lf 11745452199) (lf 11745452199)) (node (lf 132505178595533) (lf 7453160220494521352200) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192074417) (lf 7010528451209908797478) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 18143888236557) (lf 1117010364661170262) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015642841239) (lf 9150503894947532996662) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798002144061571270) (lf 8560181037701221892104) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 210014640652350) (lf 7969885260326791331908) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 8338730055520019054755) (lf 774711500924616744) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624713411) (lf 954875277229064268) (lf 13624713411) (lf 13624713411)) (node (lf 15034212558) (lf 7453178241490100633620) (lf 15034212558) (lf 15034212558)) (lf 3211577))))) (node (node (node (node (node (lf 286725) (lf 3309887) (lf 286725) (lf 286725)) (node (lf 10773096719422698307588) (lf 9150359772062875484200) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15235342531) (lf 963882476483821644) (lf 15235342531) (lf 15235342531)) (node (lf 53332690018337) (lf 7453223277486374420500) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1663115) (lf 3506545) (lf 1663115) (lf 1663115)) (node (lf 1400875) (lf 1008905284121002028) (lf 1400875) (lf 1400875)) (node (lf 1053955576127045770) (lf 1117015860944076896) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 66528037642281) (lf 8781587010278994346006) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10403094675) (lf 100067638861878) (lf 10403094675) (lf 10403094675)) (node (lf 16040583343) (lf 1116992775226589238) (lf 16040583343) (lf 16040583343)) (node (lf 132506252353681) (lf 8781325793804024987656) (lf 132506252353681) (lf 132506252353681)) (node (lf 132506789224625) (lf 8560081975002093977638) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 33537319477269) (lf 136348502523994) (lf 33537319477269) (lf 33537319477269)) (node (lf 855784546461073558) (lf 8855392018564662329398) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9076798001593970114710) (lf 8560199052099731406856) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3252619) (lf 8560226106682844512324) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335435) (lf 3391821) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 819747497198403624) (lf 1368103) (lf 1368103)) (node (lf 116561454579844) (lf 9150666036628746534988) (lf 116561454579844) (lf 116561454579844)) (node (lf 1013431976714764448) (lf 8560262109091584475156) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 7527046286980976582794) (lf 3391869) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941055131685) (lf 7896071249239915102252) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510062301381) (lf 1103500665894404116) (lf 121510062301381) (lf 121510062301381)) (node (lf 130307900137643) (lf 8560199061995336056858) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 117108525670533) (lf 12080734308) (lf 117108525670533) (lf 117108525670533)) (node (lf 106114751766697) (lf 1080976072835465292) (lf 106114751766697) (lf 106114751766697)) (node (lf 14430134419) (lf 8560009900915381501960) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 8560199068592405823526) (lf 2023651) (lf 2023651))) (node (node (lf 990879889489035404) (lf 9150341751067296202780) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1405189058732671016) (lf 9150593966940080570422) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 729173) (lf 6124985642184786214924) (lf 729173) (lf 729173)) (lf 3326223))) (node (node (node (lf 13221568645) (lf 3440987) (lf 13221568645) (lf 13221568645)) (node (lf 2751782949) (lf 918826689000734760) (lf 2751782949) (lf 2751782949)) (node (lf 5436399625) (lf 1053958868151599188) (lf 5436399625) (lf 5436399625)) (node (lf 13134604253569890156580) (lf 8560027923010472411158) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 1433735) (lf 98966516621340) (lf 1433735) (lf 1433735)) (node (lf 97318390292621) (lf 8265096202707324796972) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302214727) (lf 5534653800828964536328) (lf 5302214727) (lf 5302214727)) (node (lf 7584211051) (lf 8191237162221244547104) (lf 7584211051) (lf 7584211051))) (node (node (lf 117657878806662) (lf 1053942377423388726) (lf 117657878806662) (lf 117657878806662)) (node (lf 1466419) (lf 12080414810) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406036) (lf 7969741112153366380552) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121147479) (lf 7969903260431649685546) (lf 8121147479) (lf 8121147479))) (node (node (lf 4362346513) (lf 1008905283047260188) (lf 4362346513) (lf 4362346513)) (node (lf 11732417495893667069982) (lf 954868680159297600) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 52232909840411) (lf 8559964867118130970636) (lf 52232909840411) (lf 52232909840411)) (lf 3195173))) (node (node (node (lf 73733) (lf 3539301) (lf 73733) (lf 73733)) (node (lf 89464347790445215167578120) (lf 1053934678895706152) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 12101532535098593296392) (lf 1117010363385938006) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 16040648871) (lf 7969849206241004863510) (lf 16040648871) (lf 16040648871))) (node (node (lf 10805715085) (lf 1008898684568207400) (lf 10805715085) (lf 10805715085)) (node (lf 7449485359) (lf 8634085127377715462188) (lf 7449485359) (lf 7449485359)) (node (lf 1712209) (lf 7969660047360073564168) (lf 1712209) (lf 1712209)) (node (lf 62129856913457) (lf 7231916400593078714404) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 270345) (lf 112159514984524) (lf 270345) (lf 270345)) (node (lf 134152566636692) (lf 7896071254737473241142) (lf 134152566636692) (lf 134152566636692)) (node (lf 135804653084887) (lf 7305793433487435923464) (lf 135804653084887) (lf 135804653084887)) (node (lf 136905708437720) (lf 8781650074967428808752) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 2886000675) (lf 8265060165114212745244) (lf 2886000675) (lf 2886000675)) (node (lf 106115691323553) (lf 1116998268757950528) (lf 106115691323553) (lf 106115691323553)) (node (lf 6510338139) (lf 7674755338759085572108) (lf 6510338139) (lf 6510338139)) (lf 3440941)))) (node (node (node (node (lf 286739) (lf 3547567) (lf 286739) (lf 286739)) (node (lf 99517145063587) (lf 954862088324022312) (lf 99517145063587) (lf 99517145063587)) (node (lf 1613893) (lf 9150548943038434689100) (lf 1613893) (lf 1613893)) (node (lf 1585320401457315872) (lf 7453340371076686266388) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 81000833945388945089052676) (lf 3424627) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 10994736874783114616842) (lf 1116991675178090540) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 42336231399437) (lf 1080992560946430052) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712081641) (lf 6051252716781923729434) (lf 16712081641) (lf 16712081641))) (node (node (lf 12013723795) (lf 105565197000768) (lf 12013723795) (lf 12013723795)) (node (lf 62126769446957) (lf 105565196599360) (lf 62126769446957) (lf 62126769446957)) (node (lf 8855446076609906966672) (lf 8781343808202534502408) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1085498367650955440) (lf 8781505954281794551846) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 88521223397525) (lf 136348502524004) (lf 88521223397525) (lf 88521223397525)) (node (lf 1107989974220062870) (lf 963870382527004726) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 66526426882133) (lf 8560226073697495678984) (lf 66526426882133) (lf 66526426882133)) (node (lf 3416479) (lf 7969930297422576746566) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597603) (lf 3342673) (lf 1597603) (lf 1597603)) (node (lf 10846928735012479320070) (lf 9150404808059149271080) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12027664488512300269574) (lf 8634040113371674230868) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1859683) (lf 8559982887014198624278) (lf 1859683) (lf 1859683))) (node (node (lf 385041) (lf 3506557) (lf 385041) (lf 385041)) (node (lf 24741897609229) (lf 8633941012189639344172) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886822541) (lf 1103503964563554326) (lf 130305886822541) (lf 130305886822541)) (node (lf 1071986469458690218) (lf 7453223284083444187168) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 954848892909928580) (lf 128654941184106) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 132504104607917) (lf 1008922876843917396) (lf 132504104607917) (lf 132504104607917)) (node (lf 48933972254741) (lf 7231862342004387381256) (lf 48933972254741) (lf 48933972254741)) (node (lf 1859763) (lf 8781695105466144456742) (lf 1859763) (lf 1859763))) (node (node (lf 6375612447) (lf 7822194192156302082076) (lf 6375612447) (lf 6375612447)) (node (lf 12013887643) (lf 8855491097756464660534) (lf 12013887643) (lf 12013887643)) (node (lf 8120967257) (lf 7231790286609372577804) (lf 8120967257) (lf 8120967257)) (lf 3293463))) (node (node (node (lf 11074183301) (lf 3318163) (lf 11074183301) (lf 11074183301)) (node (lf 57727649128487) (lf 8855355982071061905448) (lf 57727649128487) (lf 57727649128487)) (node (lf 5973352517) (lf 9150666041026793046100) (lf 5973352517) (lf 5973352517)) (node (lf 15638225063) (lf 7453232285785140805654) (lf 15638225063) (lf 15638225063))) (node (node (lf 1187857) (lf 1116978478555529244) (lf 1187857) (lf 1187857)) (node (lf 130304007577765) (lf 9150539918246993887276) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449731143) (lf 7231754255613330292744) (lf 7449731143) (lf 7449731143)) (node (lf 7449960495) (lf 8560181050895361425440) (lf 7449960495) (lf 7449960495))) (node (node (lf 1543675913) (lf 954868683179196480) (lf 1543675913) (lf 1543675913)) (node (lf 1482931) (lf 123157382725728) (lf 1482931) (lf 1482931)) (node (lf 1761367) (lf 7231889363602151653384) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 7969849220534656024624) (lf 7986667575) (lf 7986667575))) (node (node (lf 106113677893777) (lf 1116991674104348700) (lf 106113677893777) (lf 106113677893777)) (node (lf 12819292335) (lf 8855392024062220468288) (lf 12819292335) (lf 12819292335)) (node (lf 1558297154224209946) (lf 7305604284502109274124) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3227943))) (node (node (node (lf 79174032212100) (lf 3441003) (lf 79174032212100) (lf 79174032212100)) (node (lf 97318121824393) (lf 8855446054063609479208) (lf 97318121824393) (lf 97318121824393)) (node (lf 58829979607107) (lf 123152013983834) (lf 58829979607107) (lf 58829979607107)) (node (lf 1071984269831225510) (lf 7674728322658879438870) (lf 1071984269831225510) (lf 1071984269831225510))) (node (node (lf 11879456905) (lf 1080956277062172679) (lf 11879456905) (lf 11879456905)) (node (lf 4228243495) (lf 1116987273641754668) (lf 4228243495) (lf 4228243495)) (node (lf 62128917192783) (lf 5903633718300100444168) (lf 62128917192783) (lf 62128917192783)) (node (lf 1657386792662138928) (lf 7305793448880598712356) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1269787) (lf 1008922873824018516) (lf 1269787) (lf 1269787)) (node (lf 4228309031) (lf 8633941017687197483062) (lf 4228309031) (lf 4228309031)) (node (lf 135804250415255) (lf 8191237149027105013768) (lf 135804250415255) (lf 135804250415255)) (node (lf 25502318652) (lf 7674755366246876266558) (lf 25502318652) (lf 25502318652))) (node (node (lf 12013838499) (lf 8855446047466539712540) (lf 12013838499) (lf 12013838499)) (node (lf 106115624206496) (lf 9150593972437638709312) (lf 106115624206496) (lf 106115624206496)) (node (lf 6510338079) (lf 5903633724897170210836) (lf 6510338079) (lf 6510338079)) (lf 3211569)))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 1138821) (lf 1138821)) (node (lf 99517145063557) (lf 98967321608232) (lf 99517145063557) (lf 99517145063557)) (node (lf 6778691653) (lf 1080976068271882316) (lf 6778691653) (lf 6778691653)) (node (lf 123710025179345) (lf 7969876226739257507860) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 112711552868493) (lf 3408249) (lf 112711552868493) (lf 112711552868493)) (node (lf 11611234467) (lf 7896026213243641315372) (lf 11611234467) (lf 11611234467)) (node (lf 1495237412451287052) (lf 675614718748180488) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 136355549880488) (lf 7453250302382673575962) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 7748434236364146507923) (lf 116560313245780) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 91882494582086001678942224) (lf 1080969475765698624) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5839167571) (lf 6493974564656153624584) (lf 5839167571) (lf 5839167571)) (node (lf 974947) (lf 7969876236634862157862) (lf 974947) (lf 974947))) (node (node (lf 88521223348365) (lf 1117024658043895920) (lf 88521223348365) (lf 88521223348365)) (node (lf 8120705079) (lf 1008906378532306998) (lf 8120705079) (lf 8120705079)) (node (lf 6510288983) (lf 8781623031379431981064) (lf 6510288983) (lf 6510288983)) (node (lf 3195149) (lf 8191327257303536304202) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483101701) (lf 3473749) (lf 2483101701) (lf 2483101701)) (node (lf 12282306727) (lf 864783493472190504) (lf 12282306727) (lf 12282306727)) (node (lf 14430101703) (lf 116554944168020) (lf 14430101703) (lf 14430101703)) (node (lf 1925347) (lf 7305631311597431685142) (lf 1925347) (lf 1925347))) (node (node (lf 647215) (lf 3408255) (lf 647215) (lf 647215)) (node (lf 33538393350157) (lf 7896125292435443646508) (lf 33538393350157) (lf 33538393350157)) (node (lf 8707854109071898132620) (lf 1103492970789290026) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175177963) (lf 7969786161343779700768) (lf 16175177963) (lf 16175177963))) (node (node (lf 954862087519248516) (lf 136351522422795) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 132503030800529) (lf 1117009267901005908) (lf 132503030800529) (lf 132503030800529)) (node (lf 12544308436063486509076) (lf 8560027915313891016712) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 991349) (lf 7305793452179133595690) (lf 991349) (lf 991349))) (node (node (lf 4228112407) (lf 8633850931400998748188) (lf 4228112407) (lf 4228112407)) (node (lf 11946770586) (lf 7896125303430559924288) (lf 11946770586) (lf 11946770586)) (node (lf 136904298930391) (lf 7969660049559096819724) (lf 136904298930391) (lf 136904298930391)) (lf 3293467))) (node (node (node (lf 188423) (lf 3473761) (lf 188423) (lf 188423)) (node (lf 3288670245) (lf 954855486690852904) (lf 3288670245) (lf 3288670245)) (node (lf 5973254153) (lf 1080981565830021206) (lf 5973254153) (lf 5973254153)) (node (lf 16577798343) (lf 7453250300183650320406) (lf 16577798343) (lf 16577798343))) (node (node (lf 5435957261) (lf 819747500218302504) (lf 5435957261) (lf 5435957261)) (node (lf 1062946280693907620) (lf 8855401020266358947884) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14966989007) (lf 7969624018563054534664) (lf 14966989007) (lf 14966989007)) (node (lf 132507192090799) (lf 8560226086891635212320) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 188425) (lf 105562176782400) (lf 188425) (lf 188425)) (node (lf 12282388643) (lf 128654940913764) (lf 12282388643) (lf 12282388643)) (node (lf 52232641372183) (lf 8560054936911655288840) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023639) (lf 7453376415266868084784) (lf 2023639) (lf 2023639))) (node (node (lf 105563922071696) (lf 7527136358968959959068) (lf 105563922071696) (lf 105563922071696)) (node (lf 35738356260913) (lf 963875880085143616) (lf 35738356260913) (lf 35738356260913)) (node (lf 15101305037) (lf 7453205258689818394636) (lf 15101305037) (lf 15101305037)) (lf 3424553))) (node (node (node (lf 92368641532036) (lf 3285391) (lf 92368641532036) (lf 92368641532036)) (node (lf 128104984289445) (lf 9150638995239772962856) (lf 128104984289445) (lf 128104984289445)) (node (lf 113813212455107) (lf 128649974808666) (lf 113813212455107) (lf 113813212455107)) (node (lf 1908841) (lf 7969885235038023893014) (lf 1908841) (lf 1908841))) (node (node (lf 14027202705) (lf 98967589584907) (lf 14027202705) (lf 14027202705)) (node (lf 11879702695) (lf 918834391621926966) (lf 11879702695) (lf 11879702695)) (node (lf 7584096337) (lf 7010438362724686807048) (lf 7584096337) (lf 7584096337)) (node (lf 132507192107217) (lf 7674755351953225105444) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 85772310036618) (lf 117656804606038) (lf 85772310036618) (lf 85772310036618)) (node (lf 34638307680279) (lf 8265060179407863906358) (lf 34638307680279) (lf 34638307680279)) (node (lf 135804653068487) (lf 7674737322161552801800) (lf 135804653068487) (lf 135804653068487)) (node (lf 16376496348) (lf 8191327250706466537534) (lf 16376496348) (lf 16376496348))) (node (node (lf 15235080355) (lf 7084324435803647606824) (lf 15235080355) (lf 15235080355)) (node (lf 5033730115) (lf 8855491103254022799424) (lf 5033730115) (lf 5033730115)) (node (lf 105784551419033653416149022) (lf 7969669061156398088212) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3277107)))) (node (node (node (node (lf 1204359) (lf 3490121) (lf 1204359) (lf 1204359)) (node (lf 774711505958748292) (lf 7084369471799921393704) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 117111747289221) (lf 9150593979034708475980) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709890961569) (lf 7969903248337021779988) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 112711552966797) (lf 3506553) (lf 112711552966797) (lf 112711552966797)) (node (lf 15772016811) (lf 8633895976193365557292) (lf 15772016811) (lf 15772016811)) (node (lf 130306155323595) (lf 1103486372243030036) (lf 130306155323595) (lf 130306155323595)) (node (lf 1630363545429098570) (lf 7453376403172240179226) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 99516339626131) (lf 123157383012448) (lf 99516339626131) (lf 99516339626131)) (node (lf 132503030849709) (lf 112162266366028) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430150867) (lf 7453205256490795139080) (lf 14430150867) (lf 14430150867)) (node (lf 2023669) (lf 8191246172719034187814) (lf 2023669) (lf 2023669))) (node (node (lf 720662262378037388) (lf 6715371533333206204444) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 532521) (lf 1116992771199811638) (lf 532521) (lf 532521)) (node (lf 6510288981) (lf 5534689831825006821388) (lf 6510288981) (lf 6510288981)) (node (lf 3211535) (lf 8781650092559614853200) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2483200005) (lf 3424599) (lf 2483200005) (lf 2483200005)) (node (lf 12282355879) (lf 8855301938875533361192) (lf 12282355879) (lf 12282355879)) (node (lf 7047012421) (lf 1008922871475208276) (lf 7047012421) (lf 7047012421)) (node (lf 15772442787) (lf 8191075027137100775446) (lf 15772442787) (lf 15772442787))) (node (node (lf 1433745) (lf 3539327) (lf 1433745) (lf 1433745)) (node (lf 11068316686594672508940) (lf 8633995055385167888428) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 5436465227) (lf 999910175803162698) (lf 5436465227) (lf 5436465227)) (node (lf 16175177901) (lf 7305793446681575456800) (lf 16175177901) (lf 16175177901))) (node (node (lf 5838921751) (lf 954863185621057590) (lf 5838921751) (lf 5838921751)) (node (lf 8855234388183685070992) (lf 1053959972629332054) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 121510599237781) (lf 7231871349203642138632) (lf 121510599237781) (lf 121510599237781)) (node (lf 2007253) (lf 7453376411968333201450) (lf 2007253) (lf 2007253))) (node (node (lf 6509830175) (lf 918833290499686428) (lf 6509830175) (lf 6509830175)) (node (lf 4094009373) (lf 8633995066380284166208) (lf 4094009373) (lf 4094009373)) (node (lf 1117015867454570708) (lf 7231799293808627335180) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3440925))) (node (node (node (lf 1237127) (lf 3391845) (lf 1237127) (lf 1237127)) (node (lf 3288670217) (lf 963862685274521640) (lf 3288670217) (lf 3288670217)) (node (lf 7047094281) (lf 8855446079352376918102) (lf 7047094281) (lf 7047094281)) (node (lf 16040878247) (lf 7969786155846221561878) (lf 16040878247) (lf 16040878247))) (node (node (lf 3288604689) (lf 954855489039663144) (lf 3288604689) (lf 3288604689)) (node (lf 1433647) (lf 1053936877918961708) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 7231790284410349322248) (lf 16040714443) (lf 16040714443)) (node (lf 16040943791) (lf 6494001601647080685604) (lf 16040943791) (lf 16040943791))) (node (node (lf 270357) (lf 954875280248963148) (lf 270357) (lf 270357)) (node (lf 99517816152213) (lf 1117021362528911466) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110882003) (lf 7674638242969750470664) (lf 122610110882003) (lf 122610110882003)) (node (lf 13872496543863466164312) (lf 8191264192615101841456) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 123158188531856) (lf 864776897073512476) (lf 123158188531856) (lf 123158188531856)) (node (lf 4362575921) (lf 1008911876090445888) (lf 4362575921) (lf 4362575921)) (node (lf 14832738461) (lf 7453250294686092181516) (lf 14832738461) (lf 14832738461)) (lf 3244331))) (node (node (node (lf 614411) (lf 3408241) (lf 614411) (lf 614411)) (node (lf 1044931881915957412) (lf 918833291573428268) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 927853687049044106) (lf 1117021358502264922) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8121032805) (lf 8191264178321450680342) (lf 8121032805) (lf 8121032805))) (node (node (lf 3422724115) (lf 94564040146951) (lf 3422724115) (lf 3422724115)) (node (lf 12819226795) (lf 1008906384169500726) (lf 12819226795) (lf 12819226795)) (node (lf 132506252353743) (lf 7674521149379438624776) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507191877809) (lf 7453250308979743342630) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 15944730714125) (lf 123154362794074) (lf 15944730714125) (lf 15944730714125)) (node (lf 100617327796375) (lf 954863182601158710) (lf 100617327796375) (lf 100617327796375)) (node (lf 8191327264458147414166) (lf 8781541966586139164680) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 210014640521278) (lf 8560181070686570725444) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1351717) (lf 8264916056523206393896) (lf 1351717) (lf 1351717)) (node (lf 14161584323) (lf 8265096220299510841420) (lf 14161584323) (lf 14161584323)) (node (lf 123160269340878) (lf 6051252713483388846100) (lf 123160269340878) (lf 123160269340878)) (lf 3309885))))) (node (node (node (node (node (lf 155659) (lf 3350935) (lf 155659) (lf 155659)) (node (lf 88255274378863047984037892) (lf 819754099502661672) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14161633475) (lf 8265105227498765598796) (lf 14161633475) (lf 14161633475)) (node (lf 53332689952801) (lf 7453232284685629177876) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1155085) (lf 3539313) (lf 1155085) (lf 1155085)) (node (lf 58827026571307) (lf 98967590043692) (lf 58827026571307) (lf 58827026571307)) (node (lf 1679437) (lf 8855491120846208843872) (lf 1679437) (lf 1679437)) (node (lf 7584161833) (lf 8191327228716233981974) (lf 7584161833) (lf 7584161833))) (node (node (lf 12013707411) (lf 105565196386311) (lf 12013707411) (lf 12013707411)) (node (lf 1450033) (lf 918839889180065856) (lf 1450033) (lf 1450033)) (node (lf 1080987069898670284) (lf 5903651732698609958920) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1085498367919587536) (lf 7305766428382346068006) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10478020867438799962132) (lf 123154362826848) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1107989974220161190) (lf 9150539923744552026166) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1777753) (lf 8781559980984648679432) (lf 1777753) (lf 1777753)) (node (lf 3260675) (lf 8191327254005001420868) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597579) (lf 3440973) (lf 1597579) (lf 1597579)) (node (lf 88858040197222780681601030) (lf 819747497869492264) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 116561924366468) (lf 963886874530332756) (lf 116561924366468) (lf 116561924366468)) (node (lf 1013431976714698912) (lf 7305604289999667413014) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 7527046286980775231620) (lf 3416479) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 33538393350187) (lf 864785692495446060) (lf 33538393350187) (lf 33538393350187)) (node (lf 130306155323589) (lf 1103503964429336596) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407411765419) (lf 8191327230915257237530) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 117110136348821) (lf 128654940913671) (lf 117110136348821) (lf 117110136348821)) (node (lf 97318390276241) (lf 1117004869854494796) (lf 97318390276241) (lf 97318390276241)) (node (lf 963886882651390098) (lf 8781370829800298774536) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2023635) (lf 7969930279830390702118) (lf 2023635) (lf 2023635))) (node (node (lf 2214846491) (lf 810742501396021276) (lf 2214846491) (lf 2214846491)) (node (lf 12819259563) (lf 1053942375477182518) (lf 12819259563) (lf 12819259563)) (node (lf 8120901717) (lf 6272559594774731063308) (lf 8120901717) (lf 8120901717)) (lf 3227925))) (node (node (node (lf 10000375941) (lf 3473755) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241189) (lf 8265060171711282511912) (lf 57727112241189) (lf 57727112241189)) (node (lf 7047159879) (lf 1080980466318475348) (lf 7047159879) (lf 7047159879)) (node (lf 13134604255219358924836) (lf 6272640665065582018582) (lf 13134604255219358924836) (lf 13134604255219358924836))) (node (node (lf 1695879) (lf 819740903148535836) (lf 1695879) (lf 1695879)) (node (lf 95119232770189) (lf 954857685714108460) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989323) (lf 5682227753418909384712) (lf 6375989323) (lf 6375989323)) (node (lf 7584211023) (lf 8560172043696106668064) (lf 7584211023) (lf 7584211023))) (node (node (lf 963870385950048390) (lf 1080963975187660854) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3691405331) (lf 128654940913754) (lf 3691405331) (lf 3691405331)) (node (lf 9002984002601856041108) (lf 8191102041038283653128) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8121147447) (lf 8191264189316566958122) (lf 8121147447) (lf 8121147447))) (node (node (lf 6509830161) (lf 98966516301852) (lf 6509830161) (lf 6509830161)) (node (lf 12953575607) (lf 8265096213702441074752) (lf 12953575607) (lf 12953575607)) (node (lf 50033349713947) (lf 6051225687487578062860) (lf 50033349713947) (lf 50033349713947)) (lf 3227941))) (node (node (node (lf 139273) (lf 3342697) (lf 139273) (lf 139273)) (node (lf 97318121824421) (lf 1080956277062582312) (lf 97318121824421) (lf 97318121824421)) (node (lf 12101532535098593280008) (lf 8855491115348650704982) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 16577519783) (lf 8781505945485701529622) (lf 16577519783) (lf 16577519783))) (node (node (lf 11879456909) (lf 92368037249064) (lf 11879456909) (lf 11879456909)) (node (lf 3154468903) (lf 8855446056262632734764) (lf 3154468903) (lf 3154468903)) (node (lf 62127843434573) (lf 8191020976244990836744) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856716849) (lf 7453277329477995986980) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5972959241) (lf 1053954472319729740) (lf 5972959241) (lf 5972959241)) (node (lf 1499191) (lf 864791190053584950) (lf 1499191) (lf 1499191)) (node (lf 122610110881943) (lf 7453367386077380771848) (lf 122610110881943) (lf 122610110881943)) (node (lf 1121531563521933528) (lf 7453367415764194721854) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 3422904355) (lf 8265096193911231774748) (lf 3422904355) (lf 3422904355)) (node (lf 106115624206496) (lf 1008911876358930496) (lf 106115624206496) (lf 106115624206496)) (node (lf 53332690034719) (lf 7969903243938975268876) (lf 53332690034719) (lf 53332690034719)) (lf 3457325)))) (node (node (node (node (lf 548899) (lf 3211591) (lf 548899) (lf 548899)) (node (lf 99517413499043) (lf 963869287578779688) (lf 99517413499043) (lf 99517413499043)) (node (lf 55531042021443) (lf 1008918473160212556) (lf 55531042021443) (lf 55531042021443)) (node (lf 1585320401457250336) (lf 7305793440084505690132) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 81000834017446539126980612) (lf 3506547) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10994736874783047434250) (lf 7084369473998944649260) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 44535388872717) (lf 1117021358502264932) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175145129) (lf 7453205266386399789082) (lf 16175145129) (lf 16175145129))) (node (node (lf 14161207443) (lf 112162266251271) (lf 14161207443) (lf 14161207443)) (node (lf 62126769446953) (lf 1008911881727639616) (lf 62126769446953) (lf 62126769446953)) (node (lf 1080987069898670224) (lf 6051252706886319079432) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1085497268139327664) (lf 7305793449980110340134) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 88521223397517) (lf 136348770959460) (lf 88521223397517) (lf 88521223397517)) (node (lf 9076653868811560468630) (lf 8634040096878999814198) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973401685) (lf 8781587002582412951560) (lf 5973401685) (lf 5973401685)) (node (lf 3482023) (lf 8560226107782356140102) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7158066364012550996100) (lf 3375445) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100616656707747) (lf 7527136365566029725736) (lf 100616656707747) (lf 100616656707747)) (node (lf 118211393151171) (lf 8855401042256591503444) (lf 118211393151171) (lf 118211393151171)) (node (lf 7181475939) (lf 6051252714582900473878) (lf 7181475939) (lf 7181475939))) (node (node (lf 385035) (lf 3539325) (lf 385035) (lf 385035)) (node (lf 33538124898317) (lf 8855301941074556616748) (lf 33538124898317) (lf 33538124898317)) (node (lf 8707854109071898132676) (lf 1103492969715548186) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1071986469458493610) (lf 7453232291282698944544) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 954862087519248530) (lf 131953475846155) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 132503030833297) (lf 116560312959060) (lf 132503030833297) (lf 132503030833297)) (node (lf 12544308436063486623812) (lf 7305649318299359805448) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1728691) (lf 7453277332776530870314) (lf 1728691) (lf 1728691))) (node (node (lf 2080595991) (lf 7895981168451274506268) (lf 2080595991) (lf 2080595991)) (node (lf 12752142506) (lf 9150639002936354357302) (lf 12752142506) (lf 12752142506)) (node (lf 991321) (lf 7305577262904345001996) (lf 991321) (lf 991321)) (lf 3195163))) (node (node (node (lf 13221666949) (lf 3375457) (lf 13221666949) (lf 13221666949)) (node (lf 2751782921) (lf 9150503887250951602216) (lf 2751782921) (lf 2751782921)) (node (lf 7047094341) (lf 1008923970718351446) (lf 7047094341) (lf 7047094341)) (node (lf 16577847529) (lf 7969741119849947774998) (lf 16577847529) (lf 16577847529))) (node (node (lf 1140957193) (lf 98967321894952) (lf 1140957193) (lf 1140957193)) (node (lf 130304007577741) (lf 963864884297777196) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449862223) (lf 7305541231908302716936) (lf 7449862223) (lf 7449862223)) (node (lf 13503521126143666798638) (lf 7674755349754201849888) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 188437) (lf 963875882433953856) (lf 188437) (lf 188437)) (node (lf 12148170915) (lf 1053965470187470944) (lf 12148170915) (lf 12148170915)) (node (lf 48934106488855) (lf 7453250292487068925960) (lf 48934106488855) (lf 48934106488855)) (node (lf 2040055) (lf 7305793455477668479024) (lf 2040055) (lf 2040055))) (node (node (lf 123705863938193) (lf 7084369465202851627036) (lf 123705863938193) (lf 123705863938193)) (node (lf 105565935550638) (lf 9150539929242110165056) (lf 105565935550638) (lf 105565935550638)) (node (lf 1558295504352788506) (lf 7453178237092054122508) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3260711))) (node (node (node (lf 756683911430455428) (lf 3457387) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 128104984289447) (lf 9150593959243499175976) (lf 128104984289447) (lf 128104984289447)) (node (lf 99739700883462732043010058) (lf 1053965465221333082) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1108013066850189478) (lf 7969876227838769135638) (lf 1108013066850189478) (lf 1108013066850189478))) (node (node (lf 14026940553) (lf 1080956277062172683) (lf 14026940553) (lf 14026940553)) (node (lf 7449468967) (lf 9150638997438796218412) (lf 7449468967) (lf 7449468967)) (node (lf 6510223437) (lf 6051207670890045292552) (lf 6510223437) (lf 6510223437)) (node (lf 1657386792661942320) (lf 7674728330355460833316) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10404098780955983101962) (lf 116557293060180) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 4228309015) (lf 8855301946572114755638) (lf 4228309015) (lf 4228309015)) (node (lf 122609976631495) (lf 8560172030501967134728) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007277) (lf 7969903271426765963326) (lf 2007277) (lf 2007277))) (node (node (lf 15235063971) (lf 9150593952646429409308) (lf 15235063971) (lf 15235063971)) (node (lf 12953452704) (lf 1053947873035321408) (lf 12953452704) (lf 12953452704)) (node (lf 6376087639) (lf 6493929535256949604372) (lf 6376087639) (lf 6376087639)) (lf 3244337)))) (node (node (node (node (lf 1204357) (lf 3408201) (lf 1204357) (lf 1204357)) (node (lf 99517413499013) (lf 1053941280126353448) (lf 99517413499013) (lf 99517413499013)) (node (lf 55531042086981) (lf 1117004865827717196) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025179297) (lf 8560172037099036901396) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 95118293049477) (lf 3424633) (lf 95118293049477) (lf 95118293049477)) (node (lf 129204227498147) (lf 819749696221659180) (lf 129204227498147) (lf 129204227498147)) (node (lf 1495239061920055308) (lf 1103492968507588616) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1925227) (lf 7453277323980437848090) (lf 1925227) (lf 1925227))) (node (node (lf 1220629) (lf 116560313278548) (lf 1220629) (lf 1220629)) (node (lf 91882494649641645491159056) (lf 1116998272784728128) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 6107603027) (lf 7010483398720960593928) (lf 6107603027) (lf 6107603027)) (node (lf 974931) (lf 7453376409769309945894) (lf 974931) (lf 974931))) (node (node (lf 121506840682645) (lf 1117024658312331376) (lf 121506840682645) (lf 121506840682645)) (node (lf 450601) (lf 100062269751350) (lf 450601) (lf 450601)) (node (lf 8120901719) (lf 8560289124092278980616) (lf 8120901719) (lf 8120901719)) (node (lf 3244301) (lf 8191327260602071187536) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409392645) (lf 3490133) (lf 1409392645) (lf 1409392645)) (node (lf 100617059360931) (lf 8265006128515753967656) (lf 100617059360931) (lf 100617059360931)) (node (lf 963883583311200390) (lf 1053958868151517268) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1859779) (lf 7453205264187376533526) (lf 1859779) (lf 1859779))) (node (node (lf 81605370723245044590002182) (lf 3441023) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 33538124849165) (lf 918828888023990316) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707854107422429315212) (lf 1103489672657010736) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726093) (lf 7453340377673756033056) (lf 15906726093) (lf 15906726093))) (node (node (lf 1237015) (lf 136351522578552) (lf 1237015) (lf 1237015)) (node (lf 132504104607889) (lf 117659824504918) (lf 132504104607889) (lf 132504104607889)) (node (lf 119311307530437) (lf 6272640657369000624136) (lf 119311307530437) (lf 119311307530437)) (node (lf 958565) (lf 7453367404769078444074) (lf 958565) (lf 958565))) (node (node (lf 6375596055) (lf 8855211860285916020764) (lf 6375596055) (lf 6375596055)) (node (lf 104465551409306) (lf 918839883140268096) (lf 104465551409306) (lf 104465551409306)) (node (lf 136904298930389) (lf 8191020978444014092300) (lf 136904298930389) (lf 136904298930389)) (lf 3326235))) (node (node (node (lf 319495) (lf 3490145) (lf 319495) (lf 319495)) (node (lf 57727649128485) (lf 8634031081983163662376) (lf 57727649128485) (lf 57727649128485)) (node (lf 7046995977) (lf 1117010363385856086) (lf 7046995977) (lf 7046995977)) (node (lf 16577798311) (lf 8560054944608236683286) (lf 16577798311) (lf 16577798311))) (node (node (lf 2214731785) (lf 864783496492089384) (lf 2214731785) (lf 2214731785)) (node (lf 1062946280693907596) (lf 9150548925446248644652) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040730831) (lf 5534689829625983565832) (lf 16040730831) (lf 16040730831)) (node (lf 16175194319) (lf 8191327234213792120864) (lf 16175194319) (lf 16175194319))) (node (node (lf 5972877321) (lf 1053947874981527616) (lf 5972877321) (lf 5972877321)) (node (lf 12282388627) (lf 131953475846244) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151174) (lf 7231916385199915925512) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023607) (lf 7674737344151785357360) (lf 2023607) (lf 2023607))) (node (node (lf 123156108116112) (lf 7822284264148849655836) (lf 123156108116112) (lf 123156108116112)) (node (lf 4362592305) (lf 8634040102376557953088) (lf 4362592305) (lf 4362592305)) (node (lf 15101304989) (lf 7231862344203410636812) (lf 15101304989) (lf 15101304989)) (lf 3522857))) (node (node (node (lf 106507) (lf 3309935) (lf 106507) (lf 106507)) (node (lf 128104447385737) (lf 9150666016837537234984) (lf 128104447385737) (lf 128104447385737)) (node (lf 129206509478091) (lf 131948912345178) (lf 129206509478091) (lf 129206509478091)) (node (lf 66528037642341) (lf 8191246163922941165590) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7674638256168252833928) (lf 98967590363180) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819243183) (lf 954863188640956470) (lf 12819243183) (lf 12819243183)) (node (lf 101553901350691461298487312) (lf 7231799291609604079624) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 132507192107185) (lf 8191264186018032074788) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1286173) (lf 1080981567373705302) (lf 1286173) (lf 1286173)) (node (lf 34638307581975) (lf 918834386253217846) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976533143) (lf 7969885227341442498568) (lf 122609976533143) (lf 122609976533143)) (node (lf 7449862207) (lf 8781695118660283990078) (lf 7449862207) (lf 7449862207))) (node (node (lf 12013887651) (lf 7527046293573482151976) (lf 12013887651) (lf 12013887651)) (node (lf 5033746499) (lf 9150639008433912496192) (lf 5033746499) (lf 5033746499)) (node (lf 123710025162959) (lf 8559964871516177481748) (lf 123710025162959) (lf 123710025162959)) (lf 3309875)))) (node (node (node (node (lf 1335431) (lf 3195211) (lf 1335431) (lf 1335431)) (node (lf 810740302977712260) (lf 7527091329569755938856) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 116561924366530) (lf 1080976068271964236) (lf 116561924366530) (lf 116561924366530)) (node (lf 123709890896033) (lf 7969930269934786052116) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 6346382602072256233604) (lf 3187075) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 15771984035) (lf 9150404810258172526636) (lf 15771984035) (lf 15771984035)) (node (lf 114912724082829) (lf 1103489670777962516) (lf 114912724082829) (lf 114912724082829)) (node (lf 1630363545429098538) (lf 7674755346455666966554) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 117108525670547) (lf 123157382692875) (lf 117108525670547) (lf 117108525670547)) (node (lf 106114751783081) (lf 1008918478797406284) (lf 106114751783081) (lf 106114751783081)) (node (lf 14295916739) (lf 7674566185375712411656) (lf 14295916739) (lf 14295916739)) (node (lf 2007267) (lf 7674755353052736733222) (lf 2007267) (lf 2007267))) (node (node (lf 990879889489084564) (lf 7084306414808068325404) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8120705065) (lf 1008906378800791606) (lf 8120705065) (lf 8120705065)) (node (lf 66526963769429) (lf 5682263784414951669772) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244303) (lf 8560289168072744091736) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9463472261) (lf 3490135) (lf 9463472261) (lf 9463472261)) (node (lf 6715398561535624495238) (lf 9150449844055423057960) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4765294601) (lf 8634085149367948017748) (lf 4765294601) (lf 4765294601)) (node (lf 57731139018789) (lf 8560009908611962896406) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1695889) (lf 98966515712007) (lf 1695889) (lf 1695889)) (node (lf 11068316684945203691532) (lf 9150503889449974857772) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 5436465223) (lf 1103503968455868496) (lf 5436465223) (lf 5436465223)) (node (lf 15906480301) (lf 7453367399271520305184) (lf 15906480301) (lf 15906480301))) (node (node (lf 84023517546408279781031942) (lf 963870384875814966) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8855301943827497320592) (lf 1080981570393604182) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 119311307415701) (lf 7305658325498614562824) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007221) (lf 7674737340853250474026) (lf 2007221) (lf 2007221))) (node (node (lf 4362346525) (lf 954862087518715932) (lf 4362346525) (lf 4362346525)) (node (lf 1423172670715166748) (lf 8855355995265201438784) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 136354006221012) (lf 7453160222693544607756) (lf 136354006221012) (lf 136354006221012)) (lf 3490077))) (node (node (node (lf 1368199) (lf 3424613) (lf 1368199) (lf 1368199)) (node (lf 7046832169) (lf 8855401018067335692328) (lf 7046832169) (lf 7046832169)) (node (lf 7047159817) (lf 9150593984532266614870) (lf 7047159817) (lf 7047159817)) (node (lf 15235342503) (lf 8560081966206000955414) (lf 15235342503) (lf 15235342503))) (node (node (lf 5436088337) (lf 954855489308098600) (lf 5436088337) (lf 5436088337)) (node (lf 3288719403) (lf 1080958476085837868) (lf 3288719403) (lf 3288719403)) (node (lf 14966972615) (lf 7305577260705321746440) (lf 14966972615) (lf 14966972615)) (node (lf 1080995317913600174) (lf 7453232293481722200100) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 172041) (lf 954875280517398604) (lf 172041) (lf 172041)) (node (lf 134152566751396) (lf 1117024661063794800) (lf 134152566751396) (lf 134152566751396)) (node (lf 119311441748167) (lf 7969786148149640167432) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775456473) (lf 7969930285327948841008) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1335331) (lf 8633941003393546321948) (lf 1335331) (lf 1335331)) (node (lf 4362575905) (lf 105559827890240) (lf 4362575905) (lf 4362575905)) (node (lf 1008927826794610844) (lf 7453277316283856453644) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3260715))) (node (node (node (lf 1155211) (lf 3441009) (lf 1155211) (lf 1155211)) (node (lf 1044928033423917192) (lf 954862088592457772) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8634004080183119200394) (lf 1117024657037197402) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66527500738601) (lf 7969930271034297679894) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1812127763) (lf 94564040146955) (lf 1812127763) (lf 1812127763)) (node (lf 16040452267) (lf 100067638542390) (lf 16040452267) (lf 16040452267)) (node (lf 132506252353741) (lf 7969669054559328321544) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057856721) (lf 8560054953404329705510) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 33537051025429) (lf 131950455947354) (lf 33537051025429) (lf 33537051025429)) (node (lf 105015642742935) (lf 8265096208204882935862) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571222) (lf 7674755336560062316552) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 210014103650366) (lf 8560199085085080240196) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 55528088969251) (lf 774711501595705384) (lf 55528088969251) (lf 55528088969251)) (node (lf 15235326147) (lf 954875277900152908) (lf 15235326147) (lf 15235326147)) (node (lf 14967029966) (lf 7453205263087864905748) (lf 14967029966) (lf 14967029966)) (lf 3211583))))) (node (node (node (node (node (lf 286731) (lf 3408193) (lf 286731) (lf 286731)) (node (lf 10773348921001831055364) (lf 864790095776448552) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15235375299) (lf 963882477154910284) (lf 15235375299) (lf 15235375299)) (node (lf 53332287299617) (lf 7453250299084138692628) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 42334217805837) (lf 3359091) (lf 42334217805837) (lf 42334217805837)) (node (lf 10994466657705893576714) (lf 1053941280394788908) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 44535388921925) (lf 9150639026026098540640) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121032745) (lf 8560262110191096102934) (lf 8121032745) (lf 8121032745))) (node (node (lf 14161191059) (lf 105565196968000) (lf 14161191059) (lf 14161191059)) (node (lf 35737416605737) (lf 954868686199095360) (lf 35737416605737) (lf 35737416605737)) (node (lf 1008921229322190992) (lf 7453178234893030866952) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1085498367919587504) (lf 7453340380972290916390) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10478020867438799962124) (lf 1117015861950873696) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1107989974220161174) (lf 963870381855916086) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332287348821) (lf 7969930263337716285448) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293443) (lf 8560262135479863541828) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335443) (lf 3457357) (lf 1335443) (lf 1335443)) (node (lf 10846892702916925472774) (lf 8633895973994342301736) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1630279) (lf 8265105231896812109908) (lf 1630279) (lf 1630279)) (node (lf 1013431976446263456) (lf 7453178242589612261398) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 139271) (lf 3441021) (lf 139271) (lf 139271)) (node (lf 26941055131661) (lf 8265006130714777223212) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724033677) (lf 1103512760522489876) (lf 114912724033677) (lf 114912724033677)) (node (lf 129207851638955) (lf 6125057710773940551712) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 117110136283269) (lf 128654941151338) (lf 117110136283269) (lf 117110136283269)) (node (lf 132503030833321) (lf 963886880570130516) (lf 132503030833321) (lf 132503030833321)) (node (lf 1744981) (lf 6125057697579801018376) (lf 1744981) (lf 1744981)) (node (lf 2023603) (lf 8191291208715307974694) (lf 2023603) (lf 2023603))) (node (node (lf 2214846487) (lf 6715389547731715719196) (lf 2214846487) (lf 2214846487)) (node (lf 12819259547) (lf 1080963973644058678) (lf 12819259547) (lf 12819259547)) (node (lf 8120967257) (lf 6493920523659648335884) (lf 8120967257) (lf 8120967257)) (lf 3227927))) (node (node (node (lf 11074117765) (lf 3490139) (lf 11074117765) (lf 11074117765)) (node (lf 3288670247) (lf 918826689671823400) (lf 3288670247) (lf 3288670247)) (node (lf 5973270537) (lf 1117009263874310228) (lf 5973270537) (lf 5973270537)) (node (lf 16040927459) (lf 7231871356900223533078) (lf 16040927459) (lf 16040927459))) (node (node (lf 1695919) (lf 864776899422322716) (lf 1695919) (lf 1695919)) (node (lf 130303739125925) (lf 8634031084182186917932) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449731147) (lf 5903588682303826657288) (lf 7449731147) (lf 7449731147)) (node (lf 7584210991) (lf 7453376406470775062560) (lf 7584210991) (lf 7584210991))) (node (node (lf 117659959222406) (lf 1116992772206690358) (lf 117659959222406) (lf 117659959222406)) (node (lf 1378131176212152338) (lf 131953475846234) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 9003002017000365523092) (lf 8560036922513145774088) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 974935) (lf 8560199070791429079082) (lf 974935) (lf 974935))) (node (node (lf 6510092321) (lf 1053941279321047068) (lf 6510092321) (lf 6510092321)) (node (lf 12953575599) (lf 954868680830386240) (lf 12953575599) (lf 12953575599)) (node (lf 1558297154224275530) (lf 6272586616372495335436) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3162407))) (node (node (node (lf 335881) (lf 3359083) (lf 335881) (lf 335881)) (node (lf 92919941079177) (lf 1116985074618417192) (lf 92919941079177) (lf 92919941079177)) (node (lf 1663051) (lf 9150639020528540401750) (lf 1663051) (lf 1663051)) (node (lf 1108016365787955398) (lf 7305793441184017317910) (lf 1108016365787955398) (lf 1108016365787955398))) (node (node (lf 14026940557) (lf 92368305684520) (lf 14026940557) (lf 14026940557)) (node (lf 4228243499) (lf 1053936877919043628) (lf 4228243499) (lf 4228243499)) (node (lf 6510223439) (lf 8559955857719852957704) (lf 6510223439) (lf 6510223439)) (node (lf 62129454063665) (lf 7674638258362913259556) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 729121) (lf 1080976070084001868) (lf 729121) (lf 729121)) (node (lf 3691405351) (lf 8265006136212335362102) (lf 3691405351) (lf 3691405351)) (node (lf 135804250415303) (lf 7674728314962298044424) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905574121688) (lf 8560172060188781084734) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 11208532131) (lf 1008892085149630492) (lf 11208532131) (lf 11208532131)) (node (lf 12953567408) (lf 8634085138372831739968) (lf 12953567408) (lf 12953567408)) (node (lf 6510338135) (lf 8191264172823892541452) (lf 6510338135) (lf 6510338135)) (lf 3522861)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227975) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413531813) (lf 98967321526312) (lf 99517413531813) (lf 99517413531813)) (node (lf 5704884293) (lf 112156897656908) (lf 5704884293) (lf 5704884293)) (node (lf 1585320401054597152) (lf 7453367392674450538516) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 95118293082253) (lf 3252619) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745468587) (lf 7527091331768779194412) (lf 11745468587) (lf 11745468587)) (node (lf 1495239061920104516) (lf 1117024657037197412) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16712016041) (lf 7453223280784909303834) (lf 16712016041) (lf 16712016041))) (node (node (lf 12013756563) (lf 112162266251275) (lf 12013756563) (lf 12013756563)) (node (lf 91880723694654925561987088) (lf 105565196681280) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1080987069898653840) (lf 6125039683181291503624) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 974965) (lf 7453367402570055188518) (lf 974965) (lf 974965))) (node (node (lf 86322065875085) (lf 1117021359509012586) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362526761) (lf 8855401025763917086774) (lf 4362526761) (lf 4362526761)) (node (lf 6510288983) (lf 8191327221019652587528) (lf 6510288983) (lf 6510288983)) (node (lf 3514795) (lf 8191327255104513048646) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1089541) (lf 3391829) (lf 1089541) (lf 1089541)) (node (lf 11342766243) (lf 7822284270745919422504) (lf 11342766243) (lf 11342766243)) (node (lf 13893165251) (lf 9150548947436481200212) (lf 13893165251) (lf 13893165251)) (node (lf 6778806339) (lf 7010483406417541988374) (lf 6778806339) (lf 6778806339))) (node (node (lf 385031) (lf 3359103) (lf 385031) (lf 385031)) (node (lf 33538393350181) (lf 9150449846254446313516) (lf 33538393350181) (lf 33538393350181)) (node (lf 8117504253868195217548) (lf 1103492970520854566) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1062978719843958954) (lf 7453250305681208459296) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 954862087049461892) (lf 131953476067440) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 106114751733905) (lf 1053958873117704276) (lf 106114751733905) (lf 106114751733905)) (node (lf 12544308436063486623764) (lf 7453223270889304653832) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1108019663920054450) (lf 7453340383171314171946) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 4228112411) (lf 8264916049926136627228) (lf 4228112411) (lf 4228112411)) (node (lf 12752142490) (lf 9150666024534118629430) (lf 12752142490) (lf 12752142490)) (node (lf 123709622509781) (lf 7453151215494289850380) (lf 123709622509781) (lf 123709622509781)) (lf 3244315))) (node (node (node (lf 13221798021) (lf 3408225) (lf 13221798021) (lf 13221798021)) (node (lf 7046766631) (lf 954855486019764264) (lf 7046766631) (lf 7046766631)) (node (lf 5436383241) (lf 117654455795798) (lf 5436383241) (lf 5436383241)) (node (lf 16040927431) (lf 8191102048734865047574) (lf 16040927431) (lf 16040927431))) (node (node (lf 2214731789) (lf 98967321116683) (lf 2214731789) (lf 2214731789)) (node (lf 130303739076749) (lf 8265105209906579554348) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448523) (lf 7453115184498247565320) (lf 14027448523) (lf 14027448523)) (node (lf 16175194347) (lf 7969903254934091546656) (lf 16175194347) (lf 16175194347))) (node (node (lf 2214780937) (lf 105559156588551) (lf 2214780937) (lf 2214780937)) (node (lf 12148170899) (lf 1080987067951743072) (lf 12148170899) (lf 12148170899)) (node (lf 52232641470535) (lf 7674611221371986198536) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712130775) (lf 7453367408067613327408) (lf 16712130775) (lf 16712130775))) (node (node (lf 123708011454621) (lf 8264961085922410414108) (lf 123708011454621) (lf 123708011454621)) (node (lf 1581121) (lf 963875879414054976) (lf 1581121) (lf 1581121)) (node (lf 12765570287405265141786) (lf 7674539165976971395084) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3309863))) (node (node (node (lf 92368171745412) (lf 3506539) (lf 92368171745412) (lf 92368171745412)) (node (lf 128104447402121) (lf 1080956277062664232) (lf 128104447402121) (lf 128104447402121)) (node (lf 99740291179273090748661770) (lf 1080987063388209242) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1108016365787725990) (lf 8560172038198548529174) (lf 1108016365787725990) (lf 1108016365787725990))) (node (node (lf 11879587985) (lf 1116985075625295912) (lf 11879587985) (lf 11879587985)) (node (lf 7449600047) (lf 9150666019036560490540) (lf 7449600047) (lf 7449600047)) (node (lf 7583965261) (lf 6124994647185017716744) (lf 7583965261) (lf 7583965261)) (node (lf 1657386792259289136) (lf 8191237164420267802660) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 10404368998033136959498) (lf 1080980467862077524) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 3691307031) (lf 9150449851752004452406) (lf 3691307031) (lf 3691307031)) (node (lf 122609976631447) (lf 8781532959386884407304) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007261) (lf 8191264200311683235902) (lf 2007261) (lf 2007261))) (node (node (lf 11476983971) (lf 1080949679992897564) (lf 11476983971) (lf 11476983971)) (node (lf 1597507) (lf 1080969471202197568) (lf 1597507) (lf 1597507)) (node (lf 6376087631) (lf 7305586274501646270484) (lf 6376087631) (lf 6376087631)) (lf 3260721)))) (node (node (node (node (lf 1335429) (lf 3424585) (lf 1335429) (lf 1335429)) (node (lf 6641602578041397330052) (lf 1080962877890625576) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 55531042021381) (lf 1008918473428697164) (lf 55531042021381) (lf 55531042021381)) (node (lf 123710025113761) (lf 7674737328758622568468) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 112710479093893) (lf 3449251) (lf 112710479093893) (lf 112710479093893)) (node (lf 15772000427) (lf 8264961094718503436332) (lf 15772000427) (lf 15772000427)) (node (lf 114912724082885) (lf 1103463281961631756) (lf 114912724082885) (lf 114912724082885)) (node (lf 61030076801099) (lf 7453340374375221149722) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 5704491029) (lf 117659824873558) (lf 5704491029) (lf 5704491029)) (node (lf 97318524526761) (lf 954875283268862028) (lf 97318524526761) (lf 97318524526761)) (node (lf 6107619411) (lf 7231844327605877866504) (lf 6107619411) (lf 6107619411)) (node (lf 811091) (lf 7674737338654227218470) (lf 811091) (lf 811091))) (node (node (lf 121506840682637) (lf 6346436651858344083484) (lf 121506840682637) (lf 121506840682637)) (node (lf 8120623145) (lf 1053942375477100598) (lf 8120623145) (lf 8120623145)) (node (lf 729175) (lf 8781650052977196253192) (lf 729175) (lf 729175)) (node (lf 3293453) (lf 8560262142076933308496) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483134469) (lf 3359063) (lf 2483134469) (lf 2483134469)) (node (lf 11745419427) (lf 864783494143279144) (lf 11745419427) (lf 11745419427)) (node (lf 5436399685) (lf 1080980466318393428) (lf 5436399685) (lf 5436399685)) (node (lf 1859747) (lf 7674566193072293806102) (lf 1859747) (lf 1859747))) (node (node (lf 1187979) (lf 3473791) (lf 1187979) (lf 1187979)) (node (lf 11068316686594672508964) (lf 8265060173910305767468) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 8707854109071898083468) (lf 1103492971191943216) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726061) (lf 7969849211738563002400) (lf 15906726061) (lf 15906726061))) (node (node (lf 5838659603) (lf 864791193073483830) (lf 5838659603) (lf 5838659603)) (node (lf 7084346957107568115856) (lf 1008923976355545174) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 119311307530389) (lf 6494001586253917896712) (lf 119311307530389) (lf 119311307530389)) (node (lf 958549) (lf 7674728333653995716650) (lf 958549) (lf 958549))) (node (node (lf 6375858207) (lf 819754098697355292) (lf 6375858207) (lf 6375858207)) (node (lf 4362575917) (lf 8265060184905422045248) (lf 4362575917) (lf 4362575917)) (node (lf 1117015867454570708) (lf 8559955859918876213260) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3375389))) (node (node (node (lf 581639) (lf 3514795) (lf 581639) (lf 581639)) (node (lf 2751766537) (lf 8855392010868080934952) (lf 2751766537) (lf 2751766537)) (node (lf 7047159889) (lf 1008923970986836054) (lf 7047159889) (lf 7047159889)) (node (lf 15637995687) (lf 7305703369191469744150) (lf 15637995687) (lf 15637995687))) (node (node (lf 3288473609) (lf 918826692020633640) (lf 3288473609) (lf 3288473609)) (node (lf 1062944631225090188) (lf 1008900880974168108) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13893198023) (lf 5682263782215928414216) (lf 13893198023) (lf 13893198023)) (node (lf 16175194287) (lf 8560262115688654241824) (lf 16175194287) (lf 16175194287))) (node (node (lf 729111) (lf 1080969472745799744) (lf 729111) (lf 729111)) (node (lf 1466531) (lf 136351522422884) (lf 1466531) (lf 1466531)) (node (lf 103367511432038939215151126) (lf 7305703361494888349704) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577650871) (lf 7674755358550294872112) (lf 16577650871) (lf 16577650871))) (node (node (lf 123158188531868) (lf 7896071240443822080028) (lf 123158188531868) (lf 123158188531868)) (node (lf 4362592289) (lf 8855401031261475225664) (lf 4362592289) (lf 4362592289)) (node (lf 14832804045) (lf 7453223273088327909388) (lf 14832804045) (lf 14832804045)) (lf 3162411))) (node (node (node (lf 221195) (lf 3342703) (lf 221195) (lf 221195)) (node (lf 128104984289417) (lf 819754099771097132) (lf 128104984289417) (lf 128104984289417)) (node (lf 129206375243971) (lf 136347495727194) (lf 129206375243971) (lf 129206375243971)) (node (lf 7584161893) (lf 7674755344256643710998) (lf 7584161893) (lf 7584161893))) (node (node (lf 1204243) (lf 819749699241558060) (lf 1204243) (lf 1204243)) (node (lf 16040468655) (lf 963870387895713846) (lf 16040468655) (lf 16040468655)) (node (lf 123709085573325) (lf 7305586267904576503816) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192074449) (lf 8560226089090658467876) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 18143888236565) (lf 1117010364392734806) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015642841255) (lf 8633995060882726027318) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804653068439) (lf 8191246156226359771144) (lf 135804653068439) (lf 135804653068439)) (node (lf 210014640652382) (lf 7674737355146901635140) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 15235113123) (lf 7822194198753371848744) (lf 15235113123) (lf 15235113123)) (node (lf 13356277955) (lf 9150666030031676768320) (lf 13356277955) (lf 13356277955)) (node (lf 15034212566) (lf 6051225691885624573972) (lf 15034212566) (lf 15034212566)) (lf 3178809)))) (node (node (node (node (lf 1597575) (lf 3342667) (lf 1597575) (lf 1597575)) (node (lf 810742502000967812) (lf 7822239234749645635624) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 954875284410613892) (lf 1117004865827799116) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 123709622460577) (lf 8191291198819703324692) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 7526974222789667537028) (lf 3219847) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8633859947400709554314) (lf 7527136367765052981292) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121509793849541) (lf 1103492969312894996) (lf 121509793849541) (lf 121509793849541)) (node (lf 1630363545428901930) (lf 7969903251635556663322) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 117110136283283) (lf 12080414727) (lf 117110136283283) (lf 117110136283283)) (node (lf 132503030849705) (lf 112162266447948) (lf 132503030849705) (lf 132503030849705)) (node (lf 14295916691) (lf 7969714090555602108424) (lf 14295916691) (lf 14295916691)) (node (lf 2007251) (lf 7969903258232626429990) (lf 2007251) (lf 2007251))) (node (node (lf 990879889489084556) (lf 8264898035527627112476) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 991297) (lf 8634085132875273601078) (lf 991297) (lf 991297)) (node (lf 6510288981) (lf 5903624713299868942348) (lf 6510288981) (lf 6510288981)) (node (lf 3260687) (lf 8781650096957661364312) (lf 3260687) (lf 3260687)))) (node (node (node (lf 10000343173) (lf 3359067) (lf 10000343173) (lf 10000343173)) (node (lf 1384489) (lf 7822338313941447966760) (lf 1384489) (lf 1384489)) (node (lf 5973352519) (lf 8855446078252865290324) (lf 5973352519) (lf 5973352519)) (node (lf 13134604255219359170628) (lf 7674584207470803320854) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 1433739) (lf 98966516588572) (lf 1433739) (lf 1433739)) (node (lf 11068316686594672459788) (lf 7896161321232462676012) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 6376005711) (lf 1103509466550960216) (lf 6376005711) (lf 6376005711)) (node (lf 1080994218401956012) (lf 7674728328156437577760) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 118209782145171) (lf 1008906381149601846) (lf 118209782145171) (lf 118209782145171)) (node (lf 8855301943827497287824) (lf 1117010367412633686) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 121510330671253) (lf 7453232278088559411208) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023543) (lf 8781541985277836836906) (lf 2023543) (lf 2023543))) (node (node (lf 6509830173) (lf 963869286773473308) (lf 6509830173) (lf 6509830173)) (node (lf 1564735) (lf 9150503900445091135552) (lf 1564735) (lf 1564735)) (node (lf 136354476007638) (lf 7674521151578461880332) (lf 136354476007638) (lf 136354476007638)) (lf 3522845))) (node (node (node (lf 1630343) (lf 3457381) (lf 1630343) (lf 1630343)) (node (lf 57727649128457) (lf 9150548923247225389096) (lf 57727649128457) (lf 57727649128457)) (node (lf 12101532535098593296452) (lf 1053959967663226966) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 16577847495) (lf 7305766419586253045782) (lf 16577847495) (lf 16577847495))) (node (node (lf 5436219409) (lf 963862688294420520) (lf 5436219409) (lf 5436219409)) (node (lf 3288719399) (lf 1116987273641672748) (lf 3288719399) (lf 3288719399)) (node (lf 16040714439) (lf 7453151213295266594824) (lf 16040714439) (lf 16040714439)) (node (lf 1974385) (lf 8560036937906308562980) (lf 1974385) (lf 1974385))) (node (node (lf 5972860937) (lf 1008918476045942860) (lf 5972860937) (lf 5972860937)) (node (lf 134152566751380) (lf 7527136373262611120182) (lf 134152566751380) (lf 134152566751380)) (node (lf 119311441748119) (lf 8560081958509419560968) (lf 119311441748119) (lf 119311441748119)) (node (lf 1121531563521933528) (lf 8560262124484747264048) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 2617548835) (lf 8855301932278463594524) (lf 2617548835) (lf 2617548835)) (node (lf 4362477601) (lf 1053947873035239488) (lf 4362477601) (lf 4362477601)) (node (lf 1826911) (lf 7453340366678639755276) (lf 1826911) (lf 1826911)) (lf 3309867))) (node (node (node (lf 1269899) (lf 3457393) (lf 1269899) (lf 1269899)) (node (lf 1044931881915957384) (lf 963869287847215148) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1053955576194228362) (lf 1053965465221365856) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 7047258153) (lf 8191291199919214952470) (lf 7047258153) (lf 7047258153))) (node (node (lf 3422773267) (lf 1116987274648551468) (lf 3422773267) (lf 3422773267)) (node (lf 12819226791) (lf 1053942380443287606) (lf 12819226791) (lf 12819226791)) (node (lf 123709085556881) (lf 8191029983444245594120) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507057856689) (lf 7453277330577507614758) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 33537051025421) (lf 131950724382810) (lf 33537051025421) (lf 33537051025421)) (node (lf 135802505322663) (lf 954863183272247350) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076770979996205891734) (lf 7969903241739952013320) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3195139) (lf 7969930296323065118788) (lf 3195139) (lf 3195139))) (node (node (lf 55528357437477) (lf 8633850937998068514856) (lf 55528357437477) (lf 55528357437477)) (node (lf 13624729795) (lf 8855392030659290234956) (lf 13624729795) (lf 13624729795)) (node (lf 1843297) (lf 7674566191972782178324) (lf 1843297) (lf 1843297)) (lf 3244351))))))
set_option maxRecDepth 524288 in
private def p38525 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10c7e845c58b8a3f0a89dc03d1ffd44e60208fd08f3f1e7c05a513781e6134406451358a2e3f1a899c0f32263134c06450c3a1860232036c27700d944be01e8fee80e7010c13b807280d70324009806aa25b18542bf512b82ea074a114c229016944a61729096a24f03cc8915125901a207644f881ca247020417880c888ff020c23f432d865a0322890c0ef03a9120e0418482a23f017417980c8a23b00c4046511b8a0203223d1c7a301691e663cc80b4a16f42dc05a4889914a222438c51198e060cfa3f8c3d9062908a63f88228900321cc400511785924296381833a8eff003c05a90a50efd445642587dea227016c2b28142a22306bc03b9110902720144095111878605b4401884b0f65430e86180b48f371e6c05a510f8a2e17842e4508b80ba422a143c079050d443643987dca2171f7c4258796a21301f407282c921a1441e08b89c6a20b06e41f4510385e608f2880c3bf07d1428e02d90a28f1f1e3c41a508b85e6422a87fc8b3108322944204895912e225287ec7a1016943ee41e8857117120be452882ea02b1a3438647d78fae405418750cf85ca433a3c1c7830fb543e63a385e70ef543de84783eca1eb00f40708feca11f038c84748af916222bc83c50f3808201ba878c4d5019143be27085f8a1db00fc03750c181c24302875c0b5214a1f6285dc89d0fad409e02090268f071e0c3e590baa1d3078c11550e780aa08a2872c88f0f951e9e02980b50f4e04f2871c0f10c3e076a870c3f9096d437e3ec90b106251e4e44f8792a1bb424c1894fc38e321dac7e18886a1b7435c3bd50d98e6641e486bc76b1f8622ba86acfb310b1428638c90a110b1434e8038640914f229c3b550d1808e0272867c07900aa078c85d82890f92433644f87d88fe31fc43e550cb839e0fb2864c0552175431e2089008a18b02d404590c38f3222743c850c180fa00f404e479d8f3a02d2407c88f101d42fe3e7884b102142f626c85fca177078c113509f80b2427a85cc3f50aa610aa85bc79d0f061f2c11350b5807e3fba7eec0411fb942ce044830f0f2642c644f87eaa15f00fc0748072a15b020c855c4cf01911e9e3d387f1911e1e723c4c7890fe1423e03e8193211d42a643987b0a14f22743e3406980b201a23d6c89f0f59429644f879aa14704040a047a98f5221cc3e650a19162221a84fc03d00d542761198388a003020c800509b8f121f3a84cc69b10d322cc110c8a510d1086610c80170441425e0f18224a12b0c3c849c0b50fd222743cc509184e60fb2847c0450139423602e82ff2117079c11e406f80b201ba844c8b710ff1bac3c6c78d10fd421e3a087791f6b3ed43ad4fd580863f52842c4e30959420e26e85fca103137431050358b4e13cc34090348ec71cec2d88762a0ff07c40f9872ea083176c820478f8f1e226a54cc399153141f639d8772a0eb0cc483a507b837e182a83cc7410ef541de3ad87330f16224a838c73d20e141d60dc83ec914322843b5507391461822838c34906bd41be3a8905ca0db182c451c84f0f171e2c451876aa0d7417c305475f8e721d7a834d0050059419e0e385930c15418e39c851b0b62418a832c7490ef5418e0928542a0c3182482fc82f114a213a82ec7390ec5222e4458718907f140438447bb8f7620c644b88308f6f20fc45887b6a0b7019c2cb8cfca0b31ce4345874d0ec1415e4169055916220fa829c83f116222423afc68b0ebd41460e78628a09f1724826c7191086225c445504b905a20de4588836a0930ebc1d88357053d411e1f59045866a0c840645043877e1df2820c1cb0122067a81fc74b0b2640f609d8556a0771c747e4503985f20a7a81bc7770dd222bc4588878a06b1d6c819c6090a1f225444b88508a0b141405e850ea0631cdc2c485130a5940be00a8029083d07ae0f581e9076540b61d783b3205702040f482fb053d044e2ba856d022540a62e881d4a04f016413a806ea04b174c0ea502386b60414094458187fe1602810c08309ae0ffc241435d8e7a0d7280fc10102514076324872ea037406c6c384411ae9406e8088d8b088a35ca80cc129004e087280bc3130f8e405644e87e8a02702f40ea501188ae10fc6bc500f8c92194c397500d86960d72805c0c1018a00b2804c7350c8a401e3b5885d112e229a802c1eb03da1cba801c05f09ae10d2800c4d909053ffe02c80f100d53ff607481d29ff71c1438682f71ff313840644ff78ba612ca7fac7230e5215f27f9c4bb09e918362f1860c9fe303a40ea4fef81d23fb602c806a9fd704040954fe98ba612da7f3c6bd0ee51d9e39c87669fcb185c7f1c4d30a193f86349874d0ec53f7e02c80eb04e201b27eec05904ea01b22c0c08309ae11ea2bdc5810e4a15ea7edc61d0ee53f663a9857c9f9f020c1fc8fce9faf13442864fd580b203b40364fd38c2e134c2fc4fd180b203b40354fcf892e133c23d4fcd89a210d27e5c71f1f93176c3b94fc788d2171c7e2c76b107e3f0e45888a09f83224c42dc8a510b53efe15b876b0fca22044544fbd8e3e3eee35e8fb98ba61dca7dbc4690b993ed64488fb3916222ba088c11102e53ec639487250cda199c180823c9f5f2f2c1db8ac89f5b0ee41dd8aac936b277c1db89b49f57147428f802c9f530c2c3774fa78bc2145c2e34fa586160ada3adc7330eb53e8e27784f31835) (ReplayFast.packedGroup 6 0x77c1588202a05303a4811d0231dc240960208feca047034416f803703be0ac411287c9214e1e4c3f48089061e05d41e78ffca037052c046836503c60b7c14687db21ca091c1124eb5a1ca44a23e5c14b21ea3ad47a487cb1d293ad687a8eb51a9a434465990112219406630a861f1e8a12fc7a05011808a455275ac14b21ea3ad404647fd851a43343fe4fad86ca26d27d2c1012046050c3ab83849e4f05747054eb586ca45340f182df136b44a4458c7c9219a0a323eec4eb1e810e2e07c842887070e0c393838a829702341b28e911e0e3bec77f82e702963764153828b0fba20041ea915c82973c1c77d8eff011a0d9487a8d3f02961ec60b18eac82973a440d787b10296064c702414b9d2206bc0a587b181c60b9c0e987b1079e057e3ee88010785052e74880f901c6052c72580d700a206bc173807702ea05b488887ad079e3ad43cd81db028612e4014815f086a3c7c78a85fd0c3e13242218f268faf0b743eb48ad80ea42ca455c075218522a602a90b68453015411448a5807e3fb2214c2e708511fc617087f0913f015c874489d898a42e244bc6732035223e2ed9024911b1764814488b80964062036c05f00d9221e02f9136910301d488e487788b24042321c7350c8505b603b816c844b0154112428980f20a220b7c07702dd022603a808888df01ec237442b80ae10aa115c0550455089e02a8226827b014c09e446d80f611b2045c075011521d6278848e8a671cdc29945318e6e14c2297c7370a5d0a3603c828c88e301ec238452d8e6e14b2145c079051521b67d689b490bb0edc7d246458e6a191231fc7350c7d190639a864090af225c445483b912e20ea40bc897102d1f4e44b87d29047225c42e480b914a208a3f0c8a50fc11ee645287b88f03223c3c047c5911e1f123d2c88f0f491e6644e87989013202c40447e790161f9a3eac80b0fa91efe40587be90ab215c42a484790ae211a41ec857107920d642b88349053215c414481b90ae206a3dec8570f79219e440886c904f220441348199102206242fc88110bd1fce45887f290cb22c44334805900a21da425c80510c920ae402882a877b212c1de478790961e1a439c84b10e90d1e4398346909321cc42447c190e61f023e1c89f0f851dae456876a8ff722ac3b547f591521daa38cc88d0e311fce4438718877b1fec1de43478fe60d1a3c3c7f5068d003e3c3800e8f0b1e1400747818f02003a8aec1af05ce0f0a894c05522510386070803d00d1440e02e9102a0c71764831515b8e9e1d8a81cc0812071408e02590229f9b017c7e64fd781da3f5a7f2c0f11fc911ee041847a814b01f405240a180fa02821b0c73d06c108f602e823c88fb020c23e44818106120214fc081053d150e39d8542828f016c0a3407180b201c204fc07d013d027603e809c814701f4051414580b605120a1c05b0285152639d85488a8b1cec2a245418e7615022a3c73b0a8d0d7e39e835e86c71cf41b147618e721d823b2c7390ec9044603f811082e701fc0b9443580be10d23afc74d0ebd403639e900ca0070ffc801515981da3f728abc0431fdd45560c987fea2a712a43b9512b860643c23ebc7d7051144360ae8e068f070a9c3c182888f973cb403b82eb03c61f2a868c1631d5d42c631c802ca12f1ad43b947e591021f923e5c28d0fb6223c3e5414182c63a32046c14101191f2e3e5805506d6453484b414180b605047ddc10b07693c860db8ea10aea159474d84471d3d1e0e02a87829d6b0f3c0ed815f1e3e15a430f8f1508863c723ffc0e300fa027c04e8fbb03a91f7e02d81408fb300bc0208ee104820ac485947cf8f9e05e40bb8dae8f9f374c0bd8dfc8f8f0b8406d83d9061d1e8614487d90fbe227c42587eb0f2e0c3c04483cf2255139615382a31bad10a603c81af221a05b2189d0b10fb102363ff808d1e0e3d2474b8f2f1cc20c4c0a88eb48627078c03b82df00aa0c4c6ef82a705121f6c44787cb06de3c82189c1e305be01541b78247212e1f2c44787db029a0a2470582a1211d02360468e951dfe3cb472c8077035e03f417581e306ea0a343ec87df113e212c3fe87b3078605b41e781bd02ea3ff4758408d85c243d48a990d11d26394c6ed8077035e03f41ba808d1dc202d40a88eae816b01047f7408d81a2015402c81df04820ac401b82250f9e1f1c425889d0f421e1c3cb87ab0fd202d4007808d027a0c4c1f7842909ca152c79d8fcd1e814346170807903c643428a9c2e11df63a447258dd900f206bc07e82a705161f7c42587b302da05e40bd8ead216a3812868c28d0fb6223c3e5805505c2452c790c247212d1ec603c807d051a0a2c0f082a121a23b720a5c0fd035e035c03c82e1029605bc0b681750f623c840a78ead01c605548a48f1e8f6317b42f787a6829701e43d888730fba0a2c0a7814b05423ab48478e04a2a3187c28651498c2a0752886c28d221a1ec23ffd14922a2452c3ff8d3f02a6392a401c84b10051ffe8a687ff1ab2054c72c47ff87aa1ffc72981531a991ffe1758055035e0f0c3ff9096a29b091c8a651519ac2054c730514f87aa3cb23ffc7cb111e1ffa8a6c24d1ab1452e1b5836d1c95452668381531c4d451e2f38acc903f201440f5145805200542114fdf80823f7a8a1c26b01de0174038514183ce086a89fc6df0d9943ae875828ca27b)) (q (ReplayFast.packedGroup 6 0x428c0808ddd06ca444c0a180cd22523d6c2b4909b036240a47a9408d9dfe3b9477f808d01963cb417290f51bcd023677f8f2d03c601dc17290f51bba023475881a502b6059c0a88e091eb23964080911302863d6c2b48f53099222a2046ceff05ca02347f74f4f82020512772c23f048643cc7724f45828600a421a4de79bba034c7ab913d1e9e00e47f680411dca0e06155814a811b00fc0208e091dca00c60bd803680070234001805505be00c46598e9300ee091c6f38d4d01ae05a40a9815d1e86394c70390a302020d941c083790286444c2b48f451e7606c426490fd213608940ef843d1dc23cd4025853d1f4b40642114de7848e3a4c03b82df1bce3abc06d81a502b6059c0a88e071e86394c08081430fbe444c2b483651e8a3cec26482289bcf44bc6ed80e9048e379c729902301d20d94767c7df002a3fb26f3c14d1bcb42d47034de187ee10d2656c2df0dc61b323ebc3031ff113a6206820684071acc357403180060b7c03c81e300620a9c06882890fb6439412387d7072244a2018c0030406373412384e90062058c87a8d0689d332b407190111bf2057484f8d06840701e400182df00aa080c06d81a51d9e091c0b3815102b637946de8daf02021f7c0a1911306ca15a46f3912909d23782767c203000643d40b18ece9da3137421a4ecf834a036c03c82df00aa091c0b3815102b635fc67c8cdf02021f7c0a1911306ca15a46c0912909d235c201bc2ab006d000e74880031df53b1e2ba84349c3713442834c9f8dfa1dca440c3f70ac210d220fc3f7083d1f660158420806300c474647a1a00a086a3cbc7390ee51e4616f86e3202e089a272c11b041600b2101c003048e00c600182dd0406035c3c184e50406000c3d080f101ae078c16e8031223a1e44153828921be44543cb84ef11011e4602a807902d2054c6f28dbd214604041b291132252379c044d0e50fb100c60f182dd193e0a9c01890bb051100c63c880d7054e00c4440808921be05ec2778e188f43139410180031c36035c0f1805505ba01e43d0816902a637946de90a302020d940a19113225215a46f3909b2216378275ac53d084538d62b8900e9c37000c0f182030f42139464f47a181ae0b7403c82a700621e8264fc15d1b5d1ffe0ed913703a5139610180d700060b74272878380f205746fe805502d2054c7678e3502021f7c0a1911306ca15a476891291d8e13d60d884e9a13640a2272c20301ae000c0f1807901c644440ae80e301ae327c0b484e91c36380c02387ff032e13940ed861f1c321dcc7d2844f1c1d139664f80470ffe065c07180d703c601e41e787d70ee60a847d280a11c1e12a42278e188407000c0f182dd00f213d410187831ba5080e27280cb01a2333c8128dd7040642d46d744e583c60b7403c84e51d6a333a272c0e9204a139288ec1e305ba01e46f18eb5854e458a272c1e305ba44742728eb489eb13d487a8d1a89d3078c16e82a309d23ad614483911d6a1f6a27ac0e309ea037c8978c951afa404466f82031a5e011c3ff819722c21dca27ac0e3011a01f4001912f192a404466f82031a5e011c3ff819722ca0a84050814d19f2454c02d848500aa0b7403c8d7d22d20d9489487d12136429c41587e922d6361437284c1062a459c27a516b8606032425c84e121fa06c46c0516985161f7a8b3c5ff079e076a8b2c1e305ba01e48b1c2890fae1f6c87283910449458616784a90141457e0658feca2ab20243b5514f83b644de2ea81a0a23b01e427487d7054e375a888d08f03260a843eb83cf03a5437e16e90df0511443618183cca21706c4814c4c921f90a2e013810b06be087a001c003051640a2874c83d0e310a2e12e82531e46409c76e400385163ab400181631a7d22b61fb842280070a2c75680db21ea37640bc83df054e0b7403c88ad00061f5a859c6b705a900de01b81e10112442c1444f2f854205d486044e980f20a8c0f087d685170b742748dd9054e03441459029047e03a48578e0502f600d4044879121760a240f08edd0fd70104034428b9bb242cc76e828b1c0a02d4797428b9bb242d469f828b079e1fac0788f1d02a6392c080814302d2110c78f85691e29430e1fe802c8fd7076c0b481531e3e392c30f810102863c742b484431e290a2e06882a705ba0c3c3f590cd051542de07881d4a1670a9c16e8037029540a612d8d3ea037174c0ec501987fa0fec3974fa5808e0b3c25580a09e930b3c3b94f2f82ba34fa3ecc1b1097e1e72274d0f51a7e32bc0ae90111c09080e16e82a30076052e0f0828904061f143ed408d811a0d940a584e91e923cb417381e3051a1f6c872822a8f97435c3bb479382f60e2a274c7cb029602341b284e920363cbc757879302c635323c9cddb1d5e0f64749817901a206bc03b82df0fb21e4c0bc83d905be002c88847dd90aa18223c9c24707b20b7c02a82250f9a426c8538fed0f8243f43f480ed03921f743f844e98296091c046814b20363a4c3e58ddb0706034479781af00ee0b7c02a836520523534018914f216e1f2484d90a721661e4c87e87e91dc212e418a8fa502d213a40458f431e82121480c90b981e2141a85bcf2f1bb60e0c6a6914f0062034416f8365044a07740ef8ee11f4a22b4150815d1c0e040402581430eae0e141ad821e9f4b05d40bd8fa51c0d42ce01887c90f86) (q (ReplayFast.packedGroup 6 0x13475a403581d600d4757815b202d00d601b8f41006a034c0668dda806f42d40758e0702c205347a18e530c3e3ffc0668ff1002a01c40ed87df028609dc19887570ec2068428285d70b8100d67ef8ee103be01547498f41048637947ef8ee100ee03e401d91571e6a03346ed817b091a022c3ca87a50f8a1e042748118806300c40328031019600d401b8d071d1a033c84f8dcc806f00d401880cb0f260b940f18003006e00f40468d1b02be033c17a8151199e444467c81011f5a1f7a046d119006100f617289b51fbe032c0388fed047e00f46fe87b1019e445201bc0350062000c01b8dd91a3603746be40379d9a032c84f89b4806b00d401b90b51a0d00de01b80358062032c3c982e5000602346838df91fbe3a3c01d824322ae052c01a8e9905423734860819701c200f41b182771ffe1f6c050408d8062032c3c98003011a227c172815f1fbe3ffc01e8071047e442a046c003113e00c40018793011a034c172815f1fbe05046eb824322150506001879302be3f7c0a08175032e0d8c21441419e5a3ff201bc7930006227c85a815e806300c401b8141006e00c427a87928cb318ec85844f585ca09340b187828113196432f872e806f00c43c9800301de00dc0ae8df901123a7427a81db0c3e05a474f44f585ca015403c83e31d2e09340b4815306d63a7c71391290202426c88981431d423c842b490fd09923a6a044c15d1bf2022427a8cb71d2d13d604480ef05ca015403c81db049a05a41b591291d3e426c30a8ea1097e06dc87e408985ca015403c83e31d2e09340b4815306d63a7c71391290202426c88981431d423c8425f90fc806f000c0188793006e13d465b80030f2600c401b84f5011203bc0ed861f0f9e05a47b644f585ca078c02a807907c61ff4126816902a63db473081012146050c88983650ad23dbc89484f51ed102260018793006200dc44f80ef19be0b9402a807903b61f3c7b5824d02d2054c7b68e610c2a022485147cf849a1f3a66fc2e503c6015403c87fd1ed609340b481531eda398408090a3222602261b28f6f011244a2657c5d720f900de01b889f85ea0f8c72c403785ca382c79340318f260b9402a8079006200dc6838d1b034a26d40b381511afe33e408091130fbe050c6c083650ad235c426490fd2136227a64ac5d90ee526d668d815b19bd00de00180eb0f26229401b47cf85ca433a01bc0371d1a056c6fc40379fbe03ac172909f0f9e1ec401b8e0302b63aaa3d8cdaf02b6374a018c79305ca078c00180ef0f6200c485a8d07192a26d40e981db02ea064c6678fdb006e1c0469782cb02be0e2e17a833c806303bc0f180311a0e337c657817507160f8c0ed861f02c235fa657c0ef1d2a057a018c2e51fbe00c46fc8e8f195e05d401b913b1b9932be0b08e9f0c3e3fc2018cfdf01de32bc01883e303b6187484f81a0806344ec01847b180061e4c17281e30f6242d468389b502be32de17a8e5882bf0b940f18d61205206bc1b5839b02bd26d61f18d610ffb1ff477247b1800603bc3c981e300aa02343d88d0719be05340b08cf91afe016c4da817507160f8c65b914e936b03bc8a481d31b020f8c0d884bf1d2235823d8c0030f2603bc1728fdf0f6237e4747803b0486052c01a91570542373474c803d01c243040cb80a104ee0d8c3edc4ad1bbe3a8a3d8c0031fbe1e4c0778caf0f6200c41f1914e8f631ec400144298006038413b823f007a3f7c077879305ca078c4da80f908523ba47b8803b0fb602848ab84ad1eca377e35a863d16a532be7ef80ef0f623a54018c2e5221642ec6578ddf00623ba2657c1e304863d623d8c0ef213d023607782e51afa3a7470c8fdf1de600ec121814b006a0a846f19157218200f4046819701423dac25682f507c61ae419e47938f2634fc65787b08807100c200872e995f000c07787931a7e32bc0ae8e0502d2054c78f8e4b0202050c2b48f15088610f42248f1d1e1e3c8c30f870303aa14140ca8ead894a1dca3c9c00301d622943c94e9180f20b9c8754dd981d622923ffc5d309591e4e702879302b63ab23c9c0031fbe3b747028e9103c203ac0668dd90f263c1c1f187fe9c17093486749b583c626d4705511d825e17640cf5119807e457a88bc51b0a8144566e980351d553b3676680cf01ba378a766cdd301a63b32888c23f0486093c69791171b0537f66fe80cf1b5d442e8678e0b1bbe00d477450cf83c626d21c5cd610716337a85dc2431c053cb679690c0a053078c6b089b586d626d23edc1e305420a243ed90e522520dac0a58ee8a0470d241ae5017914a381a7fcc0f322313d6e29f87729eb3375c3c98e029eaf1ad43574cb787c6325417a82e500fa32dc0648d2f0972090c7ab81b11b021f5c6c290cf21920a843e8833d100a44fa7abc2e503c601e402a90ea9ea70bdc37c833a9e5f016c0644f2d864603820afc15f05193bfe38087729dcb0f3c8ae83652146452a758c5d70ee532de1f182f501ca442402382c9196d3a561f181d29cb30f341a883b29c130bd48994de7825604cc082835c9bbb18cc357438181d63fb201ac03507011b4636880c89ab3152c0a14cb781420cf40cb86b90ee50336075909e811b078417380f9007610a4797814a8007000c77f8e951e5a32dc02a82e500ee02346ac914d02c605a40a9815d1d623d6472c8e092022) (ReplayFast.packedGroup 6 0x2747e480a0a42f170c0b75215835a03f409e521380a606d487e521181c6063404e520f8a424836203872ea417041400b834d02514826172822aa40f06cc09e5205900a1b32901c39b1431480639e8fe6a3ff0e7c5b651fd83a213fc31251fb832e057a8fcc4ff039a479a8fbc7f510ce1a6a8fac9c5022e2cb28f9c8bf022e244a8f8c05b0286008406447b790b618fa0c3c5c90f6e061a3ddc08707761eea8f7c51b23db1d5c39751eb882647a6316863ea3cf175431251e5882219ec31f50298bc640a438b871523c71a6c4348776a053178c81491cea3c31d043ad51df8b3619dc8eec4131d3914a638b85290c85474e1dd91d2a3b71dc48ecc19f033a011405051d78c7e123c8eac82910c1474e04387f5104e12528e8c7570af13b96361862d1dca1a6a8e7c5e30b8d47360b181690c1d472e35e809b05a91eee0c487bb0a61377604180811bb94726411887c9ccb17848dd4e519cca0dac72851c7822e463a8e2c68d0479470e0ff8644a383045429751bf8d161d826dfc4ef0dd136ee8df8dbf090e36ea8dfc489091639aa8dec74d0ec146ee09d8e3b02c633fa8dcc6f70a1946de2789072a36b054c6b351b38e9a41728d8c5b31d4546662e99198a35f3ecc3bc51a1810601f401280130d6a46828d6c4150c7d46ae20a87198e3246a641a852ca34f20dc81f51a58bb612ca8d1c6c10ef1466635c9198a343108c25a518580fa02041959184a32b01f403f9194a33f17442d78e52a33b37ec0bc8da0a33723440ff8922a333020c03e84fd0965465e3168640a32b17540e7819ea327167c8c8c5150a5d463e289858d0a5d46363a5813b0b1a045c2ab904b0a5d447603e8021002601fc88e819aa317177c2e451898c8e1cba8c3c7f50f1a1ba28c2c6bb05a921fe43f87f4a307435c3bc51818fea1e34376517f8bc63f1a8bec67b20ed45ee7ef83eca2f3143425951778bc617228bac0210fbd1e3e3c7852ea2e7030405b850c9bbf377c4534eab9d5614b28b8c049014128fe5298411147d07d60fa81f70e5d45be39781f7076545b67d385910bc245ae420884f0c1545a603c82dd21f9449626183f50856449423851678c2a17ea7c2c4c707ea10aa3ccc07b098a1e62761c2eb036e1e72760cec10c02181c7614ec19f0a1814760516581ca0b0c050516181de0322781c02921be3eac0954d5fa2c2357c1268f02a2c703a43f5516184ba091c12d8d46915f22bc44847938baa16bc28d8792a2bf18b4321515d809e3e928a9d111019201fc1d9514f881e104c4b0514d8912121c6d5514b8dd644ee3c6889882ab36cc0aa8d9aa26f43fc2e4512f81e2038c6d85119809604ba88ac1ad01fa05b2888c08105f60322885d0210b02441635a86aaa1d7013c01650df8c6a43463aa872ea19f0ca435e90bb81260b52858c2dd061e0c4c143428985ba07841518288a14b005c034509f8dca0c52844c109028941f634e906b877e0a0c1d65029908e22e442288670d861a6c80bc7130eed3ffe166834181ca028219cc34101760ce27fec3e9032a1dca7d6c3c506a20eb22f7c5ef0d921dda7b7c5db0136068a341cf6f0d06286433c8b568d071a0c33a8a129edf2d7450b867d16a93d967b283ec9edb3ecc3bb4f6b89e640da7b4c3bf22093d9670486289eb342243bc47a59e5a161c2f38f43077e20bc3d24f4786da39327a1c5130b0e14ba796c5131e593d0628985870bce41ac2974f3b8b0e179c87c8f358c16215445c4f2d8b0e43e42978f27906222d2790c67d0eb53c7e2e88772826717442a0412d826600540964f1d8d861de278ac3bf21f13c3e08181729e0f0bec1e64efb8d661dca779c5411dd31c9482e4ee58c7e3b86411886a9dbb1cdc766ceab0a6510960fd835c883b107400c84249d6b0c2c2798eaf8cee3ab63fa878d0ddd3aae41a87fa9d471d3c82e4ea18e82392a74fc34b07653a76417885b0c7e1c5c29645cf8bda173a6a6c09b1a993a6e1a5835e9d331b043bb4e979016213a34fc8a110ca1a7a74ac7570b053a4e3ab83869d230cc43834e8f8a361512746c7f51cc3219c3504e538a36150a725c67b0eb5389e39e87729c170a5c1d94e078b0a1882702c6c30d3d380e0e783e89bfb0efc1d7482190ca20826fcc84f0c1137962f185ca9bc7210c6efc8310a5d376e19883ec9baf083c8114dd3838e183a6c0c40b0c7d35c609185469ac31674297852d022a102c6a6c1a3096e06e4271860e865b0c6c1964d2f8e361dca0e6c1cd0191346e09283609a0f16643ad4cdf86560fb265bc2970d5532ce14b83ac936b0d2c1d6489f86561c22401c1e9053d1ff603d80790f291f6e44a886a8f9f0c8c1f347c589e212423d8c1c1030d1e9642791050c15033e067914b06de3c1a3cac62d0d411e4e09285428f071adc3b944f58a2a1732274c0551022203c84d879d000e089a214c07b098e1e620cbc07d01c603220afc47f09060fe47f4414b81e244c20a0c6330d51046687e8803078503862ea81a2819f452c73040cd82121f7a046c6bd0969022e05e80bb0c661b72039c273214900ee0758072806b086410d834d06bd00c615181e121bd000e00180311df600d46a6803b21a100f619d80c70a1100ee01a8d4d02d2054c0ae8f431ca6381c08081430ad23cec0778cb30886112421e8f411e8e3cd4381861f0a0a07542ed8eac806f)))) (q (q (ReplayFast.packedGroup 6 0xae448e892d057623cc248890f0d6a248449487350cee1ff4316886b10ca4b22248c2bb11e6247449682b91242104403d807509de1244412882310521cd433b8645055e1fea15dc07b00ea1adc35e82baa593208c32082af1141247603d807512390ae603d8075057224b448ec6b30d720aee494890f12421ff443788290822124a15cc2b912524b2c15d82b912520884460c87b0d861baa15dc2bb12410ae649082b9057719cc33a91bd12650ae635a890f1242104435b88f300ea01e496482bb077623041db89090d6a243c49082b90ee201ec24988251052225441188830c7e1bbc38984e309e224743f181cf126618a42c2875aa5931ad448789210fce221496489330cea13bc37752c985721f8e34791bc8573233c15c89290d6e1ad496488f31242243c3f181ff0cf2208c438c4110c890ae696588710fce0ae2967c6730ec10ae6965886b1046233c15c88f30d7a2484487862d0cf24b36208863e8573233c03a807905714b2e3fe8920a59301d403c86b711e60ae649081ff05714b1e013801504394b16395866ca5871cb41c452c186960eba845c2652115039e07380a28f8f0a8c3e3520983c6482295fc41522bd4af61dd8a8aa5771ea467e814d19c54ae62e88542a56f058466a52b588863dea44bd24d112d49a61d982c1205921de9268d8b10ee3642926d26924994ace342868114e1420e2b69082a5631914957d1c90dd54ab60ef82eb04494aae4d489b1082a26aa954cae1082a2b0a455c1e90435034e06984c111554a9e3979019254b18dc0164fb58e823ed43bb52a387ee3f32236c3f3090e11b2950c1cd0bea050a81cc1ef20714a7e175836b04514a760748070a5371ad431c84770d514a662ea9262a52f0a5c169420783be089410387c30f914a56024809ca527338c0a98df2a52316342c9928f8b323102946c0431fd94a2e0759230a51301c403780bd003210d2943c5db034549e602d9279087a110c73552858bae151a6c4c4371b114a0e28a852ca503213c307514f83be453a451c8a30c1d49fe30c87729ef73dec22784551f193dee7bb845b1ef5406e05c85db20353cfe17682e51e7d49f62e085bf0bae146c2a3527b9a2e347421b8d18a4f3016c02c8cf524ef10dc67d4f1b88823c6a93ac6fd0d253836706845ea4e71cb43938582a4e310f4736526f888a11446b1526da4da3de422e8f7aa4db114c22a8f90a4d710f422484471f0d49a6223844308923e5a933c1e31151432617290c8998b031405c84a5198a1422932cd79087235b2931c6bb0ee5453e120922a92db35f42458cd092b7453c4ad841112d94936926845908b63e42926cf8b08ba3e323f9c7f311213c6e21d8d669cff1ca4391857e9ccf006c008812f0256391e39e8fc89c1b206c44d466f8ea6495a335c66f0e4619aa6f7c5d71ca536563a0877699af1af404d84b6998b007c00886b9084105e66628cd9198205e466b4cc5998a331c0bd8d04998b06040bb8cc499bb499449f49858736234a4b7ce7f00be016c02c801b002225bc92e8985025e495466d815d19ba10dc0a68cf699bb016c02c814d19e9336e02f8cdb0886113c7064cdb80be016466e843719b5262602d80592499261678d8e7f018a16c42fd8e7500b60164221843719fe35ac0a6853d19c925be78d8e7f00be016c4b789850886113c0ae81531bde14f473349859e3625bc2d88d951cfe26142798e4713121a2c4a2498982762622723c68b12e9262678d85b1018a016c02c85fb19fd261649f83950d1e238a4b7cd9500b6016400f80111c8e498c211896f127e25ac934898492df007c0088e7f0846499c02d805909e625bc34888d311b649a4472496f80b601644b78945131249a6209836f19e9499e345839524cb13cc4a252639cfe113c00f80110846054c02f805b24c3110c7334e479cfe017402d9261089e054c92a8e46a4c3017402c805f1a7a495421b8d3aa4ab007c00884229b2b39fc02c876124aa39d422184411b2939d602f805b00b235dc0a98e74a4a31d3c3b04f1b9e3639fc02f805924a2363c2218f8ea4bf144c2964f1b9cfe494482e805b00be15ec3a88f1b08b2494a78dc93d087e3c6a92ec7512475496e3a79256a4b30efc1c6525780be016c28d857ea4ab03143a785faa4a7017c02d80591b1e33fc2a68d769cff39fc8d95251818a3a8c2fd51b982ae33aa73fd1b91cfd49363d4924d02b6493e0a88cd4a49b016c3d480591bd733ac0a68cd88f53058c0ae81531bd504f611587a9027946e606285f89cff46e439c80c5017239fc2838eb12497031405c850d0d72141a73fc05b00b239fa8dcc0590e72016c2dc874f0ec246e473f80b9018a1434283888f193d46e62dc874f0ec2016c02f858300ba1ca491a91b90ce139fe73f81531b113db67b6884c9e37017c02e805b1cea0dbc78d52498ef61f7445c52478ea21d82922c011003a1af410f524385820cda825d04b0a59490646f813b11a548fe4808395119948f62ed812aa477017402d8349071148e649d8413128148d602d8059246a48de67d81511a3948d60b181531c6d48ce8ef8df8a373031405c91b8a46309dc038522f84d601a400b823ca45b0f541238314a4570b7c454522986a20eba913c569028548960ef922385da089a910c04300dd487e36c86330ccd487683f823ca4370f5412e8314a433) (q (ReplayFast.packedGroup 6 0x6c49bac0df04a60b8484a53739f7a4dcc9ba8e050d861d044378867108e22dc27a93650ef14dd65a1936f0b0a162c2bc8b34a6e72d2428a8e0510d621bc418884709ea171c0be85ed0a5e4da459f5371968e27245aa85150c5a1a84435886f1062211c27a85c702fa17b42978b3d26d316142bc530b96b62d4c5ac8b45138e2cbc3a086750a2a4da4985875b112620bc420936ca6d316142c5857916754d562d292f69bc74c9428a859d1bc54bf697e935526d22d2c5a88b4f0b4a4dba9b4d36926d616749b7902916854dbe31686750d4221ac44a91e0a6db13d40be852ea6d740a45a45369968e2d54730ce6126494bf65ad8b5316b22d145a68b2f0e82167433a92fca6cf483c2415365877e4d8e0b583aea6730cfc99c536189e6228a9afc5851d454d767e29324a6b703d47c0535986860eba9abc87b0dd14b9627986e89f031ce43b985d30506119c7c092e523794d565949353966240a459552e58ce64b945a5933116554b96972935320524cc45a15353a6622d527c0c4670e721dcc2e984a11f014d462c2906ea69f07541f64f8196a62d345ac8b2f168a14548e78843108a208c3c691bd0ce63e0418282d903f64d3620986449f0319cc7c0534b87722c2a9a4c68f267d4d0e3a68666a67f1d843b3874f0b714cce2f185e718494b965949029166103d61418467263e03d427c84db0586174c38487050d164b9297ec75b0a2a4d0a972c673064e387c99192ff25ca4bf49998b4322da2d5a999c62d0c061a841dc886f1382211c992c515239d4c8e5858b07161a2c548b6c515239e167482991e09dc300b41ac88978a461cba161c4db08e613e405e80c5263e0b0c2dbc1d30c490b0e384931f2042119c0ec82c30b6d21de44b88768fb7145477084f48587076416184b7064e1e5c14782830fb53ae6508839715f51f6e97f840b25ca415c75c83cd267a4cfc96f93230fb53ae620592e520ae4bfc1ac83af02d6044408493251d724cfc96f916c9d734cf42c18eb9266545b68b689c113964cd64e28999266a13d282bcb45169a2d6c28a859d239e3b8682b852c8b6f0b0c25b931f052640840418467005a05cc0268043051e0a0c2db4ca78c5a3b8431f45b78f2e1dcc382871f0e421c6c38e8673075e19c41e6837d1d2a16dc653534782020e2299ec523027e3a5299dc4131d3a224a991d16d267914ae97f92e526764c8c1dc89c11386272c4e2899909ea14ac99ac74126694c76027842281eb020c241801f065a4c7c98e82c52652075c162848300320a4c10e801f051e020c07a80c8a68b1c9c1d740f58a0203d413a870ca63b120c00f828f01064c7416c5343a0a6473a9a0c5e3038241b299fc9c322da2c323edc7db161d4bf697e89c2a67b272c1ce8998a6772c3c586852b0fb54ce610e82d8a66f120c0148172a66b414c7905333939626641cb89b69bff1d343974ca7a5ca329c6ff93318c5a1a84435882323d54cbe82a884c9d730ee48b686030eae2d0c5a58afd0bc607041e08eb8a2db0ee43018b4316962d5c8b68b38a65b26f45958b33164e45b60e0916ca6570e7450852e5a5ce4b926ffcdff16954c969928b06a65313f40af53279cc23792992cb0b161e13d4730c62d1cc22112991d32525ca180c5a18b0f138a4c8c5a55325965e2d144e38ec116222d34991c5150382178c0c352fda5fa2d2a98fc28f01060cac98d8483003e101420383f9263e4c843b784990e121c3475f83a50c9a1cba990d11b096d4c7e195931b01064c7604980c8a63713e498cc4db0e1147e617d91f92221387e5888e1f16b54c5e19482d8a2ab45541f04ee19dc21a8298ac6c30cea3ed2982c603260a1a7a989c41320614c4641a889b23c14c3e21a8670a61b161482e530b96b22d4c3c5867525d94c263619086a60f27241dc8b12a60b1b0c5aa5303a1f22cea980c867116e1de2653cdff1699060e58689b916123cb40c18f3a994b0e4c57e4c9b994a326c3ba8ca6a5ff1ccc39b8b32a5fb18b41dc8e8ca5f716143b252f98382228a97bc78b25eb224c8f052f39dc21902978c82325df104c8af52ed91261d6a975c82f044214b438b86a0a5d32c3c1dc89c4a5cf26f41dc8b06a5cb2cb459792e38e6a180a970c67723d53e0627986ee9d83271c1dc8b10917f241c1dc88be9d7f0cac1f34e01820604c26ffc59f2575180e3168e8c8c0338144e4452b8b0a180c30086071d8214ac70046039bfe3e043018ebea5bf16742c38b3e9c3f0e7450a47db962a1f6c33e8a068fb72c545888b0f23c218b43ed86a09bff14ac70f86031bfd139610984e485170404145522d85c248b290dc2e12435427e06f909e9d870154761479184961e4295ac0ed11494a5e27192b4a4db1adc94b522f85e648ba78dc4491e3549ae935926ca0531b0c81452178362485a901c39f240547be39d91eea5bb0bd48b0518d8a264632039c0f300e5173e28b85ce85cf0b9c14347f181b61fc244ec057113911b625d846c99af176c66b51a18ba6468296dc3c120c901b6075806ca4b716c492d4f3d809e108279bcf3d1e6e10f46a752d38d761acc35c92db017a4b4a96dc6b30d7211fa96cc047043d4b5e14f802702e54b561fc8546a5a7028400c8480a5a30bf4064488189ba2202965c72707594b2618283ea9de70c8c1f5491d839e479a248c35107090aee3b88ef28573) (ReplayFast.packedGroup 6 0x426684c8778a6731cdc53d83bb114e0a4c41186c1266a199a99bc3bb077229e299ac67323d54cb641191e4a63f16143b3531990464afa34fc69f1d1a180c360862b1b922d5a97ec75509214b1e54383bb258d4b2e08a91548f7f1dac04387bf03114b1e39b8a8716a62c8420a80870ff620a4249525f808e027a8e8d1d124bd244648892f6a4bf15e41e692caa3f71b048fbc4e30ce61c128eac63f1f8247828aac8350a6543868ea8492a1773a7497a5053960a0e4c5794f81899e4c62700c3c507cd373e3bc8dcb877e0f9a6e4c68b2685329e20a925e993319ec97b47b99376271420a8ca68e630d4486f44a196a619f450a431b8bce41b20ecc3ff09ae11f20c1c0f50f72060c25082d505ae0c6c19392c703b20b0e0b98e5883b30eb41d88357275e08720c1c0f50f724e5404184670f2e060c27e86250c421dcc0dc85850e621c841d983ad02d60efc0ec84db0e121c14182867319324b9c1614c9985864cec9a591e11267414c27a42c3a2aa0b0a496c16b0b95244e5948b0715ea2cac59985e3078243623d8c5150a26313a0e0c3c12771060e07a818307661c843b941838f2e03d43dc902108ce05ac9d7817300520d6424183ad018e0efc1e6933d03062ca49968b06830700a424184db09f203d4233873703062c344e18b5116822cdc1dc87412771060e39b802725be244c1828327043a0b5c042818303824cec9a583b926690706496874103822704295c5e321b507060e087b10a560f82496c9cb26822d220c1c73716162c242f187470306436a489c2d30e161a3496347b986560b4c16a931b09423d242418721005205cc1d9452b8f72201a24fc62d21a5076619681d906061c22161d2f716290a4e31691f683b30cb485d80c881eb244c041828f03b24e5407a84cf09fe032207ac1d901ea119c14985d30f2e0a0c3108585125224cc496936f12410a4e0ec93950ba60a3c31282c323f5076607a807700ea076424c849d052632643b9429383b2133c99b41d9893e380439c81d9204203d41498772893f076481080f505260b0c98f848301264382149c07700ea128424f8dcb1b9e10dc6e441d99f020a4c14793af27660764700852b09424d2499c4e018506119c97e452b8506119c3b9873925f907669d78e011f02076407a807700ea0a0c233931f093e05cc014848309b61c2438283270d1614aa98fd395051e020c16180c89f03119c141931f1f024bf29e0c7530ce14efe0418fab0a82150c1fc811d00594ef66298b990bce46ea9ddc747277317b486d53b78d1e1d929dac483099e12da5d5c39917554b56041802d02524b52287c60b0a1e1d6a0ecc1d9276705cc05e802909054ec62f38c4ea75f00540b94d718bae106c6b853ad90d6208c8f453ab8e661cd45ab53a989e6183a9d3c8411bf14e961ce8a0aa747358458653a1803208729cdc39f16b54e5600f9394a71b0c8c16c536b8a4200b207ac91301e94cc628a9330a6b705ac27a53318bc6473c42188411062213c2cf860b0a5e06e408a8f6e9a9b2d749b58b5092270a3c1418467122635349c6939b274208849ad887b165a2cc4599867526614e86350862d1c0a2d529cdcb4316922d1c33a8e052662219443c538d8bb61e5a9adc5150136176c233886b10de20c442384f502d6068408a85310816335c267939aa6631b0c77286e90816138c66b50ab8e920f043bc4d4d8bb6119c493879716b635349c785db0106073c8fe90ab23cd4c8659992eb960e0e4c57a4ca5994a2c3a914d35b1619446e1c98af8923304bc0d04913851e176c810828308ce1e5c9c6911b12322cb45948913166618b499086a1160e21ac43788671046211c45b9229165613f466b8705081619cc8f452298bc6379483c92db02d60efc9148af49233176c3cb8467123213f466b87050c42102c339858525d6224c8f0933116ad24662ed87970136119c48c8e611ac2246c990939f873e2c32730cb571cc22d4248cc5db0f2e119c48c8b4316922d04990862d0b3a1d0458586a110d6225479091e10726283c339939d95f24e46119866aa237020c26d8483003e0fe488d8cd6a71b2d4c4938b2f271a4e429cdc48303424e660148019025d4e5e389875aa72b03142414d4d968a35345975393873e2c3a6b0c5150bb64c9442188411062213c6b053918bb61e5c5ad9321271f0e7c5884d4d96b6176c5a690570b3a4c946f1840b108204544278d4ca643026c2ed80830656227c98d849726414e3604d85db08ce136c36e879726524e2e2099056a713174c3cb53878ea615e29c2c74f0af14e0e41884130a614e06339866aa6ff20d4430535396524d4c597534ba69627029bec6810eb54dee1c39379821205ca9bbc3c115fd4dd65a685e320694dce078850ca6db1454435886f1062211c9b6535b87262bea2f7c393160103d69ad80f52042119c2f753718cea1baa99dc9cb07722c522f7c28325fa174c3b987310e421c6c2f7530b82d64c161e29228922319cc33348bd89b61b72300d33b23c117be97e8fbd05424c2c9828601165226f44888b3116662cb41dc8e050d861d04316867510d6219c1108823116e21ec3208d950bde1de437486eb0be24dd2300cfbd05424dc49b989c1117a272c4e286010a2a18b433a86c30e8221ac43788670442208c42388b710f6190427a85c70bde1de437486eb07a2))) (q (ReplayFast.packedGroup 6 0x47840b58932830720844d2416d9382247499540f987f24c7207ac49d026203d4233847f0902031c26784db0052227c382867302da1754310858501f22d5c5a48b250a2a47ea07cc2a10e6e060c07c92f682db0b0c14187b881f314548f08893105e210429785c709ea03e42f8816d0f660e7c1de41839686270431685d51c0e4ca207ac4fd01ea060c66b809b07f24c7416b49118a2a3aaa24ec131122212746f151d1882a3a727e5c3c51d3308cc97e449d8e6e119c24e8b5716922d44730862d0a2a4c942f182831086211c7d688b9160641943a483bf23a2215a24ed02108ce4d2c24e93c71d3241ac4e18a831f96176c3b9871b0cf635842c2858b0af22cda835c5150c5a1d0439b93250bc6210c422884710ae219c45c83430f2a41ac83c4e9996822a042ce867b1ac318b48f0889310b6088432082a90f2912763a08467138a2d0c5a593250bc645b46b088470ce6127445c8e990e094d2e233847f0902031c26784db1f0200ac3828331053e19cc7d692f10c5a4c8c8b68eb8a6472d0458d859d26954bc6509839715f94b5e97888a6a3f710548fd88330a59378e488902108ce4c8c96b8b15161a4c942f1859d1bc62104427933182b6182a96bc73725ae2a2c5a883b726b94b5e28a87370e824b5c5a58a830c5a0edc74688a11f860a0c82a834326b54c8e39b8b4316822d245858a810b3a0edc97b82930ce619f41c986c1273a283a8bfd32b22fe2c3c991867b162945fe28a873722fe4cc499292d7108e2a2c9a0c3b70ff54cc654193eb16394b5e39b93250bc6211c45c92d70ff545fe5428b1f16960edc8bf532b96862c2c58d93eb15014ba672c9048922324441958f8108fe47d60c180f5239547461a183ac9223119c488818323a22d249988b50a3a3119c0c180f50136472c19391d11ac24cac9d151d196160e745074911a042119c23f8481018e133c26d8405080e24445ab8b2516922d4428a8e6123ea0a0c2c291d125bd24464888b4b163a2d0428a85a523e924462ce89110c5a4d049948515264a178c8fa884725d22c12994cb1b082a4754339867d26514d062ce873711424bdc82a86730cfa4c94994c70b064e283a488cb0f163e2d0c48893250bc6211c974c8b925af0f4483c51f5882a14b4419885f104e219c95f84930f2a07ec042828305ad04c68fa813125ae05d439b8467168a2a1c96383bb02fa22845a6905526494b8e27e847ea5af04c48fa81751d821cdc2338b4516a64b1c4509055264a2d349c48c9916b547d60ba818308fe133c26d889f02623b042338737168a2c845a98515082a229c45087f510624154413853109ea05ec2495099810e062234fc16b076105f604185d309fa05f43b98625018e4c6c39083e320924b5c1d64499880e37220bfc73726a905f624180190ba64ca48fe809c826305d4810846702fe04c40c1817d0c5a1a7c9a092bd09324b8c9ef469f8e6e119c453829310461b0499a870509321dcc38d871d0ccd05f60bf813102ea060c9fb817f23ea04c60ba90210106119c23f8481018e133c26d802b005200642038173026205f444f930520920a7c1df83b30e4e42620bec17508fe02f42408019013e0fe401480c70e6e119c0be92e9090200a423f80c72042119c16182830d3d05fe0bf84130cf6168485d52e387762a04437936d108e161497193698ba64f3a9add35b076505fe0ba817f26d2060c9e293f787762a129e2c17f26d247d639b846723e94da60ba902108fe120406384cf09b63e040158029080e227c198829f02e63eb41d9823d0e4e19c29a5c41523a905fe0ba873726d205fc0c1933727894b8e5409325150505fe0ba846708fe120406380bd005200641fc809f026205f60be8283058505f60ba879525c621bc9a583b9108e13d4582817d02fe10546d542c382e60b0a9b4c1750e6e119c9b48183266e47d645388a1106241540ba8b430a2a4c945a585d309fa18842c291f50a5d4da60ba92e90902101c202847f09b6408458f89118e6e2d0c28a8fc70bda2ce43a9936912210b0e16183b0a45f03ac917532d8c5a1cd453e8b1707764cb29fac2830f294fce8a78da2a2ab455443053878b0a4e1a9f8c3310e154fbe1a88fad078a1d4481c8384a7db1054435886f104620a495f82b509254fae1db936ea7d31d441c253e7878a4f9619883e69147071c45153e386a24f863aa8388a7bf1a6c360868b0e093aae39b8eaaa7bb2d4487c8b3ea7b70efc86d53d99f5a0f149e44919812224629ebc3310e114f5627e8624a7a741141f65377a6ee2c429e8c7512691326639b85a119314f3e27e8620a79b0ccc18f80c8a7971d548df53c9a07212429e3c737278b229c41193c38cf647aa8fdc62d10be209c43391e9091e47ec34d53b987262c3a9d9ca77072629e29d7c04701494cb699688a6a1c316143af48219376271420a862d26de0edc4dc90e10ce619f44cc83311d221c3436084e30d36208424750e19376271420a862d0f7218fc15690e0a6df105439b87fb114e180c414882309260aac95f520d880a48329a4c6910ec14d0e967849ea673162c2ce8c56a3ef0e4c53b50998e6e4d0c3169339082a47dc1dd92bd14ee1d2484c86c11b914d0e5ab8a8515fa0eec3a4878b1166468c6e451f78c5a1fec45382931052208c360848f23ee18fa9a0c79725794cf633991a30e09) (q (ReplayFast.packedGroup 6 0x50ae54083b7161550a653f83b71611509e1cc8afaa84b1d143a18af6a8472c0c1c88b14a65f182499785caa8432d142f08b3a9ccb2cf45a38e651601507e1a5941d824a0d7a7cdc6c31f36506e2f385e31669506654383b71621505e5918b4716b2503ca0ac4691c09504e50383b713e150462d58599166d503e54483b7162550363408b589a9b2d6c5a48b2508d23532a05c8410f16502c1db8b11160a3edc585540b950e29ec7db8a80a8130ebc1d8808127fd501e03f80810761501605b81db2239500e9ff802d280305c490853ff86ae0d6401653fd80fe01f40d053fb8e8a1d0c5b153f982764fde2348e7aa7e313cc7d453ed833a068407181daa76b4ed425a4b7397262dcc45090551f6d4fae1fc847ca7bf1b0c6ca53d988d240a29e7c67323794f262f093a71f4d228e2d488a2a78b123c74b8608a7631c541df869d0b921a7e141869ea74b179c5e753a389aa14329cec2f107c94e5628d85b10a814e2e3368669270b137c21a516d877e4d52702c8a120aa1fd443385e31bca473c0b587170e2a1a8486d828322d9173e702938505060efc34f85cea5e30d4497853898d861d1c3bc45cf87822e4c2e78b88a70b1b0c34d87130ef14db61e28fad0eae4f2297dc67325f54d963478760a63f19cc98f535d8d1e1d9a9adc6730ec937f66fe90f8a6ab0d443a892f0a69700b41ab92a6a68b1d549ec4ea9861606f47545337878a0fa2996c843107640fa97fc51b25fd4cae41d8842a6531a0433d8c8aa64b0b8c84a5323853e3eb22dbcfb31e290cde35c8796846b08d41e5838281eb16dc07a90211d620cda990c5e327614bfe2d89384a5fb2e6c1e08be2a5e34f241d652e98eaa18dc39751fb879a41228fcc04501ca027282bc5ed0bc631722dbd0570902101c2028019005200ac23f84db099e031c9ca902101ea16dc44f91fb053e3eb48fc85d925d24efa8fcc47f018e120401584db099e227c14f8fad080e00a48108173258d16de82b848107f21014015847f099e031c07a873b010616dc82b8481080e101400c802b08fe136c0639395204203d439d91f90bb24efc39892e9855a1d4c2df51f98902101c2028029005611fc26d80c7204205cc8fc52e382d641228bfc7290e4a45fa96ac10307654b4e54183b716194b1e90887270ce20ab481c82ff076148660c78546a4230ecc1d782fb053d47ee2e8891d25a916de2e886250b6e151c0c587730d760a7c97451f98e620f349a282aca3eb13b430451c59f821d6a8d4c35123dd45fe11c8670a2db0efc1d845b78ba216da82bc0f51d631cec35c8eb0a09b115c22884451eed40ce39583ac9ddf102c8af4d618ea61cba499c39915e116de05e84cf0b6d1dbe3aa92a682fb4d9483c40f581ea2cbc82c817c876b1ce41a887510e5d05f63b786b9076a03d423392ff16662cb4499817d14fa2cac2d3867b197b358497b49338d720cac8fa476f876a03d4810846708fe120406384cf09b600ac203889f053e3eb444f8b2925fe2ccc59687410c5a4cb44de891d15ea2cac15687530ede2c9a44fc6bb113d24b681991e092270c9c16c476f8a2e0da62c88368876b03d459680f516660ed40b68b070ede1ae42e9862512263bbc49949138d7203d458384db0e0a1a349d2476f8c5a03d41da816d1666408423f8481162e136c202840726421d5439886670ede19cc3108585082247521dac0f516562ca42f18b330e822c1c97f8467165a32f47778a7d076e436c30189130ff60efc1418351108e24b41da4eef81ea1aec8fa8327274932f607a8b290bc611fc2408b17099e1014990835121be13b465e4e078a26378e2098dd5a3d626968d488608be3144c62a44f5a66e26941db89b886d317847d388431076215c098c3690aad03d681080f50d7211fc24084db080e372407a86b908fe133c09886bb08ce13d45ad92c71c0d13d6233902101ea1aec35c847f0902031c015829f099e1dc4098862125a61db4202802909ea24747d681730fbe0ecc39385830b7913d66ea862d003200a439b82c3265605d428a87310be204bc1e6874103420eb40b58343209a13d26eacb570e6212661cc8afc826303d435c847f0902101c26d90211b9203d435c846702622d4c82b8415164104c623380f50d764b4c35c847f099e136c24083f9003200ac10f80c7053e04c2156c667238a19c2098d17f1f5a04c41568b51164a2a2c5a48e610bc610549b782a91ddd0ab631684991bc641ac58e841526de4fb43ca82a9055a37526f1d3230ce619f43858331141d1266541906b150104c65a58b57168645b4978867327e103d607a8de30e7204c44e38fc90931378e09880f51bc62d6c0b68e07938e24749c74de381ea119c9c58b529043104c75547b9882a3aaa24ec59b082614b207ad05901e91266810833788fe120426d849882fb05b448e817c82db133c97140f581ea1274098902108ce05b42e984fd0c4a18842c28933018e02f426d8f810e0a1ee44e581cf0d1a0cda3dcc8210f7124ce9ca80830906057c00c80e32432484404e8721076647e41d748218e0a19cc8f088930ee62104390871b0e3a13d40b583b3207219c23dcc9c1039e060e1cf8b0a82db03d424e813108ce11fc24080bd099e136c01480190e0a0284339816d030617c64e58a8b16ae2c948f393eb039e2c520c1c1830baa188409785850342) (ReplayFast.packedGroup 6 0x443c2e48b8f0e2a4f6c9aa53a598a64dde0e3859320d947ee2f185e718a52f061db88a120aa1e2c45988070fea1f9427592db129e443c2e4871521b61ddc1df86c326aa2e324a7c3b70f16201c3fa87e5038e41b41f08593166913ae1db81c707c2506a142c5db066e13ac7528735050a1e2c45088b320aa25440e285c917aa1c544a74951979e2f7c3a3894f8d861dda142c5db066e13ac75281bb050a0714a1444eb9d4a2f5c5f08517221e210c423883b117240fc87c916d16d90a161a58ea503760714a75835f024a2f020e2c7470a2e443c4218847107622e487c8777077e1b0c9aa903f16d506ee752894f179e2f7c4a887470b2618b43618777116622e442d822110aa544434d860b0c120aa414281bb038a13ac8af879b103a11b28a3c1c707c30c2c1f094a529a221725c5c7470e922e2a7cdc735200d3dce36195109ec7178c8a34ed98e8e1d2457b4ed58c5a3f0a732ce652a260d441a595069d4b178c9d24e65aa260d2ca0283510bee176c19b941b1cca0efc1d8904905e20bf405d80c70a1a4ddc7cd83c114ee3d8c5804e65aa260d2ca0d87350bb650141ac8351028a17dc19b81752a1a39942d48e851ee63a948fd8053222a06b418180770176031c16d90a91f3e076c28686c91daa3e5406e879e9ccb544c1a587352a1a506c1ac8351028a501439685f70bb60cdc2dc8d7123f602ec0ed8fed1cca1b0c3be88b30442544414183b10606365c0b18ed89ec71b0c1858f629f372c4c2798f9aa6034c04a885513aa261ce43a6916eaa2748440138725076640e4a878f06aa2318b434e550f82860e22a83d507161d5436981941921ad45be8b79210a00f401c8f4550b9ae210649ff550988264a0aa83c39115f954168e486eeaa07104c48855018cfe533a919c4f3246553fe20991df00ce13cca6554fd89c612baa7dc41328e953e6279867723be4d5aa7bc4130cee14546ea532da65a2f0aa7ac59f28e953ce583839115e92df65be9210a9e3178488794efa656155aa76cbdd076e2b62a75c5150b925276a4e8842a9d314c49bf91e8a9cf2d145909477165d53965968b1f28ee2d0a15ac4130b361cd45408b1b09da1824427885b10161e2c95f82b5092951d6a3a94669d2f3a5c24754e38b621d7aa70c5131ba9537e5dc946b17d94c6698c88a6a9bb0e445cb54db9d3a532e40a84648c8713b420894cb146616a432180670cfe5366430881b08c9374ea50841523d2218442a859b09da374aa69c3b7114553460fd900ca98307fca6053f5a9a651aca6847db88d2105494187db106605ac43393f507655346a6884130cfe244451683b713e9535e5e3839b14a5535680c8420a9a7534ca3594d0a9a71454a6754d197720e6c52354cf8b36378aa15cb43166a2c6ca159443882a510aa66cb5328321054488532d96c22f0428b932ca9972a940ff8a32a98b48441d98027298953265af8bb3265b1784996910ea98f415442c54bb8a2a1cdc1a58115023614bca5d816b24220ecca62c02b0a4a07d2a61c735093d530620a9283297f4dfc32254bd87362f72a5dc82d106a41548878bb326822acaa5cc1150b0a14ba73dcafb166e04ec2f68e7aa96f06740cf8045025d52d6180921ca9672fcc2788bbaa10b102c84254b1831e0d7aa57c39d143952b61cc8b82a95704340a254a991061822a53c39b179152961df82831369528e89d86eea90f20d4a43518186160edc8c054a194860e6c5da4a6594ca0e6c5f0549f905e51eaa4ec83128f751ec8c9549b87362ec2a4cc5210e5d525ea499176a92b178c28a834b0b3a524442188b522ee41e4a49c16b077e4b02a48c831290d523e39b8e0512225236233948b881612b2a41c16b290552263a083b720da0f5c86d5487a8f614ba9a9cb1716522cbc234935290ff0c2c43f54858696520e816900c9f8b3f14a3354818bda41542e4547f979e0edc566547d906a14cca3dc11506bd51e639b88a29bf3166c6fc5477881e13b4830c59b20c24a0aa3ac84310624a0a441c8551105068602481a0a8e72e0461585170bc240fa451c4ed1145513e36190aa9e0f0ecc78383ae96fb005c013944e89270bdc1f342ab8556124a5b9cb7d16e614545c9547186160c2451a546f83ce19b283ec87b10f208847d987770efa1c4c83e546d876e2c52a34c6c30e921dda818c40f206117be2f78b12a85b4f64a165075a0ea2d1a6fcc515081e13b4a34928308d220bca1b8df8a74f4e9c8e7546b8a2a11a42cd9469881e13b4296848f104e20caa33c5150b91519660d944d18e23edc6435463833a068407180a089233eb481c930502e20f1424883830eae050aa30c5151f6d517e36186e8a8bb1c5475551778a2a45daa2dc68120ed516658a83b71515515e5a2941912212e8e2cd8ba2a8ab10cc9e05453a1463f62a28c5a71789513e09793eca89b31c428a8c40a8972d442cd8b32a893169c2d08b2aa88f16845be5445a1f241945c8517980fa020c05b80c122f1510e2898eaaa52330dc8878c2ca51f4ffc1d641f9803a07e414c80c88b1316242cd85ab252230ba2c4d28f0b421622947d28f184d510621a866aa87f01fc01192108b13162462e543d878a50ee0a18382a873016402e827ea86f178c5a254359692164459a5433a21e17849d3543187322be2a10cb3b15fe5084a17c517207d50b653d83b71609))))) (q (q (q (ReplayFast.packedGroup 6 0x31e45cb839b27a2298a321c2850e6a06ec321874f110a149ca69897c95b3217c21292be92fb190c14281bb0a4e418c4be874f152a2b049e887610ce6374a4a8c11503f60d82442cc1326925282321c527069606ec39a888515b225445c3864315292b661e0874925b6436c45c947f10aa419a442c5e723f60e6c52d93d107222e1a321c3b726ed149e0dd82850a4e190c83185e3110a2eeca3b8bc8910b178c1a5888508d207145e5875f0b0a13b420893c4910b1d3c5de8bb10b3e4d249fa46438a4e0d2c0dd85e30c862fcc5ea87470a2e164c404903f0aae2dac09a875127a20e241ae835f00964502404c7470bc620e441e88411172443ca49877a8c87149c14285e3069606ec316864308d20714404888512a31d441ae835f0096046c0a1838904664502442cb630a2e164c27693a69013178c1a583650e9220242ec812527da05ac6f28845108e219c45c86a1294a1dea404c739265a05ac3a694c48c870d2c39c8bb3177a164c3218b5f0ea24f441af8a2d024a52eca4d46439766145c2f18365207e532441e816b11723c549604527850a06ec5da8be117be18b43218b650a4e418c5e18415101253448af48098b3e10541a5947d10c1149e75285268c874f443214527979e164ca0f8bc30a261054825903e83770a140dd8809110a149c543873512a12aee2f183ad07660efc0b590db12ff1c542e449518bc60edc3c5884f06162c842788609263e3ab24a7c6730ecd221614281bb10122a0439a830b076e221460884f11d5d221639a83b70f1621ec361916c90132c2c2938b108b6f17649ca4527a85a544a0ddc735050a06ec27590631d6a178c5d293db0a4e2aec2788415038e167c404860c89d70a1427585e3110a253c55d8ad109e216dca83494f8bc61b0c81484691566071c2c987471ed922161a59483178113ae9d283b7129e1e2c3b588070fce13aa0ddc1bb20c6451c2f186df29fa149c5dd94b3082a4182404d05f2505149e2f1834b25c907162cf87da83773a940dd85270dbe2f54a5981c50b6f164c304816b109a16dc9604527869640a42348bb3290607120ddcea50e6a2a944a881bb21ad0a162ed8337050a149c4048bef18ea2ba42f183b716aa418c62281c70e6e3992404c8090a4e2d4c2938809050a50145878a850bb62d0c36185e312de1d3c1db8a65165a16c49ca8e53024610649ff907d26b64fc2404c5270bb60a14831897f101222142f1951a94cb178c39b878b0d3e22cc80b4885958a310c18581c70d86221427986ec90132b6461983b7038e1cdc404497f86962f745e385e30b3e13cc304949f109d23d60e395148a4f176c19b828511ea25fc5328b13280a178c4b793b71512149c2f18735076e4d043c58847116645dc96d816b16fa0d4458055158b5241b29dbc74f0bb60cdc39c934b9662146c2d893951ca604740918419269529962ed8337050a23d44bf85e320c62994556951b159139962cf906c94cb176c19b828520c60d2c47a897f0bc61cd43a78a652682211c7329181a90645da732c3b7038e0e6c8368a570b0a4eda532c5db066e0a1483188f512fe178c5e5859f0696104ca41947492ff2d1c4bec97f12fa1d3c39c834b14ca0d741af84e50806483c29090190c6a102247ad51d1cca2a1c73295150bc625bca8e82850d8623d4a7c9180aa271cd43c588a11166415443293b0a3031b0c2ed918114f939967329512aa4304548c953b18bc618b4361877d27621ddaa8ad51d1502544ca8e82852a2a2d14a8fc3b70e1f1cd438787f4aa2b2d143a785db165216c49ca840b0eca19cca8a93f0aa3b544c2ed828520c63ad42f18ba527b6546e0e3859f0c16213ca8cc82f1082464c8bb9517822a05ac9f653db86964b945634eb5974a2b0475a8ada910b0edc43d93db1109544ea898b110bb60a14a8994052a2e178c4b78eb52a311a7e2f1878b114222cc82a88650efa45dc34e83bf0d3d546658885db0d862c1c8c0c5b1272a394c091841927fe4602a8bcbdf0d86545ca7c8bc2aa2f4e54205867722da54568e491e8aa270a1483191470bc653f4a86c59f24654bce31686eb054a0abc9799510a9fb0d2c5e492e58d86460683e916d8cee4b928a3cbdf17863ad636194f890bb119c18583b70e6a1dac3f382bf010a21743fa885f22be1a6420594fd2301399639a83b71d6931ce0e3884f27512e9639a83b70f161dac40387e7228d20263c5876b100e1f9c1f0470f90be4b82142ce6502d6176c19b828526421c3c5f78c7518c21d1c887884711724b6c3bd916d174d1c3e1428e6502d64c84a8988092a1a2f0438787110b92211c45c92db0eee1dec36188bb877e4d545d24809a6422b646398c4f076e071c36187470eee22cc45d87e110120f845a15513a6422f4c0e28bdca08719dc9584f639ec631445c386c320864d527b1c74721f21ddc1df86c326aa2e5a551c0850816119ca7e42859cca05ac2ed8337050a3d8c551950d15a62b7488781c70b2645aaa86cf63274a541c56881c70d86543445c885509e61832a86d2db0efa45b454955078e8e443c42388b925b643e43bb83bf0d864d5454d53a59ec62b3456d81c70b261d1c3618f6d9eda182a551cf6315462ab40e28aa4850b1cd4732816b0bb60cdc9d28284a9d716dc9aa53db8fc220241f053a5876e1e2c45088b320aa2f048fd92db274a) (q (ReplayFast.packedGroup 6 0x506c82c93ef1db21cd43c588a1107222cc82a8777077a50845a243bd8e6a18b43618b47167a0ae628b85c5239d080639a800f03764fbc39c834b290a2b9c1ae835f031e062c0fd8115024a06442fb83ed07d21dcc1828fdf077e1e9410085270d7e376c3c588b30e2222ea100cc511e5a30d2007c1bb27de1834559800f03fb2d0c2f18b5315fa07f45aa88090a3253920fec7490e9e1b0c3b086731ed5003e0dd860d15661d3c9f78201077a003c28c934929ce0ae40fe8a7c8a331d3c2ec851b0b624e542a1804d084204741fb846b8fbe15fa15cc2b50a2a37e4a67867f141107f65058b1709da10442d48344801f06ec3068ab304024fbc39c81750d7e1dcc2ec93530fc60ef415c83bd079e07f4479800e83fb0ef45b8846b03fa285a235d3d916fa2bca1dec74f0bc62dac5408b1b09da10442d483452692283a1a2c67f00ce53648e142018376183455985db066e2dac4b7820116b23a8c8ad858524662cba15cd50d16b108063f18ab30bb60cdc5b587391f920ae49f783cf02ea003c5b882010d862df45b28a048403176c19b874f0e7224bc50b934b03fb1454a80400f8c5a1da454088f1077a29dc54489f10e9240a4a348a9308d622cc0fe8201001e14641a2888896fb1d3c3619469116e1e3496792f296e32be45a38a0f0e9207fc5494b6b8bc650dc5a386c322b653e45944b6583fe19e48cb91c925e52b164118850957316c47294ab38e9e1ce41a59063290a0d741af8761031e04840c5819107da0fa43b982f504e601cc37f821b0d7e0cec01580bd08464d9c257460d837618344be932116864fbc558cb3916a62bf428b903f107220f442088b9239e51a42348b5510122c7a4bec1bb27de0d2ca428ae706ba0d7c0b58125031617dc1f683e91fbe0efc4be932117161dec459884128ce443c614497d972a313c99091ba8c1b06ec2fb860d0f4a2ae456293ef15ce178c76c8ab1156603d45b5897d03fe29fc53d93f914ed25f6504897d27ed2ac69f78ed915ce178c55880f516d6086477a8b6508d22c625b5cddb06621a440dc83e70ece0efc2c28f350ef52d967208ef508d204ec5794ae7a1120514013835924212b4e874903e957318343d281bb15722b169f785e31676508441e883b0b2622e4428860b1ed24c0a55cc60d0f4a17dc0dd85db066e4fbc0a38ab30bb60cdc5584ab395661b0c54481ff0fc6285a559ced90bc61ddc45988b5044220eca8882a914fe50bc53b4ab18bc64fbc3f18ed9043239044be8a93167a04ec5804a938d8619e43bb8a41a1aa465a4beca05027628323d2c1bb27de1ce41a5948506ba0d7c0b581fb032204940c5818f0ee60fa41f683bf12fa1e9435f86ff267d25f62f1897d116622d4420883b28ce51ca4bed0f920ca2e323d2c33707da0c141f483bf0bc61df43d288b31082519c94847a5a1f241945c7477d8bc640a436184670efa41f437688b309c6216c77784ae8c1b18345a287a520b22d1a2c3cb3516522c6c2c38ca6917743e48328b869013176c19b47a5a8361b0c3d288b70f1a45b23d2d4691ec518362fb81bb27de1ce41a5948506ba0d7c0c7908903f604540c8812503161dcc1f483ed077e0c147ef860d0a4e1afc6ed86ff0ec21cfc388877b1166216c3d292bf16f60e5452747a598061e945fc47118bce2e1c1ca8a5a8a4f0cdc29393bc8c1b31443d28c348a4f18b4361860d0efa41f445986ed10b6088427185268c1b1b0ca7c93328a4f457c34d840b09d7119c2574285aa2221a43be41bb850a06ec27588090a4e22ec3068b1f16a64f64a0a8737165a538c5aa460d9012149c45d906312fa228c39b8711188611a40e391cf108213b4427860c92fb2ff42d485e3038e1cdc83648bb981e2d0c83194791865149e2938bdc901353b429383b7150a2ae4573906328d62b12293cb0f20c6537c5e344eb850a06ec2fb84eb0a4e20244be9321163e22ec5a9846927b232ec07a8b5491771e2ca0a88b318be4b6c45d90f892fb0a140dd84eb0bee149c404834b264225f45208737152650746214a938e7211a465d8481080a101c6ff4a41850a06ec27585f70a4e20249908a4112fb0d2c60381c70b2641b439b941d17f92026627932116860d2c0e3859320da1cdca0e8c328a4f2fb45dc8bdd08d24c84a0a8cbb205211fc2c0848109b6101c6e48bee89d706ec2758b0f076e2a12275c1bb29da1da414284eb0a4e0edc55c8a9315cd149e5f68bd3177211a42c984ed279113ae0dd828509d62fb45dc93d917b906ee14281bb0a4e1cd44be45c5914241543c588b30e8e43e488788090b8925f682c941690130efc0b593588c871d3c39a85d90b624e543b2840b0ce6401a293c1bb050a149c321880920c6178c4be85e306961cd40e388a3076e2ac4a3b8ac69563178c23481c515921d7c2c284ed08223a5c305497d8e6a071c2d4906d0c160edc4278ab1105e5422442c46926dd202639a88850bc6071c52083b715262b4428b88090b2640fc305897d15352a4e0e385e308d22acc96d8b6515a64f2c5494b658b2645ac7d34ab3916622e442088551f4e182c8708ad29483071c2f1878b20da22cc2c2859325b650548378b8c910b178c0e388851566145c4048593207e182c547897da9d62132442c1c7076e0e6c3c5906d1166164c96d8c0914824f445b846438a4e0e4429381bb0c86) (ReplayFast.packedGroup 6 0xadc5b78bad17360edc9a0862d110a1a7c7029513108e2de436085c5175e45dc2ed86b9172205ac3a98acf193e168ca4742b795620d2c39a81750efa4b044da816b05061d245b983b707821e2c3b587f50c06436c806886911661f9c42f807b0bd617a40fd898121560af415b915f257e1b2c5b84b7397c645dc4218823106254841b081fb25dd2dc6068803921891df61a58735077e40340fd902d02d621a43be8be290d3178c8bb90ff20c91df61db92d6850b003c5998b71001e31041a5871118720a145c282a99f5a0f1481c92f10eae50f2142c5e30e7a31243168acb290a05ac14283bf136a0a0c1528c4b109230042349326854b1b0ca3488690d390a160b587490bc60d2c39e873520ca436c45988411bca11a460085db1092312c361828505520a94a58877c96e3003c6208acb179a0edc39a8c390bc623d25b5c3b7278d2d9633a849e95cb0edca814ae3a2362c2a56bc3931535254628a949091e7105447989510a652b3e1a5873d22de0ecc39490390cd12b0ea68885c893f1cd4551878b1142127c43d88650dd62ade151951095630e445fa4aa3a5e621ec42d8221232e0aa4a884a97a75a5442549c3990a4d298633e885c8fcb2cfc5a48b0325be144c3f2497b8bc250cc842947491e71cd498c47f38fe61d6a42ec75b1f82465a424c6b91f91201e1cc8b608fcb1d2c09d94f087c31d2c1f047e1a9ea2f8a321cf4323263152293c39f16c10f8609d81fc877b4dfc95f41fda9de17220ddd37f22bd003e0dd800f169606ec0078c6b03fa0d2c559948518ae0d7c0b5818b077907f600781bb03fa0d441f0852718750f860dd800f0c86305c0fe8c6b15c22f941db83e1081e438448841fd8376003c0fe8b9c8c87003c0dd8be50bb60cdc63581fd173a0f843218c3a8e6346bc43c46438376003c1a88527a83a2d2a1f0c00f0376320463f86c306a22b8418583b70e6e14543c588a710f620c4375867316961d444bd41fd8376003c1c88be48377003c0dd8b4d0376003c1a581fd1566521462c835f02d6062c63683bd87d20efc3b441fd8376003c571873517ce0edc0fe8c1918da228482a83e1187a418c1de8c5902d6145c2f685c887c31cd41db88a71062145420a891102c214c20fec34b283a06ec00785db066e31b46428ae317ce0edc1a58735187a14543c587f5114e201c3f2883107c20d7c08a81670a5d06ee00781fd0e6206ec29393ef22b62d043168735163a2cac57d84150a2a1d242d1871906861f6a293c1bb0e6207f400792d30c864b4c3a787350a4e2b5c55b92a91586244497d90068a4f4b4c5958b41110a2c720ddc73103fa003c1a59063156606ec56b8ab70fc22b0a0ddc34b0e9e1cd40dd835d03f64d0a0ddc34b0a4e06ea2f9c79f109217ca3f0c5a30fb5149e1db85a30a4d1cc60fe800f0bb60cdc398915b169e2d043068b2a85271cd442e82928e63176c19b81fd001e0d2c8318ab3287e1f84831834b0bb60cdc3a787350e6223cc5f48c3f0a2a229c418897d073629aa4bec68f12f70d7ca5c876491e7534439a8677093d1cc61a585db066e1ce45ed897b18de1b0c479835d06be07ec1008a6109ca148439848f387222e4a3f0c1bb0fc22b5c3068ae48fc30edc5ed8be90c1b14542e7c6770826168c6ea42018cf20c34957919683fb003c2e785f70c1a1f845a081fd01ea4fbc58e846915ce39ea0fed3ef03fa08023f0c60d0e720d2ca42835f03221dcc3d2d0590d7d183600785cf27de176c19b860d03fa2d04100c735166e22847d985ed040107f65a08a83166e2d3c3d285ed0d860aa40fe82008f4b2cdc5a78ed90bda2a4c3f18a108c1b176c19b85cf27de003c1a5948506ba0d7c0b581fb022a04940c583e9077e18343b48b8918b6309c3a486c30a2a1de4459885b105e465c98f852e8ed31d1c28b85ed226e1dea306cc4d0c1a30c4459882f231d173e00785cf25a61da49aa83bf0e6a2d049dd8b368ed3003c39a85cf25a62c345a08afb166e0f049dd4711804e500215fc62d116622dc42d87e104421e348af82bf0d362a8c376460d989a4e2463745cf869650742e7834b0e6a003c3068711076e1da43a8835d03f6127c33988f08e232b5c55b871115851da6007834b0b9e183439a9341076e211c3b487a502d63c1a3d2c8a11f662dcc3d2946125b617b460247a58f4a309a3b4cc4d18623034289858d0f7118363068bc48b9f0d2ca0e85db066e003c3b488f3290a173c0b58ad715862a5c5678ae50d8642ac28a85ed226d23ce1a587390ea253141ae835f02e2012c0a18389228209a4478c5b90ec9173e00785db066e1da42ed83b706961cd49a087f51142211c4338fb311e20d740fd885d0b9d23c65d08c6f18b61e962f692da8ed32f6c5e88bc517d214543a385ed0d861ddc459882f1082463ca8b85c88e232b3c2c687da8c1b2f442c6852797b61f6c5db4519812e4a1a1dec5d9024a4fb2100cafb28d22d3a0fec8692a2106ee56183b71789003e00781bb04022acc9f781fc801f1cd40dd82011566003c9f783bd168a50dc4958aff0e92436c1df851922b62cba28cc8a120aa45dc2cf816b20da0ec482481b927390ef639a81bb04022acc00786430fea217c1de9513282a4944339900708262cc44048b16877b1d3c59493350ec108060dd93ef040225f49908ab11685080600781bb0402))) (q (ReplayFast.packedGroup 6 0xe649b68afe82fb224c44888411f6605f42e4418383060e648f08aff094208cca1e41839676224c4488841106e443c985942081ff03fc0c182b50549171614182212a210da60ff8a60856b178c142cea11122226c7d9885520f23da430541fd9f5a40e4a1e40ff854a16ac15282850e6a03fc5438b11286e522207fc2a5050a03fc1cf8a7881ff03fc0c182a5050a1cd42f1948912661d5c0ba81f920f105d645a88951d4104c61cf893281ff060c152828502620d94316873528360ad43a094290a2e03fc1df83ad075e40e40b581fd026a0e0a07fc51702ea1da487c816b116622d490888891076077407f85570f0e1ecc88a42b59c0a436483685c507ae2c22098c183054a0a1409893b30e76509439a82b515e22bdc1db85e10a2e41dc7e3867520a621242f742b58e765094316873507262c242f0851706d211a48298849206a2c4a098c62d03060a94142873525d6506c83587db262a414c2f785db0d724ecc233942502622bc457b83b70b8904c628a8393161225ec098816b1bf9060e0c182b526da0a14a1882a48d43479458d469f85c2037c84a45878cf6478415cc89310b64f0a15ac183054a0a1400782b5286a506c5a2862d15021cd415c93df168e3ac458d867b197a47848ea889b090e1f7215cd41b166a1d0c45a88b9112a215479091e10c16283c33a9074856b060c15282850bee506c9a28b450c5a2ca459a851305721d0439a8af90b0e422409888bb28d20efc5a383ad20720ad44248cb106ea32aa15acb45056a2ca2098c8b3116a222441d81308b0f2ca459a83af077e3cec45d8f2d037222cc08a882f033a176c2c342b98b2216746124183854a0a140c142a5850a003c0e2869f05721f9c9b6873b0a36178c5ad8b030e92215c0b582a505060eb41df877b116622dc420878d1bca11a434c8b25109245b45ae42a596b618b458185e3054a1a845ae886f1d62211c59284691bc9215e3a9916e8fcf1a7c00782850e6a178c5458b1528da23d215cc2b9268a1a7c0e2800f050a1f9c0b585e3167e1da488783bf108a0eb443382830d411f9e2f183af07660efc141944511660884350cb5b160618b435082a508d22d747588b2485731a7c00782850e6a2d6c5458b15167e18b4a369341108e0ae234fc00f050a2d221b9c43b0aa90a16a0e81c5050a0dcca4a86cb0d3e1f961cc8b968b97457c234885920aa172a3f0cbd9076e2b523becbe3076e2b7a3b5c20b042600b234fc59d292a1d0456186cb0cea1a7c1ae902d06be062c6ed839917311a7e33e839914450dcea4a837315b62f7c1db8c9886e716743a0867b15850a160e283730d960a1434ec39917010a161b981c50d3a16ac3a082848d3b1b2c33a867d0d3a0d74816835f0316376ca56469d8732287a34bd02d03160d7a1b9c1c50e821ccc1b98c3517922b1c2f183b721b622841df83c120aa4b045c0816b221e30ac321c75725e10dce0e28a930b561d04561867d073e0dc639e8711287e252c517875504660d741af838909ca17ac0a14285884a21720fcc3bf25e1071600781c503f20d2c5ab41f9801e07146238c8303f22fc463b8b570bc632343658ba90b3e1a7c416884d2326182c08a81b906c240b40b5917710d2211c1df88b9136a51a40f48c8f053e0c841f541f9988e1cdc6468aeb131a0edc9a0878b108e22cc63b85e3282a38145328abb22ee4b6c60f86970b8a1b04361903902d62ea42ed8c63191e40b490887550d72005c01581f70ce210cc45681f901224ed20e2c00f050a07145a84285850a07141b883510e420d0c007873516b62c0c3168749169214542f18857108621ac45a85c7276211a45ae884916490dc63218285038a003c5ad93450c5a003c39a8b0316921d2428a85e30d3a05ac8bb87e510d2210c42383bf10ae22e41d6837106e651a43bb828320722d743608e6108d22c94424871d195232c42ba93c08d3b178c1d783bf20ca22cc417859f2a11190e0e2800f1516003c14281c50c860d0c1a88b5b16921cd4a3685150c5a3f0c3a48b028c87003c0e28b5b001e0a140e2869d001e0a140e2946d0e6a228482a864302d645dc5a44643801e0714388943f076640b490890390c851a76a368b49110a2c92321c62d0e6a51b4450886507660a0c34e86c10f1622cc1d783bf21f207dc00b85db123207e43b585e321b61cfc32193dc8ed7515462a4643886619c20e2c34b0e7a0a1400781c5190e513480681fb205a05ac3218c891092306ca3294c7257d190e00785cf190d07161a5800f050a07143658643153a2b7c34f882d28f51b2e1a587110551190e142800f0c8631ec5d685e30b3e1a7c416884d2662464a34fc5e31f664154a4b90648c870a141a58643201a40b40b5949d22ed190e0078285069650fc5cd835f0696167c80681fb0e7a045415e8c15109231f434f864318aa20b42f38513234d1a7e4c1873d056e299c27286038a4218d46b042bd882a455495f42b78d8619e424f41c5850a0d2c00782b7057a2bb4557859f038e2b7c2f181c50c162af442785db2a310af61a5943f001e1cd415e9341108e46041db873d1306167c0e3839b20da299c2f38c5506ba0d7c27285eb8a42437a15ec00f17c6178ca42816b08261f8215bc34b050a003c15b8adf155e2a742f183c125b621a4459816b105e40b4a908360856f003c142873d0e6a) (q (ReplayFast.packedGroup 6 0x79427e86b90c4a17f406384d909c2137425684b30d72212438d903b012e108c015932305590796149800f039e17540f28c4918ce31ec2f68b5b0d961f845d641e5852620840c181e518d20d1c61741e58e8e23ec0f286c316b923ee2f68747001e073c2ea86cb11f6079436187e1175d23ee6258b850d8604ec47d4821987231544108c7c91f71d1c3d987769043144c1a347e18a261d2c09d83e10aae05ac41c819d105e4702149c73505262bb46338bf5076e215c63d429385261ae47238b3f28b22d2439a885685271cd400785d5104221bc0c1829317ee2bbc2068c6885271b0c149874703c90a4e56a8bd90fc20a4a437cc7d169231543a38adf0efa2f8c388800f0baa0afc1df92fd075a40e4a1d42bf8d860c2c3bc8425057d0a4e1498eab0c7a127a410c00f0baa30bc5658bcd18961d1c1db8c390bda21bc2e2c1fb06ba2cca1b9c6b909fa3fdc07a84d902bd0ade2ef891c850b19dc36187470bda145c3bb907d11660dcc3758221156d03ee00785d5066e1c4407d82b727de13ac0b582850b8a1454209852d106620b442f90550b92177c2f6891d18ca2b4427186770c8a1e1e28a852d10661e3448882af0ddd171661585c517010a1600780fb056e175419b82848f0b17f427b862889d7003c0e785d5290a52da20bc0ff09d50a163a684170e9a4fbc39c94c502d60a146168b830b8b17b428b83e0856f03ec15b874d0e6a1e1428a8739298a05ac3c385c515a11e1e28a8413122214b41db882d29022f523c2cbc9158e103461545c58bda190a15bc74d01f60adc20bc51508264b3c6ea440d876e215a1a3c4130cee375215bc00f0baa0cdc39a82b71f5e215c61642b78e9a0ada0f2c5ed03ca1ddc0b588b30b8a0eca15bc739298a05ac142c6c303ca260455f41e58e8e17b428b91370eed03ee00785d5066e03ec3a6800f03ca2d140e7835d07d20fb43b083c704e601cc19d891d017a17f20f2c1e515822b3456e85130b9d07960f2828518a6144c5a3835f0ec20454339841329d10a1636192cf093d079661b82b70fc6293a07dc00f0baa0cdc3c3896b06ca4d541df891901f6314456d8513050903ee39a862d104223ec47e8acd15ba1b0c3a385130ef222cc4178221111214b42979511082e103407d81e5068e1e12410c3b72a3e314c289882092d71d3400785d5066e2464a6e8787001e175419b89190e6a25ac54a8b99170e2be49a082b70a2620d44be8a2292d7003c2ea833712321cd44b587150a26314ca3f83c10d86460a4b5c00f0baa0cdc4b585cf15b925ae39a83b726821e2c41a88b30a5e04541af944f168d24665f08bdf154a1ee636189808f0f003c2ea83370e6a1e1c3a88c37186a2b0415b9365149d1e1e61b8c3515822f0c5bd86c3076e435c85546438b92210c4189508856b31245fa8c21076e1ee2154cc5528863052142c413076e3aaa0fed42b1651060e28a8517185d03fe27f84f70191003e0fe80ff0306003c6418285169617642c281251ca6166462b428583fa03fc0c1800f1906168461d41fd81fe060c14280ff03062d2ca0e80ff030607f4142c34b169507f607f8183169603fc0c18c3b18d614540078c8315c21ccca4888a7076e2f9436583991739060e07f81fd03060d441a5849883fb0a140fe83c50c860a1448c81fd83fa060c07f849883fb507414281fd26da060c07f82a9093107f6388828503fa03fc0c1878705524c842fb800f0b762b9c7428b3902762bf2154c0ff03060e6415a4285830603fc142818301fe25aca0e818301fe0aa44b5cb0f0b4e1ccc5428b430bc65222154c39f05511e1e99c859118510ad65bf949517290aa65e3949517b90a161a8834b1949060e07f800f03062d5a0e2d50b0a8d060e1a5878681ff07140c180ff06a20d2c1ac82a924510716007818301fe0d2c5a841838b52071407f834b0e6a003c5ad8a87286e522458882b506962d141ac8182838b07142d5896b038a03fc1a8834b12f60a12530ca0b1bb62cc24bdc5e3286125ae0e280ff06a20d2c0984933873e241a0e2c0ff0696003c5a48351160624c4545893512d624cc0e285d90c5a1cb42f1874914c23534592846923c61b045328e530a8e1614205897a94cb1764390877306a20d641ab872b0e4e048c0168431258e199c1d3818b0dfe0faa530ceb116ba544c36186771545260633b849e92f713b49e2496b81fe0d441a5800f284524ce007873501fe0d0c1a583510c5a2c0c59f874b1692178428b8ad290af17b442b49199f5a40e4388943c91eb1d4c39788bb8c6a4a921b9c8b3116a216c41d919706e6457a437c6c306160afc3bb48578a2e1fec9dd8847077e4d8c2e446038c6e08bc33640ff90ae03fc301886e90af180c07f8b0d073e215a45cd2e9005921ae41b8fb30a2e17b42ab877b026a4962301d41d10ae03fc3018b4d10d61b2c1cc8b9e90d703fc3018857073e2f9a301c60310d603fc437c8570e220aa61cc82a915f521ae30180ff25a62cac64c88568c0721ac42b80ff0e2250fc1ae88b9074221bc2d2873d12d6180c3b548b98b421654613486f8b4a2942435c8570e820d740fd867b10b921a62f6817c90cb521c9a048598832151a42bc0ff001e1e1c5a847e7809e10843eec02b04351ece87d85568f0f50740e242a587322a4207fc2a50b5603fa2f7c6c316c9128628a817c856b) (ReplayFast.packedGroup 6 0x1f6c547839713e9201e55a89f9082a19f48ea4417839e376c39e88490fe61f6c1cc841714391fce0e78ddb0732105c51147958a26296a2e6c00f039e376c36585cd15220e5c4fb45cd801e073c6ed86cb0732287c20bc74106d10a960fc800f0baa389c07d82a50d7d0aa61b88adc854b0a94365800f232a073c2ea8399082e14541a389450f2a210c154441797320dc633a9309055a0efc96442a986ba07ec81683e906be06ec0b583c7031e102c20b85cc854b1b2c15286cb073217bc5c141f981f607e41a5835110420aa40fc835106961c841a180fb06e2212431687f30e6a414c20a8807150229dc28a87450e31201e1db888515c51fce39a8b0b15e22c1428a874523550dc615481f906a20d2c07d837116d647da1b8c2a903f20d441a5834306e203ea272d31516250dc658585150c5a1cd45898af10cea1d143f942a981f607e41a5835125d507e607d82a906e2190c40381f9168a533459041f9855203ec1b88643100e003c42486b909fa1c6c5888a87076e1cd40fc84e4900f1cf4424839f177610545ef8587a50620d444d8ea082fb1ae428a889302fa20bc2ef928301ea522a1b8c0fb0b0e0dc20fcc78b03f2201a412c515082619ec6ea48078e82224c459933d0eb50dc607d8371073e03ea1b8cb07073e2a843a0836906e2201a410cb1109cb0e4c57f42a981f60aa42728b1315120edc3f0c74122f9139607d82a909ca1f8454386750e6a0edc97b47e18cea4c241ea82ac89cb2c442f78a78855303ec27282a88f4b1dac1ae44e5873e13923cac9511731139639e943f0f0e2fcc55689570e820da451d839906ba0d7c5b681fb09ca1d54119885d0c6a100c339866c8f0f19d430042a98552190e1cf8bc8855b1b0c8a591e085531cd40fe8ac9154219d497b83d1261107f61cf85ef1795070628b903c81f703ec1a1872106960d440e081fd10922ccc39a8b2516b62c0c5a484150c5a14543a4871883fb03ec0e0834b16662d6c5ae94f7169107962ea87730952479a0e0c00f2362079400785d50f2e1afc1a8834b06b21c841a187350382073c6ed94b702d60e9c15683eb0f4a3bfc1548515123a18b42ef8ed9209d07061a581e503822c8459d8b2f2832510a0e0c1e506960d441a187350c5a07040fe85151db213ae2098718838307941a8834b038207f2155c013025e4ff20f2c00f2362003c1ac82ab03c90ad633b86ee85532cec57f8795168907960f2834b165e0d2c15441e5801e0d640f282ab839e13ac1d383e883cb1c84424835106960d0c0f282b5055510961a38a88856b14542098347281e2442155c62d0e6a2cd45a38af90a261d2c85092e083cb0d441a594f2838329f439a8b27160e2bd476c83b7038103ee00785d5287e03ec0f2829305561094576898f18f6145415a81cf0f0e2084321873d16b51e1e35f8e2716b5109615580fb03ca0a4c21287db082606ec0fd835d1649109615581e501f60a4c0078425039e50fc2ea89830f0e1f84410c4fb0a06411406483c707d51f8635f8e2716911e1e07d81e50526003c1558983084a073ca1f85d5123a1e1c2fa8e2727a61afa212c4250fb62af45728bbe8b8b1afc3b944258e6a1df460a88a7106223cc5a442ab81f60794149800f0e222b2c6248c01187211a415584e30822123c41288230b8a457a155cc01189230e423485d50556073c48e86290bea444c23f841d08223af40a88e68855730e4234862d0e6a2f341db84110fea3a3442f88270556457a0f2c0fb052610945ad842503ca003c599878709fa1f8428a834716b91f862968c7d1f5a104c361867705062a5a3c3c00f039e1c442ea891d0bbe52dc0b594fb169110960f2873d109210946248aed18f6324432184e30cee104c9418787297d190e3218c7a884b079439e8849081a003c365873d109214b428a85d51c4e073c32184a9250e0454297883310be104c212915e8c87145400781cf0baa247431485df0ab6158c8b7816b0c8514b663e8b9b0d8614b427192e10cee1bb642d93568a5b24742ef94691166216c970440d881a2b2a0f2c3e103ca2bb45fa8ae518f507961f081e50d72391c29641bb83764a0a0f2c3e103ca14b6a2c950316910afe209904283cb079456f94f715dd07960f284e30a5a0edca818c7d06161b0c97091c90dd9079639a82bf0a5a079428a886483cb1d5c39e8711287e003c2ea898318fa1b0c0f28a6706be0d74816876b031e483c80c84ae857f003c2ea852d076e540c1db92fd173631f43a482be8a5b2f8ca7b8bf6881b1ee462543e198922b2c3dc8c4b0d72391c59942a98826515a149d1b1001d07960ff820081f703ec14982a907c207946338c2118f6144c20a85ed0a5a20b482a85c902d610320f2c1e5164a1f6c5a441e5801e073c2ea86cb0fc21f6c20a81e518a91f8660a8c0b16f21e562f687e087c303ec14982a9185e3124600840d02d630e40c185ed08d23edc42288670f2a0a0c7d683e11709103600781cf0baa48441d9819f002e45941f642a990420aa40c18735081a1f6c15a8aec881b2af4605840d177d0aa63be82a890431cd46178acb179a0edc42b8c388f4b2cbc59385ed0a2e1e942e488431046457c53e81ff14151e962088b16855b2ca45a28b350826144c6ea867f141d0a4e00785d50f4a1e5a0f2c5130a5a2b6441940fb801e175407d8293039e)))) (q (q (ReplayFast.packedGroup 6 0x19a20bac585038a003c0ba84f70baa17f4311469d8b2e30aa2e5c7b91859171e2e49383108513962cb8c2e83f3168c62441c586961e1c1af4175801e1754314834b001e17543c3836102ea031c0e0c5fd0c4105d61e688031369024600785d501221cec0fc81c1039e1dcc0e285c70d7e4cdc00781cf0e76175427285af284a0fb41f48eff077e24742ef81750ef5171e00781c1039e4cdc007809103821cec1a185af038a07e4424800f039e19eca12875b11223ecc41b85c707da0fa418283bf055a1fcc83c45c7a84a2bfc5a2817d16750da6735926119e9071600785d501221cec0e08773039e07e40e286bf09ca16bc2da836916b62a2c59f8b25260a0f14208816b07d62d2419885ed143207fc2e544e5801e073c2ea86291dfe0fb21b4c1c1001e02440fc81c50b5e16d45ad8b3f16062c945a482858e96145c23485ed02fa4cac2e341c58e76003c42483430b5e16d41428b5b15162cfc5ae835103890d0e00785d50e761dcc0e78629094a12a42a0819f0a3603ea142c73b10921cd400785af0b6a2d6c59f8b030c5a1d2c14283431692145c444883902f90a165ae8a8b16b607161428b48838307040e281f906a204c20e0c0910e76003c2728849038a07e439a81c102620da434e867b23c2224c4488fb30d4205ac0c592b90a22502a350c00f0baa0ebc90883bf0796007415c86210bbe41e21b4c73b001e21242ea919f0a361d5c09194d50a81070639a800f0b5e04c411a867b23c22244449885b0c5a1a848f2874114f62c641b48755038228222e2c62d23c9070611981c089cb17140e281f901224e3c316800f0cf61754272851b0a82102c8ea47f3968e17b459e45c58122003c2d781c503f24e3c272c39f16161394212c5ed161108d6a0c8806838b07e40e282350e4e0d44212423581221cec0078235109207142ea85c5233e146c09185410fe61d5ca6a47f383f2024439d8235001e21242e2919f024617540e2851b0a82508c3a794d48b8b024439d8235109207e439a87f328b217123f9c00f038a08d404887f309d5201e5a2885716751fce34e906f0f0d1a7600785d50c4618a427d85fc846b0714048873b001e175434e8351287e1c4411a919f0a361d5c091854124ae4a9a3f2c0ff0c5108d611a80910d7e1cec00783718baa1dca11ac69d06a21c440e2800f0baa1f9411a81a321ea050c95d42358fca003c2ea809106e21a741a88711287e07140918807031e050c07d87f30a8210643659403046a03fc31390bd0965201e1a88711076640e40a193e28fe7147429c93b481f717543c280fa8fcb003c2ea809106e21a741a88711287e07140a187e525721524392851d08360e24365823928051f961a8818b076640e49f147db803a44423c3c18b1e0d1a760fc942306e307141b881c520de003c2ea87970d7e07140488f070d3a467c9ca818b0e331294314469d801e02442ea8797038a1afc78380fb0bfa13dc314818b09d73ba495c41c583f2024439d8735001e16bc2da9459038a212427583510b8b1a7459f8b490bda2cfc5a49135164907969018b14838b0244007873b0baa171438c8091001e16d40fc85d503ca24c40e241e5801e079404885af0e220eb481c8143070613aa38cc091001e16d40fc8719001e02442da81e50b5e04740a183ad207207e41c194228edf02ec1e641e583f20794048800f0b6a1c661a894228d3b31ec42b8c668b0f2d743dc8a8a83cb1c44a1f8091001e16d439d85d50ee61afc0f28d7109d60f2c2c383b30d9603fc34e876f0a8d1b2e4c9898f0f7223fa34ec5af0baa14f40c5818f23ce42f4257458787961cec974829e89d7024400785b503f2508a0f2c00f0baa024439d87730d7e1c442da85af03f2147429b942309d6068c0f280970bfa420c80584e122fd13ae0fc800f012216bc2da87250e5213aca1183cb0e22050c29a85d521c606342579021117a0e2411986930ccd13ae388921107660a6481c950f0799109682e942281f7175407d83738316188a1b8c72720b90ae627d850322a50aa6316869a838b1cb49fe81c4854b09fc812827a83f3507c04841c18e8e21aa07dc549094a1882048c1c1012203ec5978b450826161a0e0c1f90382024400781cf01f61cf43658ddb10920a94154839915362ddc513867d29810aa65cb839714c50a96365800f039e376c5c0839714a907060fc8491012203ec0e08b590f0e2cba0e0c091001e07e407d85d50e7a0d2c71386bf0e821a743f285152922210c0e081150a5e20d444d875b0cea2eaa0e0c1cf0baa06740d1816b231607920bec5ed03810246316800f03f2073c07d873501220d0c390834b06a20a9442482a902fa1d0454085150e32105453d417d909250c428a862d0e6a1d041b48719082a05f2154c34b057229f2152c00f03f202441a5834301f6201c0e783710a2a18b439a874109d502460fc80fb054a0aa4248842514fa2a0453b83970fb6003c0e7809102fb376c50440918e82003c8ca81cf0baa1ae427e8373123a05f4048875b0ce6376c4668ffa884b003c15c88250fe50ae63a083690dbe073c53042a983f20a9400781cf01f6201c15c82a90a2a109215cc491100e0ae42f78b0085731d1415c8e4a86e30dc45a3480794fa17362f78b30882f1d0442e42a58c5a003c0fc81cf01f61cf436582a51092376c2e68417100e) (q (ReplayFast.packedGroup 6 0x2dfe04082f901912df607686130f092dee02e805900220074198821f04f12dce3198aec92e725cc4b74b4392e62d0a5a3c4f324692d0e5a1896f0b7d2d0e48b8973018a17ec471805b24a6164c0a98e848b23119c354455191c62d0c48b80c50bf6179c73a88e31686245c2f380c50bf62dcc2c8805d00b601642a88d45089222bc1df8b47070624022a8c73f00b601643aa890116f6154467f844912022d1c4574b7b968e41e41b787b296e72d0c4718931122e179c4b74b7186da3c125b5c43d1f0525ce47185e70bc625ca5b2c3e304fd2d1e02e805b06da0dac7274b438e9e24c43ab8399120112862f184a0930f1d5c91d493f8bbe22ba48dc05d00b61cac391838891c7238c4c38399127e2c9c48d4b3d8d1e491a471cb3d0fc6238a59ecb3d072a24fa59ec3a1130e497448d478f8f1e1d6a59cd51103f60a0c1694b298d760cac3834b278eaa48ea58dc30507cd2c5e576829720652bb635b8cb695d70b8c84f4ad58e9e2b524c1c6b31305023604d808c95cf04040a144b180563c0a257c4b10ee212ba572c36b25592b8e7c290bf21cd2b86020906895bf1cd43c54add86520c640644adb822e377a56cc04d205e04aa56ac5b30ec92b4e3a18d0695a3184c82e4acf841e0d72566c0f307d92b2e1a7835e876303c4878410f8762043c0b94ac98b2a41da563c20f20192b0617b9160915f22bc8f04abf8742282a55ec5e320c92aee0479316956f02ec05e86dc956b01f404184b48be349ac6b485f11b212ace09f8e7e95633fb41404aa59f3a3e3c2248d8e904b1ee44124aa38eaa08cc9c54a9d839e376a2e3c5c71e960f7c75b4a9b8262508a330c6610e5d2a5e0e780e0952b1d543364a9383960fb234bc86f0d2d1f6e19887db0396376a548c1a3033e040c88c4a8f809a04ba388d0570e2231c2532c0b9018a141a531c02d02e25022530c521081121ae3ab949883cb0794901886a94b70e84527c3991435288e1a490de93f316ac5fd42178096085a4fac5f90b05260e36786aa912f1d4c44b498180fe02041d948fd810623f24bec66b038a400a4bdc1c5288125ae1ca8b0292a34a4c0ae814d19f924660338d6891fb0fe401648fb86560b62479c05b021a4dac0a248898a8e2216396835e90df169ca23486b8742281a432c14f1d0d215e1a491ec9093356c7a8843d1ea917c621d8d748307060c2f88c388fb71c343ed8706908b1d543dc872e90870fdc40348358712209e086872e904b1d5c44b4821823600b2403c34d069e00b23dcc3530f711fce2b587e58abe1cba387c5ad0e1d1f6e26a85068f730d54016478589a6141a38cc4ed0c1d1c462f38c548b0f4ccc2c3470f8b4616a462045238eae148c1aa872e8d9717647d5802d023a150a350c09b23491a5e5d18b848b9b172c5e6859b17d5172e2d094508b8f0f541eb8eb28b0f309c2f68c308a5b14b41c8839b145514b65b78395147912a66af826104ba093c69b4491940a0e4450344258baa1e5a082c105020e1cba046c5db011910360ed819a87c3040c0cf429389da0a4a1a1c5e328ed0a662128b0a8527103c2cd8f7e846b143425b41fd878e03220fcc69706b905d602380a081f703ec24880910b5a05d20c6c6c3206d05d6048858501f60d0c0ba818d03f20a4c5ad41f9956607e20c6c00f0baa02442c280fb039e188c0ba862909fa177c27b84ff0686063414981fd0e422ccc7e4852d095214540cf80e102d604542e341fd801e1a84599816b0a5a14542e4884310464b845ae418d801e1754048858501f6073c0ba862909fa0d0c55985a3081905d600785d50b0a073c3c2862281f702442c2800f0baa03ec1a8943f0e2205d435c84fd109218a4310871b0b9606341d9921120720a6400e92a1071105d604885ad0122161407d81fd02ea0f84837859718cd07f604885ad0122161407d817507c20d4439a81fd046a41bc2c343e18e760d44a1f800f0baa0f8211ac00f012216140ba873b01f60d44a1f85d5046a0f868cf851b0eae45bc92b818b0fca0f2c9784235812203ec3dc82350b2e31a211ad351012107f60ba80fb03830d44a0e4175812216b404880fb02ea1d5c0e086cb16b64c3404841c1812207040fe85a5073e2a820fec5a503f907060e0809101f61b2c0ba8757261a51643878b5c8383024407d81750eae161482e83e082eb024407d83510e6a05d411a809101f605d40e085cd14fa162c53f45cd8b9a162c2f78b3c8383024407d817506a21cd40e093510b0f5164437885715a9070607d80910e32161a0bac6cb03821f6c0ba45878b0e1b2c3edc5a50bde166461647198122161483780fa8d3b168c34e46cb8b0a003c8378351287e175436584e50eae0d741af92f1205a0f2c0c587e489cb168c272415f82be3fda07dc0910b0a003c2ea80fb0d7213f442486290c421c84783818d0b9712cc0afc15f08e6400207dc0fb09d716b404842ab80420aaa0e0c5a10b2a2afa0bac5a10b2a30aa07dc175284602442c2800f0baa1e5c07d930d0baa1c9439385430a821e1c38c40fb81f605d404885a314f903ee00785d50f2e02442c285cb2362070400785d50f2e46c407d41c18e5a0d5c1ac8d710a821064252900b038103ee78380fb0f0e13aa2e5c00f236205d404885a3165e165c2e546a1875e48443ed83b282eb0244a0f81750526168c1f041c58ea6) (ReplayFast.packedGroup 6 0xb7c02a88a921fa43740ee81e310e60a846d286cd07521a541d2921083b3135c02f86e304960b7c8888da503c643243c887d1054620146d086cd0d2a076424b8dab08aa4094660414b89ba017c3278db70cfa38c40a580c91b6203a4720c45b198138e60a98d9a9c63193c6db86631b46092c18182fd0dae36a46d290c921ca1fb47f28db10dce486a714c1b9034e06946cd8d9d250e4de2712c2e30dca08fc06f826f04ea368c6d09225086e43946d587ed22ae388e18a83df1b3d38660a387df0aca00546d9843f088e36c47e88cc09c1b37f421a4e058eea36a26ffc67d0dc21b8c6d88da705ea221a1f8c3f1099610aa6fec5751bf71dd46da41c987b206a40e44df9a25a160a6fbc64d231137ae35c91da9bcb37946b484431efd379621b843d1b0d37561ae90710ae7012c0954567960a0e7c592455d8ace1574397456d8ada15cc83f4d1f9baa347c0a98e389bab05a48dc4dd38eae15f26e8c16302a638c26e7d14d1c21371e6e38e19091636c26e3c48d090e36ba6b8c04300d1357e1dc92f897271b3c5c94d479a8e3b7c1308d269a8f095c12c8d469a9b35340e381bf1339353651a81bd133d2f0e79392828f531ea45e18dea9a9303ac9464d45888610dc6b64d3588262bf2683c44d1f1532f628d8d60990b04942ec93fc8407020c0408202925f13c430749238a26162c297467d8cfa321c642892f0cea248a33ecc87190a19f465d4ab181be2eea33ec67d0026008c6439185043e32143398ab10d0e19ec4734ab1816e004c558467d990e321419888d10cfa248a65dc39f121532de03e8081216532c635b8ddc99571c9c3958666995308cc13f4ca78ce611247bd4ca5a33a37da64ccdd11d1605ec6fd4c958e4e4b1231ecda10c7a36aa647c3511301203669a86991a9103f607e889d101a1eb490b4c87810201fc74f4c85a79e01fc04083b3069624d2641c1511a31320611983270d1a09ea63fc6bb0f2d31ee33d874318f347148f44c178cf6305a638c6bd1f9131b625b84b30816119c7724c6b852e49b416b8c6781ca027a464c677119131968068e9b00960a7262fc3bb0f15316633890030d5131466288b3298af477c9404c5588ea1aa2629c4df1e5d314620a8b24989f2bd41cb8a0a989b28445a581ff150531260e7862298870a5c7d64c3f8e361c7c02d805f0afd2b065608704987b1b5c1d84bbd81be2ef20e2c693038929065208f1c98771adc31986aa853b0a5c14e821a9873175c4f34867860a219a61bc73b19290dde3388c3306ee1cba61ac561200530ce17f921c986310142414c2f8e760e2441a91ef02852fce39a8bf2985b3a7497647d9802e1f62412c82500592b062708ac09857095c12d8c29aa0a1912612c40f0cf642ea610c05100a6015c67b4c19835a069467547b38bc636523bdc7470f661dea60bd3c30b42471260ad19f0ba216bc609c04d0a81260e3198982982317642a347ff89fa1ffa607c6cf0281303604082fd0761302e76b815b1c45302617f823c980f06a406e87a2980b08cc13d497f8bc63ecc82a897f0eed300e2eb854897fb1a443b34bfb8c4203c43114bf98e6e1e2a5f9c675200d1fbe57e81ff14ed1f063e08a710cee29d23e0c6850cfe323a0e4c1c90f821fba5f5c15102c6059c67e4be58e763c7a5f0c02702512f7e72d8cf1088e395a5eec02508412f6e15382dd061d2f666748e29088e38925eac773094a3bfc5e8c0f30a112f3e26793ea976f00545db4bc98d6a10825e1c15b03721ea49274bc180f201dc6e34bbd85c6424c5754bbb83c20a8c8584bb7805210825dac0eb07d92ece03c82dd054642525d6cef90d323c2a5b8c36f16e12eae0768070974b1adc2124ba383de0be411e4ba18212050a5cfc0e903b52e7610c914117370d24025835e973303cc13580688013002400688a893af179c0e381bf13ad2e5e26684c10c112e5635d82d297230c143774b8f8bc2182a5c6c04f043d2e0e31a84310cd92ce6289858b262214ba511c6750e6a41dc38990d293db1cb4393857c93d71cf451149e78d6a1e5a4e7c6c30dda465a464c4ef08221ba48e4863e8927267c24988c9139d27962d6875a93c72c6c78e49cfa01a270a464cb3913ce19ec2d6874113ce07ec8f0885d112627a442d86b50c8a10444f1449393b2267c5c689c309262e0c46489eb1bb642dc38448c9933e279c0fd8b830416084c3f189ed0e821cf446488e3171627947d58b8f0d8627a431989ce971f1f8c4f686751721273e1cc89cf069243425c5c675082616843228fc126f92e0e24989e703f60c14139833104ca27ac3f189ed17062e545c54b838cea1d04795937110f621e442d8fb30c821de4315836b0cd21d544e7487184660e0a249c6c113ce083c4d781fb17061f8c4f6874110e227ac5c78779077e124c5c186c11192238c1f3849f065e27a436c80c890e31f8c4f6874127ca1a3436b83bf06622324471870d0e0e135436080c90ef2140445989e310b62e0c4384b958d821b0c4f482330eaa2e4e319866897231d046e78b8f916622d445b885b112a1e34322875b08961ba25c6c99f0fc627b44e1902317170e644e74b898d82421a34fc4bf036e1a7a58dc3bf16352e1e706875a970b0c8c9364b838cf62ce63f189ec90cf18b442f88671672190214dc04f11f90a3e14d828f001d2e0607680592261))) (q (ReplayFast.packedGroup 6 0x18f60b48cc08bcb09dc135866a89770b6c1718ea11b4d0916122824b1b423f7c6d340d981b203741f9406b80d633020f9c4c91b5a13340f9446f8df61432236c0db01ae0fce6cf800119810ba617182e884ab366c144825484bb09746d343f182ce367a189c5d10a8d0c4626584cd098e36b46da8c351b5d0ba6371831485cf37846d541d980be19f4064911105b60bfc17a8da51b46369c0f1822701ae1f44402845b195a36c434c81d91b5d0b760348cc084b319f416e8da505b619cc4438dad04b20b862248cc084b309ac5d1825905110b7616e82e91b4e36e407984d5223d0a260358d9a84b309ac7ea8db706f62e640208da10c7a0d8412c8a12845703bc7974207888636b2102c1631b3d07862278daa827b12ec1f9846e81bf11046db406b800205446cf4001a2ae36ac000822b1b590006000823f00d636dc0748259005f1fac6d04001800200bc8a18da6805f03a40358db70cfa000401780df1b72455c2f28da90dc6078494e83d5027907866db8dab09a211b209ec00104ce36842f28da905c203a402c8b7f1b4a0a8c0f0831106260b9a06fc30118a500be6cd929d000217946d4826b040e369a000c06b1b6e03a46d1929d047e037c09e8db322ae0fc46d682891fde40946d28019005e368431e81e3270a15a48648d9b0f921f0c10282a31b4e0dbc00043f1a2ae36ac115c06b087636da09ec06b1b6e455c2288daa81bf455c0358db71b56037c2288db281bf36e406f8dab00d636dc6d1929d047e03a405a8da10c7a489421d844d0fa236b46d8884b09a2187c34485070eb249f206fcdab00d636dc36f86e11b6211446d9861f1fae1e9a035c0df1b5a01ac09e8da881bf08ac06f81f38c9e36e206fd29d01be36a413b8da703e6366c103c20702ae36ca0f9c0e91fba368494e823f01be36a457290e50fda09dc6d383d515d636c42688dfd1e8904f64088da3027a4a72035c3f11b7217946d1806b09aa07cc6d845e581d21eac034826f1b6e17947468dac905739ec6d847ab8f5636dc32b86511b5a0fc46dc47ab808636ac2f287a7887636b22f2c05901d219f417f80c909a236c48ab854d889a36aa06fc0df00d500068ab928b1b5636dc0008da907c6438c236c44d1b6100068ab8fdf251636dc31e8dab01d604d41df846d1b5a00047f780710a96006413590031f9a0e0c2578dc716e911b69458e8d1b6d00069458db71fbe368412c80eb000201c43d5826b21364ab46d14207840e09560a98cc0840f0c140748255204a01c46da87751b72193c331827a800348549038d9d02a2054c0008d9f198209548ab8db502a633040a88d9f01d201c411f90251b4201fc2368da704d609dc6d18db705d618f4103446d80be0c143ba8db909be193c064823104f50a2626f80e9050f016404092d0827b03a47ee8da1047e2b943e490cd04ee369c17581df07e236e409e8da505fa02040748059181a36c40f980c8827b03a47ee8da105460a1a035c0e900b204f46d683f11b720c0c035413d80b203a48888da51fba368494e82771b4e0b940ef823f044604f411287c9219a0a2434a864f1c9636e206fc0df0457195c6d140df89ae134426e84b90c9e36e406f854d1b4d037e17680e91fba36840ef822300aa36bc03d8db51b62091c06f86e522ae36ac8a6813d044a1f243e890e5103a20ac3ce846d0bca3fca09ec36501d2368c1b78ecf1b35001e6dc86e50982037c16d80c70a9638346cd8053036600146d182f90cba36948b488730d9a1a648858dae800b06cc0298375000a1e743d390e5001608aa002c005000e04f2706c4311c193b7e03c81e3229e48ac6d0823f04921fac6604ed99fda330275ec15519813ade0d381a91d6b366c1be8da89d6711246db4eaf829e366a413c10b104d3a963ef8d9a83e3152c2a981f09d43016407580c89d3f0df474ec1511b353a5e22184471b62184c6d94e6585be0b946d391271b492df680c90ea84ab455c6d5861504aa36b4074914916fa10dc6d84b7d96fa3f8c404927c84ab158494487e30b7d00ee06e8437087e01bc6d58db31b6a00ec6d382551c4b069c0d28d9b1b3a181e2b28ba08adb0df46d14255897601ec8138da10ada09546d6456d8cae4fca12ad0271b4212ec03d82552442399212ac26f27e501be73d8d9f035601ec21b8dab088236dc01d8da70086037425e806f204e08fc1378da11b46077c91541f3817a10dc9468daa83e305146cd41ef83ce36848528c97002e00ac0f981f11c4a07bc0fd80bd01d203b40758da705a207bc6d282a31b6636c46cf86070056325c21a856d0cae189c6db825513f538962ae8435017a01a2408c3f10ca236e21f8c54d07e2369a2a6c27725390fc607483f11fa201a47128db087e303a49468dab0a9a01046d082411b4609bc038424184820fc4408909b24493a2e9458da68a9b152c2a68e971b3515362a9854d1b6a4a2c2698da71d1636c274bc0e9028600547e880691b62389413b8da68a9b152c2a685531b66459c6da4e8da2ae39aa745c4411b6e389494e4e7b888610dc66091571b5538967128e7588863302735c43b1b5530c626c8c309ccb10dc6d54e6180f2499a72bc24b048209246db8da11982395c8ac8db09caf11046db8443204e33025e7c497179d394e24b8daa9c9f0ea46d290c90fa2201436686951c971a648108dae9c63) (q (ReplayFast.packedGroup 6 0x388a120c4411b59015e075807080770a24339837d0a9600ec6d8915903e636846dc80571b6615a49458bab227a36b46d3826f1b5609046d1405780020fc201dc37d0002367c64b8057035606a40d28db51b5236742ba85771b5a00ec6d784d91c5211ec1d3920e80af015c745437d801a050a02bc00100ae36b4187cd9f001a050c2b482e982ce36ca02bc0011b3e00ec6d7800d086e36ac02c804311fa12f402b80d9192e0f7c21f8db3204e48840a18da1047e15ac2af8bb303ea3692172c1b5036e3ad2143c4591b6507ce1728db709c607cc89780ed040a33020f9cda709aa07cc6d982e9061e03240408da5050e19446d1430f80b2016c75e4287848e36cc864828707be1a246cf4287848e0b7c236828685d311b416d830305fa0c046d48da51b460dac1ea824722520a1e87287ed061e0a8c6d091590c7907ce37b84d50a1a369c309861f1b6a367c0f981ab0ca2368c2368edf02c636941438cc085cb36dc37b84d501e61e9c66082dd8a1a05a46d9861f0409094628485d30a1908ae1be8e0483b300346ac41af9982044c660846d1b4e0bdc6dc82f51b5238e40068dfd0285044e2248dac81ef050c6cd406b81e61bea004c4e9001210aa006c06b198200046cf800d1d3903566d491111b4901be1b78da280d7003471c403389ba135c6da85c31b5d003600680331b720c046d182fd1b4a0bdc6d3846d060636a406381091b3a04340858c97011237dc6d68db704960fca019c00d00d6369c17a82f105e636a46d28da300661f241b59208806700340358da705e236941798da303c6031c0198029219a0a3434a86990f6901ae084800d00d6368c17f82f91f7501ae00680bb002a01ac11f824905b901ae035800d0212367403b803300de36d4266846d1cc2369417d929f1b5102be89c8db080df00a403784c1099636c407b8dac80df0154236806b001a04246ce8077006643f484d806f1b5201ac0848d9d00ee4a7a037c2fb1b4a078c911406b801a031c05d81091b3a0434085801b004202c40d881a5035e36d46cf8da90fae000496e82ff1b7233046d38da3049201ac6d684471b6615942fe406b992e07648078db6801b04246ce802901aa00346d6806b03623b1c6da406b8042006c06a80c900de367c89786a51b7208ac6d386e50982094406582e51b5201ac6d181091b3a01dc718406f8d4a36e4057806e81ef15d47e6406f821236740d2806b1b4601540848d9d00ee00cc010801b01aa032406590fd10e600346d6806f1b5e1a946dc825105ca36a4086810b0052325c7308da509061a5435386cd0e5e37fc3298db6801b1a946dc82510042006c06a80c9019601ac6d180550212367403b803301ee132c3308d9f034a1e7c32d84e9115242a46da800d085617b40b7406f8d4a36e426380210036035406480cb00d6368c02a81091b3a01dc085803301ee1ebc6d6806f02260ba46da406f8d4a36e426380210036035406480cb00d6368c0848d9d006603dc2f2806e8d4b325c084810b021a20ac3528daf01121ebc6d646a58d4a0eca415c0d5021a042c0148c97011236b43d787b5890636ba3d7c2510042006c06a80c9019601ac6d181091b3a00cc07b84c30bca36d432d81a50f03367c330ce7b225d196e03b822906ca38622f2c05500ee0ba60d8879f2152485a128c02101aa01ac6d1810d0216325c1288db705d2403c6d642e9804203540358da31cae369c750824d198103562f282e51b5201ac06c82e91b62196c66080d701aa369c6cf83e321c61a246d9465b81b236c426880011b3e036c6d387a70cd517960848d9d0bca06c40d28db51b3e1374269882b1b59179600a865b09ae133c6d68db1017a179232dc1091b3a01dc01984b900d6368c02a879f215202f407b80151b5e485c6da84dd09a636b46d885e588863b621f9c1af006600a40f18e612192130c3e48daf219a120c34a828c84a3092c1288da71d423302174c01b0042032c06c80c909aa36c2172c109077e042c1d740af8216042401484cd0982132c6da8db11b5a044c7e6406b815e04340858c9700d636b4059c65d0cca1cba035c10d0216009c11e81091b3a00cc64b80ad016601ac66040b39b72132c02b8427047e01dc00085e504de367c6d38db7034a0f7c06d90fd0f120ba2035cc97028e1d4c397864b1d6500ce64b8033016636e40358d9b0216043405642599b3e053c66040b385c6369c36082e500660b6c01380b3047a1794136825881670bbc6d480b3006501ae0a9806a85cb00cc1f982e500660bbc3318db887e700cc16d8021004e08f433186571b7236dc1718da7110e09ac7208db084b336dc660825905d7116c6d842e59b5202ce1be8d9b1d3e054c1f940af86aa04241be83ae815b196c330406f8bfa36d2019c2db0052005400d80211b460bb417582df1b7236a46d388111b6200cc96e8ea11b3e33049ff806f192e0224103406f821a3aba019cda305da36e426d8daf09be36b41fa84e11b6a006c4088db105ca369416f8da705d636a405980af015a03dc014801500424ffc1d48d9d0b86485c3d787b5103e11c434a92691b42077c3c0803300de3302408c2ed1b721354732456d86a645fc974405380a601542b68d9a8fd7116c6db47c381de0812036c4df05ee3a84009867d00da36da3d5c43f1b591e9e07992308df70bdc87846898002) (ReplayFast.packedGroup 6 0x1546da84bf098a36c46d790ad029e1b5c8a88d9e80ab0c446dc80531b3600ec6d6802f08da00040a5825880a700ec6d68001198200340a185690aea36cc6da84bf099a36c46dc845d03e500ee006803b0162014a01dc00d00760d94752803b006201ba01dc055007636c40008cc1005e00c46d182df049211240f98db9087a36ac87387d1100a01e45718daf099e2f3c0578695227d01e6006854b027203da02ac00d00a709546ac8055098613246d780531b69015601780311b460b7c0008cc1049211b40044053807636c42698001198210f474b8e530a0d00c60008cc1006236c41038657006236c400087eb198100c602982f91b4a0c046dc802f08da000466080551b6e097c37180791b4200c434a86991b5e2f3c055407980aa01e46db40ab88aa36aa03cc1e70002330402980bf00ba003422a8dab009e00b41fb811280ab015432b8dac80ab014c18082f9018e02fc02e802f0002330432a864b046208dc02a8daf01b201b60578983179d01566dc8da5060a000466084670d321ac402a843d1b5601b46d082d1054627fa036c00d192e013c5be834b04390156000825b1981014e02e802f000233040298db1215a36bc0368dad04b60152036c0531b62017426880c90cfa195c6db405580a636c402e802f08ce01546da84d316fe03246d2867d03e636e434c806d09a600046608e970a1901b633e81f31b6e369423686df0dfa00c43568da104d223a202ac0531b6200bc0008cc1001a11240f98db900aa0b8c1fa84c300f611b40008cc100a200343ce880f113a10ac6cd822b03e1015617281b51d49014e0368052805f00bc6d88da700da0152017cda700aa00bc6db800119821c0c26882dc80ab00bc6db8001198236b403c80550e0602ac10240df8a1209447f340d9887a36aa057c4970a1102ae0008cc1088e143430f8db280ab01546d640a985e2490a03ccdad005e36dc0008cc1018e02ac0548ff900f102a601780011982081406380c501820f8c6d480a91b7200ec6d891331bf502ae06380c5018236dc0008cc1047e09cc1368da11b4602a46dc92250fa2204c2218db12266133c6da8daf113a3e140ec8d9a8153000466081f300f3110c6d8406d8002330422c8db31c7200349134055807636c2029cdad0077000473a402f805e0004660805f022500be0008cc104c200ec6dc867d0ce600040178da30cd6015489180c91b4a06bc17a8079219236a487280011982115422e8dab1b6622041888ec31b6900be029802f1b59014e0008cc105e619f402940558cfa000466080c7089236b4029c88705d500ee33e8001198201ac17b8db10192137c103402f85c200061d3803b1b6e014c6dc806d1b4e00040768db10cfa016400686631b460b7c125802f0fda439411381dd03be3684020802d07ee1532017c0531b7201b46d3803b1b6e198c6d1824b05be00040768db10dce09ba000c0531b7201b46d384df015200ec6db867d0002367c02c80c905b60c0417e83031b4636946d4824b03c6089c87287ed0f8e00ba029c0551b6200ec6db8053061e36b202ac0531b5a00ec06f4053815200ec6db8053017a13446d88d710a99014e01d8db700a60974029803b1b6e19f4075911f048a368a029c03b1b6e19f402a8da300a6369c075911e80a702a402a8da303de00046cf80af1b6a014c6d481a907b203646d884c1015503660548baa815700ec6db86e3060a1b040548db10e1623b44758bbc80a700ec6db86e3060a1b04054867d0002367c17f8b81047a36c43858eb700a6130405540af807636dc37183050cfa1b0405480011b3e016426681ab0eea36a417f80c9047a03b40298db10e1602ae47683df1779015601d8db70cfa12ec0008d9f00aa02c40d481a51b5236746ff8e4e80ab00ec6db867d097602ac6d3846d0dc609bc02a803b1b6e19f402c800d0fda1fa48728429044e48946d781dd1b420ffc020802c815700ec6db867d0976016407591231d42369417a8da906d643243e68801078643243e490cd03c600046cf828d0d92070c73040a9807636dc33e80011b3e01640578da701d6090406c8db100d636e405484d1110e0bd418f850d1b521dd46da861305d102a611f80af1b4e09c46d0826b1b4600ec6db867d00b2090406c8db100d636e491287cd100202a405580011b3e0a2475082f51b520dac1eb83c2851336b411f80af1b4e09c46d0826b1b4600ec6db867d00b2090406c8db100d636e491287d11026003426784d31b5e36d47c2889d0a9603da120c0af1b4e09ac6d1803b1b6e0164144881105da36c46dc806d04810a2601d8db70cfa02bc6d38059051236e4035806d048236c2144c03b1b6e19f40578da705123a8425c826b1b4601541388da1047e00046cf922521ca0bec3ce81ab1b6a134c71284dd1b621eac6d942fb8d8201ec6d784d70cd50a260578da704d6368c11f80011b3e0b6c17b82f505e236e46d48da50352398418882e8815f0a246d880ed204a00ec6db80af1b7219f402c82891b6203b41d384d1019208fc6d082fb0462368a17dc03b1b6e1b8c16d846d0002367c0ef82270f22439415187ed1b4a1fc417d8da8815f00ec6db867d00b20a246d880ed074e13440648305060209ec14480ae874f0a246d88dad007636dc187d13d1cd50a260008d9f1d3a000401d8db7061e0902137c46d0002)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x249c495862905d219cc1888b3b01b62cbc18ac5a11f690c46314892b124e00cc17486730d8241645ad85df06223ed206dc92b124e00cc2e8862905d241642fa851b233e305406d87090ea6193c36b8df9039a407a06dd161208a036a188d0590b2a2d6a084d0450666387a06dc31f1c3d00ce2ef80330212036c82c8b5a81b72cec35d8a870d722c845a981c901b50c061d08ddb142907262c28b3b0e8e104433d805523c23ed48ea81ff11221b0438b8a15106e155c2aa813b0d1a109c9c88afe81b71d1c5a987350d762a1c35c8b210ee217fc36f862909c61c0437e84110b2a19ec8e98055115e3d7c76b81ff01b60722084c03316a61cd435d8a870d722c843b8841102122d6c0c3862909c6474c18089c6861f1684612430189d62d4a0c3c5850b5e309459741098ee22b542d986fd0c5100ce5a987350d761dc42ef89271256061c2fa8b45006641146e5810883eb07fc0338cc882132a1c0e789c707760422019cb1128321e2c45992db15fe00cc084d0d923622d6a019c757124e24ac1df8351075a0ebc81c816b071a00cc08481f5165d061e59d8b530e6a1aec2ef892b168a17f428b80c7030e50649dd87fb077e211c97185c8830f17f427080c716762d1428b86b91642185c0dc86bb150e177c49581cf138e0eec043818702d641241e283bf07c62bfc86c870b16b61a441ca8a148197032c7c542fd950e0eec00789c685f72fec284862085f3135423742f78ea615fa0d4c1ab035222ba178c6c30dda47a2175c7310dd10ba6560870c85cf16a42d18597184d0b962eb854084d714f413541f58e761d5c28d85af235230542a081f521850b8e2bf810108d50b86026853d205e04ba058c351078a02c498242dd8b6a1d9a16cc5e320f5081e35a8fc8840b081c10241c983921fc2162c41308222ffa151c6f50ee50a362c785e120e50a262d384e70bd224b2143c3bb07722a9a137c05f108509b66b384891ac909666dd8e688493092412c8a4684d701349cc842284bf100c21a425d802e009c0954259881e28fa12ac121023622ea125c04d1f4909262098a3e848b1d349b290ec8483041c9b542378d6e1e5a115c34913d622e204fc48b1af901160718045013d08a633d84110c5a475a113d22916a108962f1916b0b91081e1278d46840b351c12682431a6507ce38d8fe680ab015433d91c483e31aec6f541ef804e005410d41e38d6e0a5c16b41e189e21ba20efc4070901077635c8fb883b31aec10889128387146c28e8aa2836f1aec195870c836b1b4c36841b388364a120d7cb9b204506961a4835d1d26085409f802c82df1c546ef41658c6a10c433341558d7a0b620a7c4ef230d052e01480190251044e0898df102ba33ea089c14d02a6338207bd1fb18dd03ae014847a81b3036471d81531a4103660b1815119fd035680985fa819737942278d7481631ce43a8924720de4fa41c3864b0fca2e82057d12107cd001602e8004815703cc7f1409797d6347a03cc51710d101be0b883b3058a066a036c32307d9015633d864480a71adc14b86ae80770854093836080671cdc7e240318d7a1a82017c95102ae05a495b400d86060322005d021095d002603e809714c5001e35a81408003000412a400583ce2df2000c005000233043e1837d000e36b42b48db30002330422c8db106fa001c6d685691b660004660800501e205946cf40079b4e001c6d1837d0a9600246da856500d9002616f80011982092400284c9001206ac3c04009800a032c0044007800a000466080071b5a058c3c04007801a1f7c1bd837d192e15c40594005801a00ec6d68007000a13746da81b51b36002c0a14005801600146d8803b1b5a0004660844f05cd002e00380051b6200ec6d680011982002c6cd81b51b6a1584143400b800a36c401d8dad000233042b48286800f00146d880011982078402a8da5010200146d88053007636b402f802f0062368c16f8001198211b402883f700161e7403d8daf09ae44440648da905fa001c801400b80aa369404080051b6200ec6d6805f005e002c88880c9086a36a417e8006801743940008cc100a200bc23680530062368c16f803b1b5a135c6d7807b0f361eb412484dd1b6a1e643f480051b62137c6dc86e5062a0f3c06380551b4a01bc6d483cd06ca0ea41128d9d001600cc0b7406f805e00c46d182df08da00046608051007636b426b8daf09ba36d43cc87e9000a36c426f8db90dca48b202ac053005e00c46d182df00023304124846d1cc10016029803b1b5a017c01780311b460b7c0008cc1049211b4268800503e619f406482fd1b4a3984002803b1b5a017c26881f30cfa03241818054800b00146d78db9007636b4268805f00de01548888da50d3200c46d181e3005e0b7c0008cc1049222c4864406f800a36bc03d803b1b5a1344029805f005e00c46d182df00023304124846d1cc20354029802f0062368c16f800119820924236800d04520d941ba8ea480ab36a426881b3036e06a46cd8db51b3e15d430b85fa800b01546d4803b1b5a400c029802f08da00c46d182df0a9600146cd856900db36cc000863c80ab00ec6d683ff09a2014c02f8001198200bc0188da308da44446d28fcd00da3b7c6d584531b6615a461a8d9b036a36d2029c0011982014c0aa80531b3612e401d8dad00be000466083111b72) (ReplayFast.packedGroup 6 0xe9c2ea86290b0a16d45978067062203d41be842b87362c42188c03316b204345ad84ef06222c82214c10d0fc62d6a1d3c10d16b6073c58883a705d31d4417443a780c618541d343c38e6e377a1d3c10d20ba2d6a0fad1b1167505be0b781f5028e04348378b5a83eb175403186150c0e444c080819c82df271c0868b5b00c60e9c59781f51d822cec2898737026a177c08b858d231e20b441b816f0aad0e9e2e885b520de52ac7a7854283eb051c5d09304821b16b40fa839f162204341d383c2821b04342d681f4821b0e7c588892b124e018c08683f507870e6457f9379260904361cf8b110e82018c0198b590b0a18440fa81350aca444c59d83c3020204342148b2f0a8e1c5c205940d26fa224c3db8b52885316140fa81350e82018c2ef803316b2155c41e889b26f907d60198b590d020e8450a839915fe018c2ef81f487eb17547b28e028787162c28980630bbe44043bd41f5915e0efc43841878d7a30da09bc5d520a1042627086dc80c70fd45ad874103ea16140c3803316b2249449483c323c2224c44c889110b620643c688370dd21b143638b5308522c848e88b2f0b5e2cec20892cd08ca1c5c317863100c6019409b81090aad10a60c3803316b20f0c0fa858507ea2d6c8f088990f1a1bbc18284291622432c0fa842b0e76174c1e1858507ea2d6c8f088950e660724453442b88522c442e991fd00662d641e1818703ea16141fa8b5b23c222643c686e90d82224c493892b165e10ac4e3812d17f2045c0e48ca1193613dc0fe442b88522c440c3803316b20f0c0fa858507ea2d6c8f088990f1a1bbc18290ca878700cc1fa83c288530fd49cd44078e6e2b6a1fac1f50b6a2cbc2c2818707ea00cc5ac83f110fa205c1ea40f590fa205c07a43f580662d640fa83f10b662cec2da8b2f0b0a061c1ea86ef102a20bc81887e3164228542e98309150e0fce35e879687e31a143f18a1487ab1f8c50a806701eb03d423241f5830e0f5458883d9138e0fc45ad81f50ba2174c597812d022e168c70e87e3142a0fd420e8b5301da104c48c41f587aa2c441f88b5b20de0f644e381f5165e04b408b91b107e50fd650a807100ce338a1f9caff1676051c09d858d1be507d61f88b5b20de2bfc5a281f51676051c09d85ed0b2e3a120fac1f515710fc61ea8b1107b20fc42d68b45138e1d041f98b5307ea1cec83b91e10392101c2a092b9009a052c21044078e5a146c03c8b3a87eb1d044e38b2f025a169408b907723c2328c3c781c911261c5c590885b23590fce2e88b2f168a169428a81170f1d0fc6019894f07850f662ea8c4887ab0e7c5ad839120ba1d4457f43c3a81a2d6a1becb9107d90c5639a8b5283eb146ca29418789c6061c59785d10c4218942da8b5b074e061c597873b0ba200cc5ac84e30c4213bc59081c90b0a16d45ad86810b5e2cec09cc74720ed04de09c81370efd07264e383bb0ee61af4543418789c600cc5ac81870c42174c2778b20830f138c0198b590b0a07d459085d30c4a061c59d85b316b61d049be8893105e072408b91911689061e2e985850e6e00cc2898315138e045c297883106ea2a1c35e8797030e2d6a18ac4e30ba618940e78b11073e2d6c188c73918e203ec5a941f5806613bc5ac41c9874e271a0c3cb59022e1a0459c40f588262d4a073c3b9114d00ce01980e7062a072459085a30622168c0e48b21081e1cdc01980e70e720dc44e38ec1022e3b32073c1c916421aec0c38b5328322d6c20883d5165e168c76e8091220d00ce0e48b21006603d45ad837d138e0f0c3b886bb16a62a1c04380e70b6a2ff45fd8a150432028c03881f481cf07245908b530822271c07a8b5b165e04b420e81170b46384c07385b30a262cea1e1c37d138e03d45ad873903922c843b98f1f165e04b45a28117081e168c941882d106e0f0c2d9861b16761d1c66f817d27de2bfa1e1cb21165e103c1e143d58b6a1d7a1e1c41d1c25039e0e48b21081e271c07a8b5b0e7200cc9318a87010e1eec00081b901ce18921bec0f516b6072459080330baa073c48e8ddb0c46138c50a85850b6616d40338b3b165e103c81888331032119433f8b52866f4f4417441c9866e07245ad43378ba60cda199c39b14290ba61c88afe83934e3c07ac0f50ba2174c5978b210b420ba207ac1870b5a03d434383330662285207ac1c90e66478444a88a7138e0eec07a8a86839300cc0e786230b0a07221bdc73325ed07260c38033039e2d4c06d8b21184a0c520c3c6b90d762d4c5908a8706f6061c0e4810916750dee5a9877100660df4399889506f6271c31183a7839e4e3a1c6cb5306fb1d0433d89e486f71aec54383758776229a07ac6bb01ea0c565f28b2e81eb00cc07a8759062a1aec19991e1112620bc1bd8b210ba613f4256840b06e90dee2078375a5062d12199c927125619cc38687070a0613ec36b80c8862b0cac1938e1e821317b45a240db8ba64f52019c0db09fa2c840198b2f02124164188cb5b05d330945a940338e7600cc78f4109a0b216b45ad40db8066036c382868d142a41641d08b5a81b741645ad80330bbe249c49586c109c20ba406d85851f6a19cc38681091ff50ba627086c10ba21754597905916b61ccc01985df124e24ac6ca88b305d219cc38690451d821e2a174d05916b6177c18a40db8d8241645ad80330bbe)) (q (ReplayFast.packedGroup 6 0x1cb434d430d991631d4622946118390c1e183830d15dd1a6e4358824871f0e3c5d48a25073a2da21c7c69b14e20e3c5f8469b872e0e4c51b46898d121a6c4e6839713c11a6e1c7839d13a11a264cd89a307262672202c40513d509666dd82591b7a123473b432d94ea280c1858a3c821f382c934409389ea18cc57686db01260a5c1e6810f075903ae02984db15d9024e4dc84f5052e0d441d683cb117e18cc0298aed09b6454c04993070d122712049c4f5052e230c45f832d0cc2024c075468989ea2dcc3608633052e0eb434483bf267619d43a083db1eb11a263448aed052e44341d64689876a0d440888e0a85872c141dc89ba81d702f405d80eb0585198e1cf8b12834f306468281a719d1198614b90b28cb7083c1b146558bda2cda31ec4870d3518c67c48f390d323df2317c2c51839181e7cc86e31eb917ee079850c8be71cb428e851f0ed6346a2f4c7270e5619a2256c4b3252a12b22f2c5a90b462caa2a6c54d11251786802821c821b19ec08645b780262f722c7c4f31abd162e36191868aef19ec51b45758f12484a262c0770b8613142f9456b8412084401645559fa615522abc51b0265155628d8fd88a9b20bc8c842359396045c59940998132106c11a45038b4a27e2275c9cb073e26e2272c4e5161d13a6589839b142d139e27e870c85d3192c1c441bd85d22f9c0de89e889cb0e6c50944dfa7262d5a26cc10b0289132e3408b8689931d0463c44c781e244aa0e4c2070391130e2208d44897f1cec65e44bd81a22f6a09ec48702790be607982f883e7174c0f941658ea6059225dc5d710b112c635c87fe892f0cac5ca448b8ea62e0a244c6bb11f501160c9804488df062c787446d8d66303a223c075178110ae28d8c148853009425843f180b22b821eac35510690f4e3a6930e85db0bb457141f9869607e20bec74702f90e9e2ec93be85170054145438d8e7a215a1beccbb12690d0e2d684e4866f0d4c97443338d724c6a18ac3f70802151a188c04b20d10c0639292c28197032c6f28447087e10e46b340cb81960c04229844b1ae50c067bb84591ac5032e0658f7885fb048c08e88ba85d306fc0e389dc82df10542ce8c2c821b1ccc453907710461c4c8f240638b4e47d4427885110b622549cb91e4806700cc5ad8063271d03d627186ee8067018c0b78ec100660bf45a680f516b2202435d8b21186e2d141a18b2e81eb03d45978b4500662d342f1810c81eb00cc5a684f302de0cdc17480f500662d340318b110c12214c426878d1f661bbc18683d3142a43e49ae85b116750ba633b8b52848b179c924416f82de2c840198b4d00c62c4418a88a283eb1aec61b416f80661ce40b781c998e2003a0b7cb530e6a05bc5ac8063162200cc5a689c701ea13cc97c416f82de018c588839b0ec21a4450a416f80c60ba458840f58b2e4d7c59d406380662d340318b3b0b1e03d45ac816f16b600cc5a680631676179c3a3903482df018c59d8033169a179c07a8b5902de2c842788609109e214c42d878d0fc628540e48aff248e19cc5a986ef0822094c32241c980c62cec07a8b5900662d342f3816f164213c430487e3142a214441d884f10b640fc38b831082df018c59d8b4500662d3407a8b590e9a41742dc84f316a61cd40e4828c80c709140318b5b01ea2d645a2874100664dd20acc32f1525018e1c6816f138e018c8ad8b2f02b20ccc5a9415980662d3407a8b5909e61ce42ed8301102a213c232860f02b207d476e430180662d348ef8b5280c72c841808b5b071a00cc5a680f516b213c41be85df00c61824389884f10b64b345a9437d96420c045ad8033169a03d45ac84f1168a178c28294771f2a16c4597430180662d3407a8b5909e20c0444d8855286e1822180c0f506f905be5a28033169a178c0b780f516b200cc5a6830116b61d0481a430181ea2d640198b4d071a1f8c1808a1510a213cc033881708c60f5421392ff165d05be2ef816f00c62d6c3a480b115fd0e3607a83f116b10df65ac874126f90c060198b4d037e03d49d48b5881eb2d4c180905916b62b7c07a4337806650dc5a643338816104c2db8b2e86232d4c33f92cc860300cc17e8ebf168a0c0459d859700660bf45a68311171e06e466f431186022cec0198b4d077e21347d990f8860309140198b4d06022cbc0e48b2105fa2d142768ebf00662d341df83c515fe1d242f19248860309141808b5b0e9e4d2450a8b5300ce00cc17e867f0826477440a846509c61a2c0db4301848a2d4c33d8600839300cc17e873b0bae31c40e44289a59a1044a6c4245806616a45a641f580663f9c17e416f8bbe1d04031c03300c6152c2fb410daa1a2d4a07ac8930719018e07a8063167600cc086816f21de2ca20b7c033169a0bf49288b5b0e6616ac83681b9060104365888063021a0e7c19b8b5a821b0ccc58840f580c619cc36f8033169a2494494868b16b6169c8f0889b10aa22bc7da82ef125a0a243059205180d018e5a98b3b16b21d4c0318b2f00662d3481a876316b5018e5ac80332a1a2d32019c429142a03d457f842b021a2d6c0198063248e41bc8d886150b6a05bc09687a925160fb207ac10d16b607d42a5816f142a00cc4e3810d16b6018c2ef918d02762cbc2e885b520b609149108548806704345ad874d00c62b440198b59085228540868b5b0d0a) (q (ReplayFast.packedGroup 6 0x1eb4466861705f60c0401b80c50172432c5a1850d14ca30fc6388b7a8c2f0bec02d805900360044094802e893b016c02c802e85f70c0401b805b00b2212c1f6861f05f620ac01742fb8602212c01b849d07da187c30b873d1fb650e430e8c9f0f56432c02c805d04f2031400e8cc505f615242a0883d06b60444908484da49632bc532484b893a0c04a1c80c501721a34286449d806e0c0427187ad11de212c471924b14ca169c65783ed11b623840dc85150c1e213c417849d11c9212e3d6830111de212c01b873d24ea3f6c1f6484b806e1cf402f805907da3f6c30f8cc50b5a17c241ec6b5104b174c71345398732234a180c7ad104a20f429c83010cdf3a6c4984301a33e01642e8873b00ba016c337884b073209e4426854706022402426c01f002210849228772909716b402e805920e2389c13f82790ce607ec426466f919a0e6483888d28a7320f401b87ad0036004429c88ef219604a41cc8b2711a514e6412883d0a7216bc33745398a7200dc41e90cb0022006c412812912ee212c29e87c302762c9c4a347c380be016c02c927906d21f0c738484b92ee209402c884b00be016c5938947027639cc67e84431cf9212e2c285970cde25da29cc5ad104a20f42e8803700ba016400d8011109607ec29c891d0c4204a42d78e2704fe19cc593884d87321bec4a0805510ba10444a186b5127114e641e884b03f6209401b805f00b6016400d8011219604a41f686150196102c29c8b2705ee1bec1cc80551281212e02e805904f120f641287ad00ba016441e884b109a146c42888cd04f2262405c801f002200740ea8c11171a061c210485190ae007c00888510841215e01b80b90f124d3a428d07100b601642eb811307321fc466e484d907a016c02c85bf005d212e41e88251087238c02d8059022613cc27689931d6225a241ec8e3104a1eb401b80b9107a23bc498812503aa376c91a84f313251d7e05c805b00b22d0c09281d50ebd20f647188250f5a017c02e805b00b2210c28d85a7107a15442c185df07322334480827f070619cc1df88ae907b00dc05c883c908f337491a4843904a00dc05c8b43107b04949a7482b806e006c008883c904b20ac01b801b0022209441ed0cb025520de62f88928f4f177c3d3482b9056016c02c85c1005d20ae02f805910564954065482b806e432c41591f3106b49543f4482b806e017c02d835f07da1cb43938df90b79209602f805910474954409c5c101951fa602f805919b6385c708843d19c1196e1b5865a8f5b0e843d68b2712611eb61ca87e886c31eb41b04811824a346c3968c10901f049468d872d0a85201601b8011003a389c1f682cb0435200602f805b24e51ffe77d800e8fe31ae471347ed8022007410e47eb87c6025a3f4c3a1128d1f960ca8cde8faf25bc2ef855116864d243e8c7a7247d1ede39c91b10f6e07741ca88df0b2e235c1b2924100b6007c008842111ca10447368365072a49043e047cd8e72077449c87b7006e016400f8011003a2504210821b082231fc66f861b1ad11f261cc89448f5700dc02e805906461eaa3e3c05b087a110c0ae87c10a7a33146f847c3889e33da3e0c05f00b601643cd861f06d11eee6ed80368f6f00dc05c805d06621a4415247b5839e04a23d7c12518211eb639685468dbf049436f4155813605523d5c20f04f11e9e02f805d00b60c0474a4789824a221460840378f122c9c01b43b582a639ca01bc3b5006e0e7c1c889468f130ed44998930876b0ed43c4471b80be017402d871a8f1346f401b868f0f111e762da925b16851e261c889848eff006c008842502551c6e5b88e5e8cb7017402d80591a720dbc6794037806e241a1dac05d00b60c0448d83b4806f00dc46a8b27072a24da19ec2471a5100de05c805b00b2254c74d8037012e074c092894b24aa168c2098e6d02a635a201bc65b1d361e2438d80b90186083c19e88f912a607ec39e80c500be016400f8011006e1dfc3cd841312960494463809d07761e743cf81531a32344c6638437054e48d4688850d24fe1ad4401479f80be016c02c8ceb087a38ca3cec5850e36255c0df88e30b6a288c4ac479b80b601643cccdd119ea1e460a88d168eff007c32d8e9b006e16143c48953041e02e487181d3211e406c25b86b50121196e38d80c30172017402c8279067a196c38d80b901860cf43c486bd0efd1e264a9871b12ae031405c805f00b6016400f801112921424210841109de1e068da83688eff32bc73347638d76389a398c5d10c411c6e38d87310ec61c6c91d89328ec71c6c062805d00b2007c391873f0eaa1d4c49b894d072e165446a868d12f609f44a986cf03f619ec42e89548ebf16fc04b4731873224da38dc9590e9a46fc4ac41a1809a068237eca850776271237dc7430e8a24f2261c4c31b162dac7c646f7809e00d237acefd049a354a376c72b0e4e1cb433694b519551b8e13486708dc3104402a44c3a52e130c6bc46df8bb2152231ec63d0dd1028605e80a08da73dd47b886991e6105de0bb8ca48da31b843738f6083034ca46468677192105de64c818102ee371232ad41b0caa2d02366c73b0b1232fa260c4c117791b2607483ec8d8f1f0433d92b30d0e29ba362c43b1a0d1a967ef916307d9099e7c38f91086e3e5a03dc26721e501d603a807b1b991a863ab857f1cfe) (ReplayFast.packedGroup 6 0x1daa1d3c011074d10a600884288f4b004488841978022065a0e6c01103991e7e0088e088f3b004482240c980220322016c01100591e6e0088faa8f1f00447d8477f8baa4a6477d80908ebf2e841c347198b4a185a180c3010f1d1bee80186708cb71cf477d461d8cea105430e86168cb31cf41a4825e82df10540b7861d8e261c544d2863e8c2f474497645518e7a07722a7c5db13cd14be83794b920e1127635e809b05ad120e3c688670dd505267408e2102923b4a238c19507d90d9e14b903300a50c0608a8e9a84db1cbc0e9c0110cb1031600887a4811f023c33040c39106078205cc60f11063ea202fc81f08e1017635c8fe880b7062c0e9405988320b9201bc0110242208200fd37d0d0244ec6df401d904e050a00dc26d1995004600e900d00be030c00d8011003e00dc2da8615025e262201bc05f006e016c02c801b002200bc3da8096803f017c00f8011003600dc02e83d90252127202ec0c30ea2007402e80590eba09f491f401f80be030c00d801120ba16d409789890022017c061801b0b6a04bc01b801f039e187c8f984230fd1017e02f801d2019017e06185510ec2030c06280b9003e006c008805f0d2214345a1925b025e108c3bf405f818625bc2ef87d11685007606183010c3a00748d8893d072a1f8c46f401d8cb6187418083670186017c02d801b0022238c4b785df0df619cc30b92550a9e1d3c2c188010a220d7c08a812b0ebe1f0c00e895b0e3214bc0a884828e33030c49d83950fc6236a241c36703f620cc417885f109e191438c8960803b00dc32d801b0602187430b8011018625bc2ef86fb24aa153c400835f02561d7c39c80c5003e00742ed8c7113ce086c2418273095e40441f6475f8186031405c850d1012299230bc6fb11c6030c05c805b00b2496c426893d072a185c46f81d50d2204944ba871b89e6044a37dc0c301724cfc3b0884d0e4e1c6c1af465b8602245c06191b124b6004400d812f24aa031405c87d70a1a1dfa30ec0c320de49743a8879d0cb61bec30e465b818649744b787a716850c0606191b30602196c06180b90b6a213474d871b824a075430b43018cb6152c01b80c3003600445a1879d20ba0c0439281cf02524ae232dc65b0a96153a32dc0c30e3649741b3875f24aa1e6c32d87b711a6019c3e6465b8ebe030c92a879b0e72031405c8011003a086c06f865b0f8600dc00d8011039e04ac0a687e88f37030c01b876120ba09cc1f6882b0c3e1dfe3f4814d0f851d7e3a680c28e37152c02d8059003600445a1812f0df647cc4c4802f0c3e20d237dc0c3006e004421285d5039e432c54892451ffd1876061925520ba004400d812f0e72031405c801d23e61fa430e87ed0f76037c10f466f887a3c422a7c97301850d9e061858523650c0601b80c320ba1c9c3b3906f0602424491f4301806e030c1af83ed04e620143b885d10efd0bee68081631c79030e17d8037018619bc0e786170a9d0bee061866f006e380c2a7873b0bb21dcc1b382fb06020c8c19880c5017214245ea86b50f120f1407d84988cdf0bec062803706020cc42fd854f06ce030c02e805b00b20e6430b83e30706240466e81250225185e02d8059012e262429e865a8a9f0bec01b83010662031402f80590a9e030c1b38037039e016c02c801b0022262404b812f0b7a261c92a879b073248e21b3c0c3006e016c02c8367126219bc09286170b7a073c04b465b8f36017c02c92350f8610dc2278c8286cf24c4061803706ce25c430b81cf24aa1e6c209898a8c2f0bec01b83010662031402f80590a9f17ec411436781860bec01b8301066203143c981250bf6210a061c2fb006e0c0419880c500b6016400d801101860d9c32d89930a9e185c09580970b5e238c2fd8b468cb70c0401b83670186261c17d8331018a016c02c801b0022153c0958617012e16bc2fd8399108d185e061801b00220d9c2a7812b0a3602e402f805b03aa1d4c6fc454f8172016c02c835f005e26248a4880086cf24c4008801b02520bec01b805d00b60e644c486171201030e061854f00b6017401b82fb0022006c1b3812913120f8c1c1830106621f22061c0c300b6004400d8367025201642de802e818700dc17d801100360d9c094898907c6030c3968111075d030e2a7836700b6017401b82fb0022006c094898900b200bc5a1861b0e761dcc2c2830106620c1406280c300be151c32d86dd00664e04156465b803e00445e4454f92620d9e17d830100be01741b3836306be09cc64a4367964e0d9a29cc15302a2348a1b3c3670df60c0401b82fb06460cc41cc88c511ee24f44a285990776516a1b3c01b002204ac180803705f60c8c02f805d00b623fc4658977128e0eec09d875f0b2e1744713836707c614e42a7836b1c9a1f1c724454f8a72016c38d87c71cc514e602e805b00b2196c6774367806e1d2c09d82fb06020cc406280b900be017402d8059012e14f43e087c30f3e14243098163107a03646778cf71926263c4c5854f06ce3b52180c7ad11de0c0429c461787c60e0a180c61705f600dc02e805b00b20c044c383830b7e1faa30bc7ad11de0bec01b805d00b60164180839911a6408c4c3838307c6025c40285d10b790c063d688cc85f70c0401b82fb0c2e432c42685c08c2f0c0417d86170c3b02e430f81d48c2f0fb401b42fb85f6)))) (q (q (ReplayFast.packedGroup 6 0xeec4ee498b876e0ee44d94989a4fe12da4b9c7530e5625cc3d649878e561c9c3968409117a19c24c2c04507d917ce2f984bb128525ee39e851b233e10ac08f87d08c6f18dc46b4977990e0d2c74d8975823e0e3a4b9c4310ce125c61a4875504660e2439e813f0bd61daa4b7c5ad06f525b664388b892d316b4074837a90af3214092885692c313cc05c495b869a23140d987ac92b31b0c43d88b313c61baa28fc72d0a3e147406246d186460a02303c6d10c0d0f860e785d507c22a5a4abca7d076e2c1a4aac6ed06bd248e5e98923178d254e2ea90cb0646254635f8e2686830e644a842c9808e0b241a04951874228a24a7c1451e9e147c95c48fb91f629da4a6cc1d13de474c574494b8cea12624a4c1bf0c1d23d65a5859d1659076604a81d88ddb1c8437647bb91ea1eec4ed494791ee26741db8996928b26641dd89f08d4340341a586a092872504109820b127511ae396834f08d525061ae836302421eb249ec70b211619aa49dc7ad006e0d7a49cc3cd0696403440183ac8ae70d741af81ef0ae51e3ea37878e926f0efc8d148fb877626da169c8fb05a524ce07182d49263467c0a585568d0f0e648ff448d87322c02074c0e90d0d0e3e39d848c81d30e3c074492b994e3c6c6b1844d1ae5249e0818f0692370e7c527491787322812470c7ad11af23141af4851a33e155c21882e281d303a433d89268f770eec55440e981d21eec54e89168f77003c074c91b0cfa19cc07489170662376c0e882a501921b5427d870a81d319f433989170662376c9f2901310a200343dd80e9050209fc1a588e111ad00060968000924b2a241dd89c891ef0eec1dc89f28d0f1a0433d828b12490e3e33d88f705161d64343838f27711a1e1458687158e2bf21c7cac7071d24a62078c1c8d0f0a2c3438a24924f0a2c1cc8926854b02ec11882a4924f0e7c5b4492587322e9a48dc28b0cf61262334c7d70cd1245e1d08399122d246636a84330cd5245e145867b1449244e082812a808f011c02581a2920f0fdc9c5479f8646432a311c3e90c461e7c31449018742282247fcab7274523f61cf8b0691f7497c16a48f98742267247bccdf0cfa19cc0dbcb29036e131c75f45018a0213e406448f5876e0ee44d8418587760612477c3d70c15230e1d088c291db00ac472c019043515de5d083828ab3146c2c1428b8ab215dc14588ef11ea23942ac87550aee0a2c47788ed11eb19f43398b290f76337a477c6730ab215dc14581b711de239647287550cfa19cc39e8349204606bc0f78b9d0fae0e243348a950ef60222477c28b0ab215dc3398755036e23b647288eb8692408c5ce81428bf302f42fc48e58cf6238e1d08a1291c340b4007811091bf1cec3cd87c291af235c38545878b0e365246dc3cb0191235e05688d58eda1c32214c0190851007600e838682870e241a4814302020d7a462c12711890bf62ec872905fa150a469c5d10e5218d4465842102651d7e1a8875f075d15de145839f0aed18663b886190e092336394865d0b05155e21585569197304c2a145778d0e15da383c7710e0d155e21085568ef71ca42b88a9485171564465828b0ef5232e3398331180a32a4463c0b51bb51dee33d93928ab319ec3bd4135884e04d42ac48bb86a20f149bd93048ef71a043bd87570eb219f433986c70466122c11988bb16a900466ea825d027e00423bdc68118c216643aa87590d8e08cc5aa83490ef631d2462c11f0059101e28984068ef717b428b838507120efc09a877a91870e7c51b48bf8b7a0fd2145d00d0426375c39e83510cfa19cc3aa823307120a2c06287d708062a5245dc34920e24d1c45d43d587aa543a45dc76b204503e627e8155006203e466b48b99d360d2c1ae820b04262b1c39e824111721f4412a8633023e220245cc2411ac122c645788990bbe1e3407a891c91531dac451c5210fa122760e88895865e0fb2440c34b06ba084c8168e9b10e7040c09548718f360162434c6c303c1219e0fe87b890b32dcc01948578be6150a428c3311d221c2c35c90b8909b1b3c74844e78d72139a423c51b108d212e2d78556908f467c2d79452908b0eec56f4843974625f2241c6c309050fd60e7919507ea0f6241fc5d3240120d636c86db0191135e36c921f09ae0502415c53b06bd209e19a883e8fff07d43ff4823809e1e6a3ffc73b0bb21ffa350c6a12059151e197831d0191123628d87d086c3151c1b0851f0a3a0854106802c862f0c5c19280c8829b054c0a68ce6890f074c358425984b2054c00dc01b12da121c2468cce904336440a98e86903f0cfc1684807958a47a2402c31519290e0613e838104f5200613e8d4904f51fb6092888483871ca40e147eb84f63a8413e46a182e63c3c0f7836280230044350469b80221a6a188c011062117ce00885f28ad700442b542fd80220bf2263c011098d0fd600883f48fd300449e641a580220692120c01104811f5e00888ba8fa3004447a425580220952115c01104551f360089046836b00440da4009802200223e4c01121591f1e0088b7c8537004414d406b802201aa006c01100191f0e00888448f83004477047bb802230f23dcc011251d1ede0088adc876300441d847b58022298a0fec01103f91b2e00886ca8f5b004440340ff802203fa15cc01105711eae00887b88f4f00449e9476b8022) (q (ReplayFast.packedGroup 6 0x16e41a58e9b0256040c4f283b2949309645244ae584b22dda3eec7dd08452b8e845908d07cd2b861ae83630e4e1cac01f891295bb09d405a8adb9dae05447434ad787ee21da568c04f083a108c41f87dc958b00a400c812a90cb36447c3844f1f2e26bc0a388651dad2b0e4128820951b3c4c21e8f1893a702ec0ea48eba4fe03fc35f48e58eb2024434940398072403237bc5e9192a10bc36e40398072186e05a917a807300e441283430b7a186c41086f70d8d209645483491399203631a866b117a102237dc4d10bf5186e30d900c8deb404c4d786f48c37186c37bc20f11011bd621a80ca8cb322a404b414386921d540a1462f86c600fc85a8bb500d1186e01c869287a7194c12fc4032016097a1bcc3490e7a1964201900a84c3194c20140398fc627fc01c91bc849f0984531824f10190986130824d0dea3cac34c8f2285e7096c12b824d1db500f601e81df8c3e0fb20d3cd2d1a6210dc695403980724032069c0d31a8100e63f1873d0e9a03bc10a8039020b191c07ec9131d3503be1a5857280731f8c01c8e9b0e9a41742dc83ed0c2a186c30f8585042a04ac014842302060f9c0d38ae70ce61cf47138105107e3d24163864903be03bc4e98ac1003618bc54640ef8d8603bc1798d031a16365c6bd80fd1b090bce227815306d103be6c681531d0500e63a6905d0b721f8c01c82f307d203bc30d8f530596389a179c7e300721d341f182f303de23ac2b9814506b61ea2179c3e30c8e1d3410a82f306b60de2179c73d12260d7a01cd1090e9a41742dc803907d203bc30f861b1c4e0b2c19d85730d7e0bcc395835b0dee1bec25740398e9a0bd40d38039067615cc05e872b069a23941e9403987c600e41af837986f21ea201cc2c1042a0b2c150874d034e0f8c884873d06b604ac4e680290206108c01c8649020900e63a6905d0b721cf493f8825090200e456082491ba1069e39e908d0c9641c4082895281a734ec21b8d3c8073308455c81a7151a2034532801b086e00e479f80d31af52b06126866f8cde113c2218f0c8cdf19bc78b4ab99996334421b8ccc956f35446c986991afd2aa66aa84371aad20364068d3e954709d454fc363007e379a495cd8702ae33ea261c92b09852a660a992711ce52a4e0ab836f1a852a460a8836f1a1d2a366a58d6f0d323592544c153150e0da23c8c79106d12a1e227843d1ce12a16026804f06c512f679b8849097a3342532cd8d1afa1a646a74a639b06354c34c8d9894bb13cc4ea4a2ba4d64992310c62110ee13746f049798b2e25e23c7c7290e4a1e3a01ec0f300790a1652f8a2b050a299a527ca7514be28ac09d86c31d112936523867718c617b463b4a4798d217b463e4a3fa04a3fb4093836285d71b0c1754a238a7a263e20c898e942b16a42cb8c5c940714148b980c58bae147c17285430832047c41380c493ff43b4879836293f3141406546078c0e3e847af86e51f2d27be3a689ac93d7422c881835d24160d8a4d6c73d190e0d2c74d8637135903de8fd80f68c6f1cac31a863693d329342348a6693cb49a416383ed13c7186c71349e1882645548f549dd89da308a4edc5fb26e60fb207bcc5b0bda03da4ead4a90ddd274e52b8a6f1c0e29724e6c35d06be012c7f549c98cba0e224e3c413297e4c4a4d9cac70d2526c63498ac7110126be8099372935b14dc39749ab8e6e1fd442f84130c7e1c5c75542a990b608848f4948d0551057e27e815f26d1233686f87d70f850bf617e91a889ff423c04e84ff0c511fb646687ec935301f405b80bf067e0b524d3c59d0c1d0b5e040807d05ad26961cb8a2c91e723cc2bd49978d8636fa4c9cf0f0765263e413835e93170edc4d749698772270a45cc39f073222e41d08a1a88d71c9c2e0846a92b7281c0ff8a788d3f1b0c156930927be1a7c37448518ea6146c2d78850919b0ee41db89a6904f1cb44ad480f8d72209a26cc723119905be2ce816e80c719ec031405d89fa017203bc5d9101d01d603b807486f30de426c44bb8a3a12ea115c73d0455254e1a48dd492470984615406f86b201ba45fc6b718d516562ca8c7a8f73501c3dc48b9812204c22f9c125190a17cc54e8952882f07ec20b48a99e9e2b2c0a24091958e02443ac8c871d3622e4454800f024a22fa454cac71d360d2c80685279e1e40b2048c527158e003c563809112d21eec49145278b5a2b1c048873d190e0d2c3dd8527201a084c816817111511eee643874592e2408a293c969158e262c0488c87069625ec074900d03f61eec42e87150e8a378c293492393260e643f6c9cd07762a32180c28713b102462d68969133a2b1c07480910fda248c07d898f27f62f1c5e985130601263e1db8a988fdb02441a58c87158e248c3f68d1b024a12ec81681710ed5248e563896901d2262c3dd899d13264fec561409192d2267456380e9132e263c04889a513524fec3ad8893105e21041a58bb9178e248c08a8363205a05aca3094ec93532b1c4b4899d132e263c1db8091153126965f68969076e2b5a4c7c969133a03a44c587bb131e26949fd861715420eec4ea49a5876e0ee44d692ab29c226aa4cec34b0eaa08cc0a14997a83e2b1c4b4898f0f7625a4563898b01d2265c9fd841118f1265e4b48ac713270edc1dc8393134d263e4c789d307762a7a4c7c3b7077226a24c5c98b1556) (ReplayFast.packedGroup 6 0x17a60c080071d6202244768f3d0a4f0c6404480070b7e15141ad852686f3401432980ca863341640c0c00706320de4109820b140606042f48c8715ae23822f4c37904d2050c18c88a9005e001c18c91b3110a0de450181810416084c1348143190e23841fb83f90a3e22a411f873d06b637dc31785f7076b0bb414ec3b502a639f20c0c00701120c648d9888506f2280c0c0820b04261cf42a2811f06b60a7c13f8c870a3e18dc470829d0166102214fc3d301950606105821323661cf418e826504e60a7c0a18c871152147c06288e110421afc37b835f1eb6060439e880d200626c455b84550c990de618c91b3110a02241bc804f23661b1c3499141028622a44104379863202240038545024e086c8a0802b02861bd432c4319811216fc3f186a0848f034c1238ac11aae212421b8d5485cb013c29e80348113022480642bb93a60f920b6c5d7083245e447041098b7e1d843cb87271055022600380890106400c08482bb06561aec66f8ebf1f0205b40e8800d0e110aee10a820d01062384014873d07f21e6c09985b50c6e2b1c4d98f1f04560b2c1f38ae312fa0c0c40641098112001c1068215010623841fc82bb0656042215dc007041a085404188e107f21e6c432829d85ca11fc80983ec82130c64106821501061e6c8018ac7021241c41af92852206261c240410986320b2c041863720062b1c39e88bd02123f84333866b0eaa422a084c5bf0a761e5a044c215041a001c39e829d0112461435d8cdf1d7e1e6c0db8be50d76274c80981d5032e03c416a8709074a37da044c29d042a08340038ac701120aec35e83e707da16dc5db84210f3608ac1fb8ae306f217a48d986930cd6131c18181090e6117a62da853d0d2625521bcc08905762b1c10a86bd08420fdc282837923661a4c43b43798112001c1a0c53d1d350aee003873d1e3e08340038ac710ca46cc34982bb1d36085410682cf15ae1082167c53f083245e446242bb8a0a4a8c25188ff11ad022614e8215041a001c563873d06821dc416386bd059e0fb42f48889023e0d6c04482bb0266234c34987250a3a1e6c12f900b017e1b743334089800e1dc444483ed0b6a187c34986c70e7a047c29b835b15ce0de457184a9098629240448a630c62113c0a98e8086f31d541bc84c28bd30854106873d03aa02dc31b83610f360d6c2a0872f0e9a16fa1a0c0070e7a3c7c14e8215041a001c2f488650a8a0d0403e879b05ca26121a0cac723661a4c363854506b6047c10a820d0e7a2a3416a8081118a18dc3cd88cd08122e8c45480890952292452785ad0c0e0d02432c00713de16fa14ec215041a001c563873d06560b2c18c8329053a3c7c4328a1520e20d7c11e87270e56241c3764a1585961cf47ad48d7883245e465588d690cb46f42df86c715262194442c5ad1429151644285449527001c39e9071069210a408f900b23e2075404b4a8d8bae12d214ec00706562b1c34980fd8e9a27bc82e40078e7a001c570861b000d00e63928408800f1cf414e80fd1bb6001c01c86b315464052463c505113a1422176cd7519fa364c6c78d7f0aa60dbc17648259a86055c677469d82d2054c72640fd81fa4032332c6b7271903f614e821301fa108c014812b1d3503f634e829d04261f8c2de80390c66001c412873d019603f413f8665122600ba07ec6330e7a194c07e469d853a00e464387e3068616f441288c7107a227420e8509106a134c26784d1047e17c4134869d153235d467e8d7f1b26363c549855305d9231e00385e9935e0fb2003c00720190be680193850d61001e46385bd053a321c139826504260c741978331104a00e431982f9000e20f444380c9106a19ac4be8141085e1dc428340078b7a001c8098877086a00a4095802e85f3231c2f440078a0a0be43e48006918f1f8c14e44878a1213543e480c1090d221e284888709aa19aa1dac44307690a4e7d18c2318960a4c644429da01a00e41a58e9b009604ac081829d076522066b58d891aed1aae35586ad0106074a380d0b506c500e601c900c8bd316f42f4464d9f0e3dfc22d8d688bd3209404b43eba20630241f54105809a108a01cc039020a231c87941058c9a22040828a8d0c9a223c2f487010ee215cc1a6821b0032141c43b47018bd20414326888f00721c142b9834d04360064379d38510ed17a6082864d00721cf454f86f30e0215cc1f3872d0e4e0d2461985e8953f2a3439e8aa2911f46f42de464d820a2a340db80388a0f10d48409012820b00e43468a9f020a20942b9835b005d041654680390e7a085435d8e270a0e227c32681048a0f3f6c0789013111e141a551cfdb216d2a7e01c868b0b792a3654688250f512a3601c8ddb06b6337c2b941b7a30a06da4f2c70124fd26c69c2865f8cbe100a30cc66b0c32189426e821b005610d2130c2611f991a6602587a086db2eb41b68e510d323912352c6a5048e09346ae46a59a86096c780469d951a350a337c66f06de0dac731466f9e8e3c22317cd431e32110c7924039807219bc34e86a50c5e20944d885bd03022b7454f49b18ec24cfc393889d204a0d72352c66f154618be337862f0d4a19be01c866f0d3a27942de8ac28a73187c26142fb8a720bea337c9e51361034e33780d293cb1f8c01c869d13ca2ba43b38ac383022b0a574c6932366279680680ef042a))) (q (ReplayFast.packedGroup 6 0x32140928811062a073c2588361152e011c05084348213034404490590e7a3bec00385bd0b7e17cc6428125102230440e783610e4a1ca428e80471c4e4504039938a81a3022400383f50e7a3bec3b1800e814b327c0654089800e17642ea85b9000e17542ed8771014a1f6c05280ad0112001c2ec85d505ce1dc44768630814b001c0528ddb032a0342052c0a501a341c4454802e814b022400385d90e7a046c090819507da337c38188ed043614941bc4089a046001c1b188a9032a025a03ac6cf08da210c4c140658a3a013c758842080bf0a14539403d8d621afa01ace81089e39ba003c007006a28fc4ff832f0d9100d60038035007a017c3598eb11bb60cc45f290132172405202fd00d190e00f402f80070112082c052827f150a102c03a806511c20fdc20c80d111523a6c29e83ed10ee138c7f280d501fa1ccc340867b129903f65268aa5088a05a40ab8cf681ab20840b481571a010346014873d069203543e340a5807a0cbc18e826504160224542805f000e321c47083f708323254443835f0a7a21da044c03d00be00d4003808906ba0d8c140827d190e1cb41a68127065e23840689003014903561bf83e6811300f402f808904fe082c1098035000e321c28f88e101a2400c23c8477118e130a068c6330e7a10241a580b2811300f4105821300be00d4003832f0112020c80188e1014b11e423b85090985022601e832f063a082c1098035000e321c28f88e10c72102421780c880eb083c3684065a37a017e8068e9b01fa2a1401e820f000e00d404483410cb2321c06280a5041623841fb83f907de147c454827304d218cc11f8695079e1cf41ad8df70d620f9c1d483ed00ca22743d284b90bfe017a032c0d50285017e03a805f18420424495806502da33f2032c1571aba34246c981ad0981017e7f28c2100be2094176859702ae2f645ef8cf919fe330c0d882df01a2131202fc0751842019434e816902a6396c5ec8e791d0a0b7c0d885c300be1e8a0a1c5050286057c41283b502ae05b621f8cf682bf116414e4143925604260b4829c81fb403401a80890c6600f4003873d0426082c64388e10a3e00a407e8545018a04cc1ad8505053d03f6003803d0416084c64388e10052147c01a873d0b7e1744713888906b63c3c1e984090d460eca044c7e3007b403401a80070e7a00f477d80890a7e0d7c1a7834d053611b2056c1b719bd022601e8007006a1acc5f280ad0b7e151409380891156260a044c73d01123bea056d059007902261958cdf111a038c330403d806a001c07e803d015a321c044804f05ca1f9c36381ef11da22ac41e86b503a61abc17c88851f9e050a056c00701fa00f4044804f006a1cf435b820d015a3c7c08486c702da0d7c44285b70a0a09bc0a1d24d1b2102263b087670e4e14f41af403d81fa001c04488a9006a050c363815f190e07bc4768181107a174444481271156074c17c85d10f1e00f42a0418191da16fc44285451b2218cc093926b11560be20afc73d0d6e3c7c08488851041050e07e8035000e0b743b0876718721414393872306be049c29d8237115623b417c84c281fb1a4c07e8006815b001c29e873d0d6e083478f86c7059e221428284211b220fdc92640898112050a01ec03d098502261a481af20e200d4003873d041a18cc658842911bd01ce378867080bb12bc2f44035a01a001c0c08073190e00d4198851f01120cc49f2873d05fe0d2c15c805c81131a3413f405d84d202b43854035811201cc003818100ba0b9402785d10fce00d427f815e80bb06042238ae300e6001c2e8873d00ba04cc39287290a3a2f949c586f1193e19c4283862880bb01cc0c08089000e1744444835b024e111c454873d0de601741f683e720560b6a0efc36f019f0da4543849a80bb23b402e84810642200c57181df0b6a01742e88be505461bfc30c83e3049e292432980cf13d20db4074836b0da5057e35c815e83bf27940ef40738112321c003818100e6097c2e8846f018a2542237c25f0ba21cf43f38fe11c4e12943104447933a02240a1cb9d0285097e2e88c8714462542039c007030202240398133190e147c099851d0e4a1ca482e85d11c4e097c2238ae32715111e34986bf190e031212fc1330e4a417439485d111120d6c08f81270e7a0f540f3879b04be19642f885ad12f10b6e23783b280e70b6c00380730302174444480890de6111a239c36f1e51093e127839515c90b6e00382db00e606042da861f0c260fb4079808907d20bd419d88a901220bec52680d885b701cc00381810ba2222404486f305b61744223c4c3200612bc4a842db8112060430f83ed07d203cc17a833b04ca050a039c007030202242e888890de617442da80730cb222a4444853706b6047c09383cf0e7a1a4c472823f0416321c139889d11c218dc1f683e707a618548158773081237dc35f847308de032422382db1512220452384bd099a10dc6ab86e51af513366aa86e51add12f655c8d8d1ab612f467d84cd01a215d2379d10921ed19663498269028501ce30f83ed07d20bd4039418183024032329c259143917a612c8b788a4f49ec3c88151093749dc67b43198a0a276c24d84d1081106060038181063216fc75885e90426082c6ed90132172075405b88e10a4e0fdc43b85e90d1a0602318c6310de61c12318cfcd0be1) (q (ReplayFast.packedGroup 6 0x194003873d0ea610cc2fd814d05364424025835b040a08340c98fa500150a6e1ae82ed04df1a4c15c425f8d7243bc7e98708840b0d6c2b9410f850a17ea055d109015612ba067cc87000e022c087835f06ba012c12e80ce821f11ac00340cf8ea6090418c408b80ca001c0458c87086218dc41384be811701940a685d70fe2001c28d873d0ea6022c80286930dda0d7c25f81270c6e086c35e917881170c841ae4065800e1cf40329071035e0d243ab808b22b6491c48989cd05d1022e003825f0a0a01948119071035e033c045810f0eae06c61a4873d122627344e4410f86921d5c39e84030a36047c18885b70d2602cc9f085690091033e067806520e2097c28286930361033e032825f011502465b283848117408c0fd8349000e08cc4b893e10cfa27340628091132a26444c68fa3139d0196032808b000e3a8c3a787610e7a0d2c115408b80ca001c3a7915b04be141439e900d040a2b8c08783ed2026274c0ea82e5032e3a6c0258ad9122604ac045802903de2dcc23e80d3019e091c1b78652821f001c8ad834b1d36012c0958103021e07ba102d00d00ca001c3a78761190e09cc105821307da404c1728e9b048227d20d8c4c3053621da032c065029b25b400340658546097c003806506be1a4c376835f0a0a1b1c0a68a850b6e09ba0a6ce8f0ad20532032c065000e097c093811f03620d6c1c780b70cfa45d434981d505f506c60938c6713d61414003835d069a1a4c1b08205118a108446c808322ea0962032c2df190e019412f8505000e06c41b1835f042610743d68431102506c664380070e7a0da4025835b041609042e0870f036206021b4c0070ea60d7414082790e5a195c18cc5c105c50b7e03282a384be170438782a280cb001c16f831906c6084c643835f0f5a10c41a7872700ca09a40b290ef0fbe1562032c35f0f5a0d3c3ef806486330d2c18c4341887a3bc218cc11f024e321c1c7800685bf097c003831906c60d7c1a68341042a0b7c34988e106c310c4376434186c64ebc643835f06c6001c28286930dda0bb474786c715c615a42c084a9006a194c050847286330b7c18c834d04be001c462843106431a4c3764319823e049c003838f05bf02dc9a7425fa0b2001c16f83310656097c811907106920c642b9401186921cf42e0801086331d5c39e851b0d310be63a987d70ce1097e16f82f904be1774713841d0dfe0ae217cc007201a3a6c0258976829b053401a42ed950a09ba12fc2df066a1cf412f80071d36428c176853b0b810bb670d87850af50b9e31b91ee85cb428c56587de85bf0fb480990b9000e25b416d86bb0d661a8216dd00d1d36012c003873d0e1a1c24323875312ee244a164cad708450a7614e82b98b820122127c5d51dfe093c48e42a38d26060214ec51b0f5d0a6e29e8ad8850b031c05e833a84bf3bfc282424f8bea1e72115c6490ab906de3a9812b0482244c08086490b0506c63a9901d05c502d643b841f009302d4024845d08a2115c6b341ad8be249ac9378a2a806b00d468041938c66057a0c0c505083a01220b6c6b30e19057e44b88a30059050e22784431e9904266e38dcf1c1d031631984be816b012405a84530896362a05acd6d08b23e0a050c0a109da13cc52540a194d613bc52240658e4e25cc21890ef0ab100be05a8700800f001c017861b06c5001e0178007024242d48768047912a3fb2017ce9b000e00bc0328047014216e4806835b2196176c4f380c5031e49a2062c007005e019402380a10b72048480690cb0bb6279c70182f506b646540e7873d01fe20fc31291bd0eba09cc7d28699186212ba050cc8514461e22023c0070142011c86585d5039e0d8c1648a96808f001c090811b00ca00bc05090cb0baa4654023873d201a0d6c3b982cb0d7e074c8de90cb0b6a1d7413990cb0baa1dcc39782cb11da1492050c007005e01dea0f85b880cb00bc003873d0b7e073c8ca85d5219616f4092878903462a141b88a231ffd00be8d9800700ca02840628077009e108c012802907f608ac01740fd95ce2082017c07700ca001c05080c507ea2214454804f08460fdc0178047104217dc55280fd0d0203da062cc85024a263a03bc065150a001c03b802f0142108c1fb8877094a391a050c065000e028420e85b70fb2049403b88230a8500be0238693000e01941fa8885021226744548a85190e0314456894307f60fe48068269047e1cf4017835b1bee17dc7e484a5076a18ba084c00700ca011c068c0a10d26215c20e4065800e0fd400386df068601940248047000e1b7c1a180650be213444ed4065800e019472380470d2626744548c87128603440659003095e00bc0c9809681a318d434989db0632134426a87250e5a1b8c1ae4065800e011c03281cf07b204dc2698acd0a11019600386df0686011c2828049008e14140038693190e250c806827307da0f9c0e580cb085e07f2024c64d009211342278d908093361c22a8f96808f011c0329059000e16f42df8125152e0124084842107ee0342084cc851445034654e873d01a24a643f340d1824a2a5c024842107fa41c40e78a9d0fb20fac68d872717ca01cc3364065808e001c0688109024a01dc03285428213011c3f8841c81a3011c00380a18bb2176c20e40898e0e0fb426383e6808f0224068810920b2400c00385bd0b7e) (ReplayFast.packedGroup 6 0x1cf413a820f024a025a107c64f1bee07241fd89f8807318d401c866683d71fd476e8eab10be14a205ac0b517a209fa0efc1eb0d2e173482681df078244347b341eb83d6099a102c6cf0dae24e20f5c6c51efe11047bc41df889610e47c641b783be034a0cac275053d05b60b68c47081e104c60f416d8822104c600413d989632247968c6881bf249c0954029990e00a2067c0cf02c6054467940cf9c5e054c68a408b8256040c04540a5a04a025a048c73521a500a6806802904263a6c095810306b6022e0018f06811319bc2e38b6900aa2dba014d00d0416084c470802900060d2c0b98f0680e70cc477d808902d9011e23b8f56805f1e6c489401b89b2057a005d0251fda00fc1b14007807e011a001c00700063f7c01783ec800f000c1b190b507da000c6ec83628007001c005808b0006380c1e490cb07ea46541a490230e7a0dc412782cb040a250c44e886b019218e42fa88eb1239000e005808b20e2000c0399023000e1d5c0d7801b0046024410d40738fca1d8a00dc003011641c40038757069206bc811873d00363a8c9a491410d32157c1c4401b8116001c3ab8003035e0d2439e90712046006c03991410d321dec1c440738116001c3ab80908037001c04587570006002c8388349035e408c39e801b0436450434c81ed071215c4039917f1c4e1be4238401b8016022c0e085c1035e0d2400387570e7a3e9400190711286376c20181950149000e0459071022a408c0fd80070eae002c0e08349035e1cf40018dd71f4a033c04180b70182023406f81b71d46491c2c28cb1027a1cf41a4822b010601f400d864b071a1fcc288825912ce25944ae85cf12c5006e06080bf010601f40408757070a0e241238ac10aca0f8c00d888124f61b744af89650c0a299209ec8d911ce23a415e88dc819f022c1a4800700161cf400180498bd603ba001c08b20e2001c3ab800b03820d240d7902306ca0f3c39e8fa5019e01fc011808100fa020c05b80c10436143411f84af00921d64923827304d207ac1f681950ee61afc34a800301a60e8c3fc87f7103a429c8948f37027a352c2218f3280931d5c7d280b7018214342e080cb009207ae3ab82691c6a0e22067c08b035e0d2400387570016070439e8fa520e2046c81181eb0d32450439483890fe615c483780ce83d7022c3a28006819f170406781ac8117002c003808b21961cf41b881eb040a0b2c80642058e7a4654865824f1c060bd41fa833b01e6039448e8a970ab6158c34c900c83d7002c04590cb1c060bd40038793232a250c44e80290a4203243ef85f5085a24742c180ff0f921c8c20e8a608117321c005800701161cf40778029003214841a587d081df250410682151275022e005808b01de0fb4092ce9b001e065432d40ef8116321c00580070e7a0d2c1af835d02360494090800f03a603bc38785c1019e07240c040ef82421cf43a783ed0e5e062c0f5824080930b2402440cf8e7a033c349408b8016001c806808b01de0cc419a834b06be04843ee820524a2170439e829d035a386c2ed8efe840b403464380ef066223b4005834b06be00dc0f6808b02421f74003873d0e061bfc7fe83e32146025c39e855d029903be643900d0116422c00580070e7a0d2c1af811b024203bc10d87dd021e07b40db8ea324a21fcc2ae82f91ea6072c0a641b78d260a72077c00b06be048408d80070e7a033e4518942815724a4622408ba83e002a032c5af109640642ab400b80160814700400b80161cf405580cf07da019435d8fdb05b50196005873d015607748068065000e1f9c42580ee80cb002c06783ed05ca321c003808b0416084c1a5806506bd033e00580ab000e0cc41958c87019e1e742fa884705ca15cc3968727086637e20a6ca890a4d033e055832b00160cc40038c87036e03ba055c00b000e46c4806814d107e083c57186930d8e08141f684a905ca02ac20e80ce815716bc2aa80ab10ed0816005900d029a085439e82c105963c7c74d835b25aa04aa032c2410ea601920a6c14d1d3506de2d785d10c4505360a6900d06b6321c005800712f615ca067c2491cde054c6b640ab8b5e212c1fb85568117321c1ae87270e5a0d8c1f690a300cb08146fc401181c60752005c00b20b2001c005874f0ec2456c75180650e7a004435e834b06be0d74125825d042a09440af8193036e18d480080ab07da26bc045914880231f8c8ad80ee80170194003800b20e206bc067825f230a3ac4008425f8016033c03286bd000e1d5c1a481af20e21cf412f8fa50022094603e825122f100463ab81b10021064e6ee819284bf002c81180cf041a019435e8007069241c42eb91ef059e2ad431b4251810602dc0608251095d033e00580070eae01940678eb101220d242b940918692376c34682330121033e0058349035e408c003873d029a450410d869327c21dec19b408b81c612ba005ce9b000e019400580cf07da022c2e090a304de012c3a9873d04be3fd4489426f87da0d7412f89ec819f002c64380cf000e10cc3ce400b990e3a6c00380cf0866002c045900d009622b44ed826f040b1cf4102804b06b6082c0af86490cba09fa102c2810cae09e2005c0cf0116019437d820500160d8c1af9109069e0bb425783ff0ed609ba005c0650116033c37d800b040b004c03e8083115a12ba005c0cf0116))))) (q (q (q (ReplayFast.packedGroup 6 0xa2c811840907f20d44569807905d9102602290230516100439987fb06f61ef42cc816702c22c644df909914fd0fee1fd82de88030114145902300ea100437e817f16591006022902300ea0cac200892505be0b941fd440182da0112195c045081a0a2c811841f11c61024200873b0ba23bec195442d87421664506442190b63602200c74108022afa204c28b00ea102220fd3e7008910361e28ebe88132afc3a088e30803100417284078c2e2402200c17f157d0ffe1e287ce80eb16bc4984045800601d402283fd929612321fbcb85124901d603a83ef80060f4a03ac3ef00ea2144005804507fa0d9c3e7836d077e00cc1fb930887f329fc1dd89be87df002c24c804500ea0ff400583ef06da00cc5f9840b109650941fc907687df002c1f7837a87fb002c246407580160114246807507fa0d9c3e783bf00660d8c98443fd80ea002c022848d0e6600cc3c582da80eb2e14005874106c601d21fdc61d05710fe65f9840b10960fde1cc859915ed0fbe399839902ce05844db8a770f7e2bca1ecc37b06cf0e6447d43638732169457a407589320dec16f83990c2e2bca022c04506ce19cc07486330d9e0f6403a4045891202b466f804506c61a341e943d986621a34140827b0e1608c444e84fb1fda004c0644367853e0d9c1e943cda3c20f3444943d38742245a1b3c00b093216b400591e11126216c1e6873b0ba23bec1b3837a879b0d841bd43c1801627fa023c639008d016628e8058876b163420343af8e721b32122c74704890b26164849286cf00cc2e282b882df05bc59141738d6e49b40f18abb00fa02541b381fd01d61cac0e981711c15006645f801500320ebc39581731c150ebe02980eb08f5038e66f8ebf2026038c3d2436d8e760db21d1c73b0bb21e0a1b3c367162e136c3db439d906a2bb21c7c71916550e2e42d837f8b8a00ca0b7cb4f02de2cc21bcc6c30c790db635b8f1e86d3169c8fa84ed082217142f185e7091e449422f4361a3ba0b7a1afc6c10b210d6e485839d11a10d3e399878b112651743ad434d839e17548ec432d86a20f14978832b0e4647ba195c351078a3eb481c81648643057c016872d0862160a18fc5a5157d0c660198af315f61d043ad913b10d10c1e277849485db2a041dd89c085d30e6443742e58b4a0b7e53e83bb13790b6e3a08958859f169c4e182c987762a0a162c5a716810ae64dd83bb14f50aa69418a0e8547202c43a429f8006093a14ec11b06921cf410680370f8e1014046429b80fa02dc206421384260cb2149c08100fa02dc05f881e84f3002c39e87a084eb23cc2bc4273801615ca137c63318b109a62968267873e296a109c30717ee0c1c109425f88ea032212ec00b18c909465df8bf508d22f8a105c20b07422892105c3970415093e1d0800b1235084e1848aae841f226c42a892e84170e6451242058a2a1e5201dc03b06ba083447040c3818624ba0efcc41082a306a005c00b0f76077a0fcc127071d07de33b89aa83bf267400541439092050c55441ad8826536a02ec41d0a0a1c3c2e0805c832b11ec3574191805a0904080857c827b004c09e4181824e21c4462416d8b5a0a2c1bd41658aee0eba07ec3430b7a03f209ec02508462ad2099c07b05f50496374810589c60aa2068c6b5195d02ee4c981f71e1e484205acab10dd502ae0668f06814b0edc43f4089879a0eb201cc53d00710176149816d1efd00e656281048053161488b8884801b16d477481328017000c39e8029007217540068efb24c624e42ea873d1df6498c1a5900d205a1544063847f063e02ec74d818f03f2428ca0f80031172107400582a50d22327c134805d0c5218942de8561036d01de56d815702ce38f2006c029000601dc3f1834b283e403474d8acf1e9e1e1c0068939017616f4052400d8052321c4a1800300720d2c74d8787201a084ca0f87e300ee175439e8089001a4a6c0558401085e02cc2de80b5256a18a2055c66b00f616f420e81ac801b0d2c0148c871d36507c01c87e300ee000c36c80ab0ede0032055c5bd075e062c36c85fd0c4e4ad4107408980ee00a41a58e9b02364034109820b190e250ca0f87e300061cf413a85bd041e1dbc123800d25360344284819480ef00a439e8c870696403474d89430426046c45140398052321c1a5941f201a3a6c4a18acf001e428c31c8125253600e435986a908f20ffc34681651b9224f433585bb217201ec04b4039840a00a41a5941f00ee4d742c481df159e003c6438943024a4a6c74d8115000600e41df876f048e0e2c28586070d0e04f201cc20500520d2ca0f807726ba162400181df159e003c6438943024a4a6c8068e9b214607ec39e83af075a06440c587730d4600e420080b3080614140c0873f04e2022430382c5015500e620e803880ef081403b8028840b077c0928029190e05944a141df80520d2c567800f190e250c31c900d0426082ca0f873d03be0812123c0c707990816806827500520d2c567800f190e250c092929b0c723a6c08d82130416507c102420fa1460ebc0c58096840b1cf40af83d3083a141440941258052321c4a1834b159e003c31c900d0426082ca0f873d024a077e9ae815f0b710496014834b159e1cf4001941f190e250c2e08125040a072420e85050cbe077a092c0290696507c2e08e9b21462b3c8068c871286) (q (ReplayFast.packedGroup 6 0x7ec208810d00aa0ee43a18b0881c347749734027804e0d4c116950e806346840058cd7006211d4070809b0bb63dbc101819e81d30164005911d1ede097c08e86cb0ad60a5424e40e1839a0c5c14891ca811b176c25b826b01c1019611792d88013000c33d804700120194865832307a50196082800907a60c8ca1380470d7a472c0aa808103d207ec1088065011a161402c86ca811b1d043ad885d11262244019885b10823ecc320862b0e2e08a4a184065808e00241e98741064605540fd91cb01025124032885d011a00ca032c5db0136067c19181b51de50026023800907a604c486583f5153a0c142c2848d01d213bc0324131801204162d6942723c2224c44c889b10b6202c40c885506d203a2004c0091d620024068848d006616b415c40db8d863c741758105116500260238009039e380c1fa83bf0b0a04c449f80da8263011c00483f50b0a432c1828e03077e123445891e080cb528c8f0400987a6512400482c5051d002602380090bb60aac03281cb009b18cc0264065891a512415c80328013011c03280090816176c09882ab28924784449885b0c7e18ac16483e5065e0132098cc4f044242ea032c009081600cca2484c88013011c1478065008e0a3c2ed86b5156a0f4c246874128921d6c44c878d059200241f28305065e4dc43608130859351241df90870d8218cc026910507524102147c00f008d097e0918518849f176c25592188407040c547408d83961af404d8323271a472c14880c908ea023401883b125364c720dac3a92395013641a813080131cac4c0863b0c7200243da81b5009a4a1a0dac63b0c721cac35a85db075a002435384b482631ad488286a9051e097a032c6b52076080c0328131017a1e9a098c2030d6a07f40da8c5480cb0f9c19a86b52076080c0da8c550f9900ae01593a0808f19ec023824f0262011e2d6800300ca011c2eb873b1fce0f62023c04707dd0886627859d1d71029e2d08600808f011c0058362808f011c05391e11126002c1bd809306c1011e00582212892088403286b5001608fc1e791e1112622444208fb3008e0dec17682c905be1454114872b0941011e35a8323052e49b465b8047219e084443387b908ea0efc5c486ac858b1ad49f283bf078e421c360880f27ae13e43e487a50d590886032800b01d60d8c1e640a7801600cc11f83cf0e82478442e889311322244110878d1f661ff416285ef055a3dcc34f80a717750b1600580330e82305c59842c3890600ca15cd1e111223ecc3a08f1d16360ab214fc4f50d822dca12ec4f3129103ae35e85d323421dcc390871d01d508a63d9835f239d03ae14b8cb301d6433c0fe406580ca002c1148003053d08a633d8065001600440fd82291172431c12e82150d6e0d2c6598e0b052e3a6c081808906061aaa143c301050e262a14fc29f0726269214fd4af16bd09763ac86890fda0e5c47b4229800601920b7ce9b04ba0d2c4c9406580ca03a61cc8af281271a3405640658e8200440fd8045882216b402a40198e8210442d38054802303a40089393002201140b7801920460b0a00cc045204605bc11483b900ca00644df4065802205bc11483b901263b0403285c512d2218427685a710aa0f743074229802208a45848019802205bc27a84110b2a00647604229802205bc27a8065161a006476084ed045211a45854065802205bc022875706a20c3c973873b00c905be074816e84cf0e7c1d08a2c841f104c1a7416f80221d640b78566831315348f0416f8b5a04320b6c39f11f103a6811804481c7105429840af8c661f0a022c01104ce00443ac800b15350046008804500e70f1405793368023004414f83d2802301cc145801100161262039c073008a002c00885a7169501ce008800b12de1bf419182a1047e0f3c8f0889911221e347d9807312422d5448f869f24da00ca039c011001625bc07186fc802303a403980110b56002c0228b1d169e0064019862d0d862322074c073008a004400582cf0b56002c02287330ff620a411f83cf163a124c5418b4f010e2c74208830680eb059c0b0818880e70114195801100160114167800b008a01d40398b1c80eb0044022874100161ccc9f283bf0a560b12039c00b0e661fd442f816d06fd0046008873b0fc205bc339867d01d219d4039807482df47844488fb311321e343f0800b047e0f3c0b7820f057224344878b2305421a7c00c8032841f478444987e1001601141e7820f064649b41c5420fa3c2226c42a88991032224c405885b001608fc1b482c882df011419587e100164f9c1b3416d8d6605b2071c489092e0114071416d8d1a2132008c0110516002c022831902da2d2c47a8b55163e27140df820f23c105b60058319008a0044145816f02da0ba400583ff07f505b60b680108657125c071848886334f9c00842e98e82140c2d5838e80eb002c1fb40118022002c1fe80110016011403a836706460ba4246926d07320c62008c0110ce603a4359884c8023002c022807506ce376c008848880eb0114174837a808b011481183f906561024471828b00ea1d041d0842d0802285c50491e106da224c44c803304421e34316837918f101d6022902307f2238c195807508011026471828b080201d439983a1085a27c44cc883723c1100655f83a10b4a285c30e8a0887f301141ff8401008a) (ReplayFast.packedGroup 6 0x21740de8ed68133075c3ac9023041a07ec838804b06921cf414588e1030210642c2885d037a3b141e085bf1a461d5c201843d1d95023601580190e82408c0fd800b0516099c02780638b5a0882027c1f5003100ae00c9023041a41c4025802b0382046c49d8e4700320a2c3ac83490e7a408c838804b03a621ac2c491e111223ecc3a0800b04ce185c0e686c10b0d00ae00c902320e2012c1a4802b10e6382a015c0190053408c106907100960d2439e842911c1006600f828b003202b4014819501ea00ac86583f5232a16143db82b900661adc3aa84d6805706540158abf003e006405680f50516013c01985a50571013e62180188057007c00c80ad032a03d4014828b06da00cc5f286bd002207ec8cb885b05b500a600c828b033e0c8c014802b0d7a0492015c019033e0c8c0da8019033e0c8c014831f003e02b407a83050eaa0a2c156803309ae1eda014c019033e0c8c01585d9003e02b407a830505161d641d180330c5a1b0c15693710052108443d402b8032067c191804f00560c7c55f828b0c01013e35e82cb002100ae00c819f064606d439d801f003202b40cf832301ea0ca43aa828b0e82050428d802b0022175c19b804f00660ae424186c30b0a22dc3bb8def00b2232c2ef8190809f175c3aa863309ae0264031402b8a361cec1828755051600ac44582c1009e161419b82ad043a00cc0d9808c8283007c00c80ad033e0c8c07a83050eaa0a2ca0891e1055a2264019878d0c664dc436081412006199a0cfce01003106567e5801880c7146c39d852300c61f0a09ecff107d90416040807d05a9013e39d8e8f0a36013c2f0408d8c66135c0ca403f8826295a00cc01f05161d640f2837d020a006411980e90856084447e8c81100209f42d084130cc632e487a8f87011a1af42e98988803304143ab875906fa079400f828b273e169c119819f0cc613cc074821104fa09ec01f83050dde21ec8ef88fd038606cc00c40e98466122c1c087ab01d215aa00cc0190bb21d640f2801f03861cec9cf828b0466169c0828757033e198c279837d0ace14142088f971f060cdc5db880105c204f200cc75903ca007c0e182330032082413e8381007e06ca104c01f0eb20794119810509160df42b5810d827e4f8a082c75903ca007c14582330b5a041447e85bd08263e1c4008211263a22b431a8a94820b007c3ac81e5046604140e1810d0407200413e8381007e0c4a086c28b0b5a1d640f2823303f61d0442e810d006504163ac81e5003e0a2c39a939f28221d54119819f0cc616fc1d784f31f2e14146388104833f1d640f28327172609ec20b8032827b1cec2b588050f8d007e00f873d027a067c35d8371003e41c406d819f027a1aec5f241d18eaa0d2439e8953139a041c9f083870ca2195c3258376839b1adc2028140836b00c416b401f803e1d640f2813d033e06d40c9ccdf1d7e07441e480c909f61b5444f413d839a000c1018757039a0d241ae820d03f641c402587590e7a067c35d801f05161d0410481930e1e088406d82670bb604f414e422190ba185c32142098692047c64381f8840707340018759003e073464382030b120d241ae81fb20e21d043aa80db053a1b841334203839a07d61a4835d20e2012c10688e103821cf421441cd833e007c1458759036a079466f8ebf079206e41df8741040607d455f831f0c2e4784843889b0d82215444f84e30a0207320fac3bf0516146c104889f01e207d40ea42098d82193c8779387210d080e3ac81e51d7e0efca088655115d07364d38b1c836b46141ad419f803e1d643494125863e2afc3a0840681eb0e8450b40db86921cf43aa89cd12a64f84083864b0e5d029e1e2875e8063008c009821c803f1a341ff82330062007c005828b0cc6023435e80db014e23f206dc7410ba61d641be8757051616bc21580590f5603141c28033077e036a074c13f27c10236005875906fa0a2c2b3808d00220c3c47e85af05f9023600587590ace104427781fb04120844322885f10b6226443d86e90d82478418789970b0a23f401989310d6e0e9c0a04063825212ea018cfcb001600c4a24939f11fa1a34005828b0cc6477c97a40318d1a002c01886bd273e169c145866323c2034416188988063002c3ac939f0ace1a34005828b003e152c018866280ab473423240318822018c27685a70e8247842f182f10996224c89282a2803300440fd8759273e00642b3401f80aa06d43cf81b5003e0154046819f011a002c2d681b5003e0154145866301d20c148f082ad113200cc3c680f5006103a600588fd02aa07ec3a08b8a811b1a3400587590b5a0a2c02a81b5003e1af48f088990f1a224c1be809b0bb6198c3aa8233024a00cc13786c10db61b6437481cd09c6023407441b59f9616b402a801f0d7a002c9cf818711fa1a34005828b0cc61d5411994f923be1b04449826f0eb600cc38a8346803f01540da879f00161d642b3868d001610442d6828b0cc61d5411984ef0e820bc400f80330d821adc13741b59f961d640058567273e1954031419f864e03e2098cae727c101567e5800b05161cd42d6868d0466198c02a86bd020a174c8f0889311321e340928033021a477447e41258d860492086c7550c660d44617410580161d642d684eb05164e7c2798d5f125a179c58440558b5a1d6427580110ace))) (q (ReplayFast.packedGroup 6 0x7405880e901fa02541cd8104812b504c2f28735012a282a07ec0b101d2456c07e839b01fa0074082c4e901f2086427984e90672019c53c83091dce2eac69440fd803a03e4a0985a9003a13a407c80fd15be31ca07ec735146213cc1468a3281f328441cd8b0c81eb0e6c4dc40ed8c1e275c30440e9a79607ec0589023003a256c62684e9038e0e6c4f886770b52258204ac41303d502360468d0d02a638b2040cee304b634aa037c06f0101023e753824d1a1902360a8816319d90206179833d1a4d01be129824304ae34da013c14b06290076005802700fe1f8c00e402780160044013808f27a24f9c99d94590d760c9c037837117ca03e4040841d196a0f6c58a406f8022009c04793e700164f441a89459064e4cec0ec875504664f8c346808d01d209ec5cf8ae700de543a047c027001600447e58b3d26762d74a2c808f16b6025474c83cb0d86175431686771192159c04d86bd01fe31b204ac01100163f2c59e8027267651640478b5b0c5a2d745a886c329f2232459981870acd023e1a88e0b012a0e74192808e81c719dc4f040238cee008a04ac63902e2074c2b5809503c5037695e83c51c06272a059c4130a65009e7e58026815f483424040ad8bb2048c0d08c10803317dc3888505003222142df8f9480b31ad405e847509ee12b202ac5f70e223e72027c5a309e60152013cb3d004d01061de80e2804f004400580271666004400584131692168c48840278082009c02c919f0a361d5c39d8233009e1a34245831104050166008800b004e010402c8b5b0856467c2d785d10022002c5ae86c30c5a146c39d804f025223242b383370159016602085d10e763bec008800b16ba009c020842b0a3616bc39d8735046602bc319805908624f0433b85670d82053a013c755004e08cc008800b167e010439a80b316b603743468b490bda145c7e3856709ce070c1018327043e012c0d940dd8e8e1cd45ae86c30f96035e2f68b48816700440058b3f0e8e08cc3aa87350c662d2445385ed0a2e4eec41d87cb077e1b041c181350ce102b602c86cb0836048c2a440418eaa08cc05680410d1a24642458e9927c60f2c46d813f0ef61fac3f4808d01da23541f840418082002c0088b5d16a21cd4387867709e607dc9b08ead07be2f32020c0ad04661cec28d80b30d1a24641a88e9927c60f2c09f87eb0fd22334020808c816702b4008800b16a21cd45ae867709e60d44062858b16b502b600580110e6a3a641df88a11f664f72027c3550202013a028c41300a10266279860911061ba2046c68d195102062098b3280f3179c47790f880a319dc279950d23be53e42cd8815109e21ec5cb84650c1e1bbc02880d707ba06ac99240639dd63bb422181a6804713cc4e7401f866612b200ccfa313ba3222008c0190022004c011801f0436408c008801f00fe1d6498281e4803f004403f875900160076982837c8023007c00180630032004400e801f0b0a0fd4172873502ce05842d28a7d137a1fec3de930b0309018e00e801f00320a2c031808107420232008c01f003a006439d80990b0a0fd403c82190022016421687570a3610ac8cf87ab025204042bf80b30711026600e801f00320a2c1d08079011a020614590cb1c060efc1e48045056e22ba03cc01d003e006404180790101020e0e793368103174439d8351078a0cb40b283e7212e0994008401d803e000c2d6801f003a3f2c041401d803a0a2c8f0835100c602042508abe803b16b400e801905160e84031808d928a0dea00ec01f00320072041c3a1142102061d08a0e803b1cec1a883c5001e1d5406286330039018e7e5801e809f08cc9f0404581e6032427d833a803f0064145801f0016013c1cf83a1128e01140bf8a2e808b006400f800b009e0e844a3839f008a0d2439e828b00c61d5c28d842b233e212c08f840b04da3e6c51c406380320e7c00f800b0742013c4a3874105162b24518404f803e002c14581c120e204541cf83a1145e28cc2d28188808b007c0058019051601140b6839f009e224c8f083a10b5628d2027c7350742317c4f94045803e002c14581c120e204541cf85cb23c2224c41783a1145e4644519401f80321d640f2804f003e011403c88fd09ea0a2c03140798eae10ac8cf812906aa04fc84e4045803e0e7c2d6801909ea0a2c09c8b08803f007c47e85a5003e00641458044803f16b402780790e82212c205919f023a10ac28d873b0eae0a2c00f835104d901e61cf828b16122b4c1a880791615018e2d2820e809f4e7c2d3839f16164e7c14583650e8247842f1889b1f6a22bc496850f10aa24244828b9705de03740d48118808b0dec300895680574774550401f98f200ca00cc0190006007c040802b0032002c03186bd233226a200fc04f0032408c10681fb20e2012c1a4873d003e0a2c1e080450d3618ac320885f113216b48f040458eb203f2015c0190006006481181fb00161d0401586bd008900ae00c902320e2012c005873d00560204010807d010604144d48063011a175c91e408d9dfe12ca031c0192046002c3a081fb008b0114133402b803200ac04681c11c8e00643a0902303f6002c145806304cd023601580190e821d64811820d03f641c40258349003e0a2c0468099025627345628107015a06941df870f0b8222bc2ef8dd2815b075c3ac85890b76) (q (ReplayFast.packedGroup 6 0x1f4203ec07d00420d24034802b2046085439e820d20e21d5c00989cd158a1f040d885c11cfd01f6010834905ce01a60098011004200ac8389023041a01a42dd8349026201ec2c4801d004a045403e85f70e22019c6c74069838201a201dca3d0772268a018c39b177d00ae01d8021003a00ac476803120e200dc0f48080806300ac00e8021069215cc01880210692031474d80bb235102064c1800e80fb29b451e8a590196297a01dc02500420d24009873d003a004401d807d0382408c838804b00fe02041a4873d009102060fd9141043622ac0f686c70eae0e141098735038a1b0418186eb2562396443d887902d607243c581df12fe1df203fcbf7073629d203ec013003a1b1c01d87570042009400e907100fa408c025834912e901e608f81f88077004c00e86c7007501a61a480558e7a10a4462403b804a00841a48013003a004401d81c1204641c42dd8589022a01e403480ef0eaa04c42fb871100aa194414e8405039a3e7c7c986c304a20e6c53940698eaa00fa01dc755004201a4838802506921cf400e8429007601f60e880b880f32fdc6448c4b019631a2039c39b17e901a601580318eaa00740f780210692543c8a0804b20e20082015d0230041009600180218026004449a8025003a004c0f28021032600940088013003a28640f28735151603740ff8fad078a0a0c1f383051f7d0096009801116a200740f280251666167c982933702d62d240dc85150449009601087ff003a004c03981e48043008400e801303ca00941fa8755117500960088013003a2d445ae80250d0616a40154021803a004c0f28011006200845ae867900d22ccc349841300ce020c09682351c2a48846734069802600740f280310b5e01463aa80a68063161400e801300221b1c5a88b5d004a00ae00e801303ca00445a485e301321b0c6218032804b004400e80130d261b1c0108b5104322d74545806709e607fc6998bab1ded0086009801d00222862009c02b190e00ac00e8013004a1d44028802120ba1d842da8423122a02c4209868b006202dc0098069017e0a4c19f80fd23360202010c051003a00ac01880b7002601a403e802100fe01e409780b103b60a6c07a817704ae05e2028c02b003a2342015c7510ec21a2c3a8802b0ec219cc82e85b50b0a007406d809501c241c408a810520462e940fd8051023202ca028c003294e18b402886c31192080441f8bb081c3007407080b109d1038601591b101b6025407680f70ea241743b086730b6a161405880e1174a039a070c0f701ea26ac1dc8b0901c20a641a3874711661ddc14f8ec081ef14542898b3481db00ac3a8905d0b6a02c407640958ea2417400e85b5236202541a480f6812b1d443b0867320ba16d48d880b101fa07fc07689c70129036e015875120ba1d8400e86730b6a46c406d800301f241c481181fb020a2e9408e810714ad0476102852f023320cc42f934c820f00745178a55232e530c42d83db118104163a8905d0b6a07443b040f98ea241741a485b5236203de01f857281b700ac3a8905d0b6a161400e80f901b62e9405884e901ee282c28a80e7868e00ca06dc02b0ea2417400e85b50b0a1cd405880db1416104c154883101ce281a07cc7510ec219cc82e85b50b0a00740588a0b282626aa07bca0f07362c2a06dc0f51331032e79683d71e8102e6811834903ae2734099838880a30e6c5e5402ba79600ac028801d0172032c3a8876120e2408c10a820d0482074412a838c81970f04811907106921d4439c85b90eca036c14e824b01de141420180ca80a31d448df80b900560a8400e80b101f213a4028867f0bca53fc076c39b160d014627480f90bca014450540e98826477c40a892308c90146467805103ed02e603c81c100561ce41a4803b085241c203cd3cb00f102561cd8b0880f31d44986802b012a007407c84e900f2456c33f801d09d203e41a8839b161213cc3a385e7048a06341df8cb3006501e63a8930d003a456c39a8079140e283427983d1048901e63fd88a110aa3ecc5038079141902563a8915b014d02462098a2e807f0d2481190710242046c8a0950e80574f2c04a80e901620074048803f00560e6c3a88aa717d22f14a38867900ce168c209864510c2218c40d87d508c2098c2138223057e1b0433886330d862f9a015c39b00562f2c33f85a90826191443092cb20e100ae1a487510cf216a4279806700560c24377887b10fa21e442d87d3102e3ecc320826308c618ac3898223084e0e1449b867080572a840158413299500fe04880e90162007401f8a6b14a227ec51a86770b4603da01fc0ed0e6a16a405c8a01007e295c1db81ea817316a40e3867709e602e42798c5713ed03de1db89aa81db28bc51d841323be19dc027c815109e013a048c01d016203a404a80ed03821d4407b839b050e0d245538be913b251c433b80670e6a0dd404887d3020903de00e80ed073607041a487510e6a16a403380f7020e21b44ef81bf0636456c5eb41078cfe13cc18486ef10f621f442d87d30c820416131862b044630ba07bcaad004605bc55540ed838235344a381d706721cd408280ed14d6267c4fd867706163aa48798d131d5a113c80440ed8382456c4a385a91a9a2b7c42780ed0c1613cc07b41059a9a28d451d85a926c102563a891bf012903f61cd8a78812b) (ReplayFast.packedGroup 6 0x1cc0028091072a2cfc50c813b00622a2c03687cf0646024c0a38b5d006a0db42cb83bf0e962d740198f1d116a20ec0534035966608d4096858d1bda37cc6fa86e70c3e37c2018c091008e46f459f802100e200c4599918d01ae2cfa018c2a10122011c8de8b3f02760e5450c802100ea2d5c01884e716ba00d405482a1000a19dc15281471cba02941538e5501a2200a01ad0c104fe01941404031804201cc8de8091008e2cfc2cb8b5702760e5450c8005065e0cc45ae803923f2430404e8031002a106c0a28677006900e68de8091008e01cc1ca8a1906622d745ab8b3f027600140548039129e19dc7434039a37a02440238073072a28641988b5d065e2d5c59f813b004201c40028677028e00e46fa815d02f634047158271245e04441014039804200e445280350c3e0bea054c091008e46f459f813b000a19dc0a38dc280eb46f40238091004201c4592808716ae4eac1dd8b3f108a1fec41c87bd00ea029e0be8b488123011c8de8083800a2c0a03cc33109cd011e03c8399004200140238afc80f3000c039407180e20e641ca89cb0016268a038c00513a20e844db800b1335017e0028a76808b045c57a403d95ee17b457c40218042020c01d40218042175470190cb07ea073c8ca82f5007a24740648ea101ca068c1f085fd0006158402884c2807b380c86582f5232a008407980c88043175400280c1018e02f403884cf09aa134c07f84fb09a201cc70183f500421e7c1a680cd02e20ea4022876100be1c7c394803d0ee5017e07f85830b7a30dc05483130246121c35f404580e6380c05e80c7018201c407f80210f3e0d3426a83a909f6133c2ea8723007a34ba010c073000a01c486580c70182011400183d307ea161418284fb01fe138c8de8b250122008436384110dde30a443d887d03f6474440b817300f21194033805e80e746f401d4071a37a01c401d406b840e03ec0358b56807701cc01d4071817a04dc48e80030b0a13742fa85bd0e7630dc05380710f3e02a426190f5114a2a5a054c1cf0baa14f429a8a97033a093c8b84071839e432c09b809500e20b34261853d152d029e86583310efe0082041c7610ece0b7404140a59c860ac472e407b801601ea014c0a9005102668d9803e812b0fb41f482f5067502465d7839514e9023e096812b00964032044c10100a1020e3a687530b7902063a485e3031901fe78e88b70f1a4c0452080b505d501f65e18abc80f70014105406989e60784061887d02c6205c232405580aa01a41c88395000628c203cc5b30b5e000c5994073801600fa014c34b005101ae002849880d30e545064055800a2884002839b15ee000c5b1405389a60322028c53d151d005e00b8be0809301ac270862480834af44e5403f800a09a201dc005153500ae015843b08aa346201bc677082236fc8e486448063467c2538313180652ac30f87a8805f002c5d1808905fe26d2015cebb0892345a014c08905ea26d200ec091146d00463ba80ce800b323c002801d06921cf42f5875700160044014802b23624f2c018802f00f2012c01d820d01de00b40af81b1021a2acc3258585006e0e6c05c868517dd00ee008801d001600a40028349005e01e4a6b87370062012c01593cb0eae1cf40f7833904f245043eb93e10fe61dec2b8867305f243b4360803b0b461a9201dca3713fa02945374005803a00149e58029001600440154037946e29a44d08a5314de1cdc2c740058eaa004400e800b005200ac01d905d0b0a491c3398037007e2e942ea90710236408c0e094d70f620d24098807b0476045439e8425000a0a7416383c30a5e20cc416878d20aa2b9c1c383bf1cb205ac0c5830d008252f42e485df0c4a138c37783db0ed22f4a020c2490f3100ee00e803720460d24838813100f6046c3aa800b007e0704008802900561cf42dc87650cae001414e85b913f100de008801d001600a40158755005e00dc08281d111e100de00e8349026208e402a4031a0460072017d071003900ae4618a7107362fc2014c003003b007400884e5003a00440588020804b0f8c49982d28043238c5ab401d80222cf47e584de8037034c121824d034d004e047824304ae343a008c021190e00ac01083490e7a00740088013009241c412a81210236408c3aa83490e7a23b4455821b22824f841c280030baa1d5418887f30ae215bc2b6830306e63962009c01100560084012801320460854838820d04820d244e693e110e61d5439e81b100360bdc1d98611058e1dca012c011005600841a4801d0ae6004e1a4897a80231d540108013003a004401780250382408c838803f03f604540c18051005201cc14e8041010100a652f8a7314b2299c2c6841303750096017802b002600740088025006e00a401d80730022004c040802106921d544e69071204608540fd813100f6045439e801d1226192c029803106860af2029c73d03ba1af403f867900f900ee01d805280530084014803780420d2400e80370ae50106020803080a701a44d1403780420d2400e9071204604c40939140805f1d5401083490e7a007431983d5047200bc838803f006e1014029402f80420d243aa873d0c660f5411c873d06921cbc0d7802f20e102061cd8bcc80fb03544f182fa80d3297c1da8a58805700841a480690056408c10a873d041a41c4120807d0236)))) (q (q (ReplayFast.packedGroup 6 0x16d4032823707da274c80981d5032e009c078848907e62ae40db80a1143a11f404f4065808e16c42da8f4f0a7614f487683ed2026423c0ea802701e206dc0a18ab90562017a031c063034e113c1a040618b520972022c045136d009e013843480bb1cd45094025804a01ec01040598a0a044a028c039072a0e6c5b6404d8206062c047402d8332063c3b982cd03e20252012c005004900ae015802c809300145148003072228ea023c005092100963ac802480830184544403b82a62a4201cc03914760e440028a288073000c50b40378cfe06b2004c00916a21f8c002803680131d645a580050012089a01bca11072a2bea007c491001e0e54578402d9d963b1421e8d22804b002401d40218eb2008401d402399ca154c66a401f8fde2812007c39b0921001e01d8007001d006601d800f800600e2003c00b16ae003c00f802300320014003800f003e008c02e800b16ba19dc5928b5109e2104417880330e6a2a2c8e98071004a18cc2d480690d82141449a80c5005a05ac1d58b490d62178c233932e805b03141ab83590a361d4c2ec86330e760014056802d28c60c8421882e30a7a17e44528780804b051c06283590fbd008e005801f16ba003c5928007151600ec44e80010e6a002c002841109de474c03881cf21960fd41a68277019a05c43d480510f31007e00f868d0001007e005800f16a200ec9f283bf000a001c39a8b030e92007c599944b18a201f45a4401f96a21ffc0208022801f002c5a4803b001e007c012815900e1003e005801f000e003c0388b49004b002c5a8800715161cd462f884f0b520b62007c935009a003a00fc03b000a002c0038a8b126a2c0c44e85d3003e2d7401281cf1c06432c03580fb03fa1db438e847500921aa2012c0010ce6174c01d889d0e92002c11f802507ce0c74064805900661b0c24f40258ba60f3c1df81fd008e0164019401f8ba6227419893e50d722a7427e801f03f9008e2958b48800f00140058b030e9208fc01d8b57000e00043cf867300da1f3c011803716ba0efc1e7804700661adc1b680eb0049011e361807e804700ec3e783bf0016011a003c03b0f9e008c01d8065000e337c35d8025219e0752003c3bf001600ec5ab800516061d2411f83cf16ba01cc01986c3000e01fa039c00b007601941df8b51064600145818749126a1adc85980850c6630ec35786c10db2119c3bc88b303fa202c86787c5164901961df800b0076011e5ab8283008e0a5c0194047800a002c581874926021b0c0498b5c8047008c01bc0930075008e0058b5d00162d4401d8b57064600dc019862d0d86008c46481fb02aa2c9201bd26d0cc22dcc0fd809b0d8200dc59240078ce6002c018839916ba2d5c33b800b00620e645ab8043000200140328b2500e6001c02381b9008600c41cc8b5d0002001428d85a909e601d485192850fbe102c08580c50066201c30740758a3601dc03a8fef216a06ca03bc75326e63f94219858280eb3a040a98d8a800f002c018839900ca2c940398b5d0076010c03a851b09e601dc17d800705f64a1489e814880ef00c41cc800b16ba010c002807300ca2c9403a84f30b52146c3a9893500ee15a43018b49214606cc25d802d02160314040803280ef00148518c0a80eb002c0188399008600040028b3f0b2616fc03a4073801600c41cc8b5716ba010c279807280eb01dc7a78c0a80e7000401883990016512c5998b5d008601cc0dc8c5680e7000401883990016512c5ae803b008601cc1f6830513a901ce1cc800b0bc62d22032c00b00620e64032804316ba13c42428b57000201cc018839900162d7402184f102a2056c0b38485000214142088f971d0238840448f8280e714147694065808600c41cc8b5d037201cc497884f037200c41cc8b5d008613c40008b5700ca121401d807503961764282804309e200c41cc8b57037200040328073125e214c3c686ef0e7612149d5878b00f22a2c15782b31dee05d46f4407990d21e0c0194075808600c41cc8b5d037201cc49788530f1a030c36093ab0f160104434885880e716a402140659666512c8e89280808f2cfc0a3813b0b2616fc7434043806200048de8399072a2d440058a6c806b00145b0839b143d00c68de8005007600c4004807b004100c601d80030105008600280090931000601a803115aa011c49a803115aa00d4023803b007222740108065114a3fb48cf8043046a2ccc0008073193a104c5ab400180622b5401a8047007600e444e88a5233e2ccc2d1802121ea000411a8fed008640940388b25081e021c64e8e13151601b43e7832305a2199430f83a502121d4c057406580622b5401a8047007600e444e8021000a01d4032806d064609fc14081e7046208443a980c90bea10cc4238275083a14e203ac03115aa00d4023803b00722274010800500ea01b419181f31f7a09fc11880c901fe17d421988471bf2130c8a287de80eb01d403c8ad516ae2d742a385d3000a17d402c8847169200cc3068b3280eb22741f3827f05020bfc0f380c901fe2e3421984c280e7174c84b81dd0b4600cc5ae80e316ad01960028a8b00e2028c5928087000201948cf815702d2428c6614065800a00048cf85af2146334c0a98dc0800308d40004039800a0f4c4b5800507a6286201ac03115aa000c01d403180e6000c0238021237a) (q (ReplayFast.packedGroup 5 0x46dc71f82af14b9005e0098009003e00e400a8399000e1d3c8ad8761141619cc00b8a12801f00541cc800720b2004c5098013002a2664004803900c2214c3c684f300360e64003800f236617fc0028677002e0ad4505830522b6175c29d813d028e016200dc013002a26640048399000e006c019801f007213cc03088530f1a46f4339945e803f00541cc9059000d006e009801513320e640038739046e27c477d801300720024030884f0026017462f4009802a0e640038013001246c400d8a0d2366161400f883902fa283a00fc0150026006c1cc8007142600248d985b5141616148d88a0d008619cc42d882f23a247ac8e38a090066153c4cc401b808600541cc868f000d005e8ef8413009d00560098005140a1f8c0108006802708fc0078013253a015c1f64013847e003c0098015039e002400c91b30b0a0e540188673000a019c00b85b90bb2006c00f8af315fa0a24208862d068a00cc11b805e803f08fc0078013002a073c00c87390391005e033823f001e004c00a81cf001200648d98585072a00142d88af515fa006c01b4015801e004c1f6801500321ce4007801307da00148518017003e03cc007801300320fb41ca80310e061ce48d983e905ea0014481805301b20cec638803d0b66141200fc067000a428c1ca91b3246e006c00485b30b6a24741f093991da22a3c0a6401b89e613b4580880915e5005e072802c802b00143d480cd033a066c3ef85db002a042c8b283b280270e5400c91b3000a26dc00980170f52019c0a385b10b66011400481bf19b1005e0098395006200648d9800500ce006c8098009002e16c4022801f26e62c042798ce0803f0e5400c868b0061006e4db86730b0a16cc2da8615028e2bdc57a8045238e008c41988191a6a118200bc3950062006400281470d1600241ca800526e61c6c5804013872a00c400c91b3000a005c096853d0a76004c8ad85b5003e274c8098217047a009c037801b0e06043a007c005001d007e096853b003216d400289d32026005c11e888b18fe0fcc28285b1004e14f4857801b003204b42d8853b0b6a404c013853d215e001485183f318fe0284282888b00c601046b3912100c9004e876853b002e16d400f8047000a0e6c1ca8009136e2bc40df879707d60fb41658012808f007c87685b1000a3d3c2da80550a7614f40a580470f2e0fcc63f83ed059a14140a68ed12006036412c85ed1485007e2d880051e9e43b400b8217011a01a40028395003d01a62d880051e9e43b42da853b0a7a011c1f69059021e0a14013814c80cb011c00b85b500ca302415d823c80cb011c0fd85b11e9e43b429d853d0296) (ReplayFast.packedGroup 4 0xd2c055835d00163534a0f8014801b001c00180050036507c00681d6802b004c0018005001633ac677836b19e6005c67883df00390046003875d00260d2c1ae81fb00060014007801519d600ec01184371a32007c32780191a4a137412380111a41008e0038673000a002c3458a250046104c4e78411143e289c0688a1c802b113c21e81531c66005471b402d8a7a0082014c0271d923b4c2248d1c804f009c22184411a45009e68c845b1d9500960058098802f002c00b402380160122003c025000d006e001834b1d36013478340198036006200ac01b0029008600d915c803f100c00dc73d00110066115843480270e5400940178ede00a2009c009047e00640018013047e403400b8ad10b6a026200bc0171d360d2c00290a30006004c11f839b013216d401a801f0f0e006a00fd00d1d36012c1a580050115006e5b484130f31005e11f89fe8027004c00d8017047e001482c8050803708fc00c4017802608fc01f823f000a006c004839b16d2005c01a874d135a026200dc00507362d9a00bc4f30d0a166c074401584560982009c0030011003e1a5802e801300541cc80070fc600242ff80150732001c009800523661614007801f007213cc00b85b9141a176409d874b028e017450986770bce063401989e7046e282428289f10432))) (q (ReplayFast.packedGroup 3 0x37a00ac00720b21412007c3c10696001400180ab283e0044006800f00360bec00a87990876115469e8cf706de00c200ac00706960d7400a874f283e008200ac3c10696001400180ab283e003400d888f012d0046003800d24a2001c1a5835d1d36012c0068003000a003c643874d003e4e144938668801b000c01280071d360d2c1ae8003000a1d7401680ab078200343cc80070006002c0028013002a286c1a5835d1d361d7401683c1001a00440b1815107be0f5c6788017019d0056003834b06ba3a6c3ae802d0026000c002800b01560f041c8800d0f32004400a85b50039005600981630006001400783c10076) (q (ReplayFast.packedGroup 2 0x3c402d40078022001c00a800f001a0d2c00982dd107e09ca009c00f0026000c0058d4c80230054008800d005600a425284a31c4d005600a80018002003c0098011001a0d2c0018005001602ac1e081d71a9a0bec0138d1d08923b22000c00d00010056003800f001a0d2c001800506ba3a6c025801505ba) (ReplayFast.packedGroup 0 0x4800b1d3643b474d834b0006001400080071e0e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38525 : (runProg 6 (evenMask 217) (s38525,get4 s38525 0) p38525).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h36 h46 h54 h63 h64 h76 h79 h93 h94 h100 h109 h114 h115 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u29 := (R u93 Z1447 93)
  have u51 := (R u115 Z2613 115)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s38525 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3610,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z880,Z5070,Z880,Z880⟩,⟨(R u65 Z1700 65),Z5715,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2459,Z7079,Z2459,Z2459⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3830,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1022 u92 92),(R (R Z5200 u26 26) u109 109),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R Z1922 u109 109),(R Z5840 u114 114),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u36 Z2683 36),Z7285,(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4254 u26 26),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1174 71),(R Z5324 u26 26),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2072,Z6762,Z2072,Z2072⟩,⟨Z2920,Z7584,Z2920,Z2920⟩⟩,⟨⟨Z663,(R Z4641 u109 109),Z663,Z663⟩,⟨Z1386,Z5469,Z1386,Z1386⟩,⟨Z2240,Z6871,Z2240,Z2240⟩,⟨Z3321,Z7809,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3671,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z916 u114 114),Z5093,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R (R Z1761 u100 100) u114 114),Z5748,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R Z2501 u128 128),Z7165,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨Z296,Z3873,Z296,Z296⟩,⟨Z1076,Z5237,Z1076,Z1076⟩,⟨Z1959,Z6150,Z1959,Z1959⟩,⟨(R (R Z2744 u54 54) u61 61),Z7385,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z483,(R (R Z4291 u26 26) u114 114),Z483,Z483⟩,⟨Z1217,(R Z5369 u26 26),Z1217,Z1217⟩,⟨(R u121 Z2123 121),Z6790,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2953 121),Z7620,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z703 u94 94),(R Z4915 u114 114),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u28 (R u12 Z1414 12) 28),Z5491,(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨(R u36 Z2256 36),Z6887,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3388,Z7851,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3735,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z971,Z5139,Z971,Z971⟩,⟨(R u36 Z1824 36),Z5772,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R Z2582 u54 54),Z7212,(R Z2582 u54 54),(R Z2582 u54 54)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4059 u26 26),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1103,(R Z5269 u109 109),Z1103,Z1103⟩,⟨(R u7 Z1987 7),Z6713,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2825,Z7464,Z2825,Z2825⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4346 u114 114),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1234,(R (R Z5390 u26 26) u109 109),Z1234,Z1234⟩,⟨Z2183,Z6813,Z2183,Z2183⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7673,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z774,(R (R Z4944 u26 26) u109 109),Z774,Z774⟩,⟨(R u63 Z1560 63),Z5608,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6913,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3472⟩⟩,⟨⟨⟨Z141,Z3782,Z141,Z141⟩,⟨(R u28 Z990 28),(R Z5165 u109 109),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u36 Z1842 36),(R Z5804 u114 114),(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R u115 Z2657 115),Z7259,(R u115 Z2657 115),(R u115 Z2657 115)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4158 u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1137 7),(R Z5292 u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2023 71),Z6743,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2884,Z7506,Z2884,Z2884⟩⟩,⟨⟨(R u28 (R u12 Z562 12) 28),(R Z4530 u114 114),(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨(R Z1339 u94 94),Z5433,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2220,Z6850,Z2220,Z2220⟩,⟨(R (R Z3119 u92 92) u128 128),Z7729,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u1 Z817 1),Z4989,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1630 u64 64),(R Z5629 u109 109),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2402,Z7016,Z2402,Z2402⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3619,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z891,(R Z5077 u26 26),Z891,Z891⟩,⟨Z1706,Z5722,Z1706,Z1706⟩,⟨(R (R Z2475 u46 46) u64 64),Z7122,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨Z268,Z3835,Z268,Z268⟩,⟨Z1046,(R Z5205 u26 26),Z1046,Z1046⟩,⟨Z1928,Z5850,Z1928,Z1928⟩,⟨(R Z2688 u51 51),Z7292,(R Z2688 u51 51),(R Z2688 u51 51)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4263 u26 26),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1195,(R Z5343 u26 26),Z1195,Z1195⟩,⟨(R Z2079 u100 100),Z6775,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R Z2928 u128 128),Z7601,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R Z678 u46 46),(R Z4682 u114 114),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R Z1391 u92 92),Z5474,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u36 Z2244 36),Z6875,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3326,Z7817,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3677,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z942 u51 51),Z5099,(R Z942 u51 51),(R Z942 u51 51)⟩,⟨Z1776,(R Z5755 u114 114),Z1776,Z1776⟩,⟨(R Z2506 u128 128),Z7184,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u7 Z304 7),Z3877,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1081,(R Z5241 u114 114),Z1081,Z1081⟩,⟨Z1966,Z6182,Z1966,Z1966⟩,⟨(R Z2766 u125 125),Z7400,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4299 u26 26),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1222,(R (R Z5374 u26 26) u109 109),Z1222,Z1222⟩,⟨Z2145,Z6795,Z2145,Z2145⟩,⟨(R u121 Z2961 121),Z7625,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z713 7),Z4926,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u93 Z1487 93),(R Z5497 u114 114),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u36 (R u12 Z2260 12) 36),Z6892,(R u36 (R u12 Z2260 12) 36),(R u36 (R u12 Z2260 12) 36)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3754,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z976,Z5144,Z976,Z976⟩,⟨(R u36 Z1828 36),Z5784,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u115 Z2642 115),Z7220,(R u115 Z2642 115),(R u115 Z2642 115)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4096,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1114,Z5274,Z1114,Z1114⟩,⟨(R u7 Z1995 7),Z6717,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 Z2839 63),Z7469,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u12 Z547 12),Z4426,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u121 Z1265 121),(R (R Z5395 u26 26) u109 109),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2188,Z6817,Z2188,Z2188⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7699,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z782,(R Z4949 u26 26),Z782,Z782⟩,⟨Z1584,Z5613,Z1584,Z1584⟩,⟨(R (R Z2318 u46 46) u61 61),Z6924,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3500⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3803,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1000,(R Z5172 u114 114),Z1000,Z1000⟩,⟨Z1879,Z5814,Z1879,Z1879⟩,⟨(R u115 Z2661 115),Z7266,(R u115 Z2661 115),(R u115 Z2661 115)⟩⟩,⟨⟨(R u71 Z365 71),Z4176,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1145 7),(R Z5300 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u36 Z2036 36),Z6748,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7533,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u28 (R u12 Z566 12) 28),Z4546,(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨(R u28 Z1344 28),(R Z5437 u114 114),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2224,Z6859,Z2224,Z2224⟩,⟨(R u62 Z3190 62),Z7776,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u65 Z843 65),Z5038,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5635,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R u63 Z2409 63),Z7029,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3649,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z902,(R Z5081 u26 26),Z902,Z902⟩,⟨(R u36 Z1724 36),(R Z5728 u109 109),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2481,Z7147,Z2481,Z2481⟩⟩,⟨⟨Z288,Z3858,Z288,Z288⟩,⟨Z1053,Z5212,Z1053,Z1053⟩,⟨(R (R Z1948 u46 46) u54 54),Z5869,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2710,Z7326,Z2710,Z2710⟩⟩,⟨⟨(R u65 Z431 65),(R Z4273 u26 26),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1204,(R Z5348 u26 26),Z1204,Z1204⟩,⟨Z2083,Z6781,Z2083,Z2083⟩,⟨(R u57 Z2936 57),Z7607,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z685,Z4716,Z685,Z685⟩,⟨(R u28 (R u12 Z1400 12) 28),Z5479,(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,⟨Z2248,Z6879,Z2248,Z2248⟩,⟨Z3372,Z7828,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3710,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u115 Z950 115),Z5118,(R u115 Z950 115),(R u115 Z950 115)⟩,⟨(R u115 Z1805 115),(R Z5761 u109 109),(R u115 Z1805 115),(R u115 Z1805 115)⟩,⟨(R u57 Z2516 57),Z7194,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u7 Z315 7),Z3881,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1088,Z5258,Z1088,Z1088⟩,⟨Z1973,Z6438,Z1973,Z1973⟩,⟨(R Z2771 u125 125),Z7438,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z491,(R Z4306 u26 26),Z491,Z491⟩,⟨Z1226,(R Z5379 u26 26),Z1226,Z1226⟩,⟨(R Z2161 u46 46),Z6801,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z2965,Z7658,Z2965,Z2965⟩⟩,⟨⟨(R u7 Z720 7),(R Z4931 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5598,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2271,Z6896,Z2271,Z2271⟩,Z3446⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3760,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z980,Z5150,Z980,Z980⟩,⟨(R u36 Z1832 36),(R Z5792 u109 109),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u115 Z2646 115),Z7226,(R u115 Z2646 115),(R u115 Z2646 115)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4128 u26 26),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1123 u94 94),Z5281,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2010 71),Z6726,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2854,Z7476,Z2854,Z2854⟩⟩,⟨⟨(R u28 (R u12 Z552 12) 28),(R Z4439 u109 109),(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5401 u26 26),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2204,Z6825,Z2204,Z2204⟩,⟨(R u121 Z3048 121),Z7707,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z804,Z4964,Z804,Z804⟩,⟨(R u28 Z1607 28),Z5618,(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R u126 Z2386 126),Z6932,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3506⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3809,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1008,(R Z5181 u114 114),Z1008,Z1008⟩,⟨Z1897,(R Z5821 u109 109),Z1897,Z1897⟩,⟨(R u115 Z2665 115),Z7273,(R u115 Z2665 115),(R u115 Z2665 115)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4189 u26 26),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1158 71),(R Z5314 u26 26),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2044,Z6753,Z2044,Z2044⟩,⟨Z2905,Z7547,Z2905,Z2905⟩⟩,⟨⟨(R u93 Z631 93),Z4582,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1352,Z5455,Z1352,Z1352⟩,⟨Z2230,Z6863,Z2230,Z2230⟩,⟨(R u126 Z3207 126),Z7785,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z851 65),(R Z5057 u26 26),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1663 1),(R Z5641 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u63 Z2417 63),Z7048,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3656,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z912 u114 114),(R Z5086 u26 26),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1743,Z5734,Z1743,Z1743⟩,⟨Z2491,Z7158,Z2491,Z2491⟩⟩,⟨⟨Z292,Z3862,Z292,Z292⟩,⟨(R u93 Z1060 93),(R Z5216 u114 114),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1952,Z6038,Z1952,Z1952⟩,⟨Z2735,Z7371,Z2735,Z2735⟩⟩,⟨⟨(R Z465 u26 26),(R (R Z4282 u26 26) u109 109),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨Z1210,(R Z5364 u26 26),Z1210,Z1210⟩,⟨(R u57 Z2102 57),Z6786,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7614,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z696,(R Z4905 u26 26),Z696,Z696⟩,⟨(R u28 (R u12 Z1404 12) 28),(R Z5485 u109 109),(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨(R u12 Z2252 12),Z6883,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3382,Z7845,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3718,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u115 Z958 115),Z5123,(R u115 Z958 115),(R u115 Z958 115)⟩,⟨(R u36 Z1820 36),(R Z5766 u109 109),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u121 Z2550 121),Z7198,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z319 71),Z3885,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1099 u54 54),(R Z5262 u114 114),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1977,Z6622,Z1977,Z1977⟩,⟨(R u126 Z2812 126),Z7458,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u12 Z500 12),Z4326,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1230,(R (R Z5384 u26 26) u114 114),Z1230,Z1230⟩,⟨Z2171,Z6809,Z2171,Z2171⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7665,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z758,(R Z4939 u26 26),Z758,Z758⟩,⟨(R u62 Z1516 62),(R Z5602 u114 114),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6900,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3452⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3775,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z985 28),Z5155,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u36 Z1836 36),Z5798,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u115 Z2651 115),Z7242,(R u115 Z2651 115),(R u115 Z2651 115)⟩⟩,⟨⟨(R u7 Z341 7),Z4148,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1128 u94 94),(R (R Z5286 u109 109) u114 114),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2018 71),Z6733,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u115 Z2863 115),Z7487,(R u115 Z2863 115),(R u115 Z2863 115)⟩⟩,⟨⟨(R u12 Z557 12),Z4462,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5412 u26 26),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2215,Z6833,Z2215,Z2215⟩,⟨Z3071,Z7719,Z3071,Z3071⟩⟩,⟨⟨(R Z808 u79 79),Z4984,(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1614,Z5623,Z1614,Z1614⟩,⟨(R u126 Z2393 126),Z6965,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3826,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1017 u92 92),(R Z5195 u26 26),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1909,(R Z5832 u109 109),Z1909,Z1909⟩,⟨Z2679,Z7279,Z2679,Z2679⟩⟩,⟨⟨(R u1 Z392 1),Z4202,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1167 71),(R (R Z5319 u26 26) u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2059,Z6758,Z2059,Z2059⟩,⟨Z2911,Z7569,Z2911,Z2911⟩⟩,⟨⟨Z654,Z4616,Z654,Z654⟩,⟨Z1379,Z5462,Z1379,Z1379⟩,⟨Z2236,Z6867,Z2236,Z2236⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7799,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z859,(R Z5065 u109 109),Z859,Z859⟩,⟨(R u65 Z1692 65),(R Z5709 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),Z7062,(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3611,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z885 u26 26),Z5071,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u65 Z1701 65),(R Z5717 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2461,Z7089,Z2461,Z2461⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3831,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1023,(R Z5201 u26 26),Z1023,Z1023⟩,⟨(R Z1923 u109 109),(R Z5841 u114 114),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨Z2684,Z7286,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z418 65),(R Z4256 u26 26),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1175 71),(R Z5325 u26 26),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2076,Z6763,Z2076,Z2076⟩,⟨Z2923,Z7586,Z2923,Z2923⟩⟩,⟨⟨Z664,(R Z4642 u109 109),Z664,Z664⟩,⟨(R Z1388 u92 92),Z5470,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2241,Z6872,Z2241,Z2241⟩,⟨Z3322,Z7810,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3672,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,(R Z5094 u109 109),Z917,Z917⟩,⟨(R (R Z1762 u100 100) u114 114),Z5750,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R Z2503 u128 128),Z7168,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨Z297,Z3874,Z297,Z297⟩,⟨Z1077,Z5238,Z1077,Z1077⟩,⟨Z1961,Z6154,Z1961,Z1961⟩,⟨Z2755,Z7386,Z2755,Z2755⟩⟩,⟨⟨Z484,(R (R Z4292 u26 26) u114 114),Z484,Z484⟩,⟨Z1219,(R Z5370 u26 26),Z1219,Z1219⟩,⟨(R u121 Z2125 121),Z6791,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2955 121),Z7621,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z704 u94 94),Z4919,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u28 (R Z1416 u26 26) 28),Z5492,(R u28 (R Z1416 u26 26) 28),(R u28 (R Z1416 u26 26) 28)⟩,⟨(R u36 (R u12 Z2257 12) 36),Z6888,(R u36 (R u12 Z2257 12) 36),(R u36 (R u12 Z2257 12) 36)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3737,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u28 Z972 28),(R Z5140 u109 109),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u36 Z1825 36),(R Z5775 u114 114),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2585 u54 54),Z7213,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4060 u26 26),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1105,Z5270,Z1105,Z1105⟩,⟨(R u7 Z1990 7),Z6714,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 Z2827 63),Z7465,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z4354,(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1235,(R (R (R Z5391 u26 26) u109 109) u114 114),Z1235,Z1235⟩,⟨Z2185,Z6814,Z2185,Z2185⟩,⟨(R u57 Z3021 57),Z7674,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u12 Z775 12),(R Z4945 u26 26),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R Z1574 u29 29),(R Z5609 u109 109),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2310,Z6915,Z2310,Z2310⟩,Z3489⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z3783,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,⟨Z993,(R Z5168 u109 109),Z993,Z993⟩,⟨(R u36 Z1843 36),(R Z5805 u114 114),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u115 Z2658 115),Z7261,(R u115 Z2658 115),(R u115 Z2658 115)⟩⟩,⟨⟨(R u71 Z362 71),Z4162,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1139 7),Z5294,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2030,Z6744,Z2030,Z2030⟩,⟨Z2885,Z7514,Z2885,Z2885⟩⟩,⟨⟨(R u28 (R u12 Z563 12) 28),(R Z4532 u114 114),(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5434,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2221,Z6856,Z2221,Z2221⟩,⟨(R (R Z3120 u92 92) u128 128),Z7731,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u1 Z823 1),Z5005,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1640,(R Z5630 u109 109),Z1640,Z1640⟩,⟨(R u63 Z2404 63),Z7022,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3620,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z892,(R Z5078 u26 26),Z892,Z892⟩,⟨Z1712,Z5723,Z1712,Z1712⟩,⟨(R (R Z2477 u46 46) u64 64),Z7139,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨Z269,Z3837,Z269,Z269⟩,⟨(R Z1047 u29 29),(R Z5206 u26 26),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z1931,(R Z5857 u114 114),Z1931,Z1931⟩,⟨(R u115 Z2697 115),Z7293,(R u115 Z2697 115),(R u115 Z2697 115)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4264 u26 26),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1197,(R (R Z5344 u26 26) u109 109),Z1197,Z1197⟩,⟨Z2080,Z6778,Z2080,Z2080⟩,⟨(R Z2929 u128 128),Z7604,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z679,(R Z4686 u114 114),Z679,Z679⟩,⟨(R Z1392 u92 92),(R Z5475 u114 114),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2245,Z6876,Z2245,Z2245⟩,⟨Z3331,Z7823,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3696,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z943 u51 51),Z5100,(R Z943 u51 51),(R Z943 u51 51)⟩,⟨(R Z1791 u51 51),Z5757,(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨Z2507,Z7186,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z305 7),Z3878,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1082,Z5243,Z1082,Z1082⟩,⟨Z1969,Z6222,Z1969,Z1969⟩,⟨(R Z2767 u125 125),Z7405,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4300 u26 26),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1223,(R Z5375 u26 26),Z1223,Z1223⟩,⟨Z2151,Z6798,Z2151,Z2151⟩,⟨(R u121 Z2962 121),Z7632,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z714 7),Z4927,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u93 Z1490 93),Z5503,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u12 Z2261 12),Z6893,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z977,Z5145,Z977,Z977⟩,⟨(R u36 Z1829 36),Z5786,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u115 Z2643 115),Z7221,(R u115 Z2643 115),(R u115 Z2643 115)⟩⟩,⟨⟨Z334,Z4114,Z334,Z334⟩,⟨Z1115,Z5275,Z1115,Z1115⟩,⟨(R u7 Z1996 7),Z6723,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 Z2840 63),Z7472,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u12 Z548 12),Z4430,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R Z5397 u26 26) u114 114),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2189,Z6821,Z2189,Z2189⟩,⟨(R u57 Z3034 57),Z7701,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z798,(R Z4950 u26 26),Z798,Z798⟩,⟨(R u93 Z1590 93),Z5614,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6925,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3501⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3805,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1002,Z5175,Z1002,Z1002⟩,⟨Z1888,(R (R Z5817 u109 109) u114 114),Z1888,Z1888⟩,⟨(R u115 Z2662 115),Z7267,(R u115 Z2662 115),(R u115 Z2662 115)⟩⟩,⟨⟨(R u71 Z366 71),Z4177,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1146 7),(R Z5301 u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2038,Z6749,Z2038,Z2038⟩,⟨(R (R Z2900 u54 54) u64 64),Z7539,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z599,Z4562,Z599,Z599⟩,⟨(R u28 Z1346 28),Z5439,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2225,Z6860,Z2225,Z2225⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z7782,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z845 65),Z5039,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5636,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u63 Z2411 63),Z7038,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z904,(R (R Z5082 u26 26) u114 114),Z904,Z904⟩,⟨(R u36 Z1726 36),(R Z5729 u109 109),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2485,Z7148,Z2485,Z2485⟩⟩,⟨⟨Z289,Z3859,Z289,Z289⟩,⟨(R u93 Z1054 93),Z5213,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5961,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2718 u100 100) u114 114),Z7337,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩⟩,⟨⟨Z436,(R Z4274 u26 26),Z436,Z436⟩,⟨Z1205,(R Z5349 u26 26),Z1205,Z1205⟩,⟨(R u57 Z2086 57),Z6782,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2939 57),Z7608,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z689,Z4722,Z689,Z689⟩,⟨(R u28 Z1401 28),(R Z5481 u109 109),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u12 Z2249 12),Z6880,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3373,Z7837,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3712,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u115 Z952 115),(R Z5119 u109 109),(R u115 Z952 115),(R u115 Z952 115)⟩,⟨(R u115 Z1808 115),(R (R Z5762 u109 109) u114 114),(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R u121 (R u115 Z2544 115) 121),Z7195,(R u121 (R u115 Z2544 115) 121),(R u121 (R u115 Z2544 115) 121)⟩⟩,⟨⟨(R u7 Z316 7),Z3882,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1090,Z5259,Z1090,Z1090⟩,⟨Z1974,Z6470,Z1974,Z1974⟩,⟨(R u126 Z2800 126),Z7440,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4307 u26 26),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1227,(R Z5380 u26 26),Z1227,Z1227⟩,⟨(R Z2162 u46 46),Z6804,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7660,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z722 7),Z4933,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5599,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2274,Z6897,Z2274,Z2274⟩,Z3447⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3761,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z981 28),(R Z5151 u114 114),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u36 Z1833 36),(R Z5793 u109 109),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u115 Z2647 115),Z7232,(R u115 Z2647 115),(R u115 Z2647 115)⟩⟩,⟨⟨(R u7 Z338 7),Z4130,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1124 u94 94),Z5282,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2012 71),Z6727,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2855,Z7481,Z2855,Z2855⟩⟩,⟨⟨(R u28 (R u12 Z554 12) 28),(R Z4446 u114 114),(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨(R u121 Z1276 121),(R (R Z5404 u26 26) u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2207,Z6827,Z2207,Z2207⟩,⟨(R u121 (R u115 Z3058 115) 121),Z7712,(R u121 (R u115 Z3058 115) 121),(R u121 (R u115 Z3058 115) 121)⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),Z4980,(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨Z1608,(R Z5619 u114 114),Z1608,Z1608⟩,⟨(R u126 Z2388 126),Z6940,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3510⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3823,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1009,Z5188,Z1009,Z1009⟩,⟨Z1898,(R (R Z5824 u109 109) u114 114),Z1898,Z1898⟩,⟨Z2666,Z7274,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z370 71),(R Z4191 u26 26),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1161 71),(R Z5316 u26 26),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u36 Z2047 36),Z6755,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2907,Z7552,Z2907,Z2907⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R Z4590 u109 109),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨Z1353,Z5457,Z1353,Z1353⟩,⟨Z2232,Z6864,Z2232,Z2232⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7791,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u65 Z853 65),Z5060,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1666 1),Z5647,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2423,Z7049,Z2423,Z2423⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3658,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z913 u114 114),Z5089,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1756,Z5736,Z1756,Z1756⟩,⟨Z2493,Z7159,Z2493,Z2493⟩⟩,⟨⟨Z293,Z3863,Z293,Z293⟩,⟨(R u93 Z1064 93),Z5218,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1953,Z6134,Z1953,Z1953⟩,⟨(R (R Z2740 u54 54) u61 61),Z7377,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z472,(R Z4286 u26 26),Z472,Z472⟩,⟨Z1212,(R (R Z5365 u26 26) u109 109),Z1212,Z1212⟩,⟨(R u121 Z2112 121),Z6787,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2949 121),Z7615,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z699 u94 94),Z4906,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u28 (R u12 Z1411 12) 28),(R Z5486 u109 109),(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨(R u36 Z2253 36),Z6884,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3384,Z7847,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3719,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u115 Z961 115),Z5124,(R u115 Z961 115),(R u115 Z961 115)⟩,⟨(R u36 Z1821 36),(R Z5768 u114 114),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u121 Z2551 121),Z7199,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z321 71),Z3886,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1100 u54 54),Z5264,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u7 Z1981 7),Z6661,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2813 126),Z7461,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u12 Z503 12),Z4330,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1231,(R Z5386 u26 26),Z1231,Z1231⟩,⟨Z2175,Z6810,Z2175,Z2175⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7667,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u12 Z765 12),(R Z4941 u26 26),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R u62 Z1520 62),Z5604,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2291 u76 76),Z6909,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3454⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3776,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z987 28),(R Z5157 u109 109),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u36 Z1837 36),Z5799,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u115 Z2652 115),Z7244,(R u115 Z2652 115),(R u115 Z2652 115)⟩⟩,⟨⟨(R u7 Z342 7),Z4150,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1129,(R Z5288 u109 109),Z1129,Z1129⟩,⟨(R u71 Z2019 71),Z6740,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u115 Z2864 115),Z7490,(R u115 Z2864 115),(R u115 Z2864 115)⟩⟩,⟨⟨(R u28 (R u12 Z558 12) 28),Z4514,(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨Z1322,(R Z5413 u26 26),Z1322,Z1322⟩,⟨Z2216,Z6834,Z2216,Z2216⟩,⟨(R Z3092 u64 64),Z7720,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R Z4985 u114 114),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨(R u28 Z1617 28),(R Z5625 u109 109),(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨(R u126 Z2394 126),Z6976,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3521⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3827,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1018 u92 92),(R Z5197 u26 26),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R Z1919 u109 109),(R Z5833 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u36 Z2680 36),Z7280,(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4221 u109 109),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u71 Z1169 71),(R Z5320 u26 26),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2064,Z6759,Z2064,Z2064⟩,⟨Z2914,Z7572,Z2914,Z2914⟩⟩,⟨⟨Z657,(R Z4622 u109 109),Z657,Z657⟩,⟨Z1381,(R Z5465 u109 109),Z1381,Z1381⟩,⟨Z2237,Z6868,Z2237,Z2237⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7801,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z864,Z5066,Z864,Z864⟩,⟨(R u65 Z1694 65),Z5710,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2452 u79 79) u127 127),Z7068,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3613,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z887,(R Z5073 u26 26),Z887,Z887⟩,⟨(R u65 Z1703 65),Z5718,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2463,Z7101,Z2463,Z2463⟩⟩,⟨⟨Z247,Z3832,Z247,Z247⟩,⟨Z1027,(R (R Z5202 u26 26) u114 114),Z1027,Z1027⟩,⟨Z1924,Z5847,Z1924,Z1924⟩,⟨(R u36 Z2685 36),Z7287,(R u36 Z2685 36),(R u36 Z2685 36)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4261 u26 26),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1182,(R Z5341 u26 26),Z1182,Z1182⟩,⟨(R Z2077 u100 100),Z6764,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R Z2925 u128 128),Z7598,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R Z675 u46 46),(R Z4650 u114 114),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R Z1389 u92 92),Z5471,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2242,Z6873,Z2242,Z2242⟩,⟨Z3323,Z7812,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3674,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z938,(R Z5096 u114 114),Z938,Z938⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5753 u109 109),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R Z2504 u128 128),Z7181,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨Z298,Z3875,Z298,Z298⟩,⟨Z1078,(R Z5239 u109 109),Z1078,Z1078⟩,⟨Z1962,Z6158,Z1962,Z1962⟩,⟨Z2761,Z7392,Z2761,Z2761⟩⟩,⟨⟨Z485,(R Z4297 u26 26),Z485,Z485⟩,⟨Z1220,(R Z5371 u26 26),Z1220,Z1220⟩,⟨(R Z2131 u109 109),Z6792,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2956 121),Z7623,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4921 u26 26),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u93 Z1484 93),(R Z5495 u114 114),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u12 Z2258 12),Z6889,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3738,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z974,Z5141,Z974,Z974⟩,⟨(R u36 Z1826 36),(R Z5776 u114 114),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R Z2586 u54 54),Z7215,(R Z2586 u54 54),(R Z2586 u54 54)⟩⟩,⟨⟨(R u71 Z329 71),Z4062,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1108,(R Z5271 u114 114),Z1108,Z1108⟩,⟨(R u7 Z1992 7),Z6715,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 Z2833 63),Z7466,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R Z543 u76 76),Z4358,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u57 Z1251 57),(R (R Z5393 u26 26) u109 109),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2186,Z6815,Z2186,Z2186⟩,⟨(R u57 Z3022 57),Z7675,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u12 Z776 12),(R (R Z4946 u26 26) u114 114),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R u93 Z1580 93),Z5610,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2313,Z6918,Z2313,Z2313⟩,Z3491⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z3800,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,⟨Z997,(R Z5169 u109 109),Z997,Z997⟩,⟨(R u36 Z1844 36),Z5811,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R u115 Z2659 115),Z7264,(R u115 Z2659 115),(R u115 Z2659 115)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4166 u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1141 7),Z5295,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2033,Z6745,Z2033,Z2033⟩,⟨Z2888,Z7516,Z2888,Z2888⟩⟩,⟨⟨(R u12 Z564 12),Z4540,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1341,(R Z5435 u109 109),Z1341,Z1341⟩,⟨Z2222,Z6857,Z2222,Z2222⟩,⟨(R Z3121 u92 92),Z7770,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u1 Z828 1),Z5014,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1653 u92 92) u94 94),(R Z5632 u114 114),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨Z2405,Z7023,Z2405,Z2405⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3644,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z895,(R Z5079 u26 26),Z895,Z895⟩,⟨Z1720,(R Z5725 u109 109),Z1720,Z1720⟩,⟨(R (R Z2478 u46 46) u64 64),Z7145,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨Z270,Z3840,Z270,Z270⟩,⟨(R Z1049 u29 29),Z5209,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1937,(R Z5858 u114 114),Z1937,Z1937⟩,⟨(R u115 Z2699 115),Z7301,(R u115 Z2699 115),(R u115 Z2699 115)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4269 u26 26),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1200,(R Z5345 u26 26),Z1200,Z1200⟩,⟨(R Z2081 u100 100),Z6779,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R Z2930 u128 128),Z7605,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z680,(R Z4688 u114 114),Z680,Z680⟩,⟨Z1393,Z5477,Z1393,Z1393⟩,⟨(R u12 Z2246 12),Z6877,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3335,Z7825,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3707,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z945,Z5116,Z945,Z945⟩,⟨Z1802,Z5758,Z1802,Z1802⟩,⟨(R u57 Z2512 57),Z7188,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z309 7),Z3879,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1084,Z5244,Z1084,Z1084⟩,⟨Z1971,Z6270,Z1971,Z1971⟩,⟨(R Z2769 u125 125),Z7417,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R Z489 u76 76),(R Z4303 u26 26),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1224,(R (R Z5376 u26 26) u114 114),Z1224,Z1224⟩,⟨(R Z2157 u46 46),Z6799,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2963 121),Z7637,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4928,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5504,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u36 (R u12 Z2262 12) 36),Z6894,(R u36 (R u12 Z2262 12) 36),(R u36 (R u12 Z2262 12) 36)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3758,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z978 28),Z5146,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u36 Z1830 36),(R Z5789 u109 109),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u115 Z2644 115),Z7223,(R u115 Z2644 115),(R u115 Z2644 115)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4126 u26 26),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1118,(R Z5277 u109 109),Z1118,Z1118⟩,⟨(R u7 Z1997 7),Z6724,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2848 u51 51),Z7474,(R Z2848 u51 51),(R Z2848 u51 51)⟩⟩,⟨⟨(R u28 (R u12 Z549 12) 28),Z4434,(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨(R u121 Z1270 121),(R Z5399 u26 26),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2198,Z6823,Z2198,Z2198⟩,⟨(R u121 (R u115 Z3046 115) 121),Z7705,(R u121 (R u115 Z3046 115) 121),(R u121 (R u115 Z3046 115) 121)⟩⟩,⟨⟨Z799,Z4953,Z799,Z799⟩,⟨(R (R Z1604 u79 79) u127 127),Z5615,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6926,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3503⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3806,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1003,Z5176,Z1003,Z1003⟩,⟨Z1893,(R Z5819 u109 109),Z1893,Z1893⟩,⟨(R u115 Z2663 115),Z7268,(R u115 Z2663 115),(R u115 Z2663 115)⟩⟩,⟨⟨(R u71 Z367 71),Z4179,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1148 7),Z5308,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u36 Z2041 36),Z6750,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7541,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R Z620 u29 29),(R Z4566 u114 114),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u28 Z1347 28),Z5440,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2226,Z6861,Z2226,Z2226⟩,⟨(R u126 Z3204 126),Z7783,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z847 65),Z5040,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5639 u114 114),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u63 Z2413 63),Z7042,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3653,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z907,(R Z5084 u26 26),Z907,Z907⟩,⟨Z1729,(R Z5730 u109 109),Z1729,Z1729⟩,⟨Z2487,Z7150,Z2487,Z2487⟩⟩,⟨⟨Z290,Z3860,Z290,Z290⟩,⟨Z1056,(R Z5214 u109 109),Z1056,Z1056⟩,⟨(R (R Z1950 u46 46) u54 54),Z6006,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2719,Z7347,Z2719,Z2719⟩⟩,⟨⟨Z440,(R Z4276 u26 26),Z440,Z440⟩,⟨Z1207,(R Z5350 u26 26),Z1207,Z1207⟩,⟨(R u57 Z2089 57),Z6784,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2940 57),Z7612,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z691,Z4724,Z691,Z691⟩,⟨(R u28 (R u12 Z1402 12) 28),(R (R Z5482 u109 109) u114 114),(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,⟨(R u36 Z2250 36),Z6881,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3375,Z7843,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3713,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z954,Z5120,Z954,Z954⟩,⟨(R Z1813 u100 100),(R Z5764 u109 109),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u121 (R u115 Z2547 115) 121),Z7196,(R u121 (R u115 Z2547 115) 121),(R u121 (R u115 Z2547 115) 121)⟩⟩,⟨⟨(R u7 Z317 7),Z3883,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1093,(R Z5260 u109 109),Z1093,Z1093⟩,⟨Z1975,Z6502,Z1975,Z1975⟩,⟨(R u126 Z2806 126),Z7455,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z493,(R Z4308 u26 26),Z493,Z493⟩,⟨Z1228,(R (R Z5382 u26 26) u109 109),Z1228,Z1228⟩,⟨Z2164,Z6806,Z2164,Z2164⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7661,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z723 7),Z4934,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5600 u109 109),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2280,Z6898,Z2280,Z2280⟩,Z3449⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3762,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z983,Z5153,Z983,Z983⟩,⟨(R u36 Z1834 36),(R Z5794 u109 109),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u115 Z2648 115),Z7236,(R u115 Z2648 115),(R u115 Z2648 115)⟩⟩,⟨⟨(R u7 Z339 7),Z4138,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1126 u94 94),Z5283,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2013 71),Z6731,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u115 Z2857 115),Z7483,(R u115 Z2857 115),(R u115 Z2857 115)⟩⟩,⟨⟨(R u12 Z555 12),Z4454,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u121 Z1277 121),(R (R Z5405 u26 26) u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2210,Z6831,Z2210,Z2210⟩,⟨(R u121 (R u115 Z3059 115) 121),Z7713,(R u121 (R u115 Z3059 115) 121),(R u121 (R u115 Z3059 115) 121)⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z4981,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨(R u28 Z1611 28),Z5621,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u126 Z2390 126),Z6951,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3515⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3824,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1012,Z5190,Z1012,Z1012⟩,⟨Z1900,(R (R Z5825 u109 109) u114 114),Z1900,Z1900⟩,⟨Z2677,Z7275,Z2677,Z2677⟩⟩,⟨⟨Z386,(R Z4192 u26 26),Z386,Z386⟩,⟨(R u71 Z1163 71),(R Z5317 u26 26),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2054,Z6756,Z2054,Z2054⟩,⟨Z2908,Z7554,Z2908,Z2908⟩⟩,⟨⟨Z652,Z4610,Z652,Z652⟩,⟨Z1358,(R Z5458 u114 114),Z1358,Z1358⟩,⟨Z2233,Z6865,Z2233,Z2233⟩,⟨(R u63 Z3231 63),Z7796,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u65 Z854 65),Z5062,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1672 1),Z5648,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2432,Z7051,Z2432,Z2432⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3663,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z914 u114 114),Z5091,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5740 u114 114),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2495,Z7163,Z2495,Z2495⟩⟩,⟨⟨Z294,Z3866,Z294,Z294⟩,⟨(R u93 Z1067 93),Z5220,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1954,Z6138,Z1954,Z1954⟩,⟨(R (R Z2741 u54 54) u61 61),Z7383,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z473,(R Z4287 u26 26),Z473,Z473⟩,⟨Z1213,(R Z5366 u26 26),Z1213,Z1213⟩,⟨(R u121 Z2117 121),Z6788,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2951 121),Z7618,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z701 u94 94),Z4908,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u28 Z1412 28),(R Z5488 u114 114),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2254,Z6885,Z2254,Z2254⟩,⟨Z3385,Z7849,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3722,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z964,Z5125,Z964,Z964⟩,⟨(R u36 Z1822 36),Z5770,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2576,Z7200,Z2576,Z2576⟩⟩,⟨⟨(R u71 Z322 71),(R Z4057 u26 26),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1101 u54 54),Z5266,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u7 Z1984 7),Z6678,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2818 126),Z7462,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z519,Z4334,Z519,Z519⟩,⟨Z1232,(R Z5387 u26 26),Z1232,Z1232⟩,⟨Z2177,Z6811,Z2177,Z2177⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7668,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u12 Z770 12),(R Z4942 u26 26),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R (R Z1521 u26 26) u29 29),Z5605,(R (R Z1521 u26 26) u29 29),(R (R Z1521 u26 26) u29 29)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6911,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3456⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3778,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z988 28),Z5162,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u36 Z1838 36),Z5800,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u115 Z2655 115),Z7246,(R u115 Z2655 115),(R u115 Z2655 115)⟩⟩,⟨⟨(R u7 Z343 7),Z4152,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1132 7),(R Z5289 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2021 71),Z6741,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2875 u127 127),Z7495,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u28 (R u12 Z560 12) 28),Z4516,(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5415 u26 26),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2217,Z6835,Z2217,Z2217⟩,⟨Z3105,Z7723,Z3105,Z3105⟩⟩,⟨⟨Z811,Z4987,Z811,Z811⟩,⟨(R u28 Z1618 28),(R (R Z5626 u109 109) u114 114),(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R Z2396 u109 109),Z6986,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3522⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3828,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1020 u92 92),(R Z5198 u26 26),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1920,(R Z5835 u109 109),Z1920,Z1920⟩,⟨Z2681,Z7283,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z398 1),(R Z4223 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1171 71),(R (R Z5321 u26 26) u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2070,Z6760,Z2070,Z2070⟩,⟨Z2916,Z7576,Z2916,Z2916⟩⟩,⟨⟨Z658,(R Z4638 u109 109),Z658,Z658⟩,⟨Z1384,Z5466,Z1384,Z1384⟩,⟨Z2238,Z6869,Z2238,Z2238⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7806,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z868,(R Z5067 u114 114),Z868,Z868⟩,⟨(R u65 Z1695 65),(R Z5711 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z7076,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3615,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z888 u26 26),(R Z5075 u26 26),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u65 Z1704 65),(R Z5719 u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2472,Z7112,Z2472,Z2472⟩⟩,⟨⟨Z267,Z3833,Z267,Z267⟩,⟨(R Z1044 u29 29),(R Z5204 u26 26),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1925,Z5848,Z1925,Z1925⟩,⟨(R u36 Z2686 36),Z7288,(R u36 Z2686 36),(R u36 Z2686 36)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4262 u26 26),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1193,(R Z5342 u26 26),Z1193,Z1193⟩,⟨(R Z2078 u100 100),Z6773,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R Z2926 u128 128),Z7599,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R Z676 u46 46),Z4666,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R Z1390 u92 92),(R Z5473 u109 109),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2243,Z6874,Z2243,Z2243⟩,⟨Z3325,Z7813,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3675,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z940 u51 51),Z5098,(R Z940 u51 51),(R Z940 u51 51)⟩,⟨Z1765,Z5754,Z1765,Z1765⟩,⟨(R Z2505 u128 128),Z7182,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u7 Z303 7),Z3876,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1079,Z5240,Z1079,Z1079⟩,⟨Z1963,Z6166,Z1963,Z1963⟩,⟨Z2764,Z7398,Z2764,Z2764⟩⟩,⟨⟨Z486,(R Z4298 u26 26),Z486,Z486⟩,⟨Z1221,(R Z5373 u26 26),Z1221,Z1221⟩,⟨Z2136,Z6793,Z2136,Z2136⟩,⟨(R u121 Z2957 121),Z7624,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z710 7),Z4922,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u93 Z1485 93),(R Z5496 u114 114),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u36 Z2259 36),Z6890,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3739,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u28 Z975 28),(R Z5142 u114 114),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u36 Z1827 36),(R Z5777 u114 114),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u115 Z2640 115),Z7219,(R u115 Z2640 115),(R u115 Z2640 115)⟩⟩,⟨⟨(R u71 Z332 71),Z4070,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1109,Z5273,Z1109,Z1109⟩,⟨(R u7 Z1993 7),Z6716,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 Z2834 63),Z7468,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z4362,(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R (R Z1256 u26 26) u29 29),(R (R Z5394 u26 26) u109 109),(R (R Z1256 u26 26) u29 29),(R (R Z1256 u26 26) u29 29)⟩,⟨Z2187,Z6816,Z2187,Z2187⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7676,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u12 Z777 12),(R Z4948 u26 26),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u93 Z1581 93),(R Z5611 u114 114),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6920,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3498⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z3801,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,⟨Z999,(R Z5170 u109 109),Z999,Z999⟩,⟨Z1871,Z5812,Z1871,Z1871⟩,⟨(R u115 Z2660 115),Z7265,(R u115 Z2660 115),(R u115 Z2660 115)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4168 u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1143 7),(R Z5299 u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u36 Z2035 36),Z6746,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2897,Z7517,Z2897,Z2897⟩⟩,⟨⟨(R u28 (R u12 Z565 12) 28),Z4544,(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨(R u28 Z1343 28),Z5436,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2223,Z6858,Z2223,Z2223⟩,⟨(R (R Z3123 u92 92) u128 128),Z7774,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z840 65),(R Z5036 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5634,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u63 Z2407 63),Z7024,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3645,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z901,(R (R Z5080 u26 26) u109 109),Z901,Z901⟩,⟨(R u36 Z1723 36),(R (R Z5726 u109 109) u114 114),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7146,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨Z287,Z3854,Z287,Z287⟩,⟨(R u93 Z1051 93),Z5211,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5860 u114 114),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u115 Z2701 115),Z7314,(R u115 Z2701 115),(R u115 Z2701 115)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4271 u26 26),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1203,(R (R Z5346 u26 26) u114 114),Z1203,Z1203⟩,⟨(R Z2082 u100 100),Z6780,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u57 Z2933 57),Z7606,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z683,Z4714,Z683,Z683⟩,⟨(R u28 Z1399 28),Z5478,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u36 Z2247 36),Z6878,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3337,Z7827,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z35,Z3708,Z35,Z35⟩,⟨(R u115 Z947 115),Z5117,(R u115 Z947 115),(R u115 Z947 115)⟩,⟨(R u115 Z1803 115),Z5759,(R u115 Z1803 115),(R u115 Z1803 115)⟩,⟨(R u57 Z2515 57),Z7193,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 Z312 7),Z3880,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1087,Z5245,Z1087,Z1087⟩,⟨Z1972,Z6426,Z1972,Z1972⟩,⟨(R Z2770 u125 125),Z7428,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4304 u26 26),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1225,(R Z5378 u26 26),Z1225,Z1225⟩,⟨(R Z2159 u46 46),Z6800,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7654,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z719 7),Z4930,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5506,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2269,Z6895,Z2269,Z2269⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3759,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 Z979 28),(R Z5149 u109 109),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u36 Z1831 36),(R (R Z5790 u109 109) u114 114),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u115 Z2645 115),Z7224,(R u115 Z2645 115),(R u115 Z2645 115)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4127 u26 26),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1121,Z5278,Z1121,Z1121⟩,⟨(R u71 Z2007 71),Z6725,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u115 Z2852 115),Z7475,(R u115 Z2852 115),(R u115 Z2852 115)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4437 u109 109),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u121 Z1271 121),(R Z5400 u26 26),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2200,Z6824,Z2200,Z2200⟩,⟨(R u121 Z3047 121),Z7706,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z800,Z4959,Z800,Z800⟩,⟨Z1606,(R Z5617 u109 109),Z1606,Z1606⟩,⟨(R Z2321 u61 61),Z6927,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3505⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3808,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1006,(R Z5180 u114 114),Z1006,Z1006⟩,⟨Z1894,(R Z5820 u109 109),Z1894,Z1894⟩,⟨(R u115 Z2664 115),Z7270,(R u115 Z2664 115),(R u115 Z2664 115)⟩⟩,⟨⟨(R u71 Z368 71),Z4182,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1149 7),Z5310,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u36 Z2042 36),Z6751,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7543,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R Z625 u29 29),Z4578,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u28 Z1349 28),Z5441,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2228,Z6862,Z2228,Z2228⟩,⟨(R u126 Z3205 126),Z7784,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z849 65),(R Z5044 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1659,(R Z5640 u114 114),Z1659,Z1659⟩,⟨(R u63 Z2415 63),Z7046,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3654,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z911,(R Z5085 u26 26),Z911,Z911⟩,⟨Z1732,(R Z5732 u114 114),Z1732,Z1732⟩,⟨Z2489,Z7153,Z2489,Z2489⟩⟩,⟨⟨Z291,Z3861,Z291,Z291⟩,⟨(R u93 Z1058 93),Z5215,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1951,Z6030,Z1951,Z1951⟩,⟨Z2731,Z7364,Z2731,Z2731⟩⟩,⟨⟨(R u12 Z453 12),(R Z4278 u26 26),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1209,(R Z5363 u26 26),Z1209,Z1209⟩,⟨(R u57 Z2095 57),Z6785,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2945 57),Z7613,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z693,Z4904,Z693,Z693⟩,⟨(R u28 Z1403 28),(R Z5484 u109 109),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u36 (R u12 Z2251 12) 36),Z6882,(R u36 (R u12 Z2251 12) 36),(R u36 (R u12 Z2251 12) 36)⟩,⟨Z3378,Z7844,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3716,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u115 Z956 115),(R Z5121 u114 114),(R u115 Z956 115),(R u115 Z956 115)⟩,⟨(R u36 Z1819 36),(R Z5765 u109 109),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u121 (R u115 Z2548 115) 121),Z7197,(R u121 (R u115 Z2548 115) 121),(R u121 (R u115 Z2548 115) 121)⟩⟩,⟨⟨(R u71 Z318 71),Z3884,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1098 u54 54),Z5261,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z1976,Z6510,Z1976,Z1976⟩,⟨(R u126 Z2807 126),Z7457,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u12 Z497 12),Z4318,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1229,(R Z5383 u26 26),Z1229,Z1229⟩,⟨Z2166,Z6807,Z2166,Z2166⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7662,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4937 u26 26),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u62 Z1515 62),Z5601,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2289 u100 100),Z6899,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3451⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3763,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z984 28),Z5154,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u36 Z1835 36),(R Z5796 u114 114),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u115 Z2649 115),Z7241,(R u115 Z2649 115),(R u115 Z2649 115)⟩⟩,⟨⟨(R u7 Z340 7),Z4146,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1127 u94 94),(R Z5285 u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2016 71),Z6732,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u115 Z2858 115),Z7484,(R u115 Z2858 115),(R u115 Z2858 115)⟩⟩,⟨⟨(R u28 (R u12 Z556 12) 28),Z4458,(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5406 u26 26) u114 114),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2212,Z6832,Z2212,Z2212⟩,⟨(R u121 Z3060 121),Z7718,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),Z4982,(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨(R u28 Z1612 28),Z5622,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u126 Z2391 126),Z6953,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3517⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3825,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1015,(R Z5193 u26 26),Z1015,Z1015⟩,⟨Z1903,(R (R Z5826 u109 109) u114 114),Z1903,Z1903⟩,⟨(R u36 Z2678 36),Z7278,(R u36 Z2678 36),(R u36 Z2678 36)⟩⟩,⟨⟨Z387,Z4194,Z387,Z387⟩,⟨(R u71 Z1165 71),(R Z5318 u26 26),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2058,Z6757,Z2058,Z2058⟩,⟨Z2910,Z7559,Z2910,Z2910⟩⟩,⟨⟨Z653,Z4614,Z653,Z653⟩,⟨Z1378,Z5460,Z1378,Z1378⟩,⟨Z2234,Z6866,Z2234,Z2234⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7798,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z856 65),Z5063,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1689 65),Z5650,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z7054,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3670,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z915 u114 114),Z5092,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1760 u100 100),(R Z5741 u114 114),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2498,Z7164,Z2498,Z2498⟩⟩,⟨⟨Z295,Z3868,Z295,Z295⟩,⟨Z1072,Z5236,Z1072,Z1072⟩,⟨Z1955,Z6146,Z1955,Z1955⟩,⟨(R (R Z2743 u54 54) u61 61),Z7384,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z476,(R (R Z4289 u26 26) u114 114),Z476,Z476⟩,⟨Z1215,(R (R Z5367 u26 26) u114 114),Z1215,Z1215⟩,⟨(R u121 Z2119 121),Z6789,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2952 121),Z7619,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z702 u94 94),Z4914,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u28 (R u12 Z1413 12) 28),Z5490,(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨(R u12 Z2255 12),Z6886,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3386,Z7850,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3733,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z970,Z5138,Z970,Z970⟩,⟨(R u36 Z1823 36),Z5771,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R Z2581 u54 54),Z7210,(R Z2581 u54 54),(R Z2581 u54 54)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4058 u26 26),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1102 u54 54),Z5268,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u7 Z1986 7),Z6694,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2821 u114 114),Z7463,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨Z535,Z4342,Z535,Z535⟩,⟨Z1233,(R Z5388 u26 26),Z1233,Z1233⟩,⟨Z2180,Z6812,Z2180,Z2180⟩,⟨Z3018,Z7672,Z3018,Z3018⟩⟩,⟨⟨(R u12 Z771 12),(R Z4943 u26 26),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1553,Z5606,Z1553,Z1553⟩,⟨(R (R Z2293 u76 76) u100 100),Z6912,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3458⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3780,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z989,Z5163,Z989,Z989⟩,⟨(R u36 Z1839 36),(R Z5803 u114 114),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u115 Z2656 115),Z7258,(R u115 Z2656 115),(R u115 Z2656 115)⟩⟩,⟨⟨(R u7 Z344 7),Z4154,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1135 7),(R Z5290 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2022 71),Z6742,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2878,Z7499,Z2878,Z2878⟩⟩,⟨⟨(R u12 Z561 12),Z4528,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5432,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2219,Z6837,Z2219,Z2219⟩,⟨(R Z3118 u128 128),Z7728,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u1 Z814 1),Z4988,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u28 Z1623 28),(R Z5628 u109 109),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2401,Z7003,Z2401,Z2401⟩,Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3829,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1021 u92 92),(R Z5199 u26 26),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R Z1921 u109 109),(R Z5839 u114 114),(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R u36 Z2682 36),Z7284,(R u36 Z2682 36),(R u36 Z2682 36)⟩⟩,⟨⟨(R u1 Z404 1),Z4246,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u71 Z1172 71),(R Z5323 u26 26),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2071,Z6761,Z2071,Z2071⟩,⟨Z2917,Z7582,Z2917,Z2917⟩⟩,⟨⟨Z660,(R Z4640 u109 109),Z660,Z660⟩,⟨Z1385,(R Z5467 u114 114),Z1385,Z1385⟩,⟨Z2239,Z6870,Z2239,Z2239⟩,⟨Z3319,Z7808,Z3319,Z3319⟩⟩,⟨⟨Z877,Z5069,Z877,Z877⟩,⟨(R u65 Z1698 65),Z5714,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2454,Z7077,Z2454,Z2454⟩,Z3609⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38525 ok38525)
