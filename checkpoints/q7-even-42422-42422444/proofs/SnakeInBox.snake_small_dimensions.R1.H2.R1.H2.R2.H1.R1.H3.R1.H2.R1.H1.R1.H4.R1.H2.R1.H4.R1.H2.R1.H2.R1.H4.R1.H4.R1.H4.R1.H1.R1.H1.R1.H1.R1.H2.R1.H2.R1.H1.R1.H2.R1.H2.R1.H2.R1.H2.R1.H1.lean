import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s35997 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 116557561364532) (lf 90117) (lf 90117)) (node (lf 29140078370853) (lf 12214255668) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912455614661) (lf 1130531060154433562) (lf 114912455614661) (lf 114912455614661)) (node (lf 1859763) (lf 693635712381304852) (lf 1859763) (lf 1859763))) (node (node (lf 109960827576452) (lf 774704900767809564) (lf 109960827576452) (lf 109960827576452)) (node (lf 8707709976289488486564) (lf 1035937877672394806) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6510223437) (lf 1130517868430622782) (lf 6510223437) (lf 6510223437)) (node (lf 3178765) (lf 101165136805910) (lf 3178765) (lf 3178765))) (node (node (lf 1543675923) (lf 8043735265026314502172) (lf 1543675923) (lf 1543675923)) (node (lf 12886417590) (lf 116561118134336) (lf 12886417590) (lf 12886417590)) (node (lf 1558297154224275530) (lf 882793497022201864) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3375425) (lf 122056528871512) (lf 3375425) (lf 3375425))) (node (node (lf 88521223397525) (lf 1008918473160097832) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235326147) (lf 1130480481410842632) (lf 15235326147) (lf 15235326147)) (node (lf 15906709701) (lf 5534689831825006821388) (lf 15906709701) (lf 15906709701)) (node (lf 3473789) (lf 1044939579503476798) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1204359) (lf 12214919222) (lf 1204359) (lf 1204359)) (node (lf 1035923583015338118) (lf 12885426228) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 50032947060803) (lf 1130507971080994852) (lf 50032947060803) (lf 50032947060803)) (node (lf 2039929) (lf 7010501419716539875348) (lf 2039929) (lf 2039929))) (node (node (lf 95118293082253) (lf 94568469331996) (lf 95118293082253) (lf 95118293082253)) (node (lf 4362477613) (lf 136351656640566) (lf 4362477613) (lf 4362477613)) (node (lf 14698586323) (lf 114357061746768) (lf 14698586323) (lf 14698586323)) (node (lf 3408153) (lf 87971265708058) (lf 3408153) (lf 3408153))) (node (node (lf 5704491029) (lf 864785690750451752) (lf 5704491029) (lf 5704491029)) (node (lf 35738356244535) (lf 8043735289215570313288) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832853149) (lf 7305658325498614562824) (lf 14832853149) (lf 14832853149)) (node (lf 3490121) (lf 101166076330020) (lf 3490121) (lf 3490121))) (node (node (lf 1302559) (lf 94561892728876) (lf 1302559) (lf 1302559)) (node (lf 14295802051) (lf 1130525561388253192) (lf 14295802051) (lf 14295802051)) (node (lf 1108013067185963206) (lf 6051207673089068548108) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 85771235573788) (lf 127555697705048) (lf 85771235573788) (lf 85771235573788)))) (node (node (node (lf 2483200005) (lf 900825487919087680) (lf 2483200005) (lf 2483200005)) (node (lf 10994520700901422022666) (lf 126458064961588) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 44535388921869) (lf 1130500274902138922) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056413) (lf 8560081965106489327636) (lf 2056413) (lf 2056413))) (node (node (lf 1187975) (lf 8043600157037493141532) (lf 1187975) (lf 1187975)) (node (lf 3557187603) (lf 981896874993221690) (lf 3557187603) (lf 3557187603)) (node (lf 121510330671253) (lf 828743704423596040) (lf 121510330671253) (lf 121510330671253)) (node (lf 3211559) (lf 747687708834709540) (lf 3211559) (lf 3211559))) (node (node (lf 12282224791) (lf 15435464744) (lf 12282224791) (lf 12282224791)) (node (lf 175926223028272) (lf 1035944476218654796) (lf 175926223028272) (lf 175926223028272)) (node (lf 14967070879) (lf 855785093397463048) (lf 14967070879) (lf 14967070879)) (node (lf 3539285) (lf 909828290939273254) (lf 3539285) (lf 3539285))) (node (node (lf 14966841503) (lf 11543199788) (lf 14966841503) (lf 14966841503)) (node (lf 179225160597510) (lf 1130488178797658132) (lf 179225160597510) (lf 179225160597510)) (node (lf 1941613) (lf 7674584201973245181964) (lf 1941613) (lf 1941613)) (node (lf 116557292929064) (lf 8560226106682844512324) (lf 116557292929064) (lf 116557292929064)))) (node (node (node (lf 319495) (lf 981901276328181844) (lf 319495) (lf 319495)) (node (lf 26941055082509) (lf 981884780365168694) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 138000521166896) (lf 130305886822541) (lf 130305886822541)) (node (lf 141303889002688) (lf 1044916484390453268) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 3288473613) (lf 7822284264148849655836) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091751) (lf 1884218) (lf 105015777091751) (lf 105015777091751)) (node (lf 135254024700054) (lf 7231799291609604079624) (lf 135254024700054) (lf 135254024700054)) (node (lf 3391797) (lf 114361558630480) (lf 3391797) (lf 3391797))) (node (node (lf 85232590957989897410068490) (lf 15435513896) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 141300197630113) (lf 123159530176596) (lf 141300197630113) (lf 141300197630113)) (node (lf 1013431976714698912) (lf 882780299661443080) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3359091) (lf 882806693846089776) (lf 3359091) (lf 3359091))) (node (node (lf 2885984291) (lf 8043735273822407524396) (lf 2885984291) (lf 2885984291)) (node (lf 57730333745223) (lf 138001058545686) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047094321) (lf 7674728317161321299980) (lf 7047094321) (lf 7047094321)) (lf 954857688331354156)))) (node (node (node (node (lf 548871) (lf 1105972) (lf 548871) (lf 548871)) (node (lf 11611185315) (lf 116553870164020) (lf 11611185315) (lf 11611185315)) (node (lf 114912455614601) (lf 138000521756720) (lf 114912455614601) (lf 114912455614601)) (node (lf 958549) (lf 792721505279934484) (lf 958549) (lf 958549))) (node (node (lf 352267) (lf 864776894657396764) (lf 352267) (lf 352267)) (node (lf 8707709976289488437388) (lf 8265060179407863906358) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123709085556937) (lf 1130531062570352702) (lf 123709085556937) (lf 123709085556937)) (node (lf 3326221) (lf 891795195497594902) (lf 3326221) (lf 3326221))) (node (node (lf 10403094675) (lf 9150539909450900865052) (lf 10403094675) (lf 10403094675)) (node (lf 136352328261814) (lf 119859653066816) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245066955) (lf 1044923083607834632) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522881) (lf 7305658340891777351716) (lf 3522881) (lf 3522881))) (node (node (lf 88521223348365) (lf 1008922871206674472) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161633475) (lf 137999447818248) (lf 14161633475) (lf 14161633475)) (node (lf 129757943185604) (lf 6124985642184786214924) (lf 129757943185604) (lf 129757943185604)) (node (lf 3383707) (lf 107764488273988) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335435) (lf 109960223064122) (lf 1335435) (lf 1335435)) (node (lf 26940786663461) (lf 981894675969933364) (lf 26940786663461) (lf 26940786663461)) (node (lf 1486237360089219082) (lf 1130525563267301412) (lf 1486237360089219082) (lf 1486237360089219082)) (node (lf 1693419988130267224) (lf 828753600833699860) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 112710479093893) (lf 900805692213329948) (lf 112710479093893) (lf 112710479093893)) (node (lf 106114751783085) (lf 981890277923356730) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728707) (lf 5460866824533992112136) (lf 1728707) (lf 1728707)) (node (lf 3195163) (lf 891813891624452122) (lf 3195163) (lf 3195163))) (node (node (lf 117108525670533) (lf 981879282806915112) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228341815) (lf 9150539933640156676168) (lf 4228341815) (lf 4228341815)) (node (lf 14832804045) (lf 8560036922513145774088) (lf 14832804045) (lf 14832804045)) (node (lf 3260747) (lf 936838888352776228) (lf 3260747) (lf 3260747))) (node (node (lf 4228112407) (lf 1008900880973856812) (lf 4228112407) (lf 4228112407)) (node (lf 14295834821) (lf 137999447851020) (lf 14295834821) (lf 14295834821)) (node (lf 1108013067185733798) (lf 828747003226963980) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 954848892238331932) (lf 891817185730150462) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 11074084997) (lf 918844284206678088) (lf 11074084997) (lf 11074084997)) (node (lf 96218878664867) (lf 126458467663924) (lf 96218878664867) (lf 96218878664867)) (node (lf 12249124497688531386436) (lf 1130512369530224682) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2105533) (lf 101165002588180) (lf 2105533) (lf 2105533))) (node (node (lf 1302667) (lf 9150404801462079504412) (lf 1302667) (lf 1302667)) (node (lf 100067571941522) (lf 981901273039798330) (lf 100067571941522) (lf 100067571941522)) (node (lf 990909030104334484) (lf 7453151213295266594824) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3326247) (lf 101166211137574) (lf 3326247) (lf 3326247))) (node (node (lf 5972877321) (lf 918834384642424872) (lf 5972877321) (lf 5972877321)) (node (lf 106115691421881) (lf 119860458373196) (lf 106115691421881) (lf 106115691421881)) (node (lf 1585320401457315920) (lf 936849886690279432) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3490139) (lf 1044936279760633894) (lf 3490139) (lf 3490139))) (node (node (lf 123708011454623) (lf 8265006130714777223212) (lf 123708011454623) (lf 123708011454623)) (node (lf 15503794375) (lf 1130496974890811412) (lf 15503794375) (lf 15503794375)) (node (lf 1941709) (lf 828755799320117260) (lf 1941709) (lf 1941709)) (node (lf 123154631229480) (lf 936857580050448454) (lf 123154631229480) (lf 123154631229480)))) (node (node (node (lf 1368199) (lf 1117009264881107028) (lf 1368199) (lf 1368199)) (node (lf 97318390292621) (lf 1116992771199549494) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132620) (lf 138001461477438) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 3227907) (lf 855771900197453846) (lf 3227907) (lf 3227907))) (node (node (lf 5436219409) (lf 105563585773596) (lf 5436219409) (lf 5436219409)) (node (lf 135802102669479) (lf 8043681241621995257920) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769429) (lf 720660611901636616) (lf 66526963769429) (lf 66526963769429)) (node (lf 3522869) (lf 104464342777918) (lf 3522869) (lf 3522869))) (node (node (lf 8043492070650799079562) (lf 981890277923356712) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9445602264933595480224) (lf 1035951074228043866) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1153045214430625952) (lf 7674737322161552801800) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3408249) (lf 1044936280431722544) (lf 3408249) (lf 3408249))) (node (node (lf 11208532131) (lf 9150539918246993887276) (lf 11208532131) (lf 11208532131)) (node (lf 57729796874309) (lf 1130517865746268182) (lf 57729796874309) (lf 57729796874309)) (node (lf 974931) (lf 720658413683654676) (lf 974931) (lf 974931)) (lf 11543830572)))) (node (node (node (node (lf 548883) (lf 100064618299446) (lf 548883) (lf 548883)) (node (lf 10846928731713944436742) (lf 475188) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 128106595131529) (lf 138001998151750) (lf 128106595131529) (lf 128106595131529)) (node (lf 8121147447) (lf 891800697082265620) (lf 8121147447) (lf 8121147447))) (node (node (lf 1400971) (lf 1008892084880736284) (lf 1400971) (lf 1400971)) (node (lf 11745452199) (lf 1035944474742259766) (lf 11745452199) (lf 11745452199)) (node (lf 8265082710607389065360) (lf 1130514570432561222) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3260687) (lf 1044917583902081046) (lf 3260687) (lf 3260687))) (node (node (lf 12013723795) (lf 9150566931048665137180) (lf 12013723795) (lf 12013723795)) (node (lf 32439015923739) (lf 15436611648) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956933029675210) (lf 828752500516749320) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162439) (lf 765702102512386084) (lf 3162439) (lf 3162439))) (node (node (lf 121506840682637) (lf 14630469672) (lf 121506840682637) (lf 121506840682637)) (node (lf 46734412161093) (lf 1130500272620437512) (lf 46734412161093) (lf 46734412161093)) (node (lf 129757942939812) (lf 7010429357724455305228) (lf 129757942939812) (lf 129757942939812)) (node (lf 3539327) (lf 108863999901766) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1597603) (lf 119856096297018) (lf 1597603) (lf 1597603)) (node (lf 57727649128487) (lf 1117002666804314164) (lf 57727649128487) (lf 57727649128487)) (node (lf 8043708269824413548682) (lf 1130507971215212582) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1153058410315186360) (lf 7674593213570546450452) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 7526974222789667537028) (lf 1008892084880834588) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318457409680) (lf 1116998268757737530) (lf 97318457409680) (lf 97318457409680)) (node (lf 1744981) (lf 6493884492663606050824) (lf 1744981) (lf 1744981)) (node (lf 3375389) (lf 855768597501820954) (lf 3375389) (lf 3375389))) (node (node (lf 116558232961156) (lf 1116987273641295912) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115691372703) (lf 9150566955237920948296) (lf 106115691372703) (lf 106115691372703)) (node (lf 1826911) (lf 828759097586614280) (lf 1826911) (lf 1826911)) (node (lf 3178833) (lf 7010555472807673069606) (lf 3178833) (lf 3178833))) (node (node (lf 10805829783) (lf 7379517379178834346028) (lf 10805829783) (lf 10805829783)) (node (lf 117111747289221) (lf 1130500272888872972) (lf 117111747289221) (lf 117111747289221)) (node (lf 8121032745) (lf 792721504743063564) (lf 8121032745) (lf 8121032745)) (node (lf 1116978478823964700) (lf 7674737355146901635140) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 13221601413) (lf 126457260073032) (lf 13221601413) (lf 13221601413)) (node (lf 95668988559498) (lf 15033172020) (lf 95668988559498) (lf 95668988559498)) (node (lf 130306155323595) (lf 1130525563669954602) (lf 130306155323595) (lf 130306155323595)) (node (lf 1153058959399813308) (lf 7453367392674450538516) (lf 1153058959399813308) (lf 1153058959399813308))) (node (node (lf 1433735) (lf 954848888547131420) (lf 1433735) (lf 1433735)) (node (lf 1387172460461588500) (lf 1117009263874179130) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14161600663) (lf 8559955857719852957704) (lf 14161600663) (lf 14161600663)) (node (lf 3195179) (lf 93469226500138) (lf 3195179) (lf 3195179))) (node (node (lf 153937533632520) (lf 126456051449896) (lf 153937533632520) (lf 153937533632520)) (node (lf 106115691323553) (lf 9150593979034708475980) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025212113) (lf 7231979435594699227144) (lf 123710025212113) (lf 123710025212113)) (node (lf 3440993) (lf 936839987864404006) (lf 3440993) (lf 3440993))) (node (node (lf 864779649745649808) (lf 7527172396562072010796) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1646665) (lf 137998642118676) (lf 1646665) (lf 1646665)) (node (lf 893009) (lf 792710506137124876) (lf 893009) (lf 893009)) (node (lf 136348502523944) (lf 1044943972181147718) (lf 136348502523944) (lf 136348502523944)))) (node (node (node (lf 40134926016521) (lf 1117012563684425818) (lf 40134926016521) (lf 40134926016521)) (node (lf 103915728511141) (lf 8043645207327418089526) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027448519) (lf 138002669437008) (lf 14027448519) (lf 14027448519)) (node (lf 3350935) (lf 738672808166719510) (lf 3350935) (lf 3350935))) (node (node (lf 14026940557) (lf 8043681221830785957916) (lf 14026940557) (lf 14026940557)) (node (lf 135801968320663) (lf 9150485886046581620800) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120901717) (lf 7674539163777948139528) (lf 8120901717) (lf 8120901717)) (node (lf 3359035) (lf 107762877661252) (lf 3359035) (lf 3359035))) (node (node (lf 1286173) (lf 1116998268757737512) (lf 1286173) (lf 1286173)) (node (lf 4765294659) (lf 136354072559706) (lf 4765294659) (lf 4765294659)) (node (lf 1859747) (lf 7674755336560062316552) (lf 1859747) (lf 1859747)) (node (lf 3506553) (lf 8560145030894435418160) (lf 3506553) (lf 3506553))) (node (node (lf 11476983971) (lf 123156845821996) (lf 11476983971) (lf 11476983971)) (node (lf 57729259970569) (lf 1130494776270176282) (lf 57729259970569) (lf 57729259970569)) (node (lf 2056439) (lf 6493929535256949604372) (lf 2056439) (lf 2056439)) (lf 100064618266676)))) (node (node (node (node (lf 1138821) (lf 981884783653765174) (lf 1138821) (lf 1138821)) (node (lf 100617059360931) (lf 954868679756480564) (lf 100617059360931) (lf 100617059360931)) (node (lf 1044945627757707400) (lf 138003608764510) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16712130743) (lf 1044923084413141012) (lf 16712130743) (lf 16712130743))) (node (node (lf 80999653353768227677749252) (lf 774704901304713244) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450033) (lf 119858981978166) (lf 1450033) (lf 1450033)) (node (lf 1008921229187940496) (lf 1130517869235929162) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3211543) (lf 855771900465889306) (lf 3211543) (lf 3211543))) (node (node (lf 7748434236364146507923) (lf 15436316700) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953559213) (lf 8043699260418551283784) (lf 12953559213) (lf 12953559213)) (node (lf 9224371956382669815962) (lf 8560027915313891016712) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3342663) (lf 7674638258362913259556) (lf 3342663) (lf 3342663))) (node (node (lf 8117414157133615939732) (lf 1117015860944044072) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 117111478853827) (lf 1130512367248523272) (lf 117111478853827) (lf 117111478853827)) (node (lf 135805324288167) (lf 7674512144379207122956) (lf 135805324288167) (lf 135805324288167)) (node (lf 85770967089180) (lf 114361558040656) (lf 85770967089180) (lf 85770967089180)))) (node (node (node (lf 4630585349) (lf 1138746) (lf 4630585349) (lf 4630585349)) (node (lf 57727112224777) (lf 13690830900) (lf 57727112224777) (lf 57727112224777)) (node (lf 981897982089117834) (lf 1130517866820010022) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2056411) (lf 6494019607249497178132) (lf 2056411) (lf 2056411))) (node (node (lf 253969) (lf 819740897981153308) (lf 253969) (lf 253969)) (node (lf 1466419) (lf 1008916274136809530) (lf 1466419) (lf 1466419)) (node (lf 12544308434414017740820) (lf 6051198663690790535176) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3522845) (lf 936833390794637338) (lf 3522845) (lf 3522845))) (node (node (lf 3691241495) (lf 112155286732840) (lf 3691241495) (lf 3691241495)) (node (lf 105565935485086) (lf 15436677192) (lf 105565935485086) (lf 105565935485086)) (node (lf 15101321435) (lf 7674638242969750470664) (lf 15101321435) (lf 15101321435)) (node (lf 3391829) (lf 8560081975002093977638) (lf 3391829) (lf 3391829))) (node (node (lf 12819095707) (lf 864785690750566444) (lf 12819095707) (lf 12819095707)) (node (lf 1630279) (lf 1130514566540247052) (lf 1630279) (lf 1630279)) (node (lf 15638257865) (lf 891800696545394700) (lf 15638257865) (lf 15638257865)) (node (lf 9328558120) (lf 7674755369545411149892) (lf 9328558120) (lf 9328558120)))) (node (node (node (lf 7231862348606289805445) (lf 954875280248963148) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926672416811) (lf 864791188308705334) (lf 59926672416811) (lf 59926672416811)) (node (lf 130306155323589) (lf 1130511270421233712) (lf 130306155323589) (lf 130306155323589)) (node (lf 210014640521278) (lf 7674755343157132083220) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1695919) (lf 10469457948) (lf 1695919) (lf 1695919)) (node (lf 11437512784544503578646) (lf 1117012562409111610) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16577519767) (lf 6272568599774962565128) (lf 16577519767) (lf 16577519767)) (node (lf 3178801) (lf 936845490254381104) (lf 3178801) (lf 3178801))) (node (node (lf 50031738724379) (lf 112155286781992) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115557105825) (lf 1035947775290458196) (lf 106115557105825) (lf 106115557105825)) (node (lf 141302345490593) (lf 8560145008904202862600) (lf 141302345490593) (lf 141302345490593)) (node (lf 3285391) (lf 8560081977201117233194) (lf 3285391) (lf 3285391))) (node (node (lf 1008911880453079184) (lf 8043699245025388494892) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 40136939708425) (lf 1130493676490096662) (lf 40136939708425) (lf 40136939708425)) (node (lf 663601) (lf 936849886958714892) (lf 663601) (lf 663601)) (node (lf 819749699509993516) (lf 999913472794493008) (lf 819749699509993516) (lf 819749699509993516)))) (node (node (node (lf 900799099506311300) (lf 1884299) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130304007577741) (lf 7527172402059630149686) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972615) (lf 891817187676307518) (lf 14966972615) (lf 14966972615)) (node (lf 3514795) (lf 7305703369191469744150) (lf 3514795) (lf 3514795))) (node (node (lf 11879587985) (lf 9150485866255372320796) (lf 11879587985) (lf 11879587985)) (node (lf 9076626847213796245654) (lf 9150503900445091135552) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120901705) (lf 747685508200841224) (lf 8120901705) (lf 8120901705)) (node (lf 3522875) (lf 936859783905542218) (lf 3522875) (lf 3522875))) (node (node (lf 156132597514260) (lf 126457259556904) (lf 156132597514260) (lf 156132597514260)) (node (lf 6644392003) (lf 137999716098084) (lf 6644392003) (lf 6644392003)) (node (lf 15638225093) (lf 8560226073697495678984) (lf 15638225093) (lf 15638225093)) (node (lf 3375485) (lf 909823887658270768) (lf 3375485) (lf 3375485))) (node (node (lf 15235113123) (lf 918834384642424884) (lf 15235113123) (lf 15235113123)) (node (lf 57730333745161) (lf 1130507970409906202) (lf 57730333745161) (lf 57730333745161)) (node (lf 2056419) (lf 675621313871790100) (lf 2056419) (lf 2056419)) (lf 109960223064116))))) (node (node (node (node (node (lf 286725) (lf 119856096297012) (lf 286725) (lf 286725)) (node (lf 29139809902597) (lf 1116992771199516724) (lf 29139809902597) (lf 29139809902597)) (node (lf 128106595147973) (lf 137999716450340) (lf 128106595147973) (lf 128106595147973)) (node (lf 1728691) (lf 738678309751390228) (lf 1728691) (lf 1728691))) (node (node (lf 1138699) (lf 85765396955164) (lf 1138699) (lf 1138699)) (node (lf 8707655931444491223180) (lf 109963377180726) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6510223433) (lf 104461457096766) (lf 6510223433) (lf 6510223433)) (node (lf 3195149) (lf 1044936278686892054) (lf 3195149) (lf 3195149))) (node (node (lf 1812111379) (lf 8265096193911231774748) (lf 1812111379) (lf 1812111379)) (node (lf 136352328261814) (lf 9150539929242110165056) (lf 136352328261814) (lf 136352328261814)) (node (lf 1558297154224275482) (lf 891800696276959240) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3408193) (lf 127554087092312) (lf 3408193) (lf 3408193))) (node (node (lf 88521223397517) (lf 126457528025128) (lf 88521223397517) (lf 88521223397517)) (node (lf 13624729795) (lf 1130484879457419272) (lf 13624729795) (lf 13624729795)) (node (lf 15906709669) (lf 5682263784414951669772) (lf 15906709669) (lf 15906709669)) (node (lf 3506557) (lf 891820490707484740) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1335431) (lf 12214255627) (lf 1335431) (lf 1335431)) (node (lf 1035927981061849222) (lf 1116998268757737524) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12175256454401242972170) (lf 1130512369127571492) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 13872496543863466164312) (lf 7674584206371291693076) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 112710479126669) (lf 819740897712701468) (lf 112710479126669) (lf 112710479126669)) (node (lf 35737416572945) (lf 900825483422728250) (lf 35737416572945) (lf 35737416572945)) (node (lf 14295916739) (lf 1130525566220091472) (lf 14295916739) (lf 14295916739)) (node (lf 3424537) (lf 828753601236353050) (lf 3424537) (lf 3424537))) (node (node (lf 5704687637) (lf 900814488306286632) (lf 5704687637) (lf 5704687637)) (node (lf 4362592315) (lf 8265096218100487585864) (lf 4362592315) (lf 4362592315)) (node (lf 15101305045) (lf 7674593206973476683784) (lf 15101305045) (lf 15101305045)) (node (lf 3162443) (lf 1044936279626416164) (lf 3162443) (lf 3162443))) (node (node (lf 2080595991) (lf 900814488306352172) (lf 2080595991) (lf 2080595991)) (node (lf 117111747322053) (lf 1130531058946473992) (lf 117111747322053) (lf 117111747322053)) (node (lf 1108013067185963174) (lf 6272568601973985820684) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 864776899690758172) (lf 7305793463174249873470) (lf 864776899690758172) (lf 864776899690758172)))) (node (node (node (lf 4630683653) (lf 126456723202112) (lf 4630683653) (lf 4630683653)) (node (lf 1342096881098178570) (lf 14227767348) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 42336231399437) (lf 138001058709546) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056381) (lf 855785094202769428) (lf 2056381) (lf 2056381))) (node (node (lf 1302673) (lf 8264961085922410414108) (lf 1302673) (lf 1302673)) (node (lf 3959873587) (lf 1008918473160097850) (lf 3959873587) (lf 3959873587)) (node (lf 120960574963908) (lf 7010429355525432049672) (lf 120960574963908) (lf 120960574963908)) (node (lf 3227943) (lf 792723705108496420) (lf 3227943) (lf 3227943))) (node (node (lf 819742003734659206) (lf 426024) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 21475369022) (lf 116561923440716) (lf 21475369022) (lf 21475369022)) (node (lf 1008928926708908190) (lf 882806691161735176) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3359067) (lf 936849888703545382) (lf 3359067) (lf 3359067))) (node (node (lf 8191210140627843104918) (lf 7379562415175108132908) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13490512067) (lf 137999447916564) (lf 13490512067) (lf 13490512067)) (node (lf 893005) (lf 738667310608580620) (lf 893005) (lf 893005)) (node (lf 116557561364520) (lf 999906875724726340) (lf 116557561364520) (lf 116557561364520)))) (node (node (node (lf 581639) (lf 1008922873824018516) (lf 581639) (lf 581639)) (node (lf 59926403915789) (lf 1008906378532044854) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898132676) (lf 1130525564072607792) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 3187075) (lf 828747003898052630) (lf 3187075) (lf 3187075))) (node (node (lf 5435957261) (lf 8043645193033766928412) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091735) (lf 16643981370) (lf 105015777091735) (lf 105015777091735)) (node (lf 135254830006422) (lf 7305586267904576503816) (lf 135254830006422) (lf 135254830006422)) (node (lf 3424565) (lf 12349341784) (lf 3424565) (lf 3424565))) (node (node (lf 120407194837147) (lf 475176) (lf 120407194837147) (lf 120407194837147)) (node (lf 7121298999747529801888) (lf 9150593983432754987092) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1153045214564941984) (lf 8191237149027105013768) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3391859) (lf 891813893100847152) (lf 3391859) (lf 3391859))) (node (node (lf 2886000675) (lf 8265096202707324796972) (lf 2886000675) (lf 2886000675)) (node (lf 48933166964745) (lf 1130507970141470742) (lf 48933166964745) (lf 48933166964745)) (node (lf 1657384043480219696) (lf 936825694213242892) (lf 1657384043480219696) (lf 1657384043480219696)) (lf 981879286095626284)))) (node (node (node (node (lf 155659) (lf 1138740) (lf 155659) (lf 155659)) (node (lf 11611185285) (lf 119852807700532) (lf 11611185285) (lf 11611185285)) (node (lf 128106595147913) (lf 16845832352) (lf 128106595147913) (lf 128106595147913)) (node (lf 958517) (lf 101165808386068) (lf 958517) (lf 958517))) (node (node (lf 614411) (lf 900805692213231644) (lf 614411) (lf 614411)) (node (lf 11879702699) (lf 112162400469046) (lf 11879702699) (lf 11879702699)) (node (lf 114912724066449) (lf 1130512371275055172) (lf 114912724066449) (lf 114912724066449)) (node (lf 3162383) (lf 8191246163922941165590) (lf 3162383) (lf 3162383))) (node (node (lf 12013707411) (lf 8265123215508996046876) (lf 12013707411) (lf 12013707411)) (node (lf 16644571321) (lf 9150566950839874437184) (lf 16644571321) (lf 16644571321)) (node (lf 122610245066907) (lf 6125057697579801018376) (lf 122610245066907) (lf 122610245066907)) (node (lf 3547567) (lf 747687704002871332) (lf 3547567) (lf 3547567))) (node (node (lf 103914654638229) (lf 126458064961576) (lf 103914654638229) (lf 103914654638229)) (node (lf 15235375299) (lf 1130493675550572552) (lf 15235375299) (lf 15235375299)) (node (lf 129757943185572) (lf 6272559594774731063308) (lf 129757943185572) (lf 129757943185572)) (node (lf 3408255) (lf 1044942878038360132) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1597579) (lf 112159514787898) (lf 1597579) (lf 1597579)) (node (lf 22542605918217) (lf 1008916274136809524) (lf 22542605918217) (lf 22542605918217)) (node (lf 113813212455107) (lf 1130496976098770982) (lf 113813212455107) (lf 113813212455107)) (node (lf 141303956300009) (lf 7231871355800711905300) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 112711552835717) (lf 918820090991247388) (lf 112711552835717) (lf 112711552835717)) (node (lf 106114751766673) (lf 1008911876090232890) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728659) (lf 720652915320127496) (lf 1728659) (lf 1728659)) (node (lf 3244315) (lf 909828290133966874) (lf 3244315) (lf 3244315))) (node (node (lf 85771907383428) (lf 1008900880973791272) (lf 85771907383428) (lf 85771907383428)) (node (lf 4228341791) (lf 8265123239698251857992) (lf 4228341791) (lf 4228341791)) (node (lf 14832803997) (lf 6494019600652427411464) (lf 14832803997) (lf 14832803997)) (node (lf 3293515) (lf 1044925280483475492) (lf 3293515) (lf 3293515))) (node (node (lf 6375596055) (lf 11543150636) (lf 6375596055) (lf 6375596055)) (node (lf 117111478853765) (lf 1130493675819008012) (lf 117111478853765) (lf 117111478853765)) (node (lf 1108012517094375590) (lf 693631314334793740) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 1008892087766876188) (lf 936853182003937342) (lf 1008892087766876188) (lf 1008892087766876188)))) (node (node (node (lf 13221568645) (lf 954873081225707592) (lf 13221568645) (lf 13221568645)) (node (lf 783720904639398026) (lf 14630469684) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12249124497688531337228) (lf 1130514568553513002) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1941725) (lf 999900282278887444) (lf 1941725) (lf 1941725))) (node (node (lf 1433739) (lf 864776894657544220) (lf 1433739) (lf 1433739)) (node (lf 1387172460461703204) (lf 1008922871206674490) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 120960574849172) (lf 7674512142180183867400) (lf 120960574849172) (lf 120960574849172)) (node (lf 3408169) (lf 855775199403425830) (lf 3408169) (lf 3408169))) (node (node (lf 5972860937) (lf 954863182198259752) (lf 5972860937) (lf 5972860937)) (node (lf 106115691421873) (lf 9150566957436944203852) (lf 106115691421873) (lf 106115691421873)) (node (lf 193520556818520) (lf 101164197281800) (lf 193520556818520) (lf 193520556818520)) (node (lf 3277151) (lf 8560145025396877279270) (lf 3277151) (lf 3277151))) (node (node (lf 106113677893777) (lf 1035933478954729516) (lf 106113677893777) (lf 106113677893777)) (node (lf 15503777987) (lf 1130500273425743892) (lf 15503777987) (lf 15503777987)) (node (lf 1941677) (lf 765688908372852748) (lf 1941677) (lf 1941677)) (node (lf 15436177448) (lf 8191291226307494019142) (lf 15436177448) (lf 15436177448)))) (node (node (node (lf 1630343) (lf 1008926172627337306) (lf 1630343) (lf 1630343)) (node (lf 103915460059301) (lf 7379562420672666271798) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707854107422429315212) (lf 138001998348358) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3252619) (lf 87970997272598) (lf 3252619) (lf 3252619))) (node (node (lf 9731940489) (lf 9150449837458353291292) (lf 9731940489) (lf 9731940489)) (node (lf 105015642841239) (lf 8265042170506912530496) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510288981) (lf 828747002958528520) (lf 6510288981) (lf 6510288981)) (node (lf 3359031) (lf 999903581619077182) (lf 3359031) (lf 3359031))) (node (node (lf 981871590655615114) (lf 1008911876090232872) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 9445602264933327044768) (lf 123159932829786) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1859683) (lf 891787498916200456) (lf 1859683) (lf 1859683)) (node (lf 3424633) (lf 7453340386469849055280) (lf 3424633) (lf 3424633))) (node (node (lf 11476967587) (lf 8265123224305089069100) (lf 11476967587) (lf 11476967587)) (node (lf 44535120437257) (lf 1130525562327777302) (lf 44535120437257) (lf 44535120437257)) (node (lf 974899) (lf 6051207677487115059220) (lf 974899) (lf 974899)) (lf 11543085067)))) (node (node (node (node (lf 548899) (lf 100064886734902) (lf 548899) (lf 548899)) (node (lf 1324080283297005574) (lf 136347495383092) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 128107132035209) (lf 138002266587210) (lf 128107132035209) (lf 128107132035209)) (node (lf 974903) (lf 909815095591780372) (lf 974903) (lf 974903))) (node (node (lf 1663115) (lf 126454306504732) (lf 1663115) (lf 1663115)) (node (lf 12819226795) (lf 116560447045686) (lf 12819226795) (lf 12819226795)) (node (lf 941365585509941392) (lf 1130517868967493702) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3293455) (lf 738678310154043418) (lf 3293455) (lf 3293455))) (node (node (lf 14161207443) (lf 1035951070067294236) (lf 14161207443) (lf 14161207443)) (node (lf 1414164371814629418) (lf 1117019164310962240) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9224371956933029675162) (lf 7305649318299359805448) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211591) (lf 8560054952304818077732) (lf 3211591) (lf 3211591))) (node (node (lf 103914386137229) (lf 1117012562409111592) (lf 103914386137229) (lf 103914386137229)) (node (lf 97926090784102505085681668) (lf 138001058430984) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108608643271) (lf 7231790286609372577804) (lf 128108608643271) (lf 128108608643271)) (node (lf 85771235426332) (lf 999907981276201030) (lf 85771235426332) (lf 85771235426332)))) (node (node (node (lf 7158066364012550996100) (lf 123154631229498) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 981896874993221684) (lf 57727112241161) (lf 57727112241161)) (node (lf 927853687049044106) (lf 1130511269750145062) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 140754200477880) (lf 747678907909849108) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 7527046280383705464964) (lf 126454306603036) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 864788446912544912) (lf 918844280247222330) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48933972254741) (lf 630578720528236552) (lf 48933972254741) (lf 48933972254741)) (node (lf 3391773) (lf 7674728324857902694426) (lf 3391773) (lf 3391773))) (node (node (lf 954848892909928580) (lf 100059182432296) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 864796144030826654) (lf 1035951073020084296) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510338139) (lf 7010555456314998652936) (lf 6510338139) (lf 6510338139)) (node (lf 3211601) (lf 7305703377987562766374) (lf 3211601) (lf 3211601))) (node (node (lf 12819112095) (lf 8043600165833586163756) (lf 12819112095) (lf 12819112095)) (node (lf 13758931077) (lf 138001058463756) (lf 13758931077) (lf 13758931077)) (node (lf 7047028777) (lf 101165808320524) (lf 7047028777) (lf 7047028777)) (node (lf 94567060045864) (lf 891820484265033796) (lf 94567060045864) (lf 94567060045864)))) (node (node (node (lf 11074183301) (lf 13422878792) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 1117015860944044084) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 101166881873968) (lf 114912724082829) (lf 114912724082829)) (node (lf 974943) (lf 7674728321559367811092) (lf 974943) (lf 974943))) (node (node (lf 1695879) (lf 981870486714007580) (lf 1695879) (lf 1695879)) (node (lf 1499191) (lf 1008926169741606970) (lf 1499191) (lf 1499191)) (node (lf 16577716423) (lf 720658412878348296) (lf 16577716423) (lf 16577716423)) (node (lf 3244331) (lf 855780696961564720) (lf 3244331) (lf 3244331))) (node (node (lf 1269787) (lf 12214255656) (lf 1269787) (lf 1269787)) (node (lf 141300197744817) (lf 15436709964) (lf 141300197744817) (lf 141300197744817)) (node (lf 123710025212065) (lf 7305766411889671651336) (lf 123710025212065) (lf 123710025212065)) (node (lf 3490145) (lf 1044926379995103270) (lf 3490145) (lf 3490145))) (node (node (lf 1008894837821505680) (lf 7822320301741961707564) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 44535120453701) (lf 1130525562193559572) (lf 44535120453701) (lf 44535120453701)) (node (lf 892977) (lf 8560081960708442816524) (lf 892977) (lf 892977)) (node (lf 136348770959400) (lf 936859779073704010) (lf 136348770959400) (lf 136348770959400)))) (node (node (node (lf 4899282953) (lf 126458870685792) (lf 4899282953) (lf 4899282953)) (node (lf 97318390243469) (lf 8265006136212335362102) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966989007) (lf 138003608961118) (lf 14966989007) (lf 14966989007)) (node (lf 3416479) (lf 828753600967917590) (lf 3416479) (lf 3416479))) (node (node (lf 10805715081) (lf 8265042150715703230492) (lf 10805715081) (lf 10805715081)) (node (lf 7010591510958326464662) (lf 7822338327135587500096) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769417) (lf 693629115311538184) (lf 66526963769417) (lf 66526963769417)) (node (lf 3391803) (lf 936857584882286662) (lf 3391803) (lf 3391803))) (node (node (lf 15944730714125) (lf 918844280247222312) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033730115) (lf 136354475212896) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 8560199052099731406856) (lf 15504007363) (lf 15504007363)) (node (lf 3539321) (lf 7305793455477668479024) (lf 3539321) (lf 3539321))) (node (node (lf 12013854883) (lf 9150593961442522431532) (lf 12013854883) (lf 12013854883)) (node (lf 57730333810761) (lf 1130496975293464602) (lf 57730333810761) (lf 57730333810761)) (node (lf 2023651) (lf 828744804740546580) (lf 2023651) (lf 2023651)) (lf 100064886702132)))) (node (node (node (node (lf 1204357) (lf 1008906381149601846) (lf 1204357) (lf 1204357)) (node (lf 127005875298467) (lf 981890277923356724) (lf 127005875298467) (lf 127005875298467)) (node (lf 1044949476249747592) (lf 1130496975964553252) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 2023655) (lf 6125057704176870785044) (lf 2023655) (lf 2023655))) (node (node (lf 81000833945388945089052676) (lf 7527046286976412385308) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 35737416605737) (lf 9150566945342316298294) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728595) (lf 138002265997386) (lf 1728595) (lf 1728595)) (node (lf 3227927) (lf 882793498230161434) (lf 3227927) (lf 3227927))) (node (node (lf 1220629) (lf 136349911810076) (lf 1220629) (lf 1220629)) (node (lf 12953559197) (lf 1035940077903642696) (lf 12953559197) (lf 12953559197)) (node (lf 15101305051) (lf 6494001586253917896712) (lf 15101305051) (lf 15101305051)) (node (lf 3408201) (lf 792723700276658212) (lf 3408201) (lf 3408201))) (node (node (lf 8117414157133615939724) (lf 1884200) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 13490495683) (lf 1130514566271811592) (lf 13490495683) (lf 13490495683)) (node (lf 128108608413863) (lf 666609716570521612) (lf 128108608413863) (lf 128108608413863)) (node (lf 85771235524636) (lf 999913478834339920) (lf 85771235524636) (lf 85771235524636)))) (node (node (node (lf 1409392645) (lf 136348502523962) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128457) (lf 1117004865827602484) (lf 57727649128457) (lf 57727649128457)) (node (lf 1679437) (lf 137999850078246) (lf 1679437) (lf 1679437)) (node (lf 25502318700) (lf 828759098391920660) (lf 25502318700) (lf 25502318700))) (node (node (lf 253963) (lf 7084369465202851627036) (lf 253963) (lf 253963)) (node (lf 3691421747) (lf 13422362682) (lf 3691421747) (lf 3691421747)) (node (lf 12544308436063486509076) (lf 6124985639985762959368) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3195173) (lf 8560226083593100328986) (lf 3195173) (lf 3195173))) (node (node (lf 10256632915856606773254) (lf 116553870114856) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 864796144030826654) (lf 136352864600136) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101321423) (lf 792708307113869320) (lf 15101321423) (lf 15101321423)) (node (lf 3424597) (lf 855785095410728998) (lf 3424597) (lf 3424597))) (node (node (lf 14966579355) (lf 918828887084318764) (lf 14966579355) (lf 14966579355)) (node (lf 1468213065706651654) (lf 1130517865075179532) (lf 1468213065706651654) (lf 1468213065706651654)) (node (lf 136904835915977) (lf 936836692819181580) (lf 136904835915977) (lf 136904835915977)) (node (lf 9328607272) (lf 8560199085085080240196) (lf 9328607272) (lf 9328607272)))) (node (node (node (lf 1105927) (lf 954875280517398604) (lf 1105927) (lf 1105927)) (node (lf 24741897609229) (lf 900819985864540214) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724033677) (lf 1130512369932877872) (lf 114912724033677) (lf 114912724033677)) (node (lf 17249018081) (lf 909808494495481876) (lf 17249018081) (lf 17249018081))) (node (node (lf 7600842271574581133446) (lf 1116978477548388380) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015777091763) (lf 126458870366266) (lf 105015777091763) (lf 105015777091763)) (node (lf 135254830104774) (lf 6493929528659879837704) (lf 135254830104774) (lf 135254830104774)) (node (lf 3211569) (lf 96767761383472) (lf 3211569) (lf 3211569))) (node (node (lf 50031738740763) (lf 116553870164008) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115288670369) (lf 119860995244116) (lf 106115288670369) (lf 106115288670369)) (node (lf 123709890896033) (lf 7305793433487435923464) (lf 123709890896033) (lf 123709890896033)) (node (lf 3457393) (lf 101166478983210) (lf 3457393) (lf 3457393))) (node (node (lf 1008911880453062800) (lf 8265060173910305767468) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 48933703852103) (lf 1130494776001740822) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315726417) (lf 101164465717260) (lf 7315726417) (lf 7315726417)) (node (lf 900814492534374444) (lf 1044949469739286608) (lf 900814492534374444) (lf 900814492534374444)))) (node (node (node (lf 900799099506311300) (lf 136354877988984) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 103915460010125) (lf 7822320307239519846454) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712209) (lf 1130512370872401982) (lf 1712209) (lf 1712209)) (node (lf 3383707) (lf 792716003695263766) (lf 3383707) (lf 3383707))) (node (node (lf 14027071633) (lf 7822338307344378200092) (lf 14027071633) (lf 14027071633)) (node (lf 9076653869361651826838) (lf 8043735284817523802176) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 792721504474628104) (lf 1794139) (lf 1794139)) (node (lf 3277119) (lf 114359947427920) (lf 3277119) (lf 3277119))) (node (node (lf 156132597514252) (lf 13422362664) (lf 156132597514252) (lf 156132597514252)) (node (lf 13356277955) (lf 138000521404464) (lf 13356277955) (lf 13356277955)) (node (lf 15638225061) (lf 999873890375893000) (lf 15638225061) (lf 15638225061)) (node (lf 3391869) (lf 936845485422542896) (lf 3391869) (lf 3391869))) (node (node (lf 8338730055520019054755) (lf 954863182198259764) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99135754527527676485877828) (lf 1130517866014703642) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 2056403) (lf 720660612706942996) (lf 2056403) (lf 2056403)) (lf 109960491499572))))) (node (node (node (node (node (lf 548869) (lf 123154362794036) (lf 548869) (lf 548869)) (node (lf 88253503491431971867082756) (lf 105557411708980) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 110514274869385) (lf 137999850668070) (lf 110514274869385) (lf 110514274869385)) (node (lf 1126035161941164210) (lf 747685509006147604) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 106507) (lf 819740897712603164) (lf 106507) (lf 106507)) (node (lf 8707709976289488486540) (lf 7822338321638029361206) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12396644407632368042000) (lf 138001460691006) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 3244301) (lf 855766398478565398) (lf 3244301) (lf 3244301))) (node (node (lf 1812127763) (lf 1035944472997429276) (lf 1812127763) (lf 1812127763)) (node (lf 136352328261814) (lf 8265123235300205346880) (lf 136352328261814) (lf 136352328261814)) (node (lf 1558295504352788506) (lf 936836692550746120) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3440961) (lf 6494001601647080685604) (lf 3440961) (lf 3440961))) (node (node (lf 103914654638235) (lf 13690830888) (lf 103914654638235) (lf 103914654638235)) (node (lf 14161600707) (lf 1130485978969063432) (lf 14161600707) (lf 14161600707)) (node (lf 15637979301) (lf 720657313635139596) (lf 15637979301) (lf 15637979301)) (node (lf 3539325) (lf 909834889216999492) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1597575) (lf 12214951990) (lf 1597575) (lf 1597575)) (node (lf 1035927981531652230) (lf 918844280247222324) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1486229663507824650) (lf 1130514568150859812) (lf 1486229663507824650) (lf 1486229663507824650)) (node (lf 1693419988264583272) (lf 8191093040436098662420) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 112711552868493) (lf 85765799706652) (lf 112711552868493) (lf 112711552868493)) (node (lf 4362477609) (lf 918839882200645690) (lf 4362477609) (lf 4362477609)) (node (lf 14295916691) (lf 138004279394392) (lf 14295916691) (lf 14295916691)) (node (lf 3490073) (lf 828755800259641370) (lf 3490073) (lf 3490073))) (node (node (lf 46732801187861) (lf 918828887084204072) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362592311) (lf 1035944475950219336) (lf 4362592311) (lf 4362592311)) (node (lf 15101305037) (lf 747672310840082440) (lf 15101305037) (lf 15101305037)) (node (lf 3195211) (lf 7674737337554715590692) (lf 3195211) (lf 3195211))) (node (node (lf 4228112411) (lf 954857684640104492) (lf 4228112411) (lf 4228112411)) (node (lf 13758963909) (lf 1130484879725854732) (lf 13758963909) (lf 13758963909)) (node (lf 1044962122311188646) (lf 6493929530858903093260) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 900805696441352220) (lf 882809986475393086) (lf 900805696441352220) (lf 900805696441352220)))) (node (node (node (lf 9463472261) (lf 126456723234880) (lf 9463472261) (lf 9463472261)) (node (lf 1342104577746755594) (lf 1117009263874179124) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 44535388872717) (lf 1130507971483648042) (lf 44535388872717) (lf 44535388872717)) (node (lf 2105581) (lf 909828289731313684) (lf 2105581) (lf 2105581))) (node (node (lf 1433745) (lf 1035927980322766876) (lf 1433745) (lf 1433745)) (node (lf 12282388643) (lf 13690830906) (lf 12282388643) (lf 12282388643)) (node (lf 120960574963860) (lf 7231790284410349322248) (lf 120960574963860) (lf 120960574963860)) (node (lf 3260711) (lf 90170691616804) (lf 3260711) (lf 3260711))) (node (node (lf 1543675913) (lf 100059450884136) (lf 1543675913) (lf 1543675913)) (node (lf 175926223028272) (lf 9150539935839179931724) (lf 175926223028272) (lf 175926223028272)) (node (lf 1843297) (lf 891813890416492552) (lf 1843297) (lf 1843297)) (node (lf 3391835) (lf 101166210547750) (lf 3391835) (lf 3391835))) (node (node (lf 106113677910173) (lf 7822284272944942678060) (lf 106113677910173) (lf 106113677910173)) (node (lf 13893181639) (lf 1130493676355878932) (lf 13893181639) (lf 13893181639)) (node (lf 892973) (lf 8560027917512914272268) (lf 892973) (lf 892973)) (node (lf 119856096297000) (lf 1044942872669519940) (lf 119856096297000) (lf 119856096297000)))) (node (node (node (lf 1122439) (lf 1008922874092453972) (lf 1122439) (lf 1122439)) (node (lf 97318390292645) (lf 126456051482678) (lf 97318390292645) (lf 97318390292645)) (node (lf 8117504253868195217548) (lf 1130531061630828592) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 3195139) (lf 693636811892932630) (lf 3195139) (lf 3195139))) (node (node (lf 3288473609) (lf 8265006121918684200988) (lf 3288473609) (lf 3288473609)) (node (lf 135802505339063) (lf 7527172407557188288576) (lf 135802505339063) (lf 135802505339063)) (node (lf 1108007568218308758) (lf 7674521149379438624776) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3473717) (lf 127555698163816) (lf 3473717) (lf 3473717))) (node (node (lf 120407060603027) (lf 136347495383080) (lf 120407060603027) (lf 120407060603027)) (node (lf 9445602264933595545776) (lf 15436775508) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9445746397716005126304) (lf 8560172030501967134728) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3252619) (lf 936849889374634032) (lf 3252619) (lf 3252619))) (node (node (lf 3422904355) (lf 1035944474071171116) (lf 3422904355) (lf 3422904355)) (node (lf 57729259986953) (lf 1130512368188047382) (lf 57729259986953) (lf 57729259986953)) (node (lf 974965) (lf 1044912086343942156) (lf 974965) (lf 974965)) (lf 1008900883859898412)))) (node (node (node (node (lf 286731) (lf 136348502523956) (lf 286731) (lf 286731)) (node (lf 94569074278532) (lf 123151745237044) (lf 94569074278532) (lf 94569074278532)) (node (lf 128107132035269) (lf 138001461280830) (lf 128107132035269) (lf 128107132035269)) (node (lf 2023543) (lf 855771900063236116) (lf 2023543) (lf 2023543))) (node (node (lf 1155211) (lf 918820090991149084) (lf 1155211) (lf 1155211)) (node (lf 11879702695) (lf 8043735279319965663286) (lf 11879702695) (lf 11879702695)) (node (lf 123709085556881) (lf 138001863344196) (lf 123709085556881) (lf 123709085556881)) (node (lf 3211535) (lf 936831191771381782) (lf 3211535) (lf 3211535))) (node (node (lf 14161191059) (lf 1035947771532361756) (lf 14161191059) (lf 14161191059)) (node (lf 34638576115755) (lf 123158187999296) (lf 34638576115755) (lf 34638576115755)) (node (lf 122610245001371) (lf 6272631650169745866760) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195205) (lf 8560036937906308562980) (lf 3195205) (lf 3195205))) (node (node (lf 121506840682645) (lf 14227767336) (lf 121506840682645) (lf 121506840682645)) (node (lf 8338874188302428700867) (lf 1130494775062216712) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 127558517031076) (lf 6493920523659648335884) (lf 127558517031076) (lf 127558517031076)) (node (lf 3441023) (lf 909835988728627270) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1335443) (lf 116557292929082) (lf 1335443) (lf 1335443)) (node (lf 57727112241189) (lf 126457259556916) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410416455883) (lf 1130500274633703462) (lf 120410416455883) (lf 120410416455883)) (node (lf 141303956185273) (lf 7305658332095684329492) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 112711552966797) (lf 954848888547082268) (lf 112711552966797) (lf 112711552966797)) (node (lf 864788446912544912) (lf 126456722620474) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698569923) (lf 6051162634893771505672) (lf 14698569923) (lf 14698569923)) (node (lf 3277083) (lf 936849887898239002) (lf 3277083) (lf 3277083))) (node (node (lf 954848892909928580) (lf 126455380279336) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11732417495893935570974) (lf 1035947774485151816) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 14832738461) (lf 828755799051681800) (lf 14832738461) (lf 14832738461)) (node (lf 3391821) (lf 828755801064947750) (lf 3391821) (lf 3391821))) (node (node (lf 6375858207) (lf 819749694074175532) (lf 6375858207) (lf 6375858207)) (node (lf 13490495621) (lf 1130494775330652172) (lf 13490495621) (lf 13490495621)) (node (lf 1908841) (lf 738678309214519308) (lf 1908841) (lf 1908841)) (node (lf 10470121500) (lf 8560226103384309628990) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 10000375941) (lf 1008916276754251848) (lf 10000375941) (lf 10000375941)) (node (lf 95669055742090) (lf 1117012562409111604) (lf 95669055742090) (lf 95669055742090)) (node (lf 114912724082885) (lf 1130517867088445482) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941693) (lf 1044936278552674324) (lf 1941693) (lf 1941693))) (node (node (lf 1695883) (lf 900805692213379100) (lf 1695883) (lf 1695883)) (node (lf 1387172460461703188) (lf 126458064961594) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14967005383) (lf 666607517547266056) (lf 14967005383) (lf 14967005383)) (node (lf 3457321) (lf 91270203244582) (lf 3457321) (lf 3457321))) (node (node (lf 153933104447496) (lf 981884780365135912) (lf 153933104447496) (lf 153933104447496)) (node (lf 106115691389105) (lf 1035951073288519756) (lf 106115691389105) (lf 106115691389105)) (node (lf 193520556818512) (lf 999900281473581064) (lf 193520556818512) (lf 193520556818512)) (node (lf 3318163) (lf 7674737338654227218470) (lf 3318163) (lf 3318163))) (node (node (lf 123705863938193) (lf 105564659515436) (lf 123705863938193) (lf 123705863938193)) (node (lf 15503843527) (lf 138001058529300) (lf 15503843527) (lf 15503843527)) (node (lf 15906480301) (lf 8560054939110678544396) (lf 15906480301) (lf 15906480301)) (node (lf 1105960) (lf 8560226107782356140102) (lf 1105960) (lf 1105960)))) (node (node (node (lf 1122313) (lf 126458468032602) (lf 1122313) (lf 1122313)) (node (lf 95119232770189) (lf 7527136373262611120182) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898083468) (lf 138002266783818) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 3293443) (lf 6272631657866327261206) (lf 3293443) (lf 3293443))) (node (node (lf 10805715085) (lf 7527172387765978988572) (lf 10805715085) (lf 10805715085)) (node (lf 100617327796375) (lf 1035937878343483456) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426865737) (lf 7231817306008113594376) (lf 66526426865737) (lf 66526426865737)) (node (lf 3408183) (lf 1044939577892864062) (lf 3408183) (lf 3408183))) (node (node (lf 981870491076804746) (lf 126456722620456) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 9445602263833815416992) (lf 9150593986731289870426) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1892579) (lf 8191246156226359771144) (lf 1892579) (lf 1892579)) (node (lf 3449251) (lf 855780692129726512) (lf 3449251) (lf 3449251))) (node (node (lf 12013838499) (lf 119858310889516) (lf 12013838499) (lf 12013838499)) (node (lf 57730333745221) (lf 137999447965722) (lf 57730333745221) (lf 57730333745221)) (node (lf 679987) (lf 6124994653782087483412) (lf 679987) (lf 679987)) (lf 11543863340)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900819990092513334) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1324087979945549830) (lf 900825483422728244) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 1044949476249747652) (lf 138002669240400) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16712130791) (lf 936836693356052500) (lf 16712130791) (lf 16712130791))) (node (node (lf 1155085) (lf 10469310492) (lf 1155085) (lf 1155085)) (node (lf 12819226791) (lf 8265123229802647207990) (lf 12819226791) (lf 12819226791)) (node (lf 1008921229322190992) (lf 138001997561926) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3326223) (lf 747685509408800794) (lf 3326223) (lf 3326223))) (node (node (lf 12013756563) (lf 123155772080156) (lf 12013756563) (lf 12013756563)) (node (lf 1414164371814629402) (lf 136352327729216) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9224371956933029609626) (lf 7674584199774221926408) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227975) (lf 828759099465662500) (lf 3227975) (lf 3227975))) (node (node (lf 6936696433977169445004) (lf 126458870366248) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11953868501719538221060) (lf 1130507969201946632) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 128108608643239) (lf 7305577262904345001996) (lf 128108608643239) (lf 128108608643239)) (node (lf 774704906874748956) (lf 1044943977549987910) (lf 774704906874748956) (lf 774704906874748956)))) (node (node (node (lf 872488965) (lf 475143) (lf 872488965) (lf 872488965)) (node (lf 26940786647049) (lf 1008918473160097844) (lf 26940786647049) (lf 26940786647049)) (node (lf 981897982156300426) (lf 1130512369261789222) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 136905708339384) (lf 8191102047635353419796) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 7527046286980976582794) (lf 10469408796) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 105564995960976) (lf 954873077803057210) (lf 105564995960976) (lf 105564995960976)) (node (lf 12544308436063486623812) (lf 5534689829625983565832) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3440925) (lf 8560172040397571784730) (lf 3440925) (lf 3440925))) (node (node (lf 116558702747780) (lf 3892740136) (lf 116558702747780) (lf 116558702747780)) (node (lf 105565935550638) (lf 123158724870216) (lf 105565935550638) (lf 105565935550638)) (node (lf 6376087583) (lf 7231916385199915925512) (lf 6376087583) (lf 6376087583)) (node (lf 3244369) (lf 792724799788285990) (lf 3244369) (lf 3244369))) (node (node (lf 14966595743) (lf 8264961094718503436332) (lf 14966595743) (lf 14966595743)) (node (lf 14295801989) (lf 1130507969470382092) (lf 14295801989) (lf 14295801989)) (node (lf 66527500509225) (lf 855771899526365196) (lf 66527500509225) (lf 66527500509225)) (node (lf 94567328481320) (lf 8191246189211708604484) (lf 94567328481320) (lf 94567328481320)))) (node (node (node (lf 13221666949) (lf 1117002667811340360) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131685) (lf 1884212) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713566560397) (lf 138001058758704) (lf 112713566560397) (lf 112713566560397)) (node (lf 974911) (lf 882786896731209748) (lf 974911) (lf 974911))) (node (node (lf 1433759) (lf 1008892084880883740) (lf 1433759) (lf 1433759)) (node (lf 34638307581975) (lf 126458467663930) (lf 34638307581975) (lf 34638307581975)) (node (lf 14966907031) (lf 6051207670890045292552) (lf 14966907031) (lf 14966907031)) (node (lf 3260715) (lf 882802294725836848) (lf 3260715) (lf 3260715))) (node (node (lf 32437673631771) (lf 105557411708968) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115557171377) (lf 136353133035596) (lf 106115557171377) (lf 106115557171377)) (node (lf 141302345490641) (lf 7674701293364533772296) (lf 141302345490641) (lf 141302345490641)) (node (lf 3514795) (lf 828759099868315690) (lf 3514795) (lf 3514795))) (node (node (lf 1008911880453079196) (lf 1035937877001306156) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 48933166964805) (lf 1130488178931875862) (lf 48933166964805) (lf 48933166964805)) (node (lf 860241) (lf 882806691430170636) (lf 860241) (lf 860241)) (node (lf 94567060111404) (lf 8560226109981379395658) (lf 94567060111404) (lf 94567060111404)))) (node (node (node (lf 79791760605864921497911300) (lf 15033524320) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130304007577765) (lf 105565330604086) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893198023) (lf 138004280049768) (lf 13893198023) (lf 13893198023)) (node (lf 3449251) (lf 747680007421476886) (lf 3449251) (lf 3449251))) (node (node (lf 11879456905) (lf 1035937875927564316) (lf 11879456905) (lf 11879456905)) (node (lf 9076653869361651925158) (lf 8265060184905422045248) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288969) (lf 8559982879317617229832) (lf 6510288969) (lf 6510288969)) (node (lf 3440955) (lf 108862389289030) (lf 3440955) (lf 3440955))) (node (node (lf 1279038238836817932) (lf 954873077803057192) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 5033746499) (lf 16644882552) (lf 5033746499) (lf 5033746499)) (node (lf 15504007331) (lf 936823495189987336) (lf 15504007331) (lf 15504007331)) (node (lf 3187075) (lf 882802289893998640) (lf 3187075) (lf 3187075))) (node (node (lf 15235080355) (lf 136350985551916) (lf 15235080355) (lf 15235080355)) (node (lf 48933703852041) (lf 1130500273828397082) (lf 48933703852041) (lf 48933703852041)) (node (lf 2023635) (lf 7010438369321756573716) (lf 2023635) (lf 2023635)) (lf 9060171828)))) (node (node (node (node (lf 1335429) (lf 1008906381418037302) (lf 1335429) (lf 1335429)) (node (lf 127005875364007) (lf 1008911876090232884) (lf 127005875364007) (lf 127005875364007)) (node (lf 1044949476249731208) (lf 1130500274499485732) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16577781943) (lf 6272631656766815633428) (lf 16577781943) (lf 16577781943))) (node (node (lf 81000834017446539126980612) (lf 7822194192156302082076) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055115281) (lf 123157516910646) (lf 26941055115281) (lf 26941055115281)) (node (lf 6107603027) (lf 1130525565817438282) (lf 6107603027) (lf 6107603027)) (node (lf 3277079) (lf 891800697484918810) (lf 3277079) (lf 3277079))) (node (node (lf 29139004465171) (lf 819749693805658152) (lf 29139004465171) (lf 29139004465171)) (node (lf 12684992669) (lf 112163608428616) (lf 12684992669) (lf 12684992669)) (node (lf 14832853205) (lf 828753600028393480) (lf 14832853205) (lf 14832853205)) (node (lf 3424585) (lf 8560081973902582349860) (lf 3424585) (lf 3424585))) (node (node (lf 8117414155484147122316) (lf 16643981352) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 117111747289283) (lf 1130517864806744072) (lf 117111747289283) (lf 117111747289283)) (node (lf 127008828350631) (lf 8191020978444014092300) (lf 127008828350631) (lf 127008828350631)) (node (lf 819740903416971292) (lf 1044949475108126800) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 2483134469) (lf 136348770959418) (lf 2483134469) (lf 2483134469)) (node (lf 10920940892388331913224) (lf 981901273039798324) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 44535388921925) (lf 1130525563401519142) (lf 44535388921925) (lf 44535388921925)) (node (lf 2105595) (lf 7674638249566820237332) (lf 2105595) (lf 2105595))) (node (node (lf 1215988393138274310) (lf 7527091322972686172188) (lf 1215988393138274310) (lf 1215988393138274310)) (node (lf 3959857203) (lf 1117002666804314170) (lf 3959857203) (lf 3959857203)) (node (lf 121510330785989) (lf 6272559592575707807752) (lf 121510330785989) (lf 121510330785989)) (node (lf 3227941) (lf 999883785980543002) (lf 3227941) (lf 3227941))) (node (node (lf 10671546515) (lf 119852807651368) (lf 10671546515) (lf 10671546515)) (node (lf 105015575691422) (lf 8043735291414593568844) (lf 105015575691422) (lf 105015575691422)) (node (lf 15101321375) (lf 8191147077034557440008) (lf 15101321375) (lf 15101321375)) (node (lf 3473749) (lf 882806693175001126) (lf 3473749) (lf 3473749))) (node (node (lf 12819095703) (lf 981879282807029804) (lf 12819095703) (lf 12819095703)) (node (lf 1468213065706651654) (lf 1130525561656688652) (lf 1468213065706651654) (lf 1468213065706651654)) (node (lf 16712016073) (lf 87970326183948) (lf 16712016073) (lf 16712016073)) (node (lf 105562176487464) (lf 936856480538820676) (lf 105562176487464) (lf 105562176487464)))) (node (node (node (lf 73735) (lf 13691347020) (lf 73735) (lf 73735)) (node (lf 59926403964965) (lf 918834384642457654) (lf 59926403964965) (lf 59926403964965)) (node (lf 130306155323533) (lf 1130514568956166192) (lf 130306155323533) (lf 130306155323533)) (node (lf 17249018049) (lf 936830092259754004) (lf 17249018049) (lf 17249018049))) (node (node (lf 1187857) (lf 7379562406379015110684) (lf 1187857) (lf 1187857)) (node (lf 101717107957927) (lf 15033172026) (lf 101717107957927) (lf 101717107957927)) (node (lf 122059885166742) (lf 828744803935240200) (lf 122059885166742) (lf 122059885166742)) (node (lf 3309873) (lf 1044931881311469616) (lf 3309873) (lf 3309873))) (node (node (lf 85231410240267290920763402) (lf 119852807700520) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 141300197695665) (lf 9150566961834990714964) (lf 141300197695665) (lf 141300197695665)) (node (lf 141302345375905) (lf 7453367386077380771848) (lf 141302345375905) (lf 141302345375905)) (node (lf 3482023) (lf 1044936280029069354) (lf 3482023) (lf 3482023))) (node (node (lf 1335331) (lf 112161729380396) (lf 1335331) (lf 1335331)) (node (lf 57729796874311) (lf 1130496975025029142) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315726385) (lf 1044936278015803404) (lf 7315726385) (lf 7315726385)) (node (lf 900814492802809900) (lf 8560289163674697580624) (lf 900814492802809900) (lf 900814492802809900)))) (node (node (node (lf 109960357789828) (lf 136354878021752) (lf 109960357789828) (lf 109960357789828)) (node (lf 130303739076749) (lf 8043681236124437119030) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750395977) (lf 1130514569895690302) (lf 53331750395977) (lf 53331750395977)) (node (lf 3178761) (lf 855785094336987158) (lf 3178761) (lf 3178761))) (node (node (lf 14027202705) (lf 112160655638556) (lf 14027202705) (lf 14027202705)) (node (lf 9076653868811560468630) (lf 8265096213702441074752) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909840411) (lf 101165808287752) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309887) (lf 999913477223727184) (lf 3309887) (lf 3309887))) (node (node (lf 1279038238836817932) (lf 954875276826345512) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13624713411) (lf 138001460928574) (lf 13624713411) (lf 13624713411)) (node (lf 15906660549) (lf 1044909887320686600) (lf 15906660549) (lf 15906660549)) (node (lf 3416479) (lf 1044931877553242160) (lf 3416479) (lf 3416479))) (node (node (lf 1351717) (lf 981884780365135924) (lf 1351717) (lf 1351717)) (node (lf 99135754527527676485877768) (lf 137999044771866) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 2056371) (lf 6125012668180596998164) (lf 2056371) (lf 2056371)) (lf 112159246352436))))) (node (node (node (node (node (lf 286727) (lf 15436177460) (lf 286727) (lf 286727)) (node (lf 10773096719422698307588) (lf 109955995090996) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 128107132035271) (lf 138000119103530) (lf 128107132035271) (lf 128107132035271)) (node (lf 991349) (lf 765699907515662356) (lf 991349) (lf 991349))) (node (node (lf 221195) (lf 85765799608348) (lf 221195) (lf 221195)) (node (lf 8707709974640019669132) (lf 8043699250522946633782) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085573325) (lf 1130525565012131902) (lf 123709085573325) (lf 123709085573325)) (node (lf 3293453) (lf 7674737329858134196246) (lf 3293453) (lf 3293453))) (node (node (lf 10134659219) (lf 116558702215196) (lf 10134659219) (lf 10134659219)) (node (lf 16644513974) (lf 1035947773948280896) (lf 16644513974) (lf 16644513974)) (node (lf 122610379350219) (lf 87970057748488) (lf 122610379350219) (lf 122610379350219)) (node (lf 3506497) (lf 828753601907441700) (lf 3506497) (lf 3506497))) (node (node (lf 86322065875085) (lf 981901273039798312) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235342531) (lf 1130488177992351752) (lf 15235342531) (lf 15235342531)) (node (lf 15906414757) (lf 6051198665889813790732) (lf 15906414757) (lf 15906414757)) (node (lf 3359103) (lf 936856486981271620) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1204363) (lf 109955995090951) (lf 1204363) (lf 1204363)) (node (lf 8486322024707295297670) (lf 954873077803057204) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1486237360156401674) (lf 1130517866685792292) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1693419988264583256) (lf 6494001592850987663380) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 95118293049477) (lf 864776894657495068) (lf 95118293049477) (lf 95118293049477)) (node (lf 11215908654132547092496) (lf 954868679756480570) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1794259) (lf 1130531064717836382) (lf 1794259) (lf 1794259)) (node (lf 3522841) (lf 7010555466210603302938) (lf 3522841) (lf 3522841))) (node (node (lf 117108525670547) (lf 954857684640038952) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362592287) (lf 116561655005256) (lf 4362592287) (lf 4362592287)) (node (lf 15101304989) (lf 8191102041038283653128) (lf 15101304989) (lf 15101304989)) (node (lf 3244363) (lf 891802892078989348) (lf 3244363) (lf 3244363))) (node (node (lf 6375596059) (lf 981879282806980652) (lf 6375596059) (lf 6375596059)) (node (lf 112713432342661) (lf 1130485979237498892) (lf 112713432342661) (lf 112713432342661)) (node (lf 9076843046387410583718) (lf 675616915825278988) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 954848891969896476) (lf 7674737351848366751806) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 10000343173) (lf 12886007872) (lf 10000343173) (lf 10000343173)) (node (lf 1342104577679573002) (lf 1008926169741606964) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 59928820162573) (lf 1130511270018580522) (lf 59928820162573) (lf 59928820162573)) (node (lf 2105565) (lf 936849887495585812) (lf 2105565) (lf 2105565))) (node (node (lf 1695889) (lf 100066027552796) (lf 1695889) (lf 1695889)) (node (lf 12282388627) (lf 1117004865827602490) (lf 12282388627) (lf 12282388627)) (node (lf 117112082825364) (lf 7305577260705321746440) (lf 117112082825364) (lf 117112082825364)) (node (lf 3309863) (lf 792724804620124198) (lf 3309863) (lf 3309863))) (node (node (lf 5972877333) (lf 900819985864507432) (lf 5972877333) (lf 5972877333)) (node (lf 21475369008) (lf 8265123241897275113548) (lf 21475369008) (lf 21475369008)) (node (lf 53332690018385) (lf 909828288926007304) (lf 53332690018385) (lf 53332690018385)) (node (lf 3440987) (lf 999900283486847014) (lf 3440987) (lf 3440987))) (node (node (lf 123705863954589) (lf 8043645201829859950636) (lf 123705863954589) (lf 123705863954589)) (node (lf 127007486189767) (lf 1130494775867523092) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315497005) (lf 828753600296828940) (lf 7315497005) (lf 7315497005)) (node (lf 123154362794024) (lf 8560289157077627813956) (lf 123154362794024) (lf 123154362794024)))) (node (node (node (lf 1237127) (lf 14228217940) (lf 1237127) (lf 1237127)) (node (lf 103915728511147) (lf 12214288438) (lf 103915728511147) (lf 103915728511147)) (node (lf 8707800064226900869260) (lf 104465953628222) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 3219847) (lf 101165808402454) (lf 3219847) (lf 3219847))) (node (node (lf 5435957257) (lf 1035933477880987676) (lf 5435957257) (lf 5435957257)) (node (lf 101717107859607) (lf 7822320312737077985344) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287332425) (lf 675614716802023432) (lf 53332287332425) (lf 53332287332425)) (node (lf 3506485) (lf 936853186835775550) (lf 3506485) (lf 3506485))) (node (node (lf 711654513434574986) (lf 954868679756480552) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 9445602264933595545760) (lf 136353669906516) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1153045214564843680) (lf 7453376393276635529224) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3375481) (lf 101166881636400) (lf 3375481) (lf 3375481))) (node (node (lf 6644129827) (lf 116559775957036) (lf 6644129827) (lf 6644129827)) (node (lf 48933703852101) (lf 1130514567211335702) (lf 48933703852101) (lf 48933703852101)) (node (lf 958515) (lf 5682272796012252938260) (lf 958515) (lf 958515)) (lf 126455381024812)))) (node (node (node (node (lf 286739) (lf 136348770959412) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 15435513908) (lf 1368103) (lf 1368103)) (node (lf 114912455598217) (lf 138001863934020) (lf 114912455598217) (lf 114912455598217)) (node (lf 991351) (lf 882793497827508244) (lf 991351) (lf 991351))) (node (node (lf 1269899) (lf 954848888546983964) (lf 1269899) (lf 1269899)) (node (lf 12819243183) (lf 8265096208204882935862) (lf 12819243183) (lf 12819243183)) (node (lf 1008921229322191048) (lf 1130525565414785092) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3244303) (lf 999881586957287446) (lf 3244303) (lf 3244303))) (node (node (lf 10403111059) (lf 119857237147676) (lf 10403111059) (lf 10403111059)) (node (lf 34638576050203) (lf 9150593972437638709312) (lf 34638576050203) (lf 34638576050203)) (node (lf 120410684874907) (lf 6493992579054663139336) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227973) (lf 828755800930730020) (lf 3227973) (lf 3227973))) (node (node (lf 103914654638221) (lf 1008926169741606952) (lf 103914654638221) (lf 103914654638221)) (node (lf 1613893) (lf 1130496974085505032) (lf 1613893) (lf 1613893)) (node (lf 129757540286628) (lf 828743704692031500) (lf 129757540286628) (lf 129757540286628)) (node (lf 3506559) (lf 936857586492899398) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1597587) (lf 116557561364538) (lf 1597587) (lf 1597587)) (node (lf 26940786663433) (lf 13422362676) (lf 26940786663433) (lf 26940786663433)) (node (lf 120410282221763) (lf 138001058676774) (lf 120410282221763) (lf 120410282221763)) (node (lf 140754200477928) (lf 7453232284685629177876) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 6346382602072256233604) (lf 981870486713958428) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105564995961004) (lf 12885426234) (lf 105564995961004) (lf 105564995961004)) (node (lf 14698569875) (lf 6272523563778688778248) (lf 14698569875) (lf 14698569875)) (node (lf 3293467) (lf 101165405241370) (lf 3293467) (lf 3293467))) (node (node (lf 116558702747794) (lf 11543085096) (lf 116558702747794) (lf 116558702747794)) (node (lf 106115691372719) (lf 119860189937736) (lf 106115691372719) (lf 106115691372719)) (node (lf 8265136760400524181660) (lf 765686709349597192) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3457357) (lf 828759099599880230) (lf 3457357) (lf 3457357))) (node (node (lf 10805829787) (lf 7084369473998944649260) (lf 10805829787) (lf 10805829787)) (node (lf 14295867589) (lf 1130496974353940492) (lf 14295867589) (lf 14295867589)) (node (lf 8121032777) (lf 747685508469276684) (lf 8121032777) (lf 8121032777)) (node (lf 1116978478555529244) (lf 1044939574134636606) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 11074117765) (lf 1008916277022687304) (lf 11074117765) (lf 11074117765)) (node (lf 94569476931722) (lf 126458870366260) (lf 94569476931722) (lf 94569476931722)) (node (lf 121510062301387) (lf 138000118513706) (lf 121510062301387) (lf 121510062301387)) (node (lf 1810621) (lf 855765298966937620) (lf 1810621) (lf 1810621))) (node (node (lf 1302663) (lf 918820090991296540) (lf 1302663) (lf 1302663)) (node (lf 11363716796102272647188) (lf 14227767354) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14967005335) (lf 8191020976244990836744) (lf 14967005335) (lf 14967005335)) (node (lf 3162411) (lf 1044926383753330726) (lf 3162411) (lf 3162411))) (node (node (lf 153937533648916) (lf 1008906378532012072) (lf 153937533648916) (lf 153937533648916)) (node (lf 106115691389089) (lf 123158993305676) (lf 106115691389089) (lf 106115691389089)) (node (lf 193520556769360) (lf 1044936277747367944) (lf 193520556769360) (lf 193520556769360)) (node (lf 3408225) (lf 891803991590617126) (lf 3408225) (lf 3408225))) (node (node (lf 123708011454621) (lf 9150449846254446313516) (lf 123708011454621) (lf 123708011454621)) (node (lf 8486430125394151096454) (lf 1130507970007253012) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 893033) (lf 828759097855049740) (lf 893033) (lf 893033)) (node (lf 1138728) (lf 999907975236354118) (lf 1138728) (lf 1138728)))) (node (node (node (lf 2751602697) (lf 14630871130) (lf 2751602697) (lf 2751602697)) (node (lf 103915460059277) (lf 7822284278442500816950) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027448523) (lf 114361558278224) (lf 14027448523) (lf 14027448523)) (node (lf 3318163) (lf 6493992586751244533782) (lf 3318163) (lf 3318163))) (node (node (lf 11879456909) (lf 7822320292945868685340) (lf 11879456909) (lf 11879456909)) (node (lf 105015642742935) (lf 109964048269376) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973385289) (lf 7305604282303086018568) (lf 5973385289) (lf 5973385289)) (node (lf 3424567) (lf 891820489096872004) (lf 3424567) (lf 3424567))) (node (node (lf 981871590588432522) (lf 12885426216) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1597507) (lf 15436824666) (lf 1597507) (lf 1597507)) (node (lf 1859779) (lf 8560181037701221892104) (lf 1859779) (lf 1859779)) (node (lf 3473785) (lf 8191210149419573297200) (lf 3473785) (lf 3473785))) (node (node (lf 15235063971) (lf 9150566939844758159404) (lf 15235063971) (lf 15235063971)) (node (lf 48933166948361) (lf 1130493676758532122) (lf 48933166948361) (lf 48933166948361)) (node (lf 13651122103079349665842) (lf 6272568606372032331796) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 1116987274916986924)))) (node (node (node (node (lf 1106053) (lf 954863185889493046) (lf 1106053) (lf 1106053)) (node (lf 1324087979878400006) (lf 918839882200645684) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 936859236700815496) (lf 16845635672) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2040055) (lf 87970863054868) (lf 2040055) (lf 2040055))) (node (node (lf 42334217805837) (lf 1116978477548240924) (lf 42334217805837) (lf 42334217805837)) (node (lf 855780697969082534) (lf 1035947773277192246) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 1008921229322158224) (lf 1130525565549002822) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3162391) (lf 101165808435226) (lf 3162391) (lf 3162391))) (node (node (lf 14161240211) (lf 9150593952646429409308) (lf 14161240211) (lf 14161240211)) (node (lf 1414162721943142426) (lf 7822338331533634011208) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9224362949183415074970) (lf 738665111585325064) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293511) (lf 7305703376888051138596) (lf 3293511) (lf 3293511))) (node (node (lf 8117288054694580748428) (lf 15033172008) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11953868503918762827780) (lf 1130511267736879112) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 135805324288199) (lf 7453151215494289850380) (lf 135805324288199) (lf 135805324288199)) (node (lf 774704907143184412) (lf 936859785516154954) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 2483101701) (lf 1105978) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128485) (lf 126457528025140) (lf 57727649128485) (lf 57727649128485)) (node (lf 981896882577490058) (lf 1130514568285077542) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 140754200363192) (lf 8560036929110215540756) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 7527046286980775231620) (lf 1116978477548339228) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105564995944592) (lf 981894675969933370) (lf 105564995944592) (lf 105564995944592)) (node (lf 12544308436063486623764) (lf 720657313366704136) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3490077) (lf 909811793030365210) (lf 3490077) (lf 3490077))) (node (node (lf 1237015) (lf 105557411659816) (lf 1237015) (lf 1237015)) (node (lf 105565935550622) (lf 9150593976835685220424) (lf 105565935550622) (lf 105565935550622)) (node (lf 1576312652513886238) (lf 7305703361494888349704) (lf 1576312652513886238) (lf 1576312652513886238)) (node (lf 3342673) (lf 8191147093527231856678) (lf 3342673) (lf 3342673))) (node (node (lf 10671579287) (lf 100067101294636) (lf 10671579287) (lf 10671579287)) (node (lf 7822338331541218279556) (lf 1130512367516958732) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16712016103) (lf 882793497290637324) (lf 16712016103) (lf 16712016103)) (node (lf 9060122664) (lf 8560181070686570725444) (lf 9060122664) (lf 9060122664)))) (node (node (node (lf 13221798021) (lf 1117002668079775816) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131661) (lf 16643981364) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510062301381) (lf 1130507971886301232) (lf 121510062301381) (lf 121510062301381)) (node (lf 778303) (lf 891794095985967124) (lf 778303) (lf 778303))) (node (node (lf 1695903) (lf 126454306652188) (lf 1695903) (lf 1695903)) (node (lf 11437512784544503578662) (lf 14630469690) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16577716375) (lf 6124994647185017716744) (lf 16577716375) (lf 16577716375)) (node (lf 3309867) (lf 891809493980594224) (lf 3309867) (lf 3309867))) (node (node (lf 50029725442067) (lf 109955995090984) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115557171361) (lf 8265123246295321624660) (lf 106115557171361) (lf 106115557171361)) (node (lf 123710025113761) (lf 855758701897170952) (lf 123710025113761) (lf 123710025113761)) (node (lf 3539297) (lf 792726998811541546) (lf 3539297) (lf 3539297))) (node (node (lf 8265006124671624773776) (lf 109962706092076) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 57729259987013) (lf 137999447932950) (lf 57729259987013) (lf 57729259987013)) (node (lf 860209) (lf 909828289194442764) (lf 860209) (lf 860209)) (node (lf 94567328546860) (lf 1044946171204403274) (lf 94567328546860) (lf 94567328546860)))) (node (node (node (lf 79174032212100) (lf 1117015861950873696) (lf 79174032212100) (lf 79174032212100)) (node (lf 103915728511117) (lf 9150449851752004452406) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966972619) (lf 1130511271360757822) (lf 14966972619) (lf 14966972619)) (node (lf 3482023) (lf 6494019608349008805910) (lf 3482023) (lf 3482023))) (node (node (lf 14026940553) (lf 109961632350236) (lf 14026940553) (lf 14026940553)) (node (lf 9076653869361651925142) (lf 112163071557696) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120967257) (lf 738678308946083848) (lf 8120967257) (lf 8120967257)) (node (lf 3506491) (lf 1044943975939375174) (lf 3506491) (lf 3506491))) (node (node (lf 1279038238836817932) (lf 981894675969933352) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 5570650179) (lf 137998105485324) (lf 5570650179) (lf 5570650179)) (node (lf 15906709731) (lf 8191291192222633558024) (lf 15906709731) (lf 15906709731)) (node (lf 3219847) (lf 891809489148756016) (lf 3219847) (lf 3219847))) (node (node (lf 12013887651) (lf 864791188308672564) (lf 12013887651) (lf 12013887651)) (node (lf 57729796874249) (lf 138001058578458) (lf 57729796874249) (lf 57729796874249)) (node (lf 2023603) (lf 7305586274501646270484) (lf 2023603) (lf 2023603)) (lf 9328607284)))) (node (node (node (node (lf 1597573) (lf 126456052146230) (lf 1597573) (lf 1597573)) (node (lf 819750800901554310) (lf 126456722620468) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1663051) (lf 138001058660388) (lf 1663051) (lf 1663051)) (node (lf 2023607) (lf 6493992585651732906004) (lf 2023607) (lf 2023607))) (node (node (lf 112709673787525) (lf 8264916049926136627228) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288703017) (lf 15436529718) (lf 3288703017) (lf 3288703017)) (node (lf 1745107) (lf 1130531063375659082) (lf 1745107) (lf 1745107)) (node (lf 3293463) (lf 936836693758705690) (lf 3293463) (lf 3293463))) (node (node (lf 3557007381) (lf 94561892663336) (lf 3557007381) (lf 3557007381)) (node (lf 1564735) (lf 9150503904843137646664) (lf 1564735) (lf 1564735)) (node (lf 14832853197) (lf 7010510420318724866056) (lf 14832853197) (lf 14832853197)) (node (lf 3457353) (lf 936849888569327652) (lf 3457353) (lf 3457353))) (node (node (lf 8117414157133615890572) (lf 819749693805723692) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13758931139) (lf 137997836812296) (lf 13758931139) (lf 13758931139)) (node (lf 135805189808295) (lf 8559955859918876213260) (lf 135805189808295) (lf 135805189808295)) (node (lf 85770967138332) (lf 122058139484248) (lf 85770967138332) (lf 85770967138332)))) (node (node (node (lf 4630618117) (lf 900825487650652224) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 1008922871206674484) (lf 1400875) (lf 1400875)) (node (lf 59928820162635) (lf 1130531060959739942) (lf 59928820162635) (lf 59928820162635)) (node (lf 2056429) (lf 792714904183635988) (lf 2056429) (lf 2056429))) (node (node (lf 1187979) (lf 7822239228152575868956) (lf 1187979) (lf 1187979)) (node (lf 3557187619) (lf 954875276826345530) (lf 3557187619) (lf 3557187619)) (node (lf 117112149942421) (lf 6493920521460625080328) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162407) (lf 1044919782925336602) (lf 3162407) (lf 3162407))) (node (node (lf 12282159251) (lf 123151745187880) (lf 12282159251) (lf 12282159251)) (node (lf 1581121) (lf 8265096220299510841420) (lf 1581121) (lf 1581121)) (node (lf 14967070927) (lf 8560081958509419560968) (lf 14967070927) (lf 14967070927)) (node (lf 3490133) (lf 891813892429758502) (lf 3490133) (lf 3490133))) (node (node (lf 14966579351) (lf 1008900880973905964) (lf 14966579351) (lf 14966579351)) (node (lf 179225227747334) (lf 1130485979774369812) (lf 179225227747334) (lf 179225227747334)) (node (lf 136355080093896) (lf 828752500785184780) (lf 136355080093896) (lf 136355080093896)) (node (lf 109960223064104) (lf 8191291225207982391364) (lf 109960223064104) (lf 109960223064104)))) (node (node (node (lf 188423) (lf 1117004866834595916) (lf 188423) (lf 188423)) (node (lf 59926403964941) (lf 954863182198292534) (lf 59926403964941) (lf 59926403964941)) (node (lf 121509793800333) (lf 1130517867491098672) (lf 121509793800333) (lf 121509793800333)) (node (lf 17248821441) (lf 999880487445659668) (lf 17248821441) (lf 17248821441))) (node (node (lf 1140957193) (lf 7527136358968959959068) (lf 1140957193) (lf 1140957193)) (node (lf 101717107957911) (lf 1117015860944044090) (lf 101717107957911) (lf 101717107957911)) (node (lf 135254830104726) (lf 7010438362724686807048) (lf 135254830104726) (lf 135254830104726)) (node (lf 3375413) (lf 104465953980478) (lf 3375413) (lf 3375413))) (node (node (lf 85232590831888008332066826) (lf 123151745237032) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 141300197695649) (lf 1035951073825390676) (lf 141300197695649) (lf 141300197695649)) (node (lf 1153045214564942032) (lf 7674728314962298044424) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3539313) (lf 1044928579018358826) (lf 3539313) (lf 3539313))) (node (node (lf 2617548835) (lf 9150503889449974857772) (lf 2617548835) (lf 2617548835)) (node (lf 44535120453641) (lf 1130500273559961622) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315529777) (lf 855760900920426508) (lf 7315529777) (lf 7315529777)) (lf 918828891312324652))) (node (node (node (lf 109960827576454) (lf 16644137080) (lf 109960827576454) (lf 109960827576454)) (node (lf 6936768500368374268044) (lf 8265042165009354391606) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436448841) (lf 936853183950094398) (lf 5436448841) (lf 5436448841)) (node (lf 3227913) (lf 936849887629803542) (lf 3227913) (lf 3227913))) (node (node (lf 1204243) (lf 9150503880653881835548) (lf 1204243) (lf 1204243)) (node (lf 136902151184567) (lf 1035944475413348416) (lf 136902151184567) (lf 136902151184567)) (node (lf 50033349713947) (lf 855771899257929736) (lf 50033349713947) (lf 50033349713947)) (node (lf 3350935) (lf 1044949473497514064) (lf 3350935) (lf 3350935))) (node (node (lf 156132597465100) (lf 981896874993221672) (lf 156132597465100) (lf 156132597465100)) (node (lf 14161584323) (lf 138003608412254) (lf 14161584323) (lf 14161584323)) (node (lf 15235326117) (lf 8560289124092278980616) (lf 15235326117) (lf 15235326117)) (node (lf 3441021) (lf 104465953390654) (lf 3441021) (lf 3441021))) (node (node (lf 29139809902627) (lf 1008906378532012084) (lf 29139809902627) (lf 29139809902627)) (node (lf 99135754527527676485861384) (lf 1130525562596212762) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1859795) (lf 828747003763834900) (lf 1859795) (lf 1859795)) (lf 116557292929076))))))
set_option maxRecDepth 524288 in
private def p35997 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x446488e91251ffa2fec0d185d917d12fee2ec8bfaa24b448c5ff81ab17a9448e0d181a717d5446688c8c54a24300141de5119a21e001c074863922424134238847919322fec88c8ca2a24303940f480690c7217e42f882210b42447c5c3910d08de40644c8511f8b7201ea003c2a7218a1b64003805f0cc62f743678242a21f021c0448bf2a21b03a40728b9c8e5307a41c6c04f0419083e14a808d221201a4321863f0c7a17f42fd8281041e1ca419c833d067e0b84177867306da036c880910d218604648878be118aa2fdc0d18087011a17ec2fc805f218a03a40728c71172601142378471016640cc22d838ca23b2fd40d18bdea2372fcc0d18bdca21f31548878c1ea18702340c490c2a21f095462146978eea1a5a886c295067a0b84887804522191ca60d98c0303661ca4604511989fa264288bc06900ed1ca614a808d2212083c39481b30372070406b86430c7e0a040348255216e023431c85d918e2444c86b8c6ca22b0a5403490b785c2087a394c29500d2087c1708c42841f190c31f8295011a44241408639003a00c4107910f0186035c0d081c1036602cc0578439087605c4603802d21c20074321863f052a44241408069011242dc601911517ea318c62e810509fa109c394815ea22b08d412a911300ee2e6a889c63913da2fb4888c4fd1831443e14a8069067a0b843398077221b307c885cc55046a2e4a85bc6430c7e0a548848281216e0cf417082ef17c142de01690e1006218e406b81c1037a10e45ef8bd917aa2f9c5f5825509fa27b2107c20f0436266a339c6430c7a030c07690b6841f00c414a808d2212083c31c831f067a035c0e081b30872190c31f8281180e304c4a98639125e258c4c882c30c260b5c37686730de60c5427e8c2904aa318a884c1f104a1441e1a682e10669441603080bd218a1a3c19f866b066a1b0c1698210a1bb437435f5103852a0be2880c18321d543fe3ba86bea1fb1ddc35450fb8c8618fc87bc2850512024414990f6a1f30a2487bc1eb04a11c463ba8710a1eb018c0d390f3817a1a3c3358715077543c635490ef8eee1a32876c1b3051e0d4419c47298d5a1d6439450b98c8618f485c50eb8c7243a6047816aa1cf190c31e8335067a0a3c1b650c18bfa17c4033806905f24302872c1b3069e0ce2871c0eb00ed43860dc90a4a1bf041c0a150dd8eea19f286dc0790812136a86cc43b0845433e04890cea1af114c21a502b812640aa86ac66f0d8d434e0228076a1a30b8c0a150c78c72431a867c29304994336171834f0669432e04790c6a193078c10850c7821e05ba862c2a7017a1b643ba868aa187013405750c1819e034419e50bfa16a01da85ec0c3018a0cf285dc2950eb707a410f407d80ca01f233bc6770eb542e606280f5216f0db419c50b58c7e17e4024804b0b1d42ce00f90b180620832857c04b1ff142b63c3867b0ef31de431d50ab8c8217ec85350a981e601da853c3a90985429631c90a3811e05ba850c5fb0be20f3c23c84de866f17ec2f884e0866b0cdc06a8334a13f035c19c505f89e6120c2d7905ea13b0e8c84dc529098541d683a86f0a13307cc0fa8604a12f16ec3174679896e1cfc31386790ee14256051846ca1270e3c236509182b205e2847c60f0cb142363b4908b8efa1b8233ac76b0cea1c141a050798c76153483c877aa113186432e82ff0c65421e3a986790e0e0d0a842d02f0065420e33d8700a103184c32c507f86860b6438086eb8f121baa83ec54920f71ce483cc77d0e9d1b8e37183430cea1c1283bc78720eb1e2436f5073859a40c631d90310dc541c63038626a0df1ad439dc76d0e751d0e3a187890d611a9633c86a4a0db1e243a1506b839e15a2834c6b520cf1db4371506586361942831c2910495418629485c9075e118a82fc62320bb152424cc76b0eda1d42247c48f018e126282dc58920b3192c2615057803600bc1db505580ca414e07a8076a0a3191c327852303aa074c0d98364a09f042c095500b8706402a826c09308ea0e0c21c504b820e04aa81fd03f1aea0f746b550498cb618da81fd03f1af20f846b450478186031c2a150458c2e18d2821c3190ca1410606380d703a540fe1f983db1add40f6035861b079d40ee03280f300f140e63ac869ca06f01ac23a9035879e165e2c985970c0940ce06680d3006540c63b6877ea05f07b40f7860489bb186c26e806b08ea0f3a816c093174240ae23b8438a053185c317502781e606c40e850258a4a11a2811c5f30bfe137a810c6150c69407e299854ca03b03cc80dc06500ed406627d8ffd2005076e292846c83ab076c06181d4a02f0194209807aa02b1734328501388e6125a808c06501ea01ea807c065082201ea806c0f906b60ad2805c09308ea10c2804c5f109bd138e27185f509b9401e2ae855b0ca140162aa85510ca1400e5cd84fd1741154e0da81d103a6197c2a98650a003137c26e861b1ffd3fde049837d1fed3ffe238806b08020dec1e74ffd836a155c23985429ff701942388409079d3fe603280f7081e01e27fbc44d08de10c27fac63b06821dec3be87029fe7184427b86269fe317342fd8fef8a5a0c743284fed8f121de27f5c5cd1fd314943284fe78f121e1a7f2c6070c22189a7f1c4a3094a00ca7f0c2c306420c4a7efc1f10522089a311c6070c452d4623f848316a1) (ReplayFast.packedGroup 6 0x182c15e82cca32b03d4889512da25a258a8c6c2511889462e19f918d23152fee5fa86390cae2ffc7fe8bfaa3274634557519197e22fe42fe85f117aa0bf416a918d14cd463e1a68bf6a31b0ca41918a74a1070d0484186f0a3170c945335189857a0b2a8c2c08f2309461e0dc833ca30b093c126802d01aa42928c1c23f06b6440460d8bb104b630725d9c1b71765460616183290629430e07690c2a2ff05145e19101174944b618a82bd12851e1e3c48787211d31d64978299041e010c6178229045e08c460f8b9318ea44b485cc0c301e642e2896d0172259400e8018b868a6b056c29a8bfe97e7017c6288bf3035604ea021c2990086020a8bec1bd05c60cf28bdc10921c145e60f4820ca2ef2f0c5f68173175102ee30580baa1a3019c0de90d0a2eb04c42c284c2808745cc0d0804300ca19a4852801b215245cc021866903424294084801b011e18e40b580650c861904871819e8cd301940d0866900361a548ba90d122b545d61a780f303a119a6032901d22b60b8c85e807681770af483a4043a2e602ec0d08061219e18e44f6892f138208bc118916902b614d45c78ba3170e078c8528243005e03fc08486d3205a2e0c3b28585173619a45cb8373008600528add15b17ad45ce14c829ca2bb018434880bca2b3090c877c0bd21de1b42367c7750d9d306e60d9159175d446e2ec8c98a21b078c882c089048543960f190198112094c12148818c72312c8268c488cd7018405e868f0cd61b0c898429d8106083c31c85f90be2220414e915d171208bc80c8c13209a16ac4cd501980c2022c05e868f0cd61b0c8a38c0705470244149824d04a2094c0ee9104853b22048668639036643941a780c501960364149833503a20b4c14e90fb015a440421a911b01ca44345c3901916120a8c4c8511ba21e446a8b8c639086a457c21d803501350a761a7833505a6439414980d90196018431c829d0872459401790e1221e02f4347866b0d8645ac1178b8f22df078c10b516b80c2085214ec34f066a0b4c872829300c20a745cd8c4b01ca08bc04480bd22324322333c7650d850a761a7833505a6439414981b3219a022c3339101053a446e8b5822f170a2e1c5e4c10522550a7631c80e5221a2e1c80c8991053a27b2333c08b00c245b405e868d0d1e199c33586d10d8645bc5ee8bf3223606045e4516f811601840f190c9045e090c12b8b8097932f745e48145171d45b607280e1170145ae8878061017a1a3c33586c321922f745f9911b189545a6114822f1715306e130825718352206032888103660d3c07981d100ee1a5400d90a491030194440807701ee176460a48818c86190400d80450092011c87090fb1752066c6018bc317da05cc1308229110143360de82e3219a42f48b4467f8eca19fa8b4cbb317da2ecc03386430c82050c00d810700ee066431c8b89045e258c4c881591129458e31c8b9b209a2e62041c20f010643346024083841e020c8b4863917b6458c0d58c05187a3ff4894c5d91871020e041808701122fc461581b9225145a606e80e5171a01948b45163841e2f6c8b18c05069e0cd4169912b80be44aa8b4c0e501c22e348698baca2c703fc0829162a0eb0b2c83a8314a2cf1e24378516581ca038488686711701458e8708bf0a2c3035c19e515f8c72024c8268435176e114c649515d81ca2e2288dc08b223644aa8adc1a317d9449631c8bf7224a31ca8acc255175540ee023903aa24b44948754fed8bfa17c40d990e505f20cf2341c7770d051d862f7863b1fda1d828abd0ad0cb1455630390ad211d19ee33d87870cb1454e64984d51945406680c8b88a2a3013c05750d78812435a8a7c08900c2078c8988243229b1b048a5c7770da1446688c86c2a293073c1b6514780c244c2890c68b0eea1a0286bc06700f21a563218641008a011c0ce467188de435a337c719017a19c434a46638d7e1b1c331866f0cfa1c5c89051458cd6450e34780bca2831764626513f817a1a2c34786630cd619f438a9121a24201d289ec7650e2944ee363874d0e2d44e60308063186944de2ec8c39192644c4363866f0e2e0efa89ac1dd04a144ce60c90cd18e544c60f18212a1af023431c90d6a25f0dd41e05129a14a0a4c0168250a18f0b4c8638334a24b073c2a150c7869e31525d9c08f218d001e044825701c2001a1e3d04d192d083e10790fb219e0f1c5d98c4297e703fc08290e117e52ece10783c71816449410783c721f60a540d98339067a0b4c17791291765405e0249016a2532f8412b80892252068c082805f01c20224895512d8bb231c2894c33f00d22fdc85290eb003600b40b881cb00ee083460f80e1007a442c36dc099054e1a0c3bb86daa24b083c1e38c54a227011c03b50b7812611bc06d43c7a1f6433c14a80690c720b84872833d043e032406b81c1037200c40f484391812301c609911304aa095c5d5420f852a01a410781e9216e0f1c0d98c0aa23f1d9434d51198eca1a3a1e3c2950ce6083c0f4804f011a442403486430c7a0ce419e80db067e0db416982ef22021ca4129910f223208848928bf718aa01a42fc85f1223e168423883c700f6449c11d8c74a23f01a42cd911f17c2017c082912901ca44ae05e868f0cd61a6c09d51298bf617c4893847309c9449e2ec8b9c8dbb19bc36e512597c2068c5fb51198c72)) (q (ReplayFast.packedGroup 6 0x3bc411505380860b9c5fb500981f20ad2600cc010be217ec1478339037a4492600d009180220dc5e081c90c8217ec8298c5517e24644115810717de014c8ba50b58dae41d63a68686a0a703e45f650098be218f42d6862f06162fda62ac28d05692f1e307853320bd2f0e04680ef04e6454241bc83717de2f0c08d8bc7170e01945e9804921c601dc80e9177018a030c47488d906720c8c5fc4bfda3421c125e3c14b17f920de02181c9178e2fdc41b8b8704562fc4173814517a920de08d86410bf62f4c262883697a701943218641033a1a548714bc79786010c5088a2117ee0c8c5fc82e318a92f0e5e38b8717ee010c0e48bc317de2f4c5fa822917e20b9c62acbd5028e2ff25e9c06517a52f0e5e38b8717ee44b45e14bd3a16a414a5e6c1f1052209425e1c6430c7a2f0c80e905506d12f1e0218bf7039205145ea8bed05ce0d6c5f8822f17e92f0e08d86430c8217ec02b804f0992067454cc8371486048445a4837823e048c483466d8dae00543a6866c904709cc15846f1851a087a372c6250d9b18ec3b4877d0ef50a76372875d0d99010e021829d06522f0c41188250c722a643788043053a20dc8c59193039231545e081af214a05ac01681cf179a2a741ad853317962f4c1178543178e036410f4c5580860a7441188372316464c0e48145029646641ad8bfd104a18e454c8bb3035e42945ef816b005a08bc0e78bdb153a087c29980d90a862faa411cc5500860a7419588232316464c5c38bb3035e42948808b8501fe2e045c9835b172203848954c55853a010c0798837217d2f0e41286f100860a7441b918b23260c7c32186410c7218f41b48bed17862ecc5eb8145171203d403b8c17803601140cf816c8de318e4378808f176604240b690a503021e245fdcc1717ae05245c4483786522082378c0432316464c18f86430c7a1bc45ea87cd170e0194023807701ea03cc1b447cd82922ff23c4c0c3019e444a378c04300ce1f3214ec043106e0a743788bd50f121f360838143037e195c5ff47898de2010c8c591930c8217ec5e0878915ba13145fe84eb159d1e263e68789159d1f36321864117f606643e64bfb839e1f325dfcacf0f9b048446c47898c8217ec26246f197660a7402186f1021242940dd865717d51bc632085fb098a2b3c5d9829d177e048c50846798c0e127427886788cd312642a5429d94ce010c16a918b23260a745fb8bed06b62fea14ec1370bf61bc414e8bc7178620dc41c863915ae06bc0b7816b005a073c10f8add01b214cc2a18bd2853b284432085fb0236048c2628ace8087072414e804317f231a4180866906b63032378c109214a06ec80446699422190c31e863f18ae0da48d481af2202308414482011381010e14e8a11106e20e40e4833500861bc40dc833d052a0a3c3c48669185e31541148c1e8f130a745338a11066a072441c8837008645fc378c6430c822fdc5e0834f0332047c46c40438c8618fc8bd8bf70dda2fd43788bef040208a40218bf105020a5488446f1a2f61bb45fa90bd2176014c5f8822f00ee2e1a376c34d06690a76376829d03fa02ec500429d8de21f343768789053a06e419e829314ea0d340e486430c7e0a0450089b70c160af41009074853b29d41a681c9233e0a5414e8082a33f17c42fd917d067a44960e084de8f131bc43e686ed14ea46645fb81370372466c605833d01b24492378c6ed14022df48cf82bd062a1bc43c486df059a051c64250e78c1e1892334c66917ee06cc87690e1220200b400d90fb041919a687381b917ed0a765fa822f170e19a414e51a9811e190c31c863d0c7e0a641b481af02de05ac880802d0042006c0e5820d00ee0a145ca8251045e0a446184083810630b23a2c77d0e89469e2f885fb09bd46962db858a8ddb469c8d286eca34f0b0c30982d9026e466c840878b234b1df43799180a347101c249517f9766190c3208639069e0d340dc90e1217a05ac00d819f00ee02545eb813922fe0a745c8512d869e2fb23e6c1c9225a0b0c3e6519b8be217ec29884dea25b072450082bd0f9b0c5437887890e02189e15283408393258c0e4896f06460d0c89687028393466c31381c917f20d3c5fb41c98c4e07248cd863913221f343e781af02de05ac00d8109039e072c4cb80770a66468c2a58149028e2e0a8d1c5330e9e1d4c3be87550e8a1e3c370c5030bd21962313c1c9026e466c4b1863913221f3c2fe85f1063e0ca44a982f705fe0d6c4ce89430c0e183c37081af02d6073c4cb853309ee152c24c8626a3431db43b546e192c60af430786070c8618fc5fa91a10c4e1da43be86e10de60b2c18b81fd04aa08fc140892ea34307248cd87cd0c8217ec27884f9029226344bd8b8709860eac85446938d2602f20e4c1c91285467e5fc8bb317c507264b182bd0c160724166811b0c8217ec09184c51319467687690fa839346644b182bd0dbe1e243788315064625bc8c089530dd21c2c3b9860b23361f3c32086390bf60bfc4ce860f0c4e13c427b84f9131a265c4bd84c5098607240e783ab02d6412c5ea519b8c7a250c31c89910c822fb45d98bd7233a2f0c08490a503763064299919aa33b190c32085fb0236048c08f8145131a22545c484c9033e012c3e690e3028a2e228cdc563132d46665f08bb317ed1ce63be8738a25b1df4379912ca32f) (q (ReplayFast.packedGroup 6 0x44b45fc91a9221e068402e80bd0d161a443ba87590db21bec32b91c518a20c3c19682d30eb630a411a8255054d2fe602e91a9000e083c8968bff17f145760da90ef8cae31425ffd10f03421f348c582d317fe301c0d88fed97922f725ffc1a1061e43bc122829b12c52fe6896910f034209668ec8c0d17f22df46228c8703622f8c05e81050d1a1ddc35486d10e4a2ffc27e842906ee004c0b083790ca6090c18882590ec12ffe0d080bd0d1e1d9438a91ba8ec71a2c05e469d8ce231f2003cfed0ec606f400391a922ba30f46438bff231e3144187869c878f0f1c64e469da31e31440f191a917fe021c34e518fa3522ffc04381a101aa032402e825103ba07ac614918d845645428aec763036206f432b8c0ca2330f7c1de474d95ae090c21384290622194c3a648238c72208c6064fed8ec606c40de80072352035431c80e501be039c5f68c0d183230245d48c15230619c4603882398260c3c27e8ad68ec7001c8d3474d8b8e0ddc1bc87608d3b068402e90ef048d001e0df8007036a2f5a003c5fd0be204dc8df91c1000e0c7c17e869d05aa1d343b181371fda470c4114fed83420b543a68763020a01740da911890470c7c8d481c318e6318c1ad8a71239a296234ed1bf2382001c16a81370bfa17c418f82fd0e9a1d8c02e829901ca470c4118763063e190c31e81b506d21a72411c0871046314418789449047068406a80c9049a094c8624763a3521d8a3a6d1a90e9a1d8e32b91c48e9b08ac11782d50342021c3a68c09104646c4187832d0df61d648ae474d845e06d48e191c918e60d6c63146c79886442460f4007a37e3fb46068007045e31a462b835b2371001e8d48fed17f230348df813701aa47648e991c123aa31a400391a917f2463402e863904261b1c3a687170ec631f427e8b08a2a302f434787650d86084a003d1a917f2021c0d080c301aa032402e81c506b6467c07290c504a60934622800704aa2ed48a88c209fdb035409b91bf23523fb45f6918f23ae46a45f680870342302c1a68c0901ca3024151866b180d463e06180d5045e302c8c78c08a38347448e091d9836a070460651b98186035415a8c568ec7035c0648639237117be3be87630bdd47568c68105034201748ea8210a3af46fc09b80d51fda0cd4169805d020a068488cd11923ab1b1c3a6869f0275474e6438fed1831474619f91bf026e46a42fe85f1063e0b5417e91c3238a1a748e491caa39f07ac14451cd810e0354064805d061e05646288251049a460c0ee8253177a084406f803520eb026483a86c6a3970c8c4a251c98186035411782b518c51a7616a869ca38f078c187825304811a760da81050342030c06a805d02761a743ac86c5223208bc15a8c08a38b2ffc0da8beca38714c48e0c137234d46be19291ae94e318e45388329155146fe60281b5187a035409b8fed0cae30c28dec0530255463606a80c903ba078c8c651bb81ae032431c8c7d2373413421c8c7b06de0f023adc0d5019e1d6a8dbc3d9077946d619f82b4a233035406490c9042244d46034215a23208528d7c639064629828d4d1af235146ce3ac86faa363301c8848c029047030c06a80df1806208c5d451af835e06ec8d6c657183146ae06180d5056946a60dc81af1819467e62b82d517bd466e1479186a333447c35546d78e9a1b5a884c1eb22111abe0d280870d5d1c3e3b2870ea32b07ac1425191820e434238cc6ff0e31463e1a682b4a3070234134824c8dfb062482546af865a057437e874d0d5d448689080bca2ff013c13681eb041943c618780bd21e205728bacc41061e315a896c091179944565fe8346a2130244132824ea1cf07a488a508380a645e25fbc67f0d092f6618782408fd703e43f54bc583722f0614783388fd72ecc2fe85f121da315417e432b811209020b5c0430f9a05ac5e08bb3011e190c2fe85f10c7e06bc880919d06560bda379c60721cd07268528109033d05ae3e68bb303921bcc5ec8bc1011e18e40d7816b030205145e246f38f9a010c379820d176617f42f8802d03d2438417e476b85360d1a379c08f0c86190431c801b00a6013c0b6816f035e067a195c2fd179a0a1418bc0f906b631520e4c1c9178107fe19183408393072411c8bf70c0e439c3b5876d0e0a08d40fe87cd1766023c021806d035e420c8529101005a44948c281ff04020d1c510918306b631020ffc7cd011e07f40d79101214a00b489281c904722fdc30390e70ed21df4379805d13561fac4e081ff057a0c5418b832b048601bc8774bf7839208d40fe87cd1766023c021806d178206bc8529101005a420c8848201224a27044fa8bf705fe2732892c6430c7e0a24143910b85160942884c7cd1766010c52b8a1123360bfc510834706461c0c384877d0e161bcc3c88315217717ac32c50838bfa17c417b90ed22152fde1918bf6a0a71a3405e4bf7857a02ec18a823521052fc63be86f297df1d6436a4bc18f9a01b45d98bfa906f030c15a47cd97da20dc5e087cd170e2f56032804721511f365f78bf5008607241178bf717e20b9c3e68bd497df20dc5e08bef180301948ca4bef970e30048c78c01008617f42f88bef20a60bda5f7cc01008617f42f88bef051a0bd4829c35b17d92fbe60088371782041c02181c90c8619042fe85f120a60bd45f8835b04562fbc029812b0336) (ReplayFast.packedGroup 6 0x24434687770cca1a2c3ba868104b2021c02e828b230609341288bbd04a6077401a8421a3c2026421083bd82ae005212cc00717720ef432b866d01be039c12c82951806083a336c66d17720ef432b8093034e021c02e8639017a1a2c3ba86810d3a083c62b85d9190230cc12c46fb84ae1bea34ec087034e2ee41de865700ba02f434787650e2a1a2c3ba8731000e0a345fc869d1902441c6384c3384ae11bc37dc6fb23c10ef65dc83bd0cae46a407280df01ce09641478c32a3532ee433683bd0cae024c31c80d908720df41b7904d034e021c02e80bd0d1e1d9438a91a9051e47048f451a980ba46d48db8c76877b2ee40038657077a039406f80e704b230cc601cbf921da30521dec66d0cae18e45dc904d0126069c043805d017a1a3c3b286c3235247a48f68c031fee11bc21c836f077947b604381a700ba47ae05e868f0eca1c5487a4083810630ba8f4cc3523d6316a8d4c087034e19b432b805d017a1a3c3b286c30e2a1a2c3ba87311772001c5fc8c030d3b18e482680070d3a467e63d8339069a31aa5f9c00718622fcc19c514585a60cf25fcc0930c722fe2601c00700ba30e464081e3067a0b4c10b4bf988de03f460184388d3b01741ef80930c7214cc1dd848506de10ec21b466d8c722ee482680070be217ec32b866d225a311414a833d05de1392336c6571772024c0d380870c7219b434e80d905260a2c21c91b51862315c1be80e5045e46a463b469d8cda2ee4120869c97e70d34617469d8c72024c1288031086e10ec21c846f03d6093412985f1209a17e42d581a7010e017405e868b0eea1a048f0919f015a1a6e5708159123119b632b8bb9034e021c02e8c450cda09048a2869a8cdb195c6228bf91772024c31c80d9051e10e41b7837d0d3a19b234dc69b000e0cf41698bf317ba45f46214c33986619c462f42418126001c06e80e501be039c12082510046036c2378c5f23062eea8f0c0350139467e5dd8bad176e2eac1ef822b17d92ee627e81a7010e2ee48f08c4b0cae31f414a828f233e47b28f0cbb909fa0a4c32b8c7c977313f40d3808700ba2ee4625865718fa467c05e868f0eca1b0c8f491e0a33f03948cf8c12a3c7031c15a4bb989fa069c04391e301ca037c62e9183177147b661b8c5d23d708bc33551e9841e479e8768c12a3cb176462e51e1800e30dc32b8c7d067a0ce416991e0a3c701740488bcd04a230dc0ee81eb231a30928f0c05d219208bc636834d18b9477e02e911986ea44628eec05d2231476e1a68c728cff01745e68251187a07ac33f8c28a38301748a283bc9867039406f8bb0877b017438a86c3077a0f646198c59188f078c11782128cdb13f40d3808700ba090462088811856311c06f8035045e0f6433680bca3530f645f6519fa1da3172411c09104a2008c321863f0122093412880db03d6208a87ac05d07be0efa607c0110775300e01280da97cb095463a482381e20a2234ec08701ce0f7c87a467f817a08ac01b866d8d1e19fc03a400782d6001c0da81b1234d0e365de8671194509666438c81176a13f434e424198a22ebc62684fd0ce2312a003c24101ca001c604915d0482037c5d480e7182a19c46098007225a301c31c8c0d04b20c3c1b98ad7181e108422d8ac484b3090406f8ba901ce30543388007225a301c0728c092352443c6068823061e30640df8bd7020a096460181e904e60e3212cc05d006e07843368246848305ac12c91a9000e44b488781a100ba470412081b1036606d405e868d0eee1aa436887250c722f9482691c923aa04140b0830f06222df46438c7d0852109c009837706f2194c8cf824297cb2f946248c7b020a475e1878160a3ab2f8c5f3918f0851474e8838c42a3a318e48e6c30f15ad47268778c44a38309648d48007225a443c0d0805d0c7247040d981b5236a2fe405e868d0eee1b4439291c3209a2dfc8dcc65719392dfe18784fd09fe463c1228247084a2dfc32a91b897d72fac27e8be6a387195c64b51c1a39a46a4003912d221e068402e80bd0d1a1ddc35486d1239247048e191c903820c3c60651cda38605640b882592352001c896910f0342030c064805d0c7202f434687770da21c948e48c11209a4764609918f084a091421d809704a602d45d451c9800e47168968c06a387306431c84fd2386413460951c384b230428e0c15d001e091a8dac63918f6321c82684fd18f92fe644084fd18a12fd621c8bf506fa31da12cc3b90be217ec5fc824184820964003915da20e302a120c24118191bee21d84348483001c896824122ba301a120c16b2352001c896910f0342017405e868d0eee1b4418786fb0482094c8e046fb82d60c3c8d48007225a443c0d0805d017a1a443ac86fb04b2030c06a80cf03ba087c16991b50659470612c91bf818646ee06a82b097ff17c42fd84e497eb1a3c3b2871506de01748db4b7ba20e31ca12cc25916f6315c0d98c0896f7001c8968259188246a45fa830f16f6443c0d0805d0c7202f434687770da21c945ff8c5b209a31748c78ad7048e0914212865509fe46e60f381e5233f171c3b0518f861e44fe009824697ff096460483b90be217ec5fcc1b1036a13925f6c05d227d1d6e33783be84b346a4003912d221e068402e820f04b22fe4003912d041e46a4321863d0eb62fb46038369061e2aba3adc1b5000e)))) (q (q (ReplayFast.packedGroup 6 0x1c06c8157048211e48cf824582ae090423c84730bf217c41228c81077a317c1078c390b5608bc4cd43bd800e03640ab824108e609146408339069a31c2122c157048a0ef45bdc20f0bb2315a1dec24108e609141de83df08ee11e4043805d0bf217c42d58bf316f631b664d80bc97e7017462e8c37045e44da5bdc68f0eca1c548ef424582ae090423b8b7b048a31f48838c6c848b2fcc1de80c701b2021c8ef871305621ddc12986d104892fce120847702ae2fcc653d1e718f92fce043805d02b602f434787650e2a44625bdcb7b048217c423c85f916fd2dee0ab8241077a11dc06c8087000e01740ad80bd0d1e1d9438a86c317e6078c8ef8217228a31f21dec157077a2dec896820f18892dee12083bd08ee11e42fc85f10b562dec64dc15b15c12dee5bd91e4992f450462043bd82ae0ef489691d318890ef612084790bf217c42d58ae102ae0364043800702b6056464b8b77077a19b46228339069a310a1dec24108ee0ef45d74c97848211dc1de8c4a96ef00d41ba844101361a143b2871523b9055e12080070c7217f42f8831f02ae037407280df01ce313c61d830f191a02345bb8c93191e326c7fe8c11180a135417e8c9717ad326e18f85310bfa17c48a98bab18720bf464bc2d514cd324e239847919252dde120815701be039c646808d01ca313c61d830f01ba001c5bb866f191f01a414680da96ef090423b8b76991b18e45dd8ffd1751313e31c8c091ffa317a61dc639175a3ff4603866d17512eb65dd866d18992dde0ab80e701be0394120805d08e6326462f8bbb06ea19b4626830f03ce1ddc38983bb00e2258a0f3c6a90da21c940f3466f87722ee20abc6390482001c5bb84770a861514049843906fa0dbc21a843b209a19bc0d2808700ba02f4345868f0eea1d9434087310e2a2eb4645803902ae2f6c6148c5b1866457c12b809c98670fac2424c29812618e421c837d004a10d431f828d17f2036c07781da82af2ddc0498639048211dc21c837d209a001c2a1843508760dbc3378087034a017405e868b0eea1cc434787650e2a2eb464580390d1a1ddc33286810a8a078c00a815722e232541fa8484975b01741dd83e307b232325bbc66f034a0904043805d017a1a343bb86a90da21c945bb81e7192213545f3814919352eae8a98be884b30694043825896ef19bc04381a500ba02f434787650e2a1a343bb87250da21aa418781e716f22ddc1dd4b7987c6326a5bbc6d1010e44fa27fc0c701b20ac20f3c30f034a021c27f918f084a091c41c82450876171c00781e103ce0794129865502ba05c404b876116ee2de402780b68cdf06941208087175618e423b809308720dbc018904d00ba19bc128828b017a1a3c3b28715175a300e02e83c08cdf18e423b809308720dbc20f805d110219bc6014bab834a0904043805d017a1a3c3b28715175644b46258c190a6b312426a8534983344b41ba8c0380ba0eec1f18c4e97570694120838d077a2eac12081a5010e300c5edcc3509aa2f6c0a48c3a9807024402e80bd0d161dd436c831f0bfa17c45d684d505fa2f341178c03049e094c8c582a698071a3c3b286c300ba07741094bcd98c205245ef4bad98b618e42ec8c111ffa324a5d5c087034a017405e868f0eca1b0c38a8b7b186e3174117821300260f025bdc08706ea017455dc0bd08431a3c3b2871507810ef6048808700ba02f4120800705164424336824d04a2094c01181dd077a1afc2108c908d7f190431c863d08f2150c06d80fd0d3b03e42b444218d1a1ddc332868b0eea1a04043805d18462edc01b8420877b021c02e80bd0d1a1ddc332868b0eea1a0434e80370d7e30dc5d6837507791afe02e918c8d3b1a343bb86650d161dd4340808700ba30945d58375006a0ef61de8098871b021c0d2805d017a1a3c3b28715189630ac34e8c4909aa0e3234ec05d225d14d6627814917b90e365ee8259820a0b54895424184b214d4120838d0cfe321c34e913322451a765bd808700ba078c35f8c0322a119fe1c68087034a19fa1c6c0df01ce0e3233fc639209a2aec02e80bd0d1e1d9438a8c9700ba0efa120c2590a6a021c62882410d3a321c0d2867e84830964628853501ca09041458c628cff024c5e68c3d157618e48268c970cfe2fb4601c22f18c52aee31c904d192e0f641ef8c8f1fee328a33fc639209a325c0498007051619fc5fc83df194514d612c80870a6a039406f8c1918c62ef48768c870cda31441878abb051a40346394abb81ca318c06f8bbd0cda31440738ca3187a078c12386d30eca1b0c5dc805d0bf217c48988ae100e2168c2038aba977317e42f88b7f8b562b82336c28b230514d612c8c9d0cda321c29a8b7b987a2dec107453584b21a74628808702a61afc631822f0cd614d44b146bf800e0a3c8ed83388d3b001c02e8091179a0a4c8678c3d04a20cf419c825303ba07ac169833f185208ac10886bf0eea1b641538c6321da3062336c259010e01740d280bd0d1a1ddc36887250cda44b45bf8c508cdb096404381a500ba02f434687770da230f43368c51061e078c123466d84b230f404381a500ba02f43368c63045e17642eb8ca3194e1a7406280d91772325c2038493087602f434687770e4a109400991509773021c0d280bd0d1e1d9438a912e8d3b318c117809100ba09440ee91508cdb) (ReplayFast.packedGroup 6 0x195c329843f0a8630a46058b7886ef0554043805d06ee02f41bc8c8108e6321a1bcc68d0eee1c940aa8157010e10fc2398477181632621bbc15504820a340ab8087000e017405e868d0eee1c9432b831199022fe460c415584820a340348157010e001c31c8377062206940d1913121da03e43a68be301b613540468093106231ec5da8c7d02aa2dda188c31106f20902188c241051a01a40ab8007077a0c443ad8c8718f6308c35f475ba25a055c31c867f239a14d233fc639239a3142188c08700ba09041de80bd0d1a1ddc392912d02ae18e432b8b7d188a31ec826831118f90ef61bb824102ae021c003805d0c720f7c1de80bd0d1a1ddc3928653190e302c2a18c2918f9194e34787650e2a1a343bb87250d5209040ab8087000e017431c843f0a8630a41dd8bab0022475a21fc157010e19fc6058c9c877b0ddc0ab808700ba18e405e868d0eee1c9432b8c0b18fa024c5fa437784820ddc1bcd0ed22b90dde1de8377034a1d3423c8c7a86ef0ef4120912d02ae021c02e8639017a1a343bb87250eb62df46228c7b209a11e463e8c87062310a456b842706ee0de41888653087e1d823adc241225a0ef40ab86390cae4734628847918910ef60ab808700ba0f7c3ad81a50e9a11dc63e837508520ef43934c1998fa302e1ba842897571a3c3b28715225a3064625475b87be021c02e875a8e9b06940d38c868547001c1514241800e0904151c28f06720d348768c0a842b085405e424184820a8c3a68b7b190d1d3612082a3190203f45be8c3102ae021c003805d0c72069c5d580bd0d1a1ddc3688725176e31ec035904d18fa308c06d828b188a078c3a64c238c7221ba5d5c241054632040ab86c78c7217e42f884710d8d0a8e0d2808700ba0a8c61180bd0d1e1d9438a8c0317b60a8c1208c23034a021c02e80bd0d1e1d9438a8c030c7214c4036825917563ff46538c109847055c31c85f90be211e436342a384820a8c0ab863915aa47340358007181f195c6518c5101fa1a7256ac1570cdf18e42fc85f10d8d0a8e12082a3238611c432b8ca2854717e42f883b90b562f7c0d2808700ba02f434787650d86036406681570c722b5418783290cae314489a821684830a8c12081570cde2ede31c85f90be20ee4363c5ab16dd10863bb872485470694120847b02ae021c003805d0c8218e431e84210a8602f4346868f0eee1d9436887250e2a43d41518bdb00d6413426a825923aa15a41c680f90d3b024414580da854718e40038087034a017405e868f0eca1c5487a868d0eee1c94368868b0eea1cc433e85430a8a30d464a83f5090a10ec1518c91086b024c21a42a382ae021c151842888430694120808700ba11e423b80bd0d1e1d9438a8421186a477c61b4421810e069402e80bd0d1a1ddc39286d108ee11e40ab869d07be324421084268d3b021c0d2805d017a1a343bb87250da21a2c3ba867d08f211dc0ab869d1922108415184228d3b021c0d2805d017a1a3c3b287150d1a1ddc35481570d3a0c3c60781608d3b021c0d2805d017a1a3c3b28715071a44245f691df04563092120c157010e017431c82410d3a321c6188c7b034e413463e80bd0d161a343ba87770cfa1c9421480130d8e308a34ec24123862f7c31c904d010e069402e80bd0d1a1ddc39281570d3a2edc04381a500ba004c363c07322a11a7631c904d0d1a1ddc3928157010e2edc34687770d521a2c3ba867d034a055c043800700ba0014008807502c2057c115830f02e21b1c8d880f90d3931b602e80bd0d161dd433e807500064542635c0f903a5308e31c904d18fa0174002837300ea31dc119822b191216146104bdf8cae30f25dbc6570852327234ec35b03a1108606380cd010e10ec21e844119162edc33680511892471c05942a3810e0174002918f00ea31241159109184509061ef808700ba090464381a70eb509165da866d18890906043805d034a47aa0abc0070482055c12280dd01ca037c0738b7b189e323414790ed0672023460a834d08e63fda122c2a317be0a8c1228241000e055c036828d22461a7419e82ef17f50a8e12284210c720904298806d0d3a31b41518ffd18d6329e26a8bfa98d717c42fd8c3518b613848668c6a8547021c61c8c5f175608bc0d1866b05463132636c69d048a1084120800702ae17f42f89123051e0ce419e834d05f213546084bdf841e1a72122c47b084218e41208007048a150c320863d0d3a31b45f984d50ad217640438153223a2f7c08290c7225531b631c85430c8218f487685688d3b108412081570cdf31ec26a8be302923212210c24102ae108434e866f041e2dee31c8c811ffa303234ec42102ae2dec6364421877218e41208007048a150c0ab808700ba17c42fd866f18520a3434e9123226202f42108ca718f944c60a9915b181a0bbc19e442186ea01742104ca7867a0bbc270469d8cde001c31c8241048a150c6148157194e017412282410c72001c2a1866f07be11ec04386410c7a0dd41dd87150eca1a3c05e815b10721a7464751238c723ff48768c808cdf0914043805d18061c543b2868f017a056c3374c0380ba300c1b7837522322de41df51198c7210e604984389fef430406d4c6d80ba0ee41ef8ff70be217e42d5808718d93fde34783bd8eca1c541df4245848211e41228c93077a2fce2ec8c5a877b)) (q (ReplayFast.packedGroup 6 0x6d41c6866d03361a34363cc0505aa2f5a346c63914ca2a5c0ac88c4871b17c42fc85ab071a1a341208c2a8d8706fc8dc468d85aa2b841878bdc8d172ffc1e3c08301aa03240df86bf078e1a348e440838d16001c0418b868d1b1b0c128468b8d1a001c5ca808381ea020c048828b0d160942346c08701060244145825100460934129866d2212069434686fb0d8e1c42354c6a9153e0b5461c85d5187d1c9607a8023003a102c03d4711800e14d45cd46fb81fa11c406d46c781060244145825100461a3400e80f501b60f1403d4535800e2e3403085348d1b021c0d2913901060244145825100460934129866d22121b1c36c86c30d191b6607e86d188e6036a363c08301220a2c12886bf0d8703d434546bf800e195c5d046a98c7e1904234863917d62fa45d3844115820ca4543468d800e14d45cd468b804619fe00e80768a6b001c5ce8b8b170200f422080e3077b448404e40838bf217c404187cd034a068c3a68be309aa16ac64d866e8107001c04187cd077a14d4035867f172a31a460680f506b610a621481d08cff17f42f882fd061e194c33f918b185e2abc1ad8c048cff0c3c16a8be123162abc1ad8bd686f30de427e8beb05aa30f2329c30f14cd14d60418336887f22e419288ca877b1f342fe85f101060bf431c8c4518562f7416a838d21de09641de8ffd180d0ef631c84790a86001c5c780f500ca190431e863f189a15a40718baf008a0ef4231840500f50ef6022808d01ea02c40c48bd2871b17e42f885ab153d090e2fe85f105fa001c31c8b8d170a2e54801875a8107190431e82430f9a0ef407a843f09aa020c1c681d9204e435c2af408384861f3421f8c0d09aa0ee43e685350cae020a29ac30f09aa18e48888ad6871b019c2fe85f1071910fe2f885f90b560ef407a8067078e31ec5db8ae102b22464214c69500ed0f1e1878bb8877b001c31c85f90be22e541878ad7200613545bf438d86b60bd41bbc143003642a2188c0071711090e033910f000e18e45c78c2b00c2301c15180bd04864722151c2a31895090e7fe824318990a8e61580610d1e1d9438a91c909aa44bc624408180960202121c0e3175e077602290e282d713f46394157978a466c1a682f880e32484191891e800f001c0b540118e2219f2003c63902ae004407280e7000e077462f820f0ec230b462d899100e208cc1218b2e83bb0a8c003c01101ce03941c681570c7226440438157002207740738007077a0a34034865306ee039406f831117f231f460587270eca1c541ba805d00e20eea1dec1570c720774618866f1322055c00880e501be039c188863900e208cc5978407191109163af870b0e120d1a0eec63902ae077400880e501ce09141c6cc4f0d7d091600880df01ce30ec122838d225a43ba1c6c01101be039c61d800702ae0e341de91c300d6303a1dec6390bf217c41dc85ab10da303a1c6c1570022039406f80e70d8e0c4631c8c5f190247345d64243880e31920eec30f12ba01bc008415584ae26f2041c639078d00460aa81570cfe004410780830c7226420afc105034644aa008c67f077a055c043805d0c7221bc05e868d0eee1aa4368872503ba0c448e88c8118f6413463e8c230852109c00880130876057c121817104a6095c5da80f101690c460ee83bd10de021c02e867f017a1a343bb87250d161dd434081570c720c446408c0b18fa024c338846f0df62ed2188c31103bb07748968c4518860e340ab853506f10e360ee912d077a3134622886f010e01740aa80bd0d1a1ddc39281570c8618e431e843f235e29c41b48ffd071910fe896808705a60b9c7f6438d8cae10fa0eec3bd10de19fc043805d017a1a3c3b286c316ee0772188c15723a1077618883bd10de021c02e80bd0d161dd433e867f02aa055c003863903ba320463d8377186231148268823045e31f4062838d1ffe31dc01c807507de32121c6c0bd0d1a1ddc39285f90be2168c8a8840715a9077618881dd17b62f7a0eec3bd10de021c02e867f02ae08bc0ee831102ae220420f838d06f1077604880bd0d161dd436c821522a20b4c0ee91af049e094c1534b7796ee0c3c6238c3096ef055c31c8ad695ab124c00990d890df06945bd874c8cff0ef40aa81570c72317c33f820f185a1d8462d8991046631942038073165d1d861078bb68cff055433f815518ae0694043805d017a1a3c3b28715077a317c35f847318051d6e18782d514c10ef62ec83bc810708bc04143bd877a05543ad820f17e6021c0a9805d185a1d8405e81a7223a135463147618d1a1ddc3928639209a31740ab80870852109c4c88373046611fc62c8c6508062cba3adc5d902aa0ef433fcc5718b619fc26a8bcc8d7f315c33fc65718c50ef60ab8155062244b410785d90c7245d456b431187722b52120c30f15c10556120828d000e055418881a5226243b4891874c86230554120828d00d2055c003863906220ef4876867f182a03f443780da8cff30542388c10877b0c440aa8241051a44b40348157000e0ef432986570eb5194e64080fd1846036a1decc9306ee0de632b867e86ef32042388c7a862309041468087000e0c4419e82d317920c441208007051a0cf4177815502ae021c02e8be917f22f9c05e8c0b08421a32188c15504820a340ab8087000e017431c8377017a1a343bb87250622) (q (ReplayFast.packedGroup 6 0x2e12356c00717051aa60038b808d37001c5c34695800e2e52348c00717451a3e0d8868d80ce437a345c5c90ca1065e03381b1028506560cb864f032919fe2e6828086ef019c0d88376838702240d2830f03860572336c65f06323faa1b5c5cd08c50d8e010802f079d070e0e1824683bb150c253851683872fbc356416b86d619241b14157808617f42f8816b1766055a0b5c16b00860a3c19e81bd0382469a0b5c429008617c42fe81c305f2430487685f903ba05ac26a85ab0f9a190c320819b01ea18e488991770d36243a0b5d0ed0f9a190c320819b01ea430431c911322ee05ac48741dd808643040ee44298486070e021828f069a20dc19c416f81c2432412b907480f302140708261007a026203bc7650d7a081a021c04300f2023c003863900ee06bc0b78021003642a45cd8b95011606bc875818102e244045d9800717222e148b68b811706017c0d4803b0386079e89080988387001c1298257230a2e3a03bc079062210a40f380650c86190403b90e30186070a214c1090f124292021c04300d201e45d9808f0c7217f42f88429035e05bc01686f105ee0d6c3f54653850e03bc15a442980860c4407a807903ce445a12cc08f03761b62121c0071725010e03c8bb30bfa17c417e804283cf011c04786430c8218e460b41c3833e43aa021c153008501e63e681e700f2070c1218c57000e2e54079912d188a31f403486430c8218fc1bc807718420a0402380450d2a012c12a8bcf176a096463b4243800e2e54079912d00d2190c31f8242854701a40d882e70285079e0f3807900d2070c07990be83cf079c0e18007172218e415186be84b311ac0b984431135079e0e18079225a01a4321863f01f2079c121c259048603e414682b083cf03e414681e70569096603480492151079e003835b1725070e03c912d00d2001c321863f0852070c5ca8c5703ce03dc12c807b008e012402286950502306c8bb88a084b3315c0038b95082609620f3c1c30852079a0e1c0790622070c8e2830f0ca618fc07b80690bf23fe403d84130b11070e03c8429062244b464b830f0ca646b403480770c8218e431e80c3018e070a329c047008a1a548bb88d8885301e421483108a6f0f2427040bd817a1a443ac874b0a6d10a6321808301ea0a3489680690c7e0ac4121d0d3050d020e024905480f31f34041807918fa315c21482430bb22dea121cc31190e13f462b8007172a0de461082290486315c61086430c7218fc622828104aa24a2214c079181909662eb8c8883cf315c2ec8c8082ab0194024807a80f3020c31c825900f23ff40aa911b18b9055604182590c7201e47fe815503cd0a8e7fe866e83cf020c12c80790546079c31c8ffd036a19bc079806508510a8e31c8ffd054605560aa866f00ca07741bc80f300ca0244321863f0cd90a8e31c8ffd054644a431c8ffd0cde0de4032833f034a021c0ee80610bb22eec61382290ca519be003912685470a5c0da80070bf217c45c8917500ca03cc41c80db15c211e42d5407980f246e2121c0f300ca02441bc824300ed01e6041825900f20a8c04886430c7e0e3406880c50d7e0de4336c2890cfe093a329c26101c243120aac091000e2e44079837902aa090e00e8045224a093a0aac00720362e4203cc08304b2001c03c8243171a30ac337865302a9090e12c8243054719b435f424380c2020c12c8079034a021c1218155175e038415180bc80f3001c5c88c4100f219ba1e3d1cb232509666098083181246b412c80070a6a2e2212cc1a5010e30145d4806101c202f412c868f17ae1d9426a8715225e30421c6c0910c8618fc87c824c83cf18e46168c4122ea20d456b8aaf064a079c3bb86c122dd090e041838d02aa090c03c83c6871b190c31f82850bfa17c417e80070c722e3c6208c2b18a22f7427e82d5071a26ca329c04500ca03ec31c8ffd0be217ec86d4155861e020c321863f050a0554345865282ab001c31c900302aa2e0203cc30f01f618e47fe80070c8618fc2fd8b9118c6019427e883106f20a0460e89bd04b62ec402280b3218601e47fc909d1796316463084b315911a2e12b89c08cdf0f1c336c045203914d6022806521c50f1e32186410c7218fc1428469078e0c3c329853518be328c12b84fd1379194e321863f050a18e45d88bbd09fa0e344de45358c7211044dd8ac104ae13f463143c78c8618fc142863918822ebc6288c4d09fa11044ec838d98360de6024901c838715a42a140838f9a0de404185fd0be20e3417e91d9038631a41ad8300871b06c46064379871a020c06a80c9000e17f42fc85f106f22e6c61b83c705fa2f9c16a86531896094401887250b46327c7fd85d519310f1e1bc86c301050de61c6808301aa03242fc85f106f206d41e38251006214d434683108a6b020c06a80c9078e094412682530cda44241c68087034217e431f85350e4a162a1e3c08306f217f42f8866f05fa06d41e343798bfa17c433782fd071a020c0d080d5019217e41bc91090cda0934128825300621a2c35f868d8e4a168c7fd468b810e17e42f885350e4a168c3544379a1de0c3c1bc8a668cdf020c0df81b123590f1e603830f0d8e299a1c6c083071a31f42f88007172a17e42d586430c8219bc57084fd02b2321c48c81b50f1206621c6c0830be217e42d586430c8217f41e382fd0d16) (ReplayFast.packedGroup 6 0x10f46c94fed9fda0c2280bc6070d9a3f92807c2a11fe9400e33b876e9fdb185c0d98fec9ff7366c0a48d809fdb076432d8fec9ff3196c7fbc6171fdb0c043194feb80d6138a7efc0fb01da3662008c3df00220efa607c4fd08451b3e029813082bb068c082815c8013038c220809b0d021b3c3858425084e00240098c0f02b6091a653c7490f01328e048829301b5327e14a821e993b0a3c19d4c9b822a428a230c05108c2172c0594c998e060d0a64bc057006532560f0825b0655324e2c785c90b9602da648c0d9018e088400e807a98c711d463142b781de02ca157c2b7018a0aba646d0670e09322e29680ad033d3226147833c990f0db45c68568990b1d243c74c818cba194263ec523098504d60848166825f04d400d812e98f716f48144c77898617fc2c44c7389424272632c4a10985318e1c183ce98c3172c3284c5f8efe19dc2f14c5d81e202ca62dc05108aa0df41db4c598e6e1e0262bc5330a95314628e84a10989313e25084c8989b170c3324c4b875e1322624c61f09c9311e30f82f6988b0ea4621c49f098d31061d484ca987f197c2af4c3d85760c9416c4c3b8bfe162c2c4805706fe0eda61cc49f098930de1d7858e8deb1bd48339196986b073c1b34c338d6e1e02618c3a920b530b62b8803298571d1c614c73b096d309e3079070984b0e942364c2385260ce260ecc1d0599308609484c897c315c45f04c1d8bd641c22a4c47b0a91306e253851298332ff41a14c17839a071c06d417d824a05f260ac6cd20e1304e24e850498230a4c8c34c0f81161c8a606c08d01da036a605c01b0419301e28f8516980b01440584c03886a10e41be81da972b03ec5ca4bff8d061c4a5fcc3bb0023004403a46d1836a03ec36846978d2e1a025fac527033d2fce02280b097df043c0cb453f8a7e129c2884beb836e043c0b345678b9a11aa2b0c5670c8e15825f4c0f517cf012c8074be3836e050a5f0c56f00652f7e253851b0a7214425eec109035e2f6e0c0816697b3038c01f844501392f5e15880d909252f4e0d8835103b12f3e0d981d8979b030c1584bcb81fa0ac213bc2770ca12f262958650978b0e1c1c28604977b02248784bbba1ba084a5dccac1076d0d661b083590ca12ede23883ce976b04c4295819a9767127c2614bb1851e03e41a882ac975f03f415a4bad88060f3a5d5c067037a036a5d4c55703b12e9e3ae8ba3805a04aa5d0c3550ca12e7e0df8142973b006c80d4b9b881201ea5ccc0d503a12e5e1479008972b155c0eb4b938a521942103c6bb040d2e4618781a502b92e3e1a6828f05692e3614781c10db12e2e24f909c97130b4c8b54313857a0c4a5c3c44501350cce1698332970b104403e427d8596422c381834084f709f413d8650970715ec3024b81a2ce1de25bfc37b076d2df60b8812a85f7068c08282fa96f7437444d499186f60f3a369c9910da52de680381d896ef06f434642838e1218ea13fc2830c9a09fa597c4030f092b86078845b01652b5631d870906852b061c0837f0c092a7e029883520960bf2538c0472035070e0b981c294cb1e044dec7490a911b6e070803d04c21b6a362c57f098504ee3629039027526ee08391bc9323199c44d495d8c3e0bd217dd11f0275070e08181c285e70bcc2fb82fa923f44ec1dd46d5820a04ea196c6d523660cb236dc0850db505be042816e877b02141de48c580c2454210ac06104291e1603590348cc7018c33144dd89ba137a3c1c383206d1df60448bd88ef7039c619477780c645ba3bac06b21411db62d6903e8ec714ac82846fb80d61bea3aec053041919ce06286728eab18e4816407580ba01d20aec08702b908460308210813b021404e4161810e058204cc0850131109604584248777018c1dd43c180c60f021dfc063077d085e030821684270184109413b80be04ea211c08b0845109e04584268137021404d42cf8c160b3a166c60b05990b4630582d08977182425d44b98c1212e225bc609096d0b2e30582ca848f022412346258c0e1892314c6070c5112d630484b48e3b1db438e46ef8eda1bba351c76d0d451d4e3be877a8e5b1df439646b38efa1aca391c7750ec51c2e3ba87228e131c2c38446f98e161be2374c70b0dd11ae638586b88d4f1c2c35347498eaa1d4a39fc7550e911cde3aa873e8e431d5439046b78eaa1ada397c75d0e5d1c7e3ae871e8dff1bfc39b40158eee0052386c7770e191aee3bb86ba8c771e1431d47818f0618ea3bdc77b0c751dfe3c0863a8ccb1dfc31d40158cca005244dc06121911bc603486f09103182c8c4486d8c2e18ca41bc09120c520d6029904e8863024c21840b7811a02da059c08d0165087e034821e8867024c2194437812610da113c069044d088e0348222844301a4110422580d20892128c09104a1092e048824a849b0244126424f8122093a289c6390a25145631c85148a2f18e428b45118c7214421e7c06b079d050e033814280ff019403f40b1811a02c2057c08d015d02d604680b480f7019403d4169811e05a20b3c08f02cd05b6047816c8a3318e428c4157883e055a411c09122151fae00391628f130124808476581ee405a3b0c0691fbd1d7e0038ba08eb7001c5cf4759800e2e723a5c00717351c960038b988e2b001c5cb4711800e2e42363c007171d1b0e0038b8c8d7f001c5c546bd800e))))) (q (q (q (ReplayFast.packedGroup 6 0x36a0bdc5030e8605ea5ddc49f165f187c30248758cbe410a433c04700f917a62f485eb222d21762938564904b129c2888c6309c91ea62b687a8903f187c26d481980663f8c262812703a114062998500902f0c742e680ad0509201e1cd83ad0065200e19283428fbf014405b47cb8c162cba12ec14d04ba1974319861704bb1f2c41c825d0632023404885cb050e07f443e881f0c4a1da48458881100d1f2e3ef88030b621f2a401c7df0b5a21f43f6c65d20511f7e3ef86150fc221fa3f2c56d0792169a3efc7df0fc316c43e747df829a16b443f87d78cba18c212ec25d10711eb65dd80748f2f181c2798c1484bb09743cb887e8f5316e42c4479d84c237223cbc14d04bd0e8e653854a84bf1974436425d904a436c0a6879704ba0e8c3ce87ad04be17143d088030c0e18ec3748de7232d097e30380cb011a0244014808f02b20b0c7528da91cc6097c31d86f9062a0b5410f8ea28f3b219c30886070fda1d4c3b484f120e11e6e04680270032023c098819c87471f1443a425d8f2e1f7c412825d0f5a1514303879d0a56033405f8093011a17042e3885d08d60e8c234425d904a097443384e90c0e024c04687d70e92153c23d8fe50ed21d4c2e085c710ba098e296846884bb053441286110c0e023404887a909d21e6c838876921161d4c440826304ba37223efc14d0fbe1f8440b87a1103205640b885450fc91f863cb86070b8a1e723efc7970c0e13a4412861120e21da43ecc5c50ea51f5e3b88fe510491e5e3ec87e10fb2053486d87a10fc61f5c29585230f2e05643f247d78f421f8c049808d011e1f5c3cb81591b523aac731849f0fca31f475784f902921f74675909d081e1f7c2208eac8fcb032405f808f03a63a5a3ebc607011a023c18d87c5033a1f9408d8ff30fae43c63b4908b232d1f863eb82c30c0e1f842788123059a1b9c37487370ee612dc7f9849d21e10e8e1d18496a2370b34887c6e90ee641c2880c08d01223a662e582849c430aec08f82cc9bdf0aec16647c58636023404787c48a6f186c29b486184020aec43082ca9bd7148c61c4de78fee1e8408f8802903f184440f4b2fa0622202432c76921162202430c6e90ee61f220a6c14d060d216e30887f38c0e1fca418c0cb0192024c19e80428fe71b343e4c5b10c491f1629381cf03351e763668ff2829b436c06580290cba087c3ce831b176a0d3c0e787f31016024c18d8bb5069e010c0e7835b0cba0234047814d0a5619440ce811b05760b3483385c10c1619920a6c08d004e00640488029011e04c40ce864b0a5a1484142820d029a1f1443087e3024608046f58e1b05aa38820a6c2bb029a20bc41987c382460b34888881c829b0aec05f801920361f0c37388310d4a1cdc3e488650fca048c24e8201029a12dc0a48dea8f87465c16581230f8608043f048318c161ba4418812310b61f842e3863a906302fc00c901b0dce1cdc352814d103a1f0c3f08201223a37aa40ec4eb1027127425b47f3811a009c00c808f10261fcc40e860b057a20c416686e70dd21cdc5978131102e06742758521096e127440c4b2f8126010c29586510b8218ea418c08d011e046c091819d0a56205a3cec029004e0b2432e90db0f3a009c00c812b019a00ac400c49f1872185c62184e10c822cbc31747a18126023c28e910e8f3b009c00c812b017e406c86d8091011e1fdc3d088130fe6205c15e82cd0dce1adc39b88010f3a448c049849d10322f7c88d881c8f3b1e7406480bf0126074c0bc815917be2062400cde71bd20d3c6fa47f78fee048408f88008fef1e6c09187a88f431e8401380190256032c014821f21b6032405f8093105e1ea43fb81d317be37ba3fbc7c3017e006480d8e988f43009c00c812b019600a410f80bf2036436c3fb87a10f2620c474cce05196e37a416a822f1c1a0d34704483185861e6c16686e70d4a009c00c812b017e406c048808f069e053488e91008fef009c00c812b019600a410f80bf2036436c74c87f70f760aec16686e70d4a1cdc890883106b60d3c0a6911d1bda08bc6f8511da23a052416a8e32829b053466182d5197520c60498de917be20c424e9123896e052465b5121819202fc41981d322353a66013801902563a646f7c0cb0052087c05f80192036436c06580c90122023c19e8def2203379c6fa4def811e447416a8def2201447666181491c9d37be0ac8dfc9bcf37bc1878de69d33437c01380190256032405f851b03a6032c064833d06523a6288dc4eb1c2d445e25b9113859a44463748740976b02340138019011e2ed40ca510f8942145a885c01900520832884c2b504fd44061948818a1f30a1406580bf056943d62b68604a1e3024c3f18bdf0fc91fb62e287ec9d3302340478db59b6a3a62877ce4f02e6377a6dace0d02e636d2869c6e921a543ae24b8468a1c70af483950df8126023c86ec4a70a2d41fe30882c3064241fa86dc0270192050a86cc0cb017e0ac2614cc290cc9435e327836ca1a71dcc31250cd82e636f2864c29103e20882863c28d2181430e0fb81f90c0943060f48220a17f03f424a4bad86f62eb2854c3750781428628f8c1aa0eb0384655506381f206cc06d505586b60aba828c0f9209f06d406d503f88e2124a3c3c7870ecd40e624e8502a06f12a426983870c0940d61e180329fd7019c7f5502d8882) (ReplayFast.packedGroup 6 0x19419b82a70eda45bc6b58d691ade0f9c6ad91850cbe019403591450bb234da8b7c06b00ca1db419b83d1238e35d46be83d31ac23c948b780650cbe45142ec8d3aa38f01ac032876d1fd60cdc1e883db07aa35e46af91850ab234128e0c7870de54616792916f8ad246dc83ac021002e062c0954f25804a005c2608d3f8a4a0eda153c7c71fd6155c8b783d101a6030415384928fd335bc1ea8d64854f1f1c7f582a70fd1340613083bc8327030400b81928fd3155c03287e91a0d32ae18e812a908f008400b91d48fd3155c03580651a0601941ea8d008dbb08a44624687893e31f2153c7c71bee3fac19b8459200a0a9c010801700461d7418e91c6854f37dc3e38feb0876116c22c86dd054e03440608687056a01ac03288468d0f1b7414c8df70f8e3fac21d845b08b20a9c19b90050fd2461418542a78aae0cdc3438cab054d0cde0358067066d32ae2a8802310ea1d72343c06b00ca1a1c8028355108f34fc69b83e11a751b7622c845b08761f1c7f5855700ca161442382a70d0e40141aa8cfa8d0f01947928710854f0cfc8e0806520ea32ac67b806900ca00f404e86870dba0a9c67cc22919f132ae0328caaa3830344032802304a6092c8e08cad04aa32ba8e3c3af026546e68698dee908f37dc22c87c71fd611348dc900501a22ebc2c2845b108d470612b82611a19211e1d787e981a201940108017004604cc18e824b0fd2211c6588d0f04b634aa423c2a1108d46e606880cf0672010a22bc025002e115c26083b6a3171944887c45909252f965f286c69e4b034c0348065004a44640abc1570e95388e8879196900b009400b85c9076d1f1e3e391b923b51f1e40291b922e221dc1e880d30182019443184ed0f8e388c6b083d323a1388e8dc917110ee218c27680650f8e0f44035838f225e1db471186288f8f46e48b8887710c613b440283d101a603041ef83e51e4a470406980c100d2161424b8f510f8e3ca2792c3d907be0f4406980c1092e3ef2402d1b922e221dc1e880d3018201ac0328f25100a218c2768d6b1f660fac8e348059e4a01ac032918b1ad6356c1f68804a3173c941e880d3018201ac8c58fb307d63f2424891d98a522eca8c5c3f910093c968dc91dd1e4a0ebc23d917110ee01ac032886309da47648c54f25a372034c06083d1092e3c9240dc5eb059920168dc917110ee460c402861f0de6206c7a6c769211637ba792c06b00d201947a68f251ad147761e88025002e0edc8edd1830c3621ca8eccd6b1e4b475c2c287c71e49462e03580691e9e462c7a64f259e4e0fd479251d7a3ae0fd41fb8fd0a3af3f241fc8fcc9c471da439c84ba9bef388c032806b198e019c6fb81491cad388e8eb83e507c639848eb91b907a2476489783d907be394c8ed85851c45476e0348e310f8f08ac3e351d9a3ae0f8c1ef8e5f1cba155c70b51d780ca333c8ec91d722e147660328ccf237247648eb84f910ed475e03291d7196d47660328ccca3af155c66683db199546e62a291b8a3ab0c6c09551d387ae357a8e8c4971ae947263a886a302a146e68dc83d101a6030424b91c8a39b15b42c5515f8bfe17cc2704d29a2be34a2390c7210ee14726241917100ca35d427991c910f5472e2df856d0b1d471606880c10b960ac28e1c50d0a8546e68e185ad090647141f191b9238a0f8c1ec91c309060f448b880d3018201a424b8f511f7a1614794822b0fa147168b891cb238a13cc43d51c589060f448e251cb89060f448b891c5239313cc27388690c36460a8e2c0d3018201ac8e351c389060f4406980c100d6470c8e283f9238f125c7e451c587a2034c060806b092e3f328e1c3e307ca120c1e880d30182470624b8fda8b53422c16845a58b5217cc2d251b9a0ba18a274ec3d91f0d064e0c980ae9b733a740b98db8a36f1604328427788be09da625c49f0a52312a8dac5cd015a11b28d9c323211d46c63b4908b059543c68788628a35f32dc655817319d146b68cf8d44a353120c40d51a78dc6465a001c01300062fe28cfc3df07d63e0a5ffcbff01351f5e30c82ff0fad466e09184ba84fb0aec13e5193a116463e381918d854a0d1a799c06b00d201946908f099e1208d4799518b80d601a403283db07ea34828c4c229045634ea8bac0d3019e01ac0339174a30f08bc0a58e1e99b7336c0a38cbea30b185c8c14ecd80d23b328c1c06b00ce45de24f84e0a2eb13842538542a2e33fac06980cf00d6019c2a18617094e13828b7c06519f904ee09d8216937b033c06081d90636074a3c7c659137a1e3a8b6c32521020d048b1c7090f21457e1148d3e99170c74645515da1160b328add0670ea1454e328852b0a5a0eda8a8ccf9046233ea8a2c0d101820ad28a0c23304763b1a89fc5210ca139067208cbf0466389a89bd111232d44d6117822b1e2944ce00983c0a26315b42d3512f81a6030424b46638cc6084a894c37107aa0eea893c1df04254496098812b224714ac2614e63808a398a890c01f004a00ac0188fe3098d447681983cea22f166c8604ecf9dba08bc767509d81ae031c0ec504386fa10c2285c50b21451b560d186d49d5f017c0d586929d5712a41c586049d4b147c216853e9cc703ac03d4de7876a014c2c74dc9863a066c5fa81092145217660b885c9b5336a43cc81230f4d36a6090811f0ffd1d0e03482210052)) (q (ReplayFast.packedGroup 6 0x16dc3d951e78c2e136a8f2c6150b4147862ec8e468b5316a43b44501893a14028efc12523a547762558604a3b7043c27251d78bfe04fc08c51d5827e12ac08c51c7a38e2dca8e9cdef23a332341a351c78a662dc28e1c02301a209428dbc2ab051146d606a81d88933153c24c86288f0f1e1c838448b81a200ca1d3c48b074e11b27a6cf4d1fc946a660c8fe4a3170ecc8c2c20b0b1d392e72186571c9545c683382cca2df181c3048a44a2a71d4c8a0c7690de51fe601287f8a25f139c2748b3aa21f0a9462f50ef85160ad23d2c0250f49212e012884aa19b03140618251005a059a83ac1090265418e25b903f8bda0b3280ac60f18291b3636686289fe72fac2724dc98a4e37225dec1a5177905be030816e9d9f03cc03f4da7a2823b3a008c0e700212f4e23d8da6908f03e45e947c7807a1f1a153c3e5108d064e0c982a6970f038c5c34fed81fa40fa781c28f20c507ce0f98f02994f06ec6534185837606120afcdeb02bd3f4629691b49f870c948404be3821e2f8a5cac1b5172919ce07786728eab001c3aa4fb78c7205b401790e901ae10e40dc80429f6b181c7f9450b8376142a799c65b10d93c960f4821e9e2f207c3474f09851a0892781c2dd04453c060f482229df7178c80186289deb180c17c4663869e3fb2001c0030cc53bc60e085429ddf078c10b4ecd8b8a279a747d0ef1d613a268668ea09d0f148c2624e7981fa03e42b04da787be39c269fc61d1a0315b42d049798b6225e2285c1170a152fce0758bf299cf12842894ce5837604d2671c0e3077933862ba803288470dcc21e8422906f07c441b4cb39e1208bc6d34ca788ee470a4dec10f21a121de00f837d2249155630d85a087270f9c222803f01c60dc48948713227a1c3439a839309d6121209cc37117b21a1489e83ba80b7074c43a81d0804b019c1e8813919c6016c01283e307be3a34897806700b6338c09c802507c60f7c74685551d1e155c735402580ce019408d8ce707b60f546728ce1004a3fac03380650aae334a03bc0770d09218e0c180b0900b127425a46dd83be1b72345c52d0d150cce1ae830a831f329c2a741858a1a05a202dc05b028a04e20afc06700d6138c06980cf030900961e880d3019e01ac0338025002e138c0af83b7030b31442a1405b8272051c02d415f989645c443184e709da21da080c3470a9e1d24383405b80ca338c09c83d1019e0304683805b1ac20f4c6ba81011d0e0762080c11b225e156c2658e7880b7019409c8d0700d234943ad8ecd02360f4406780c1004a005c7448d7500b6074c0ec89bd06be0d3c6ab82d522a60f4403480670c96201426291a90bea180c17e405b87a204e408d8ecd00ca341c3ad8d0100b60d7c1ab815f0ca1016e1e88d0100ca04e408d8d071d1235d406780c103a2016c080815f98722012080c0650eb634fc328405b82e2019408080d1019e016c011818f030a0c746598cf30496021407181a31a5e2ef40af83331aad3b3609c80651d9a05140a38d4a9d9b338c033806519ba0f8c7404e899d0e44ba671c13919c60514035806702963a22745c2a1068d3a1e2ab8fea9cf3073c6d44e719ce20fac1f88fcc9ce33ec41fb8fb69bef063c3284da784563c5a671c13900d601946b5806500d6019c0a38ce29a7f15647f548698a5630e2431c86309e621a2680c025002e148c69f4cab8b122e862ff84c8908f0f748e947c784c202723d9c56d0b110d761ae8ba08e431c841fd476d8dd20b4209cc1390aab14c47f544578c4a423416642b387c20fb46ad42a7854e3ecc1fc8fb6854f0fbc1f88fd083270f641f283e31f8904e61e880d11bee1f1c153855508ae0f7c1ec83e3032604e41598f99201a15a2159c3d107be0f641f181930aaa001c06880c10042005c3b68e8b0ca21ef48ea82b28edb034c06880c11f122ebc73c849283273c947e185511f7904e615384571bee1f1c2aa876d027241d42b441399bee1f1c15384570eda0f8c1ec90751de237dc3e382a708ae0f8c3b6907507ca3c0c6fb87c7054e115c1f1876d00d2019c09c8e7b1cea16141178e710f7a064c6d382610f651ef60108017195504e66fb82a708ae0f8c83a8edb1bee0a9c22b83e320ea3b3415384571d0e1ef422d825302711ef6153822f1bee340442387bc9d0f0f447774d01845e1eca09cc3e3087636f411780e507c6016c01a809d0d0a199c2c28ec503be340409c82108edb15543b683e307b2001c1e886511d163f0c2ab8ef08edb0f8c1f283d907be001c7ed91b71f79115e6fb87c7054e1554035806708ae1db41fa81491d0d1db603591d7000e0f447e483eb230a3eca22bcdf70f8e0a9c22b806b0aae1db477a4eef81a60304249476d854e0fe43e38df708ae155c035876d1ded3a2e06980c1221d1db615383ef0f8e37dc22b855700d61db47774e7986aa4054158476d81820f4406984930f8e37dc15384570aa21554003858508b219443b688471cf23a2c18e87b30f7b0a843de4e8b9bee008400b812a9cf30a641178f328edb001c3288021002e47540358067228a052473c44578aaa001c1e880d3018201ac7e783ef07ea3ed47e584570ac641d48c545558eda0f7c1f185551fb2157478045558ab2155477d476d9d1601ac0a4876c9d1701ac0338e891d160fd42aa8e868edb3f3c2ac8ef4854f1f1c6fb83d100d6) (q (ReplayFast.packedGroup 6 0x3ebc1878ebea6ff0c2c121535ba6b64a7253bcab1065229da958cf451e4208ac6a54b29a5622ca45b1537d82ca145a9bdc235045234729bcc6d109c53da66a78f69045e3d229bbc80726eb187c25582c70c094dce2958fe30066049c2625371815a098a9b7c81f26db187c30182f4a55713a452f4af1a5562bc458184e7161d4aae95584ed09d22baa9b5ce85028a355a9b4cf2f226a34c29b3c055026129be553832914dd4d96192832314d14d8e0a08c488f1b1bbc3c653618a4e482a9afc10b021a18129aec5b70c2a169a9a1d3431e5e08cc698535b836a06629acc52d0acd4d5e2908510a6ab0af415d8a6290cb21943795353854a45b29a8c605022213829a7c47f26894cf623e933ca69b019c067833905e54d2e2e1863aa69302840cd4c17982e036c0508dc8a68f12bc28953458b86317a9a1c231047634729a0c9f70652281299fc5c30fe52c66241848116314cf61c884e71f7910ae2348c03085640aa99dc4f109f22c9a99cc4510ca14cde30d85a2a66b13845cf84da8fb700943ed5333818a030c19d533187921062997c61d0b454cb61928340a6570c043184c2b9856140a994c4210e65425e30a865b212d4c9e246848701b519ee298867aa64b14ac262532385764c42357c11b2585040e08186aea6234c4426253219716276298fc61b0c0a33862b98ce0a63b0e74264531b8bda140a3c3c60f0f0d4c6614f823ca62f1c2c3405315a22212e2989c32515294c4608d9072a41f0aec907530f8b7640a2986c4eb0a95063e240818ea3e313ac091866520e61cec8f84e7b828a39ea985cfc320ee4922984c60b22ae17ac8394245848a178a983c0f3033d4c161a19303991a0b32980d08b0d414bfe26f84e108f2150a224c47f08914bf60cc819b009a04c297dc2bb0f854be62c4805704192ca627a8b28a5ef035c24852f589de28aa979c60909d6063a978c0fb03b2035c24a52ef85420a7c4b349c3854a270a80ac60720294bb6150829f12d14bae2de87eca5d30e3c8e552e789521812972c5b1053e3bea971c01d005a04c2970c7470e76201296fc2a512514b7695d92db80a2067296cc8070b1142c685883b6a59b0eb42c649c9a59a24ae4e482a512554b3615092cca5af185c96ac5b70c5d4b4e15d92d1824641ca967c12305a14b3614f896aa597129c30252c988ee10ca95fc56d257d4b1e091881ca58b0f2420d52c3857641ca92ac4f124a94b062b6858ca57f0f242aa505da0ba41c295ecb430b8e279a775ceeb13554aee0cc819d01da02ca95cc01d00620eda95bc4cf0c09305631d86e9059617ac60a52b5969e171c4f852b3a09a136a054c52d0b92007c05483b324414ac627584ef166d4abe15d861105ad4ab63479000a5574aac57e429b85360d02955c4f315cd43ae0468093017e033487552a98902120c51252a789024a4a952c5af145d4a8e30386cc9dd7171c51c4bb5817e03240ec8bb49dcf3bac2a38ee6a54315c40fd529f83b2066a839c60b20e54a760cc819d01da0762910d22108d54a6e23580f1092d4a661d7929786fa10ca94ac60f22354a4e27a818ea07f40fc28152918c1e182c33291a109ee41c24f6c5c513d94a3e2db8634a51b17144db528b83960da2944c2b905954a1e10082caa50b15c42b6911ca50714ac5d951fb8b9247ea940c11b189549b6295926ca4ff40bc106450582a6141293ec12502f149ee1009248a46b184491a52798ea61c0c1a352778b8a27d2632c51d18c949d61d784c2a4e70df421b52718b8617144ee526f893e479a936c3af176547661d791d88b5316a4314526b823630e2934c60b1865499e08f91eca4cb18742ba8604a4c701cc0a8525f8bfe17d492f51718c0e45c2930c6071829497e10d85aa8cd319a4838525d823637ba8b8d2350cca17ac8b8525b8a3a128402b8053099119d633a862484fb0c9413e525985320d1a84ac52d2129495e37485eb0595495609191f4a4a703b40575113a22612ea616c5910b160ecc61652518c1e48d28d8c4a7103d43d630f90f49fcb46c47f2524f8e821a9c0a8524d8e821a9c0a7524b8c360f2426d524985760b2a3b6c76d0c75491e2749245824a47d2921c04f0161490627491f58bd247d28f6c32523d948fe3c09031059a1cdc91ec5ed097148ee07880b0a473054c60d5237a07e12e291ac60b182948ce1c18475086548c61928a8ca3630aec8d8522f8ada48b630d8604a4570e2408b9033087148a6294844d08de130c25184a108713c5e78b84e2a44f11bc24b52258b5241c2911c0931fc6130c262837d024e00ca910c43908de11b290fc0d7067530860178438876314a41d88c2099030c64640521d8906153a42ac02510a920fe012883ea4370c948d44853804a214a90cd1cb0b21485e016802f04a2036421c520181aa035c90052158236465a909c02f003e04c2167c2bb059d48461d28fd0a41f048c166520d8c1e19e2905c65b0ca148262548032a22b44548384679824619e2903c38b0871481630d85aaa1c7182c8715203a32e423684686f283f307e40f5858aa40309440188438a3ff17fc2f984daa3fb16bc31151fb874a1ea28fcc1b7021e05a28fbc325140147d683891f38ed2418e845873920c547c62f684b6a3df03ec24b51ed8dc637ba40dc7530cca1da4833881b0c4947ae7558438a3d316dc2b691e48f67) (ReplayFast.packedGroup 6 0x8ac78e4f0d9e1a08d479c548f8c8618fc1408be4a91b0a94493548b8346334aa18c6390a3a19420b4c51b0a4e05a29ecc52b2861011602293d8a913013c62e5487a7460df40215485893e30e4a41c4c329030154825547f9bd6148c74bc055098536ce30887c8840f3a5c6d9400584c2004c00282070d8151f62e48590a8f704240868512a8f314ac264547781be01d28b1d163100551d62af80fb0ac53a6e30487529b6f3a6c0b98db6a8e7364c6c48d9503be0dc41ea94069d2f05cc74b5003a006178aa38c5c518bd01de01e826100ee1f1aa37c5cb10e90ba6112822105d24262a36c02d049d51ae18d819aa8d313ec0b4546780aa04aaa32c5950c09518e9af812aa8c33edc34d545f8186035c249529788de4a5aa2ec5230ad1516e1618314a8b306ec0b3545780ae0e840195455a15e15a2a29c049041a172c2c4545181e606c40ec544f91e614cc478544d81ee104c24b8e63091e11bc235544b8cb615a2773cee71dd146962b691a4a89307c4148821ea88f3c9402480c520355116a138225022603540a15443a53a06c40cc544181e607625cdc0fd173550fe24f84de87170e2c28b85130b1a50f61be92c8a0d341a4848543b8cb640a2a1cc6390ca10e2e2ff85130a2e0e2c96454378c0617dc26f49e993d213ac4f9543589ee13c44f1543388fe3e72a18cfe309854ace198816a8e431c84311432d89561382186c60722a5079618681e5065a0caa815d02b256550be02b8f10a85b196c317542b8b862612368c6d108e2136a6fbc1af02cd06460c88df6a85317341575427a132088a3dac091011a09fc3da54258b362eb2a11c0f30ad150861ba83ba830b043c0c25413a8261c0a673c51d19cd507e7a282d51efd50760728074a83741a40bc5419a0ee465aa0bd163191950560ef9406a8272fc4a065411824a37baa07d25d098d503615e8314a81713dc9f8540987b23f029e6c337019e0084328831b02cd3fae06980cf1fd6150c9e0c3a918c919a6274866890f7169443d8feb0a62183427b866890f7186c30b887aa007400c312535d8c0217cc17c48738ada01ac034935c909b172c5d0858e8b4b21cc034806b0b4a00942dc884ca6b30ea43d45347a18609428c5c0ad26b1461e2e6918a986f172461b47c781c21f1a7f6c4071fd944ee28d93c090ef14849a344678b964f32232c38910ed0f861159186872b119c3258464808301041f0837109660e52854d0a9227645aaa03c91f042550160249084a3a347448cb540385560aa406d540180aa415c09653ff823e465a9fed05726cd4fee023807aa7f304948cb53f780aa0eda9fad069232d306660c8624a7e70af49f8c11f223541be24e8121096e41bc8485303a60632329f7c5c316a939267248d4b028a3a029f6c289050e0aa412853eb8a6642028dbc0a1236d4fa6025807c9eaf023c0468f56a7cf0234049846aa7cb023c049851687af064c6b083d71af94f8e09f915ea7c304fc9efc4e1272e137a9eec13f05f14f6e6ac93688d57180c62342fb85f61aaa9ecc0eb01654f5e2b783a10b1114fe290853ea7ab16442c5856f076d122e065848a909f13dc27c884ea7a743b402153d18c0217cc17b53c58a424f125fac31b039e2fd29abc1c1067114fe9ab85170a7e06ec06d45a78c3a169a252c4a1094a428a9e7c43700854f362b882090b154f2e0fc8250a36b03148da53c9835e428a9e3c19f0336042436753c5a1be4e5401952f7a5ee150a973c61f25cd4b867958d7d04563d4a280d2e10a014f0e27b8b3ea78314e460d4c758e2231d435453bf857a4eea14dc20105354ede12a8340a75f0e8425184c8a3bb186c8ee529f83664e240ec4f5b8c92067a3cecf550f3a3c3a6edcf5b1ece095c6ed47dd8f6a01cc3ee4f57817e032494f4f1181264eba6e5c639276d370e6e18f571ba2096c78d4dc39b8609541308dca9b87370c12b8f10a77b0c9419189aca7770c8c18a4be58e22010c5f286bea7730c2c17a53b79ab22cba9a3c165268d4ed6145824c965f129c59741c98ca207240cd451583ba145297bc0c325ed4ece7908ddb04c23d9a9d8c0570b1131d68678c7504ae1b1a5c3c03f170d4be630081ed25f106e60dc90a2981700b4605517b866e066c0cf808f274a04248bd805500864ebe1be8032a7234e4455c84ed15954e462749390a75b10dc2b7837d0b1d4eae70b8e6b1a0f051468353a9852609425f2d0cf17c94e9e3ba84e0a74b00c401686392146438406b93a3a232010a9d0c38908614e7e37182caa2df182c8b7539da2ea3faa9cdc29504414e6663192c909b5040e1878102a72f11e41e74c3d8c2630f2646c32306850a6e14d8c8d11010f5e1eb8d6aa72b14849ca4f9f9efe195c7cf5395895e05949ca92c90a2d4e5629093570a2610cc0b29032a727058c289536b804a3cdc3df5365a6d6393a89ac61d1ab2181253bd36514ed25561918a5a878f25541e34f379e6e344489a8f06a72313cc55a538f840222029c6cb0306462b429c5c1c109c54e2606280c306714e1e7b38f2104aa3d6a9bdc2df09c14da630f91dc9ab30b146ac534d80d203449a64ae180a22b827b8c0d7079d3d2e25393569e6f4dec9b44d59858e00ca69ecf711ab208bc7a54d279a7a3cdc11d8d269a7b08c41198d3c92ab0c941948954a70b00943df538389e213dc59153819ebe)))) (q (q (ReplayFast.packedGroup 6 0x4b403284151b32363c80e801d00360a8c116912b04420a3410b512b843a4de2116d01d003a00346cf813b1b2a10546cc90af06f2003c9608222827704ec0068d9f225608b4007512b88e22e5e2ea8d98845b00346cf812d01e6323c10bc5d71b1904ee00780f301aa52d411083c900fd003e6c4800d1b3e03cc0078d8d010601fc80d8d87009608b46cd85d528e610246cc400fa70600360068b971b2900362058ece801706a402f82d50016450c8958667001e085a005c00b001a04eaa65c07b19510bbe6c082ef1b2153260f0822b0425531e0a18d8097df06ac0d38d811b062fbc6c254c58816166c64883cea9870f8c6cd54c18112450a64bcac1192d52fe2ec8d8ca96b07a4a5f801d00f6102c0fa94b4a97f03cc6c254b5880a16325cbd4b51b022e5ca5f8d8c972f2fa46c98d9b22521c5c86a80831b0e2e5c14694b8972f36240ef82171b1e0b541ad8b971b2152fe079807f082652f62ec8d98a96b03cca5a8d992977104c03f54b581e62f9c0d883b90bb23634041901d1b36361c00c94b501b252e680494b786b6363aa5ac065191e1a746c494730eee362a03ac0e700e910562d680f3077211eca5a841500fd52d6025901ca9670b9c6c753db88ee4f6a335c0890cd54ef63b293838bae367a94bc231045208bc6cf8d87195217643b28d9881d303a411783df00053c1622692968003000478247ad9b0213546ce4001800200343d6450d821e14348514fdf8cc6363a48fd13d077d198e6c28197021e247c6c18d8d034a364433185d91fbd247e5f18d83034a36146c880f90cc51dde3bb8d9f045a020c6c34777a9520f445f48d93081636541b8891f0eee0b4c1bb8d84a3330dc41e046f58dea50320aec6d523320572955c5b90b96472a737ce6f1ac20f7c7de4e6f87a60f646ba4b299652399e27c9382840f081c70549b98646256a4d7d3bd135e0ca44dc4de9899a134c84c4cfd9dc633f40a48e669b4b29dc6d283231a360c949554da594de13a4539ca7306522aaa66cc149029637a265eccbd028e33626d0cda104b609546d24da19b42095c73754b189d22874274812511c950d658188eb024a288a4f4d43513d152be6ac8c46a72705044d2c61f09bd22764d2889d024622624d2c11f024226929a1c12f00b145462909392a05b40b47294e59a2a239642218d98a2a3111421e8d969ed3007c1e74f238e6610842124f05846631b2720c30b188d08e611c8f231e9208ac6a74239847208cc1168d1084733c1c11c8d1c9c6f241409188b29b4f4d0c7b44d2b9b4e45446844d1b86460c945314d0f9c82343c668822f1c6d346608a81669a1f34ac1188cba9a17346468d8f051a16346468d8f051a1d255619289549a37346411b8239045a346a685c2311a1552b61ef83d31ac952ae07a8080a95303d403f523d824a48f483954a786463fd2916c49f245952962008588a60712042a75163892a1072853c12520e51fde2e487f69d133a2470b4d27811a023c295946a996313c48fa4c41823e45c23fbc529075e4f9a3f0c52318811f7615e87c2825b1f8409647d3a2c63f0a096c12d10fd145631c80cd0192024c0478514825b52940158027003200a42d687dd223a40a4323812d0f27127c853412d819603242d680190052009c3ee80cd2052197431e87d326060ce405f8093011e191c0ee9045025a1fdc1808793044232c480d8d2b1a4e195c66153038cba3d5a3eec7d30fba1fb42d690291eaf191c3248f568fbb18543e980c90b5a1f743d0849f0c5e4bfc32394849fdf023404886450c920a1a3eec7ed017e032c15a87ed0fa60064013812d0fee4c0c7f780bf0192075c01485ad0fba08348808649205134ae119823b1c4d1f7600c80bf00f60234048827f196e1f7443e8d2aa607032405f81d70122381a3f6c5ad0fd93fbe1e494a490fb096c12b8e1e8fa716b4a1d87d290af17347f747d390fa52941e488570b661f4a807c5c5201d3a4e04b844a9ce30af49814dfb8b5a0f947384dad823e38223ddcdad1d2605cc70147b9823e380a3c9c7bb0c32009c00c87b90f2604aca168bb50c9218ba3c9c0c9017e02340478dfb0f260654a1d81d89bf7032405f8091011e05c408f81d11bf6381c1878e0c9e0b08cc11d82391e0943ae06580c9067136e62e490eb074a4f9a6d7c1731b5d32c606580bf0b5a0ad43eb887c995f36e47084cad995e529c65682551961529e12b825b1a1d529643f91e910f134ae04680911b16361c12a8d8c9a1b03340648093011e185ca16862f0c8e1452657ccaf1a1a09846954c2d8b9230b2a51c031005e0b22a2cc5c90b112e8629483af174230da8e7c2870512470e8e1869c885b00bc2568c0728b214420b1c31d015a17340b28163006610b48e78816885b17341549403085a144436c8468a30b172c1da9184a9430a1ca4fc0ef016152762b88209186d48a61d78fd12452462aa09c32328263232a4dc08306d952660d98c46a92f05c45ff50d38c22434c9245495839e158aa10c45b18092ffe071942108822ffa60cc6111831524e27b8b5ea923242409188b69f03187417e4e839e923a0c16a8f8097930c745e453db8712142421c53a199ca144205bc04d016d3a5e74b8c38a4eb172c2c54f3981e6074a786c52924e934a69ed803288c3129c9d0419188c2064268ccf0d1a523462786cf0d045e) (ReplayFast.packedGroup 6 0x3946c4822f271637a2072c003297a000c09d8ca90356084c11d8d9f1b1e101c20680e51b29084e1e8938b027632a42eb8d9f080e10346ca8d9306e200e45fc41ab80064e0c0d5829100062e941098d950b362edc1c3822d1e024b9c0f98d8e845b362c14c813b1952361c13f82350459084e0d582910006362c14c813b1952084c4bd83d91b2616146c3827f045b09544974213827632a411a8d871b1e1614072cd9301ca366a0d5c06900064e2c09d8ca900ba10541098d99216e365c045822d1b2a06ac1ba82351b0e363c8738f2505ce36446c081a9157508b61098d9900d2105423880db005604b46cf859b080e2eda0d5c2131b3201a420a81ab1b3a11cc3e780da835704ec65494c30116000c9c5813b195206ac5f6421380060a64a5f40039b1a000c6cf8275042636641168d89051a166c26c431785aa531a116cd8d045a362c1098d9926f204ec654805d077602248a186671dde1a4c36b81e3062e0a3c12383291b210eee6c78d8d171e453a18bc0890d261b5c36e422d827632a4116822b0e3108b61098d9926f2363413a806b082a363c18b869d045a11e423a8d871b3a365c0ef808b224e43541dd88c4862f363c1098d9926f2363413a806b027632a402e84151b1602248a3866721aa0c5c3e780db08f21a4c6ce83bb8cc63abc6c043179b1602249bc813b19520174147914f228508b61168d8c8427363420a80031b3e09d423883171b12084c035869d1b16078c20384970b323fb4157942904a60eec360914b22090eee157813b19522e94a648eef1b0e0b4c1388d8f24160c0a18bc28d0b361d0a109c0031b3e09d42388407174a0a8c20a806b0d3a362c2cc8fed0876078c158828f0426364422884591b2e364c1b984250e4e1cac33386d71dde0ca412342758b2a09d2151c4930b32125c2e6887484eb0efc0018d9f062e0a8c6ca813b19520eec6cb86fb1b260f646ca80031b3e0a8c18b83bb1b2e1bec6c983710e2e09d46c246fb881a51ca13ac317027632a420a8ba504560abc13a8d86877736541ba86fb07761c4c8a582b5055e0a2c129910d1b151c5ea03941503c6361c5e58d8a8df704eca618ca8877f31546c443179b2a366409d8ca907be4de4151805d0b2a0c5c6c582b51b1e0a3c8a7891f29810c5e20a91450d390a8e06c900c84272e941ae8d8e80eb0f7c03a4003800604ec65480671ff5000e09d8ca9000608cc6c483171b1d000e0018d89027632a40068ffb05463612089d0990441000e096813b1952105408980db077e0a3c6c8821300063652109c13b042632a2089c12d027632a420a80d90226000c6ca86fb172d000e1f28002822704ec654800d082a3fec089871721aa2e240a14b858096406a3bbc07b19223da238ccd8d1b0e08b6145822c8dbb406415846c9882652d2177c04b170906ae5f781ab035a0bba26cc4d90baa367a26cc4d9225516662498525092d1656a5b8d84877f32a49c58d8d051a0a2c6c48d8b0466451c36487190b2a36541f283be8b2b32a49c58d8d051e3644109cfdf1ff5044e20a80dd26f23664096938b1b1a1bec06d8d9508de044c1ba8d96822b428c6c1411387ca0eea05cc115022e167a009cd911946362a006c13b19523fec08986c1002602e46c6828d1b1201840878d830516362c0f1800d010e414c109877700de32a2089c10f1b06004c05c8d8d051e36441458d8b061e0a346c481e32296091a05cc113022200b45d280b91b1216546ca859f027e088a2cac0b91b124e2c36e8ca9005a044408985991b1e043c6c18111022600b41738595044516665d2823b1b3e363c17382230b32519236ec013018a2e7205cd297271600340878d83010e02e4654938b0dba361c2ec93bd1b3102e60068061021e360c0439143227a1a4c86a80b91b2a44cc10940b9801a043c6c18087002603640898111005e2e9463683d10f0a367c1fc8d9a801b004c06c810f1b06008401380b9034e06946ce8d851b2200347818295195236346c4822f09aa36546f4d4c300050f0627d8438802710540098d91027e0cf2009c021004e105400980dd26f2036c6cc84731e45004e0878d83034a37a46c48061010e450c89e8fdf1b2a46641df83c11b260f4400988c527d201cc6544fdf89aa3c8e32b8d9c9bd352cc6f4459f8b3a167c3024595974a021c30d86050b2a367c1f28fdf17d937a6016821e96f300b41284663835a198c1718d9089b32e946f48d9d1b36151c018801d283a0f3ca1283d10816364c6548b79209a129c84c84d91ff52de623d8d971cb22de41b98f22a83b031c1e294cb07ea2ce292fc2c524be49928a7cd91035a36746c280f91b2206a46c081a51b06043c6c2841506b6076429c90a297970a2c5e55055845e5072806d4b91b092de69bc847b1cb21212072cd8501ca36245bc92971b1903961b883d5077644f403183171b1a03947fd82e72892198ca608d8a862f0c5c6c24b79801a32a407e8415174a3624806822b1b1e361c82a835b04eb09d41388b78a01b36246c7900d20aa0a2c129914f1b150a8e1518d8ea96b03dc03f537981ce4de25e5c265179551ce2268492a71703949bccd85001a32a2895c59b0441105609d8415195106f60de938a882b3fec0d88d84845b0994158421780d604b406d828f042d04ee0068d84801f0dcc212400d82763654007800d1b3e)) (q (ReplayFast.packedGroup 6 0x48cc8f3478f8b8640520bbc7ed14ae1e3c0bb47ed94aa0964528865d0fda4c3c0bb8a2f0ea2120c38e8da09403184c52a820514011e3e3a891a11b3618a20bbc25914a2152c2a785310a6611ec2418481149628bc51c851f1716290c3c78a570c1e37143b491a10d661ce40bb478f8cba4c3c52a46c18a661e3a1a0c25909ea294216cca0123ee3abc309825914a214c42998a4b0c72129c1a087050dde295430d856d0c0a0ae416c813709bd0d0636083409d5f250c9a98a009c6f14c43078c869b8b47f46e28a2e990f09645288c8714ae3abc52a85b91c6d3abe52a8c8714ae186c680825914a20f2471bd05f145d321e52a861704b22944404880b0b6e15b45088a2f09ea47a41e584cd0c5e191431e865d234a1ecc3028a2100ae356419a8a0123ee3ebc2eb916c942315b42db83c923c91f3610d81fa8f9309642758a508d7716f4a16425984b2295c32d8dd2848b170c12243178cbe149c18d8c87062d09666cd82588857149c83542598c0e1f2429886f323821da418f8a110646288432f86bb039e004c8a9831b039e149c3e488090b8217142e187cd135628e431c82a9015a10ac12c819a8d77181c35d87cd0ea537ce2b68c368f931f5c32d8a570c1e197c5108943054a1f243b9870903fe284222ac60908a91f362e187cd0a4a28e26d0ca55128601cc1fe83b923d11f5e6f98a211c9222d471b87d714ae36842918a43025e04847578a550b6e3982757c4ef18f628ba6d0cdf314421f5c52b8e49116a51d46d08a43025e0484a1d8eaf09de16f45174eaf9286295484b8a2f00fe01cc6664da19be628843eb8a5721122ecc6d08c388faf37cc5108e491c6e1aec3eb4e778792186c736c49f09b51f5e3038e6d1356172c43a85250fae454a736c5c5061938de71b8d9b14ad392629394949c6f16b4317861514a937ce19f8df30b5a366c52b90490c5e18641804df39ba6295c30786251bd31dcc3848c8d1421374e96b8a549b9b4a946e2d1fb14a9368e2e983409b43127c6c64d9f8a46157a0bbc6090242367425b8813097626ac24d8a4b071e1734289846d02a602540bb4d9d8b8a19926cdc5b112851f5e2e18a388f9b17042e2887513551b0615289428d7722d431c8fb70f9a28440ac8a4a8d072ff4646427584ea3f22102c5b70fad0476a3a84930abd01e609284ba802b147c2e4842f073e11aa002c22903be0184130803d010a1b0400286830d76005403c87c7040a0b042e1811d20e5366630d84e09b2f25740a14d958a8245426c9c08922b12f2e5e58da11b453646250853922762f7c1be8d8f97d613726c6c55f255a158a6c5c0f903b13626a518bc49b0f138408393349b0b0a949964d8385ee0be414a81129b03047c961418f8b86063a614c609185135ae30886e58c0e1b924e9c4eb09ea274c2de854513d133ee15e939e99f30af4327931099ef13dc6134cdd8e123232654c60b192f1d4c3818c8c9923182c8f84c6d823e048c4704c5591020b4461ac11f02462342619d1871b9530c61d2947c97f3269440f813f20692fbe8478bed8f160c565f8874526360c525e5c0951b4239b41308e7684af025412b879c973303145cc4ba5805a00c461692b8973b38dc090811f14812e5e8058b89082d2e3e32786490ac52e2623784309577066c026819893e7014c027819c93bf02fc06481d6923f043490448c5a74243723e7cc3321211eb6026923a8e4f03b438cc04d0161091623f82448e2f1c5c38c8cfb04563b1a38cc23519f11c5e7618cf7045e3b0237dc04900f91b765f0858c8d3b170c1864693a7c62f82335c56d0b724b32333c64708d9198e08f91d08b2b0c740cc45738ae60f2c2d042dd85ba086c873948726d2325a26cc11f20e511560908c2888a300bc00f812a884f048409188b0884b1094480811f147910960908123115d10564f9848113bd10362789492877f024c23b904e801b00346e98dc504aa37321ddc48903b50dd60d78f3886e339241b88df3029633721b8c149028e330218bc65f063630d213ace6f07d635aa123c5cd0925000e0348002845b03f4809421785764fc210ac125226e12ea109c5cb0b1d06b62f985f5186106ae83b908082b7191c322846308d604ee07880ae822b17349b840e590f64e72045c1ad0e4500e622a927280270c6c1b4400d801a3d6412d8f1c801b098412b8f128017191c7ad400383d2325a000c001000603e46c240039b1a52f400080fb1b09000600194bd0002365c0d58d9508e21054035800b002600e46518d8b01ca36240f18003027632a4117800d228e1b048a58421048e124c21d842709f6056c08a40138002365c04581ab1b2a11c4035800301ca362409d8ca9045e4e2c20a866b0026000c0728d89027632a4117938b001a105410a82d3062d00e66c881a9035a1eb2005c1ab1b2a000c2039382800306ac6ca800301ca362409d8ca9045e4e2c01c8d910016318c1e884071b3e3fec00084d5035a3672005c1ab1b2a0f2407281ab1b2a000c01c8d911b1204ec654822f2716002c6c084d51b3636740d682131b3e0fe40004213807236440d58d9500064e2c0728d8900163604268838308e22e943c2800d082a050c16f8d8e807306ac6ca847100d604ec654800301ca362411784151946085c6c58d9f0df6451c6c990ff007219f482a83ef1b3506ae09d8ca90006) (q (ReplayFast.packedGroup 6 0x17b483948df8c160e8a413ce19196e08ec70446938baa175c76c420386320c7402c825304050d4e3008d82840716dc324864f1b1e02e4752842d0c2e129c1e78ec109b613842988beb21ba080c50f860b0c761ba45568aff27f2239a101c35302c62fac21d8203159e241c4fc832310da2c9454882e3025e075462d8db48407080c65488d88407182c0928e9b0c761e04839926926121d3c37487370bda0af419382d1096e080c56e84e70a9a209c671817e8a830af426c435382c6262c4b08893024a438a05dc6090c1624ea05cc64918f50166324805918f602e458885390a620c741a985c3063202ea229c601058e4b6205dc0bb168a13c49e140bb91be2be430790710ed21dc4845874901762a949ff8a16817739242a58ac281730c74327842d00b22c4429c80bb06a60c64321864d23f623fc1d28c330b1e02e4231846d194e02ac29c8601094e4f946f4869317c21354097811881730e9421685410a72129c9f284070172104c6f490dd0d26114c9a14c338c9e0c7405d842d162214e430f84a727ca082c2bd91751b9523fe18c831d01762c442a0805923f6193c21684a727ca190c32688ff0172437422685910b12082c619806709aa1a4a619c6010c3e0c2c78e40b98c3e02e247fc0590c9e190c324864d074a30c413d846c81732fac68c830b1b05016658885410176187c253831d0632190c324805917d634640b384e114222f149cb80b90b260be4317830a80b32c4429c831d01760d4c25383190c9e192486e805911fe21b455fc61f0c864b24919937b1d55016632790dd063a0d4c09780bb162214e46f484a727ca19342168c330ada318c34993e304160ecc0558059185a513423648ff83aa0c2c5948ee291bf233c46f88ab157e23fa349c6931b952afe15e8abe9e4703841de4c5b9cc6114c62d8274957f183c724911b157e04944674b4591fe2be65a28a3b024a2be278ed0f51b052c4605d84a70c9e0c7460d8beb1349296e321859f05f91a0e3418c26868b16dc99541aba7ea49f205dc353063a0c641a280bb155e2efc8f6816281770d1418c864f063a0d4c2e1864d14b62c441948af3142e237c05d81250a6206ac8cb4b1186a60c64327831d066a296c1a283290c92363c58883190c92186c8fd92d506062bc47bf4a5b863a193c1a281630c9a0c8405d853113f3505c7e140bb894e306c288815317d602ec26f902309c607f41c18475207a22f62c784030b150d160b18319063a170c1a988bd0c9227e452c8a5f1172491c5348c7b14b6139c2418345128927e618c8a75063a0d4c73888c7024a2a4a45ecf1d14da2a144fc88bd14ba04947384f1d8c9e192454e8d8f885a2f7c29c855f0912363a789cbeb09bd3bd629892389d8f167c17c4ec386320c2a760c617290a138257cca3b158e39c457c43538c9e0c7463283af0742129c6288353118a4b24a3d4eaf863a190c8c2946290f721ec8c14d8f894e363c60d44dd8f26129c30b8bb3187240a41da83a1118a412c2db84dd272e1382737d4192365392619187869c6f28348d98a1c9bd321ec8ba4dd38c9e0c74a3d83529b9b17dc2fe8603268d1c862d78720885f0f74a56442d885e10b26e2c31b25152ea60da8ba894a300b45284da1863646da007c43d001d366e32f8e488ae7186c2b94d078a524c7263ad0fb18e933de32e90ea994300d4a3b472783121c9a643c49f28fd32160db90ca982b03c4a104b2f80ca501209cc3d3027114fe253853e94af0c649f64a558c163052528c01b2729292e321917a947317149724a2f8a56488a510c1471a0d284631c8b2e940315bc94249ab858a49921d3c50f2455027e04f83a6870b0dec1c284c8928703b460248b58c0e182c526486381da218a405c05321092026146905086a704ac097805518c90bc6017803105e2050c06a83cb044d0bc617682f117890d2e1a583530ca11fb62fa8ef484eb09d473783e307b60f546af427584ea1fb41f783e71ad11fb67d883f51ab509d613a8fb28f9346b47c746558a4a172424482d9874a118a12cc295044905de6468bfd19ed058e12c817702c6295c5288a2109ee366c6f4862882ef374c0bb85c30b8a28e44d58a550c7a19140b18a211012202c2db856d0f66119c8c3839f006612ac89a82d882ef05dc5178a1114a905de52a8dd304b2294424186450f6605dc5218609252505de0bb83af04b2294451c84810b860f442478ca1254d0d161528100868332142a5417784b2294427a8a2f09d6290c5c58a390902127c0b18a2102ee292c299901f0eae250c38482a5068a295432a8c87249505de12c8a5102ee13ac9e08a4282ef096452884f5145d058e0bb8a4302c6127c1a08a2f0f92295c71b924b14a91f668b3945a8f93058c1a092eb145d05de3e481638fda280452b8dcd1402295c30386290ed2058c3ec89aa82c7280452b8e3702ee22d418d87ed0c521dc43a48da11496129c8a88f4b085e14b42898ea51012202c2e680ad2806058c10582889b43096462b8a509403197463d8177116a1fb45178a01148636841c785c90f6629526d0c25914a2120c32e852d063636843a7854e9b431ce44028a4b0b9250e2500c177116a49b43f6ca390f1e295c3f685311402321a3f6ca390f1e295c32e825914a212043f68a4b0a662954987848f1fb11fb651c878f14ae05dc45a8f4b094e) (ReplayFast.packedGroup 6 0xc040a082e30e3a3ff4774471da8ea07442b144b7914a229c19184b7066a0c047bf44b7914e187c25b855701f61a0c271943703a222dc2388bc5036650ec17e84070b360f3a25bc563275614c407b8e49116e52eca1d43fd863a0c64327864907fa14c429e84b7063e0cd49c481d10ad21c743c388db1172234a38ec64f0c920ff429e831d0632016425b938903a215a419a85310e3a392445c8deb0ef2234ea1d8f3305c652ec9d548b98c9e19241fe853d063a0c6432184b7271207442b48339051e034406583350c3e308c0978451093e31f46438d59182a18142bf827e8e3b193c32483fd0a7a0c7418c864300b212dc9c481d10ad20ce4147833518461c7424f8c7d190e37ac60a812b04fe15fc9ba44b780b20c741fe853d21d214ec321864f063222e425b849f18fa321c6f5811b0256041c46991970dd2422c3b98703184e3234475861728763b044fb935e91a7232c7748ea1149e39aa25bc53d21d204bc7748e17096e0c8c63648b980b20c741fe853d21d2190c32783190c9a155c02d80f9117204bc25b871d06463eac2ec8f6c896f234c4688c35157e127425b8137249922e629d864f093e31f46438deb023604ac825810b11ae3b048bb861f15e20c1445c88cb064a3dfa46bc49f0c861924269860513ee40a457888cb11b6486c45c8a5b11ad2bc615e8e71252a23aa1fec6490c86193c18c831d00b219341d1855f28ea158c02d81b10366138c46f812f157e0ff438ec8e311c231b426e43fd877211ec3418c8d064639c43bc87051d0a048ca1d871d028a16b420383fd11dd2afe4658c351bf2393c7008a4f864a05724fbc5931759237e24f900118f91e5e26f8451080604ac23c810b0f091de648882031212137446d469782a201cc4c94659a0d2465a2a0c3430e061c1484591a11839137689b881289b3238c47088eb241a229a1d1c31d0c9e190c324864d28ea158c0d7805a8683506c8cb4203a922048408f8a4480b319243278059063a44ec5f5853917be129c32684df0abe408c271861b2002318c203858880b30c6418e820300b2193c1a0860d0c3e0e8c26c84dd0a82181c3cb8ad50f2625522f2c7931151150618c831d00b2080c1a0861f07461364303860d0a8228144fb832922ae31442988dd28a83129c3278af52646296226ec0590682187c1d184dd0682186c52744dd8c9e129c57a932314c5136653b833509b2137456a88eb0a822ac226ecad5144513661828c6687470d0430f860d04060c6402c83a322de136432787530ef21c0c8b386590bca455c2988c1b02a61374a06901509d22a9a26cd16f09b2196656a85e594ee369480a44d9944640542748a1887470d0430d8a4f0682187c9aa831d00b2186c1d190a712250e8e1a0861b16bd0d0632784a70d2e144c29882030632016455f8af115f20d041d184a709b2284c305875320f21c0c2ec834689b3193c67c84f50f2628c21d1cc510236294c7388ade8683193c25385130a62080c18e805911be0c8c1d185e50c1619641a08a528747455c2f583a314a6136448b4af99562288c57ac60b0cca419c90a8c5095e3193c253851304060c6418e805922de19948338af112c22ac2578c319063a0164101853115e22be49c68af495f30c7402c82030a622bc48b787530e9e4c3257ad16f20f217647fa4af1a2de19948338b6314a62b7c9fc8916957f2bc455f860f06320c744728aab143a0af49f88319157e287455582bd063a2394327805915ea429c57e4af58f2613e45754abf8c0e193c25386970a2614c418c8059157e2bc48568e3695e3193c25386970a2614c402c860709ee0e8a55fc64f094e1a5c289853100b245541868323157e16c44af4abf80b24a4234bc319063a0164253815317d61a5c2988ce5157e181c3a9874f0f162bc457a8af924a21384628939107922b342748ada95f338dc2a584e918a22822578c059157e181c18c831d0d2e14c467287530f162be45788e37202a13a46288a1895f3239480a84e918a22382578c31900b2080c18e8beb0d2e339455f8af90c1e129c2708c5124c22bc427483c915fd2be655582bd214e314457e4abf863a1a5c672853102a6080c18c8059157d2bd6191877922ae459c2f593ba957f314455f48df95be237c5094abfa2de1d4c33287790f021e2c83391670d6e2afc46d8a1324fa2b4255fc961064627e685d93ba92c350d48cb8a228d2f129c18e8f12813b1a5c04e48fb8c863b1a2f3cb812301137626e8a6914ee503226ed18110062ac2101c31d0406185c253913b0a723c4a101c6490c9e0c7410184dd00b20c642f388fb140a282474d8703068e0a9449a48fb86320c7402c82030bce192432784dd11f62584305831d0c92193c26e80590c761ae43848319154e129c4018a5f025e075461a8e0b02f2054c86e8abf0a252586324864f09ba179c47d860b0f021cdc91e8c9115860e4463d8ab891f7235464888d08bcf192432785e691cf2bd41c88aea8bcf137447388fb0646323456a87030e0217942f38bf11fce196477a93ba91f7285c50e8a1911f6241e63d8a1491f73a6c3a7847d09ce153a473c4dd11f64c3c47388ff1209239e15e860b11cd23ee15e860b11f6239e85388e691f7182c47f88fb12064a9c47748ff857a4b42101c6170c92080c31748e7a1c618ec384811f191a238222ac11f08aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x164826432ba876187c24f8c871bd61a1c8c1948509be3b0422884030a7635643c2406f84e2016ca1d864900be3ccc18e83190c9e190c129843f09b2158c29d832b0d9201bc26a8747058e1e1c193c12f190e04aa037c61f05a61ef4a4282e7025e384c7028e11196e381c706806103c642a403783271b251ef68bb812f0f0f336465b432b8c9e192432184d90ac614ec29e943b1e66187c16982db05c62f0419c9389052a52ec3a39177025e0caa3a3c643099a101c81b878489b32e541d1943709c61c740d98746887f182c324805b28760c7418c864f0abe15a429e853b03a24e2407680f904fe07f416886e9087e0e0431d443f8c3e04bc54f89bb0d0e50948bb432b9b5a32dc7038e05045e078c44d914d0655016e41c805a8703174c2e88e3c860b18048eb405b9d86193c324805b0a7a05042b194372931016e30f831d0632190c9a6805b093e321c6f5845102561de46ac810727c623ec6c1405b8c92193c18c831d00be1c7429d805921d2190c3268253025e0e043cb8dff060a330402e843f0ad2391c02d80e7271203b47218001034a00d43c38c031c8910fe18e83810f2e04bc2ab8e0a860b0c740978797060a382a1c0c8d109e2236a0d0c61f03410c1618e864f0c861934079805a84e3190c18c830509b20e0440c864f063a016421f8deb0236321c13882cd0dbe1ba48b38773108a22e43de88ea9173423416648458de62ac240cc2b905760af45dd8a588f7b2c2c0ac940d14ee1de69ba812a84e304b42d683810c86193c18c831d060a10fc3438deb190e19343c984670b160e8441f803304e220d437d9375061648b41118da712d90e062b683050d0e0e0432783191bd6321c42285f32306127c3c98be1020e137c281d39722bd136618c831d0c86193c182843f144613642d787931429136634e91d9142d10fe3438deb190e127c30b877928750c1618e83190c9e190c324843f0abe0c141fec61728760e8c2719437080e2f142db8bb68747158c0d8871c860b0c64182805915f60c744708a1900be10fc32786490abe2c0c1d184f915cd0e8e553860b09122bcc2e1811f0f9d0c1602f843f0c9e19242b1855f00b20c7418c86430c9a140c09783a30e3a06c40d984e3286e408c26c87470b260ff40ac81211c820c146ff47478c2e50ec7998bc5080e2edc2cd8f810601136627884ef1562136455141ab82b204940d5465788ce4b622c9c4072949140e32786490ac6157c38e81b109e213bc2718b0b15d21366203943a887f017c02c831d06321924298843f15f613c42778b0b18f62ba221fc43f154e286447084b782b2047c25b443f8c9210fc27784d918f6237221fc649087e13c42778ab118f62a8a21fc49d02b2140c3a39067087e13c44b0443fa7f213bc48343fd91d613b446e422782b22fba0d0c4e10d560a543f640e98196356407440dd824a2b4205ec0dd087d021e04384fd0179037619180dc81d3187c88194ae81bb0ca445d405f80b20c7418c864f0c92094c0d08c871bd604ac3de8451005a009c083810901d2399402f86571d41017e02f8687190e157c2b48eb90a7a14ec5cc8819181a0ce406e80f31b563ac467981a9006a1e1c75b904308760ef2074c1a11bd60c74643812b0216041c013802d08a21ef402c83190c9e190c32483fd1732195c2af853d0a76414440c80f3117203a424f922d0b263662074c55f0a7637ac643812b020e00b4343849f175a3b048bb861f060a089c7cc8d4b1f223d140748f6691730c6418e825300b206846f587bd07fa2e64324864f190e04ac08386570abe14ec29e8c0d067200b42288027103203cc82886871172234c8ec90429173037445c8de31bca17846e848d39ef217647e948b9917206940d18e84917322e46ba8d3b0bc235f245cc08700ba00d48a18787223e3a347d58f7b1fb61b5411d83252189195e7fe88de87fb37ac643812b0d0e193c32186490ac615a41fe84d31ffe15b49af43fd9bd6321c0958107093e3b048bb861f060a3b8a0d0c3fd00b20c7409781a10a7a14ec32b806709aa234c72b8e1700c60c748748e0100ce0c6432786430c9a094c5cc855700b6409c60683391cba03746668e8f000200d40d288b891a70c74874812f0632234c5cc8c0d11ae0ce474748d3863a1e5c212815921d23a8232bc059063a068429e90e9025e0ff418c86572712074470b87971d420564212465780b20c740d0853d21d214ec09783fd0632193c32186490c9a094c32b856900b6037407980ed1d1e234c46bc7970646047c50d906f1431234e7008df91cba333400081a500be00d445cc7871cb6338c21d8445208639523c3c4410779195e02c831d21d204bc7fe8e8904de385c7508ee91da20c3c3cb41a1863a0ff402c83190746193c32485630e3a06cc0d08ebd0cae3ac20d0c64f0c92158c38e81b109c606cc0d0812f0f0e05642128e4f0cae397a3c3c7971c9e37e43c381051552058419282fa8f2f047c0908a088f0f397c27e904d1cb512de0bc86b50d62419c836903e8683056408f834087fb016418e831907fa192445288a70c9e190c3268683116e185ca1d84b7025e127c63e8c870ef33b04a428796896f22944538323115e1e646f588ad0c1212dc2af85690a7a14ec5cc8c0d0672323456a8ddf1f561c0c22387391156424c40244b7896e229445383231e66) (ReplayFast.packedGroup 6 0x12042f140dd80b20c6418e80dd02ee01bc02f864f05861e4c46e832b15d10b0e9208b0081bb05dc037805b00b20c7418c864f01ba2bac58288e50f2606ac57e40dd80b616940bb806f00be016416185dd02b22cac43580dd152a177c5b445dd82ee017c037805b0b4a0c7447987ab01ba230c2ef8912858705dc02f806f232e1b7c8b393be81cf181c40d406f80b62b740bb805f01ce177416184e90bd6297c30882bb23a601bc83945eb8bba039c02f8177058613a456680e700be05dc02d85dd058613a4416882f0bbe4e422eec0e702ee017c18c9241154d109e1bd939681cf05dc02f8319084e13dc0738f4d14b1039e18c84270bba2ab204ec151029e05e40bf854f01ce00dc36a84470139177630f8319063a016c02f862103aa14dc1858e0a8a6f15b4757442782ee017c27b82c385860d1c88a87030bd64572161d1710bba45c431487710e920c0a138d0c304fd05de02d805902ee283450584f704e21d4462b427180b605dc50684f700b2282c02f86a30e76053c40e82c3026e2824507849f0a6d05de138805b00b20c6402f8177143a291c84886b70e0e32320bbc27100b20c6402f832b02ee286a195c4f70c0e42443e786b50d7246843ab86290bb6153a138c05b063a22c427b831d00b222bc02d88b1114a0c641954237a15e513202fc23700b20c7402f84270849017e18e805b00be08dc1828271063205dc50c442780be0c7402d8237060a13ac138831902420cae19588a6860b109c51f42378c9e49aa02fc05f0236016418e83190c9e190c11b86f7093e13243c993af076a1cfc41f8305023e22ea39fc11f0f450c1624f8d59177643d45f0830521d2035c0dd83cf26c51bde18c8237063a31b211bc11f046d1b862dc91cc8bbf16e42ef45e59e423d9c1148f44846f179408d864f187209c402c831d06461b842748cfb111e08dc2998900846f0c8c8d991c10f221c2411b81fe8dc3016c18e89148bcb1a0c13845df8c86193423387a90ada4dda24cc56d04250cae2998e488607177c2a742718236193c61c82708587016c5068a07090616bc24c4271863a2efa02fc05b063a017c13882c309d223540928a0c85870c6418e805f2436089a138c64f063a017c08d827118722342138c64f00be046c08f8c391411089e465811f1409017e308805b063a0c6402f822729620b0c93085c304e2049450b91fb143d0b0e18c831d00b6017c11394b10c2241c43b8874904e2049450e921d142909c618e831911d1089e02f811b0c9e0c6461c8b0080bf0c848d4814720fd016e18e82710dc2017c02d82c3023637ac8b78303064232643a98321044d0c0e08d8deb04050b0e02f827100b61b8402c831d058639c452688b702b2460437b86b705050b0e02f827100b60164324864f0dc20c74326830305860cac83f8531026e157c27190230b250c0e1908c18858709c402f805b254a037619082c32609016e02f86490c9e016c370827101ba17941818deb093e1a1c6c68531064a423c8e0878b211616bc3c98def140d0c0e138805f063a0c9409783028e0314ec2b145e5a3da284a181c6e101ba0c6402d83350606390a06ec2710dc2017c18e811b1bd645bc06e8325044e2b5206eca1301ba236a113c5cf1831017e138805b063a016402f86e114ce0c8c3808531044e1cfc73788c9153605642f293be8e7f0c8c113811b1bd61cfa113c9fd1146089c501473f8f2e232427888be8e030c8c3248701023637ac8b7873f0f2e23241c085cf15a91e5e0928a8d0e8f0564a09473f823637ac50184f113f51c0673887d68dc3016c18c8ff88bcb1bdc37c873f0f221b8226cc2a503fd12de29e9392887f13c427c88ee87fb330c0a48df487470a9444b438186862ff4379432b864639c41a187030e021acc7f3908f0507293484888b680df177422b405b863a016402f827100b601bc1d1828304060e04298832306550e0618e83190c9e19241c0428380b609c418e831900b2017c03783a30c9e192414185310703158c38e8141036650dc720428387fa0a0c278838111590a0e5268283116d0ff6191919721161c0c0ff85d326110e8e30f864f093e321c6f5811b0256041c26f85311ce20e0445b84f90bc90e061918283149a0caea0b908e85070c8c0ac90910d623f9c8b389f884df170c818406f863a193c321806f190e37ac1958267804e04aa037c31d00b21924321864f0632017c1fe853100b609c405c826b04de01bc133426f948213bc516426b8b6e50ea133c267130e12dc4474267854a198c482406f824639c202dc05f063a193c321864900b620e4195806f11a213bc63d88cc80df0c7432486430c9e017c02d8839065601bc50484ef18f6281a037c271063a192402d86430c9e017c41c832b0f2e0c641fe853b025e1934037826b04ce09bc1d1843f08d2182c1c082830f0241cc4ad89590e6e17b472c84b8887f1924321864f06561e5c1fe812f28763ccc26c86c905a61ee43de8dad196e384c17384d5046a38148548e1087fb0ff42af43a380b2016c799861f074610fc301904d09c110fe02c805b1e660e8c18c853d184650ec30f82fd0b6e4322141c60b231a0e0414143a38c3e190c16f91ea80df192402d8f3300b20c7418c864f00de10fc1d1853b0e8d1ef632786490ad21b243c347478c3e190c8f593db26f50e8e1d184e2887f)) (q (ReplayFast.packedGroup 6 0x38523c0c20f27451de632f856288c311d42304777841e010a3abd0a303291d4612a8dbe8e8f0164144441188221bea39bc5c30f951bde30f84e122be17ec30186a68d6b3f8c26446a7a5ce34a2331c06321e5167614286450ad1155631c8605095b12bc256803289bb17647b3441189ba0e8c20844dda88e012480d80c509ba4302208c04920360314860841103d21674a2944118822155232cc931054225c22aac1e900ca155432c82212736032c06c94870afe4dda2aacf01080a15fc2aa4659880a34fa0bdcbaf01b205ea2f5c569036a157a22fc45f1809177ea458ce88bbb182c092876c8a9b16f48224503a02a0fcc18644dd8b7234fa205c4af02310e8e20594c50b3600c43bb80c504410a7606180d7092d089e28190228407129c26f41ff90fa00020bec5d71ef505ee07e849681bb274c4f140b9853a08f204ec65f06da0b94009405f815a1734910405b9e1a17fc61b4059863a193c02f817b02fa027402c88db00b6242461c811b1ce1016e04e805f063a12c4101805f063a027402c817b11b605f48cb908b0e060e8c0ff405980b6017c02c809d02f602e456f811f0cb102e602f8059013a05f40bd80b9044e0374223d1931325089e0bd80b9258e1ce43a785ea81bb4fe456c40b980b6017c18e809d02f6037418c864f0c8602e4113896503aa0c2c08f8e0b088e0b3437386a50bbe1e4c55e4447893e0ae415d8a690c3e360c09f812b00aa2eca113c09d02fa017c02c817b044e264c195c2a50cc5089e1a0817a817305f402f8059013a05ec5ae874715a102760bd80dd00b60c7418c864f0c92094c19582270172111c08f834103aa04bc705830105a6137464892c709d61d0439c86a70d721ba43a7809d18a9137663d8ab509ea385a223c22700b60c74324864f01ba0cac0be817b06320754097844707a21bdc0bd831d0c92193c06e832b044e02e426e805b06320754097844709ce01cc9638123249d137644387dd111d111e22384eb0246385a223cc7b11dd02e602c805b063a192432780dd065605ec18c84dd088e02e44784447920207540978123088d137611386490c9e0c7406e832b02f6016426e8ac901722c8435a898689bb05f402c805b063a03740bd8319024a1924327832b03aa04bc05c8447024a39c455b422780b2016c18e86490c9e0374195817d02f60c641138ad3131e242c5ab919327f1089e324864f0656089c46a8acb024a07540978c7b1572111e2778e16844f19241a08903024613742778c7b11e505f60bd80dd00be016c02c831d0632193c324864d044e2aac58288e5161e05641958afd18f64fe4092849d0dbe1b9c83686b70e6e304c0be84b9083e02541c7846b11cd089e11380590632192418e805f16162aa4471817b18f62ba435a8968844f0c6402f80dd162619243278319063a0374113832b15fd089e275825306320c740bd8177044e204c3a087390d4e1d3c97d860b258e1d0439b86b90dd21e04091919705a202744654305a222204a0bdc0dd00b6016418e83190c9e19240bd832b060a286450d88a7143a14dc50243058c92193c18e80dd02f60cac02d8059060a111a195c32b20510c16182893f127a24d449d853789d641ba18ac31525ea28fa182c649060a28345048c7b140e139c2ee4305854a0d1c38186b306090cae24f8c3917663b04195845108064e5a182c30518f614da182ca47060a424229bc5371452289c2758750888f0c7406e88b28657185c24f8756862b13d42758a2682db05b487491f9022e00bc06b83cf09c90a0e1bd937a82f7016c02c831d00be193c3268315142622dc526815914a60a0c3a7854d08f6120c2408a3114762e2c522849d02f602546124283942622dc52681590d661d141419039023630e4522431580b6017c02c8a4d0a66294a06ec05f00b60164195844714a62934299805f0656111c50980dd00b229340ac831914461de418a8c988f1706ec874477994260c8c511444780be0cac22383191629111e02f832b0ef21e4422391ed14d1111e02c832b00be1e4456c80dd00b62b7c3c587790c16190c3cb86e70dd21adc3a4863b02fe315c80f84f5088e2af45c58ac68f2f127c16682b921e91e463bc8e708cb319645b6478b8ef2016c02f8059065619347388adf15b22b443c58703068e0a944b2478b893a1ce440984b909ce0e3c3d48abc8ef3047c06e4757a90a137a3a8d06f144d1cfe57486b5823e465c98085df89ea498a29bc4f50bb9037602c831d01ba017c488832b8c924b5a06ec61b00be016c18e864901ba4b5448b40dd8c920c7402f832b01ba4c3c3d887af0bbd03763248319063a016c02f86430c9e037429b88f9063a13d42ee88968a6f0c7432686490632016c02f86430c9e037435a853711de1bde27a888f0bba23ba29bc61b0c9e14dc61c46b589d617ac3a78739100a0e3c3d945eb8a664c322eec2a5068b120c080432b8c92190c3278319063a016c02f80dd06560d1445b88a511464c3c19088a9068613d4383874924390d163248319063a016c02f832b0c86193c06e834511b6232415e832125f64c149358908868b192418c861b06890cae7fb891682ef048c26e40dd9196229c47588e5057a3fdc45387c311c2127c61c8bb31d8240a402a8779079a27da037c61108ad017e0bb806f00be480c2d7817700de017c73880dc8587) (q (ReplayFast.packedGroup 6 0x2c5a45dc299200522e62408b1a916f49746f548ad86524fac299815917d921f66f5811b02f121ee24e9315232d21ce292856890bf0c1c18b485d815a14b40cd45e782b2179a42cc65f039e004a18bc1cf0f8a0c5c6cd40e58a5a039242ac95514d625541948aa290a3430c127484b95ca12045754849818e035c0e84845908a2124220843d1ba921267c284451bad21166ec8f9708863e1a033c0670339210e851946a907749240fe925910d5034e18e80d28ca7194c14047a384c2248a05ac0ef0169005e00b87a28d6b005c35a46f7802e1bda2aac0170aa912b600b84ac8d4f005c353480b802e202a404c017101103a600b80e88caf005c32b4453802e114a18bc017062d1b7600b86dc877f005c1df4839802e2e9216ec01705b920b600b891e9053005c6704821802e4c7a40ac01717f1203600b90b6900f005ca1747ff802e44d23fec01717c11fe600b94568feb005c9ec47e7802e500a368c0170da11f6e00b93c48a7f005c29f47d5802e3c423e8c0171b951f0600b93728f7f005c99347b7802e35623d7c017182d1e9e00b8c2c8f4b005c517479f802e201a3cac01719451df600b8f028db3005c60645a5802e2e32282c0170db1036e00b80da8067005c0194337802e3f8a16cc11f234d078600b80d728be21720afc5cd1901039618e80ad2316067420f850481a71734056828681a3120459140c19f8e3eec27e8eb4813315e43024069a10e153a033d3c9033d019601e825b03c2026485a877c804b03e4877402384364cba010c0fd191d005e00b8025004221cc42840218f7e4bac00bc06700464e140328021002e3fac098406781a6008c03388110f81019e0328021002e12c4098406580ce01941b880e5004601a46f587c10182008c3e884b10f2903063df833701a203042938bf505b20d72072c0230fa201a42d284f70f7e019c032837106b64eaa035c2bb0236115a034c7bf00ce0194010801700d20dc467e812b0262073c43d406981a6039401187d1060e01ac032841900d20ea43df806700ca008400b81310f2a1f040e784f1275501a62d284f710f601a2072c15f0b5a039401187d10f7e0c6c32f81cf1b360da4298831f2381057e01187d10046057c3cacda90f6e32c43e0415f8042005c095815e81a7008c9c2409d8cbe0c6c8a44023813a2154011879500ce01940108017060e21f2011c025013a1e5440a80230b4a3ed43b4908b01a61f6c93d87f881a7009404e8795102a008c2d284f70c22034c06084970f4a21241d78fd10f3d1e967da87710e9213dc981479f8f4a085c3fc40238a461efc32f8795013a0cdc1838023107247141ac88428f2b02744228025109613c441487f90c1e048c71140698c3e1efc035806900ce1e7c27086030f2a1fb23cfc06700ca008400b813127551e666918d15045234e23cac34f05f9008e00b80230fea083216cc2790561027604e80e4819f172416c409d8faa033c3cf87ff013a046c3f38023002e083406880c105621efc0e787fc813b005c06880c105621efc01087950636073c04e918302621efc0e7831b0cbe030400b8bf5033202cc2e493cc8f2b008c00b820d00421e540958799040222e23cfc5230a4e1ebc3cc879f0f4e36a42d884f121e11ffe3df833728dd1ff603480650e2d1fd63df8319066e31823eac8ad1041033e45d87d50fea005c010817102561efc18c8337019e030403480650b961f8443a8da902d21494058828906b622da3fac0170f7e00840b8812b0faa0cdc0fe85cb0fc221d46d485250ffa20ec41687f509e249123fec859101a1ffc3fe85b109e2170c95148598f96170c42f88590b6213c42d448bb82e2005c0338065004204ac1b847d581a2030415881710042005c011820d02561f5445c87e78fc236a23eac0170faa01a403280d101820ac4011820d1a1608042dc87e6917301a40328e1b197208bc70f48b7996e381411587ba8fab05c43ea88111b511f560b880d101820ac403480650042005c011820d0faa04ac459ce27197e08ac70f48b18c22400a3eac29f0fa922b645682d3060d22b63df801700ce01941b8802119fa073c09548a78a3a313a452ce7b1c7d214e66b822919a91fc60a581491be11efe42987bf0fe216f418548a3995a370c0a48bca8f7f008c00b88a30f7e01a403280c101a20ab41068d0a914701a403287bf01a2030415a87f1061634ac19b80cf0182076440d81d0886313ec21848878b962f22412c53910491efe443802511461efc2de87d09147221c3e8938500d6019420c83a508360304069943b0929225e19093b71fc1221e3f88621061501be15d806e90d70c7405685cd0511206e18e85cb26c1204629187928fe30344067806900ce1fc4169833b1022507c740481181a2033c3f882d30676019440d806910d605246a082d51a391fc6033806506e2046c40d934d0fe239c4408487d82620dc2435c067064a39f2422c06700d6187c8bb484380ce019467e483f8c2a18ca41cc06900ca4daa417c2351a49206e035806722be206a40ec5bd2875206e421806b00d2481240cc1cb26911f7602a92da885f10bc6bc94091f991f5e3088950885f2f4c2178d6e8f9f120c2408ab28f7b17241d7852919551ee60fe8c30822f045c95d47ab8b7a0ea431786450c8e31da3d1d35f097e202a3cbc57103d2162a3c8cdbb02e6) (ReplayFast.packedGroup 6 0x95e14c8256918b18e4686419181da0642190c321138104d6462843301ae04d44794a238c0a2b0425f93f68acb1efc2b24a1f828a3a42509c3cb0b55283e31c90df142512a601783cb0951240e330943091bb0f2430d849f1b0e310a2eac379293505f62ea817c910b073c2938bf5021251aa08bc64b0c7e18149af811681cb0e3c07247a98b621ea40bb8a9f12a11ee60c085608f53288c54d85ad144616c4481888502ee23743d487b89207266c8fd942a910b22145118177141e299c4819016941f221429385b11446283c3c9898a941f283c46e49038b62288c2d692bf09e2262a3dcc611144616b44818a1f1fca1ee416e4a1f92064982493c6450c920a0215bc52b0f2509ce13982b691af249c1508966910b058c4428a2302ee16b42d88aa7110a235c511852302ee296a442c8850b62266a442ca2323f616c4a1588851b024b4c4474885944647ec2d8942b02ee181c2d688851296316450f48d791ae2a8c46e48d791ae16c451181770b5a2a8c553cb8b05ba1ea2551ca2311ae4d643258793144529a627b8a688f530ea43d48950943f177450f923c8f53181c31d82bb0dd21ea416548d7944616b495f88d6953f288c54dc5ad257d2a3e73e81491a810eae1d58053099529ae7028daf1d29281e2ff8a070ff929a62788a8e94cf14ac52dc61b0792127c6c38c3894b300bc254c4a926691f9630d87e48caf0ebc32b4a4f863a172c527497192e20a02529c1252225293e4358289014e4f52523c3070df6090a522c0ed0509275e4628c508b8f275c2e38b1c946317345c94a2f8ada1ef2153cdfb054e356c1f48d68945303c49214a238b5e16c44bd4a1f83fa0e3c9604a1980a22fd250bc5c513ad284e2538820941f184415d812309e2446a4fcc8290b4525e61d087c092ef0c746304975873e51624abc0ef0e3125068648978920f241c89849158b862d0a0cfc04f00a6067a46ec5b11281235e2d889149117049c09486dc8ff312ac4f147ed874223723dec3af28b11ea60fe89948caf14ac2d685c90f7a51f40938a0e8b4b149c32f9064886f2f7c91988cc85bb170c5a9417785ba05dc291812d0b5a187c3c9849f190e10dc7868c7d0ada0e843e887ff24e6010c46b82e10b4505de2d881771335142e36793670b19086e1b385630b4a15a20bbc5ad0c3a15b450c81770436161c3fc9330843705dc50c856d0c3a04b42d6821b0cae0f24255813f09c1086e3d4805713f105de50c856d05ba188409692a504360c2c32f81770b8218fc325864d0b92172c44590b31816073c9e392fd2912013c2b2850b0ffd05de16e862104360c2c32f8a17143215b42d6858900ae1fb495c820d02ee0c6431c851b18c11fb650c85ad0ada162402b8a170c3a04b41cf87b702ee008c2aa421b942e4a942b685ad0436284c2c4421b94321bec121856d0c3a16b410d837b24262b0489882ed06e105de95285af12ea25dc0bb8956804715b4011421b825a015c3db85ad04861ffc3f6821b0d4d1fb62d387ec943b04349b3488b942e222a50cc5ad2582473431f856d025a2864335839b0f6e008c3534a19a54a284c50bc4f109f225d2509c5c124a1222e2d78c4111150b762d882dc932b16342c885ff20b1240e2d88903132927ee2e5865685bb0b744cd49d3818a30124bcc221051a0a0248ac9d31329234693890149193031406c8494886f16bc4bc42dd886e0b723fcc4110b4510de30e85ad0792340216ec2dd0b5a15b493a820b0b961624233861d025a1fe424f93d7075e1ffc01987d1027e10dc02189fb13491fe616e85ad0ada49d410585cb0b12119c310812d12622ca448a875b073e232216ec56d0c3a04b42d68a17181642cc16e849f11a2008c3fc48d1825a16b42c4863f0c96234216eca1703fa4a942b6861d0c4216b459482dd2262086c106805714250b761e68a170c422ca40fe92a50ada187409685ad1432287416e9336943b16b4509ca130b11286650b86fb0c422ca43ad90b3181615b430e812d0b5a28642c3805725f21ffc00184d10fd9286650b856d0b5a16242e086fb0c422ca43ad8c0b0d9e4a94303866520ce28642688370943307f494490f4942f15b409685ad0b164b0431f8a17074248b416288dc942f1884594856d0b5a162c50ac5c12029284e2e08a5491bb15b41da88dc941f16b49eb812d0b1217fc2fc85f311a128264f1812a9407309c3b486071405281e0939478940b2ecc28e89fb09bd280e54c87390ea612ec95e49fd827e0bf24fdc1c125fd27e630e820d0f2e1f924f1c61f27c1274e4a08893248e262a4b8d243050925963db8bba92c3187c24f84c492ab14cc59642f78c020bda49fc12d0b5a16442c583b50ff9245e300891692631bec9f4859085ef17cc17b4917a5f2162a17bc2f9122e0bda491c56f044d247e14682e8922f1e5c9cd49158ae60eda483c41108310e661cc87c0920b146c328490389d2262a47dc6ab022523ce6738477118923c624f8bb318723ffc78b48eb894e3652462c4a10a3a2312262c6050c821312473c63909421812470c15718e9237619b87fe91b7016414347818f024e8c883824291af131474b886704861ffa469c60f0a6641722d3c5ff09a2169a468c80b09911bde09f86f6919b14e48d848cb8436169a205c16508150ec61d88127006523263db86a6917f12a441040d181a2)))) (q (q (ReplayFast.packedGroup 6 0x26dc463872f0d0e0e3c7494c6d9ad62a22512ca3509e628924edc16311fa388454549d18b8617144ed89d098cf4fa479b4653a19208643294c5b8c3e181427082e3008531665378719018a09424e9ca5713a6094262ac5bf10ce1a4451147438af21d0c3fe45c78b8e13b495e49b99372259a2c6c5bf0b19241632f89049833146c28949cf84663cd20b7cde51afa39847af8f531efa00ec117816e8f6b3064033804f1789143e5d7850f022919664e786588e87032404880bf019603343a1901b0f6907d60fa87fd01960882627c0910f6915563fe85548f6b04b404687b4986b30d43024c418122023405f80cb22111ed60068d0b0f6930d60fd8336945328a44648284986714d40418284919323245d74c2d80964074a2a4c25996634841148d36939f0a944e74c1d873e19d260cc9f32575004e784801284e7013c13949cf853e273a3b5c11b0d6b1dac35a4c019ea63cac970822918023df260bc5c50b862492609c2a5222930362448b8880bf14b402f4bed80ce2fb496e47bf8f7e40925f7c41117de01ea5fecdb71c1d1eb639387ad0ad120b6019882d020e137a5fcc41d078a125209dd221009a04ec0578463018e481a03ad271254500de01b807497eb07fc70e4befa7120bd25f6c051178929ce68d8a7297d74c4c5824be1967e234c59e49db89e6276a5ebccff029239a25e9cbcb028a32b2552cdbd1d8a098476d4a6d8bd607442b44a5d94ba0ca41928aa494bb29741918a6c979b489c2354bc580ce02cc06190a29783036490f4b518c7244fa537d4a10501297e5378323064a297a535cb5114d52a3e5478f7e977f196c3194ba987061392482c63912092e967d58d5707be3ea25ccd397286d2e5629d85609623190431c863f0086521c5884b5396a629e25b1d397079e2d7e5af84de882b096c20a45638ad2158c595c0fd08e6124a50fce61143e35f23f4d04d266a00bc81547bb8376138a1f9c7bb235d0fb61bd903c87af13f46b942b396c62cac1fc83ed07e6357a0c9c3d703260acc3f448bfa3ba22fc0194b939cb240b47284b8da752523a5c0ccb9045232ea5b1cb2b16c60fbc1f38d7896c735941fa8fc096bf035c3464b57890611fc4c04b378986192c2c7499989f213d44cc4b2b96562cdc1f483eb1af92cde6ba83f11fb529ae58f8481166d1eee3dd822b14d52d4e2408a7e96872d0c68e48758a4621d25a2cf45029239ca5a1cf3f07be3d0a595cfc51f7a0fdc6b04b238de2327c1b4482f905e462468b822f1e3520be79a882f1e152296591822f11492c8e71981451ce92c866928f4f07be3d42589c47f0722025c6f04b1188da10d2587c0c501aa074a217d1bb03a50a9e153842e8fd3064c3f44afd81fa2f5a3e4cafd0f920fdc1f48d428f93353c1f58f8a87a71f241e98e9d1a9105f60be8f7d0bb23f6a1e9d19f07a6350a581c0d922c12bfe07d849495fb3e746a483f11f0d2bee8e4854e95f30db41b38c89051e2f3257ac6390a4231824b2c7fd12c9281e3fb83af140d1ad65d087f7075e14a42e493af2442013c35a949d015e031c078843920c110de21b8c730f7337ac3438bdf227614e46c88f050f712bce43580d305164d1a578c165006507ae43588171fa204540f5880710ee485a575c5c315152ba62e286e495cf29e42798a8895cb046c6224ad3914204944f34ad181222b0604690f8956b163c2ff84c695672e841d7949d04161ad2072c813100a046c0724a9f812202341434a75a4e235aa481c0591205261631085be912f398c5f48288907716fc233476b875e229a33ac5c9239651f2190c3210cea13e427884f715062a4c4088a9c8ceb0c843d484f10cea0c8427b84f90c221ea43b586250ee61c24401476b95de2044586467596020c9460c43218f520c844a98a750cea1dac4db46758f520c844a98a750c521dcc38487710d4a1da48458675118e0d1c55f81628ceb0c840b1867524aa2a4a33ac3210f5218a48d08607245231345454321864220ec3d486110c461d9c37587692116058c7108895064a19d241dc3210f521844311876921162a7c474432190762acc3d486110c461dcc38487670dd61da45f8908b02c649243d488970cea49ec1904897925e225c4b1483b82c62acc3d486110c461dcc38487692116483c41d8d85131920ee31087a90c22188c559876921161dcc3848309156a1ea4308862315661da484587730e1220ec8d08607189a2612559c7a90c22188c3b4908b12de2acc4e6927b02c52ace4b787a90c22188c3b7871f0ed2422c0b1920f1bde4924580811b03fa14ac4268ba1071e0ea457b8ab315dd2afe08f8abf05a11dae31487730e121daa55fc23502a12af62b6922c956f16147e846758c22492433a8229255d0096435802501a52ad69248def03fa046c295831d0b9621341d493e9068e0a6479b944905012ace039847f07fd2ac603f8e6310ce4c1a556c129024e1ff2553c3d91a9d22a6090812311512a8e5cc86d883c303540f04a9f9c42058a368c0d90da1248e2b6892290330c6440c4839805220e23d3c9750f4d28762dc92be8fcb16e43f2442b8cbe10aa25fc4bf143906b62de81ac885b147c2164a9b81f62ea2528c02f14a1292e3208a4a92eb15bc4ba44a38946341a533c6430c7e296e1448823050d1196017846491e7196c99546d1819a1b4210bc611042d) (ReplayFast.packedGroup 6 0x15f2022c52b063618742b6809d039e1f1442c82db06620b8486788e70dd601142c6863f186a43d42528aba8bbf01ac0b7856d11a2172c18c82810512084c8808bf3180a01444a180c70ca20e8494c87b7219a001e062922d000e1c44021867322fa177c8b94651a572274a2c6c65f0ca224149d68be48afb0b143e644e5917e00cc30183cb09c9093e30e90cf106e093c42881f724be13447c0416f80d618840b7885b063623442e582810512029c048878f07421edc89685bf24ea119c2f98953275227f2172c31b0a56197c04e87c510b20b6c17282e1219e16fc412857d0b1a17fc44594788afb18fc1da857d1869216e31087f311a1210e2df9274904b162c2fc86508697127c61c8e9706951d9e9d680428dbb37ac643849f06971144504416f8c421d9c0b785bf149d05be310816f0b7e1ea47d0416f86961d9c18d806b0f52188424785bf1fb616fc7be8f2b02e2187c0b7864b0f361b741278f5f04aa20942c68fc50bfe15bc491939905ce3f5c7a9843d04522492412c64b20ae4ff42be93e9143e4b7416f81411422428a36ec01d005a4ae436e416f8c3e16fc65282d3243220942c58c3b12624ff4491885105ce05ba412c5bf243201449ea47678c421d9c3f9c5cb06320a042df921908ce274a17bc2f70b151d9e3d48621025e16fc7be8e61113a0a7c64046eda432170422546eb839e149c44288428c4704fc311434b942a0d2a311c51b10490d2e1a589850b210d2e035905706960c6c293809d039e216497e82db05ca4d9c8708a1917710d2e95c86230b960c644e9828085eb0d2c1ae82f486ff0714959428386fe0a0a311c38f140517be30f92b7188d1796183824280d701ac575844a8b2b49c4225c7a9061901ae03586110f5250ac37242c38f5225ca068d18512f102d6150948c80d7184405a87a902c60344190859500d60b0c2f285cb1b424eb431287670dd61bb44438fef0f1e0ea463a885a858701ac05a8321063603440b186110f52188c3b487670e5a3f9c37585e50b9636849d686ed110e3fbc3c783a90586112c30889a911622d22161c0b502c60344190859500d61ea42f285cb275a184431187670dd6368437688871fde1e3c1d485ef0b960c844438fef0f1e0ea418d8621050244b4161478f8a56084c556884c80d703440b186110f5201ac628444b8b86120422545ef85322d3c2e18efb08fe2cd22f2d27110b5165605a83210c42217a2b5c48311a5034630885e509e2218406882130ada2d943d486110c461da430381630576218406882130ad617bc2ca849d0f1e2d222f2c9150fe503462ca80b5064221842e58163275a36843d486110c461d9c37586ed0b4a1ea431187690e5a172c05a831d136224545b286e101a22c5c59f848317c1034622585e501a126c61c787a90c461da439c8805267e2d22376c5f90086084c93a831f17ce4abc12191690dda1c424a9c5cb0ae21ff40538a568b2b058c3d480b510c2148418e8af50b960c844a986110c4a1da45f891b9023616540a9918113531fcc4ccc5c31589254e18e836105120a0429a912d06c20d7c79b486182c6184443089530c42058c4f492712469254e05a832111fb073c32f831b0c420c1c57c48b186524faa34ec1250bd247cc31140b5816a1ea4458869d15d61ea44638163024a039a458c7a90c2202d445889150dc922c63d486110c4a1da48458163282222c4397c5c311f91a7634e8a848bcb11fc22542c3860e319a05ac72f058602d427b8a9c816b184405a83a90f5218943b4908b02c629d410985ff281d0b0e05a83a913461cbc3d486211332084c2ff85f90be6509c4a985e5053218a43b4876f211619dc4d48a9d151631cc16149a98c521dbc33b87692116058c4d489db0b860b0a4d4c2171225254e4a987a90c521da40b1908b18e648d24ccc7a914ea26624d1c5b925812666938895302c6323c4db45e5860e17924b9d2710dc9251e07a82889177250c3938ab4816b1cbc3d480b511761a7457348bb816a1cbc63a88b18f5235aa3c7c5c310b5112e310844a816b1e3c545878f016a172c19083190c4248641da8a6f28921cbc0b188b111762c743d486290ed2422c924876f0e3e18842e59219071e123c24183fb07fe0ee4036822b164122ee3c7872f169d112e45d828905020254731944908964ba468548b191621cbc3d4894709e6230a4a3c9730b86251a461d42b202922c63978996816b1cbc46889a305321ea430380b509e622c453c8b53268922c64e88d6a816b1cbc247899911a2268c05a82990f5222c44d489b51512230c53f820108fe025c6e049a98c2218943b4908b24f64ad44d848b1944a28d44ff8a2b1161268e4cc872f0f5249c44d192a3135226c663684f31ad626c2636cd6b136926a6397848f0f520a7c1008f19135213cc6b58b52935326a46b58a7e935311fc63649a38f52181c6448a251456317c14f89a309e626a2515c47f255228aa647c20114a932263d48eeb254528d62e18a34928f4a8c6b5894f09e6251a4ccc7a90e5e2662640c7a91901266660b8621190226646b589469903305c9514c779e42352c11a8f668eff172c144472f8a461e4c31083070a460c8432f872f063231842fd824327d2130a397c7a924e21cbc3bf4c758b862c742798b4e98e7170c4ed477f9ad62a2a397cd6b150611fc3038d6b0efe)) (q (ReplayFast.packedGroup 6 0x6bca20416f82de26f61d7947c936f2e840b747638ec626d632390d69363155c0e949a9a18e0a124cacbaf102d1a4e3498eff0bb23b724bcc943128231f2198c5f3066103a61d6839b01d21e7a4b9c94310a11e463c88e9e90a3172c52d436790a20d9a4b8c5ff0bf215bc17a496386320d4448f495388ce00cc10587a68157172c00e820b0156295a17ac61f0f6e0bd401940e9827e20940748220928b172c10583b52431250e2e585710412163a4a0c5ff230a0cda492c4512241247e5228970902714cc83e88128fe740bc3f949078c72147c0af48fb98ae41ec40948258c3e20923c7c3af0f1d23c616391d491cf18645df43cb8c7231941e582da91a3128446848d3875e19d2468c63924b649fa466c579010122fe2e289cc917718245b248b18b12162c02b86a6839314b42e481c890c31824430488b8b8a24ba430c60b1485217e1cf83b30f6d216e48d812516cd1aae35584e090a331ac1b245019fa204541c7841f0a0121365e6848e9087186447d82f283ff00040ff82611c71209616393dc9023123c72e4809828206d43558c488ff31144251436d8c8a19341b647dd8a5604a43ee94788feb13bc8cd47f3a18629ba3e6c091011a0a123e0c0f708d90e661cc87f48e8702b418e852d19161d0c0cd479b9842428a3a1c10926cd1b7627884f7147d1b5e27b84f1159519ce8c889bd033107860dd81e08cd749240b146538dae4432328c4f3254508fe11f8a5a8bbf13ec80545c797be318c466458d805e1fe20d6c1ad0f55086e31c904d27a6010c23c8ef10c7a19040e085690c860a3c9ab834d043604b42fe84d50be20cf417c801917361a442038f330b3616fa2bec49f140913b62dc8906810f069c04344bd9cee23c2212c1710849114e1628452876f247c17e424f89da1a72050c2bb057a2512028c31b16a1001e310806b000e05bc2ca80510ada461410983a10b9631043db86e124ea2af402c889726fd01460b7856d0b2a084c2e586e1000e01ac02c92b90c3a296c028824f076e29bc140837b01420ad410e85aa886b0c7457a43cb8c721e842508c6513561fb21a9c61f027e12ac97f42f5827e360a172c653128108fe0268c5882df1ea416e830c822f2d942768b38813b21245ca407581b2427a022ccb3184a344a003c06b000e011403a856d134616e433586e124ea192c31f839b075218742b6831b0f361ffc3db84bf022e4b745078bc480eb001c03a83a925060112040c5ff155a51e203ac045010201d41a68317013901d6022807501020c7c2e5831b05120a0429a823f219205bc3d48629105e1da45f889630626058a040c04500ea172c040809d881a1632040c31b0b4a24143b340758f5205bc03a4045800e02741d480450b2a172c15582130ae20bd2022c007013a0ea404087a905ca172c18c804505010cc62ff85f906a502060408007013a0ea43d482e505ef172c10982ab0bfe15c4263871914ad0b96172914081031ea4040914085eb295c38c8c448103001c04e83a901020b942e5831905120a0410985ff0bf217cc9a380c5161e1c641b4864710990b96303813482df13c45b2409d813a163209ad2710ea502060038811010202763d4830d09e22452040c00710221632022c2130ae24ea2003c08100d6188400380450636027409a85cb24322ca41da83a105ea023413487c1005a194209ac081000e0114310809d00d61ea49da8e670a56213c5d9861f18720ed41d081270f6e1f043fe857d18a902762158b2b1b3501160038045055618842e59219180a0c6403582f505ed0116003808100d618840b78045109e4ed404e813485b7127c1d089e3014d04d630f849f237e13fc97f8543027e207c09a856d0afa0f2c59b83b5006504d62df83cf07422652053c3b50742259204ec9d718a231941be8134808b05bc00385230cbe01ac86c8afd09fe367c2b4880906a20d6c179936d29063a1a003c06b05ee001c18d852b008a172c14082890122029c3c783a10f821edc2b88e631872062416d40458a5602040358621008a213c5d9861f18720ed41d081270f6e1ff44b288e70c7e4eb49f48be4808b0114172400785ee01ac310809d0b960c6414082890fe647340488bf3117615b430e92ab230a0e8460287b7018e43344738435000d027617b808100d61884198884f093e12f42b6809d166d12f624f834b0b7e192c4ca858b27ae0ed44f18742866301ac17b8deb190e1a1c36e812b004e027217bd33b010105be04085c708950206198831b02de01ac3d486210b1a14ac46885cb0556486404083b50742177c9d682f5011a09a43db8651027e0bdc25e8abc85ef16fc348835d05ed19464a9803324ea15f42df42f58b964864155808105520a1c17a85bf2795177e2e5921907420ed431c8a510f4212844a987ff108512f6021834d04850cc60b7806b066215b446882ab04263014040858d05eb172c18c8287012215b4109861d230a0e843db8a57225a239c9d68157218612f417a458d8f524a8c48a84a5a4aa058a198c16f0c4223442e5831905560aa490c85bf180a4f2c143416f80d605bc2b6861d0bbe0c6c46885cb05020a241099101014e398c12783a10f6e239c93982db0662090c5dd433186be0d3c021888685b70c445dd424f8c3a0edc1bd912d0b5502769f483b5074218742b687b711ce49cc5f287ed049e) (q (ReplayFast.packedGroup 6 0x11b4826847b0eca44e438a94610e221aa401f886f1e45008600f912d002a190c2fe85f90be217ec21d85cb04a618fc1d2839f112e518435f86c300c2008414486a902ae00f422687550eb2069c671402188b609a402f401f8bf2461c3218639002a172c00f8287192619fc01c8be90851007e32186410c7217e42f880150b9616149f3801f004a0a142b3846d209a11bc07e876501b60084a3086c7051e16ac1208694804b161431c80150876094c5e1802500ce19c43b28ffd00861c54a3086c70e961d7c1078373181e1b0c329872a80cf029400a8bc30bf2461c80d805f8cde1c42012c0150bf2461c05280251786302480d866e803f172c32085850c72035c00f802f274610e40d9802508c5007e2e586410b0a4f9c2fc9187003e28fa012c7650621007e00f83110186406a00fc1b3036a06c42fd85f11752010a00ac31d015a014400f8c8b10ba042400a8857086a07240dc93a501aa035c58882511329005600f8c8b063a2174084801501a648a43674015804a18f400f8c8b063a2174084808f015a017c51f839f002a462c75592011935017e00f8c8b063a2174084805110d6017c435828b063a007c42e80250c7a01442879346804b18f400f8c8b063a2174084808f0bea17dc2f99187004a1e9c109862b074a20842df405fa356428a012c025003e322c18e885d0212023c0568a3f073e00548c592012145009600f8c8b063a2174084808f00a202b40698817147e46ac00a90a2803f02b4296831d004a00bc00f839f002a462c1c4805e804b0094056831d0b96019c2439007233a4e8a033c0ad0b96098c012852d1312019c23b8051141207aa033c1cd038e0c742e58c0316a2156443b8a3f239d0096028909d022a14b4056831d004a198442b84351fe24a7c88c80a9290e00bc02fd12500cd0096028909d022a00944ba805e822b045407d8a1880bf14b46dc819d00a2427421c911900bd009602885bd23de2adc012419d80a228fc012405f80a202b4296831d02ca12bc43b819d153606d408586171fa2362c302857f10d50146056852d063a0ec410f84f7041608242c2918b1fa211bc1d381c50e860674028802f07124492028c31d0a5a02b41d884f70416082410f858523163f4423783a7038a1f9c40b81cb01b61d0c0ce811b0526073c2bd81fd0b5a172c019805f2232042c093805110ee241c9af91dd06be14c42f7860d16ea2d9431286690ed2422c0b182cf15391d0e3cd801515e10e9e27b821f0b0a462c104820b063a322c42e8109074e449227bc3b10a5a02b4435878f09ee0c74056874312e513de18e85cb06b217ec2f885f90bfa299c9d2863f005a4d9c0ce421f876202b42e58467043e295a1d8c093017e03343e28a18843f25d418e8953043e322c084885c843f14b42e581c506f20ec440b835906c20d6c3f385f10bf21a449e9863108ea168410f43b186f2072c056897512a62214296831d0b9609949e580d905260a449d1868b02be0d7c6d38a1908720ec40b28877033a14c4412868f09ee4844594817c89ef11ec226884d23f626743eb87a909ee4174741894e943304548c583a5092d284e304923e941f14a4559463f8b1e18fc30248a385c6138a42ac5c316391dde26d84e30956065a1b7cba506de283a3a6cf511ef608bc6ba409b86e6110c6079317013504662ff860102311bc619a88a31431198e5e981ff83fe2fd22d1c01d17450dbe1fa83e31f4d087e3d48b74833f067c1064089803e2a24121801f1512022410f8043066a0d3c188421f803e00bc018841f0faa1fac38a83d50eb5022600f8a890c8618e431e836f005e00c42d18a13225a088c3788c9f043e166c36387110eee1a5406a8725011217648b28855214a1d643318b230d363ff43a64a138bf217c45098b388b4717e42f886911516168c59c4a8b8de2175c3884a899cc601ec06380f7217a2c42542c621183a001a53ac615251d29be31d92570dc929a60fe92810b511e3661b87bd03fa16b443242d78c260b5c3c6908091f713ac47d4a4f893e185c941932507422d8c6c34a45a00a4bda51fc20b041200ca1dbc3010c320c2a119c5f30c020edc9e842319dda33fc1198eca842334f4108823b04663cc2108cd330462347a0efc0ed248500160ef8229000a0842333c6450ccd28d627084e3094e411a515ced304623b2a510c6490c8a0abc8d591c3050d27a62db92749313023404984688567351c6a684fd19d5064e1598bb703250ec6056801509422acca4e83b08edb0cd402146dd8c161db236bc7790dba1de44c48a6909ee05dc37987692116188451089e9271e1b5a510c779131229a40bb8e670b961b5c43281fd0dc210324c4c7790dba28ac51044f789ee13c44c44a2b83fa184492486e90ee628963d486249443399c00391fb08191de629c851b0ef1135e26784d7205d10f626984cd205d108e21e93290845287e9af86ce887b10f43bd444f889e4ce21f0c14b07c205246f64787a75633643c38a2119a52716152829f138928665eb8ee8942b3b646d88ed507263b5a507cd5307b63552504c0d923c5228e45189ae87fb4d941fe814b028e337a502c07f0d9203cca254a039b16035480449ff846234ea4fed4491e1209fa4a3c535128e01fa4f1c07f01ee508a4edc6450c5a16424ebc5c91fd1274e8f08e3a93a31924323800b033a) (ReplayFast.packedGroup 6 0x29448238a7122c50176814865d208a010404283010c8a185c31e86490786133402685890c0210f426a83c92876191c03192ff27ca019c08c840b194e075402e836b08121e1a043cb9d1a1d0216814863d008210f4106406594563bb2031c0c903760464019405d8c02083402e90c927520bf202ecc3314521072026c3ad0afe181497c8301008f2b443db4041899a13541e483c52052192432386450c2e1eac32e943b0b2200ec45e8c31080a0eb4300804103aa011c82385431de2301451080d504a2296c11082fd0de1011e0ea838b20ea1e1a020c403205218f4322865d208a134c26684d508021014962837b08f23d5c02083a50752012c01d88bd008e00cc180860106a63bc417e80d505d1012e2bf8a1e808f00ec3ed4041880640a432e8f570c92191c31e864509a6133426a837b26b606ec65392ff01a640bc01dc571117900de22e824718b900d623884070f09003e23891a28013042476480091e8600dc68e8f45168a052c0d88e290d1e187c01d800f03b24224594849f0da247ba007cc2f1d9200247a180371a3a2d147a2814b1c521a3c30f803b0362041c193818b200e01040b88bdb2276155c7a3855d1d46003c6e3803501be484c9b38f3d01363d042278b888083156c2ae85570d0e127c22c86d1023900ee76480371a3a2d147a2814b1c52041c0d88bdb1d9200dc68e80091e8600ec2ab8f470a8a3d140a58e29001e371c06f805d1d4644ec0438f4108ca303201dc1091d9200247a1800f1b8e00dc68e8b4503623d140a58e2900763cbc347861f020e074c0ec8171067e01049b686d115fe2e2c3678f071e6e1b6a020cec9006e34747a2814b1c5204245a281b103a60604751818d02e207643478107001e371c01a80df00123d0c197880d21ba3d047fe8f47097a026c9b38f3c80773b240048f430076122487680091e863b242ab8f470a8a00dc68e8b451e8a052c714868f001e371c06f805d26da4dbc0ce8c1920163a8c0438f4080773b2401b8d1d168a3d140a58e290d1e187c08381b1001e371c06f80091e8604240e9884702e2060479d936d1d461b448e18aff1e5a2e2c03286cf1e0d00de0048f431d923d148578f3d0392104c2048f491e7e44a4389870d17aa0de471480411e0d0046097812b021a130a007cec90a6a003a004c0090a6a0024764800f9a3a06e47148b45009a1bf2004c00f0012069a007c00f1e7a04245c240099d9206c40078f3d021200240a1868d003638a40088f4502963474202807a8023371c004803701c63cfc0318ec903621a34714803b17c63a8c0b9814301fe00b40088f3b034a2ef4796828b038d00460d88143004e0d445e0877c801300dc76490ed010a3d240968dc7001e3cf401b8009008e05c4714803b104a3b240d88d97058a00441bd80251e8a012c0a58d1c80233d2479f83dd17fe3d043ea8807009608e40088d1c810b003c79e80091c5204245f381b8808f38a441282d31d9206c408481d1067e0d4479d8d971bee0b1475181730206208c7964009904a3b2401b800f1e7a371c0848055010a2f9c0458047011e02440498ea31e5a3d045be8d1d006a0022045cd1d006a015423d837d06f63d0479f8b43292e412a042c00f1e7a015441280371b8e3b247a4812d02ee011c018837d06f63d0479f904b26ce11041ee904507320e7458f404780aa43b40124037801e3cf46e381091e5e2e1468e8035008e05c47a283f5029638a4042803702ad0216232837b1e822ffc79f40379d92011c084800f1e7a2e1468e8f45029638a45a2868f0c3e062c08383f502e2371c01a808508063cfc5ff8f41097e024c79f8c2f09b6202c01b843b287902167978dc70b0a16047838f3705121e8a023c00f1e7a04245c28d1d1e8a2d140a594811c51003e084800f07a20fac03f8d1c801f371c222838f08f63b240238115001e43b40e5400f9d92347402e844521da003c1298bd90d121bfc3bd85451406021463581b1168902161548ec904a62f6434081c50fce3cec07180851d920424391808b035206947a38e731d4611dc087853f2791003e76490ed1e76347402e80e3010a06140b88b870d021c2c8df8723011606a40d28f47001e39cc751850d1e81061676490ed1e76347402e844501c6021408481eb0e661cc42108723011606a40d28f47001e39cc75181851e8107ae3bd8545085d072e79d808f0122024c7518f2d072a0c3c41540479b8e072c0238e29088a00fc0f5870f072e12cc7a241eb888a038c76486850e6a2e1c242817102e615141ba8ea283cf1a840a841cb8212406a0e4c10900fd071e042824b04a6079a0dccd1d02963d120cec19d1e89069e5a28d1c833b052c5ee8e28806f3cbc783803717ee1f1a0abc5e11e9100de68e8f37006e3c1a084c1091e5e03e476441158bb23cba084c1090bb23d0a084c0fb1d91036e87b836481a712b49be8032815b250c23385bd2571019e104820b0aa9017e2e486190c721ecc2b6885f259500f645488ef023e289a01cc88f023e24ea012c7b712b9007e2fc9187002a172c00f92750b120e940128bc308b6398c38887590bc21a42012c643004a01eca5580c5071a0a12012c6390bf217c43488021083e413422687eb0eb20f742d08b388043010c47090e70485007e3208639002a10ec2e58253003e44b4010820904ca161413693a90ace))))) (q (q (q (ReplayFast.packedGroup 6 0x4ec42c540df81be42cc5db40df976e3ffc06f40e39a5a3d5411a8f0e81bf0e1c2c740d38c3e4ee2067cc11050902ee3de83af0fee020201bc19b157603c401b409f891a425204dce251c6a08ac6674093893a0392026c1770099018e37d89468097012c668404d8de61dcc3848da2807717144f84025809a1f9400580930076013400482d3001a0f446a7802500c6377404f8f5c80770034121804d0076026c412861f009e1ff44fd90b3041a1edc81782f909a2106c570841880c700940068d4f009a00ec00482d307a245fc6ee8ca10cfa43fc8b5402580c601340068da70136090c30f803b017600740188467205e009427f84d1051e2eac07e841a8177026c02688250fca00ec05d820b12e227ea05dc04d0fca026c0748f8b007608340298c451c9a2d942598fa080c701340068da70fca00ec04d88250c3e4d7417c82f313f60b14229820d1762192c3268053033e1e4c031409f96f6328204dc04d0fca21e2026ca1d00763c0400682432182032c0f480e9009a16242e5908306e2187c176860509a21062026c03b1e02003486080cb03d2002c4b88053009a024e0bb8b74809b353c726814b1f4100ee95f8c31000e002c5ba400d801600ec6188007009a0244046800d010b172c46d400d825a023404890d9001a1fba026c08501260eb480e84050076002c5c280f5060e0c2c30f8071009a1914325864d185a0da48688a34812700ec618800b000e024a042c03b1862001c00580850127268c5ba4085810a14d401d8c31000e002c20783ad170a03d4079808b106e024c322864b06da15a432c8f651e2a3d5420a8dce8127162c8e6879712e2088a045c0590efd021601d8c31000e002c3f28b74807700ec024901b017e1ff404285890c961e4c32284110fca03dc1bc808300162dd42b4808a810b00ec024901b01ee030c1bc80830a6a10443f2800b07524d9c0498b750f5202143ab8b9d1c31024e005830b06f210443f28b75008205dc772403b88221f94005803b0126012420280710081024e024803b080a01c4005901b01060de418390bd02d5022e206817c810b1b5c0be4071804e00b437b406794ee3b7a01dc411007620943f28049001614d404183791816016402089b50f264f1c0088b750f52018e5ce8e4c80830c845ba403b805e009c2088049001600ec30f813f0f6e0bf429a8083061600b49d483491d32302a01dc307001740a482286170cba00ec005832d027e0c02005c03b205218f43228617208a50ec005879700c6104420c80410f3e138c17390da80c716448d2858b075a07d2005c03b2876185c81486450016018c8af8a35170a1622031d43b20521914005865d28a201340248083203603dc349404d8b22162c1d68b85017e1ff2005c03b205218f432286170f561974a1d841908360e9402091ff0b164bc4367803b08361f94a1d8419074a185c81486450c7a01041d6865d0c9247fc0498c5d0b1607f4464847b0f56002c9388861010e018c56a832313724bcc4af404188320eb41d2841b08e6125405f8a350f3e1ff4267902f0b1500ee81486470c2e010401d8203183601345f140659a4a27fc6be404d808240a4323803b094e144430b8203183606dc0878153118a0f241e183c528761eac31e86450cba411417382df142215c43fe879f0866276c4a9809f10162cbc02782af03b2002c45d8087111618ec35c8895153205e201dc0412052192432286170cba411401d831f009a137ca1b90230956162c2c48093075a0c048bc82fc809b022c26890290c9218f4322865d0c2e4114173813f05be18142b8804d0122006405f80cb1582406c156820d189d01362b89045007640a432283c9209a01041e186170f561924323863d0cba1ff43cf89db03fa026c5978a3f0d9e013c45d82af08d604d493880870e0601c47458062807740a432e904506020214814865d0076019c020943b0c2e1eac82281d5025e013481182e7046210144ed808300c901361e190452052192431e86450cba185c2c58589080a013426883fc810b40a432e80670c8a0104a1d8617208a192419a82e305c24a7c26f9023095616240498405055e34aa01dd0290c8a413402086490c8e18f430b87ab0cba00ec042833519ee026c2c98a1f26ea033c04987b4810b00ec02090290c92191c31e86450cba185ca1d808b1eae114c04d858926ea000c042409b8bfe408c2b88815190a27ca045d0290cba0c0482240858076019c02090290c92191432e8617080a15fc045821109be0abc255809280cf010481486490c8e191432e90452876019c01d809b0b1217fc8118571190a27cc042409b807607f430b87ab017640a432e864500821924323838f074a15fc04584df093612ac0498bed182e046c33290670e760b4425c8a4281272b444fd408b878640a4324863d0c8a197430b904509a2013201dc0412052191432e90452876164401d88bd075a17fc042c3011eae2052033d0290cba0f24a1d86170f56019c30b87ab008250ec82290290c8a197419a82e303aa04bc8118589080a1e1a033c1d5025e2e747064063911224dc2ee896680bb1cbc45587cb119d010602084cd09aa0f0c30b90452052192431e86450cba013402e80530092107454d878680bb411430b90290cba191431e864907861334020804d078a191c3d5943b010a017400886cf002a) (ReplayFast.packedGroup 6 0x15632e86170c5e097c8448bad06f6033406b847900aa1ab404c81430b0a09b40e1c35b0f0d026625584df0222026202ac5a300aa20b209cc617002604e49f486c304c20dec0e1822728cd070e12f93e90cba185c0e1862e84c3097c9f4865d0c2e18bc84482e9038738141ad858504d904e630b80132112070c09c82e9197638cc13081491c0a37b40d8877701f626c2174c247025d0986361865d0c2e18bc12f90891c5638cc7188e2d07263814000835b06ae1ddc076826d0b06154a09cd4a91cc6219c37d94b51c4e000409c82611c35070e0e1826980fe01f40638f688387318c0e18bb7079e4e5c06b8269025e1a34a1f42699c5632ec7198e311c5e38d40a485471bda108c5f184fd1bf9070e0178451197638cc0a48e05032e37b20bbc579098905969f48867099505160908b3309d62c92009c30500250146134882e80274bac844865d0c2e18bc5278165028a0c6c009848f00a2070c0bb819d91d62d4425382f882ef05dc091819c8387120c45c419d89d6070c0398813165905de32e9089164a2d045488b59090201cc27a86130d8235d418f817680270c6c0e785270cba10ac0b292eb1b3614ec24980fd0ef20ba484480131562185c3178a450b061c5a028cb4d00a2123c5b0847f00e6048c09081c282cb4bac044c65d063602242fd868a828b197418d9089060a31ec30b862f0b5a28b40398a4f148213bc16d868b146e11fc1c883ff0e361cb439c819d100a12d425d841f1492126c08d88eb0a42145c5ef816502862ac42478144860b197496b408986361974345852d0c72022217cc5830b0215dc31f8a51266a050ca518b9885df052c656401384b2004a174c5fb0c82022209cce31000238b409c8e2a8113097c84480890be20c6c3f48043069e19cc9d34227820e089c9af42db8c822ac43ad42cf8c2e0b3a16bc31b2112149c0e7842b03321b245f18786859f4a0c24f93250806091a156ca3b16960d04563413b8ff204ea147c28f19b634ea147c7f111490a0e36480fb0f0d09a613683e104d2051c429426d91662e0411a822f1c3509a61f08cda84cb0a7c15289cc84a325ec14f89c2848f127c6c34241942a3b6a11ec2bb26160c948b6822905ad078e17788671885070e6ba88671cb9060e0918a1282e72204025415d8b363c02087c10f03062122048cfa1011e02440468ebf1ebe37940ae8e9105ce0b8c7a98faf03c605cc0e18e6082e73e840ae8e9105be02447af82e705c6023c9c0808d1bca009c65282d302e626ec367852b093e1b145dd41739ea63cac60086d3192905760468de501223d7c0478ebf004e3e8416986d5020a1a648a590fd02ba39840b982e11f5e4e045c88c9502e246f47954173811e3afc36a869f21aa1a648a580911ebe00a47a9889b180243943ae415d85a6023c75f86d50d3e43540468de501223d7c7d0817302ba4e041708eef1ea508e62c493750c3e22c414180328457196c2de862f076e18da02dc3af0d6a016c029822a84634684512422b8022132a10fc2010f95048627a84ef16c100e601c81210246220a0a2cd751d1a051472e41038c2a040a109c7530e06200a107cc390c8e21b2101c52712ed07d60d69283034a293a0f5c1fd02362e8400341d180b6001a0d7c3051bdd045632d8114821f06bc0874071803601c20e5c12111f5072678089fc838f0ea44bc41c5836620220ddc575119506e62b689e8836f0e0c23a91190f05069e30d84e4809301245f741a587520b6a0cfc6870af905b63c5816c833b170c224418d89da268a0c5c11f02f1061624e897b006e13bc0a98c2a82ef52a46e2807e82b70cd431c8089279d055e61c8647205104d63038a6e823b05dc3794119854a49e2049c7390e8a024a073c177061902e60ad89d6816f25d44a940979cc601fc9f487c080d70a7c10080b9250d01460058b328097012c028800b15bd01460358051141901ae0358adf0016012a035ca0d00d6025c46a811f02ee28340258b8b1586170c073409780d60adc025406b96c24954506404b80d62d8455c809700962b7c9c885af141a1a7446a8a550b8617145618015137d0146028895e8097025c0358b61157202dc4af804b137e0a7c039823d0d96422c9678a0c8097257c05b806b16c22ae42e58adb0c2a16dc8d287b3141a24c403981230d22012a05bcab90b66257a04bca0d012e07f456d856d12be08044df89e9002a001c56f4097941a025c46a81fd0232047456f409780d62d8446a81251572172c2e48097137e2b0ca0080b7091e2c4a04bc8d500d62d8455c85cb0b9226fc561848f012e0e4423f80010fbe394a08ed1a515b504660358b6127221ea434e8a0c80d72b6c08c8adf1572257c2da806b0c521da48458a0d02322b7c55c895f0b6a01ac314811915be15b408681fd0c0e20cc8d082d1023631346ce8ac3141e26fa035c06b15be046630b849f1066040c56d406b89f22ae2028ca631b661dcc3848051155629cc31340518c42298c56f8db30ed2422c93d89bf0b9616c456d88331c420c1c46a8051158601ac0fe820b04120b3c08d812316c24d6419b94791572123c2c29432822b1974539410f83062a8a086cc37000d042621d8006820716dc53a856d0c5e416c31e865d076a0e843ff8300801716f400540f7887e03da07fcb5d09de2cc207bc8f909de2422074d0b101cb)) (q (ReplayFast.packedGroup 6 0x18f460a945c81bf12ac163802f274648ba010c13f0c3e0cb42c6812f0956008473180df004e040c1854021802604bc1d7813f0c3e0cb42c682c724662af437d802081bf12ac16388250486167a009c01b00fa04fc163802f004e00b430f812f075e1304196882d0696248c9198a23002649d410d8be4819b373414240b9a4aa3b32038c56d0ae2082c1858970801b187c1e4818d0b7247ec038839b075a06ec00690330f3e4b1405f8494815f02bc5ae40b1a7de005493b40af89d62db204dc2012631026630d84a880c3149440e85c9012d0146a248f09050100de27a921c8003000432e86170c5e058c01b805100c2312c2db898b0cba185c31785bd12f616dc028908900c2312c01c88930132149428f84ef013625344c78def09061b9c3a4854e813706bc0e5894e813325ec2778bd10b9242240af8097199a028452983eb07b2397406f8e5680c3476409740518cba185c31785b700a1015602a82e880a3422402885c3130501464498d8112a100de0b1800100c2014404c81232112197430b862f0136073c6cd82d70ef214f434681cf08561b245fd85a51b3614c432e85270e020b5c18d85bd28de160c4bd81850ac600dc2778929030e2a9204dc0992112253ca1592d28133422432e80890c2e18bc5b0894b12fa0b5c2e186ae8113185c31782cf0b6e293a030c65d0c2e18bc2de865d0c2e18bc000908900c216dc527898a80c30c6c000897b09ea0b6c0b1865d0d16018484489490636197430b862f0b6e067497d897e80c3048c258897b09ea151432e86170c5e16b4844843b08fa0e448cd873d0e3e0fec1dc8a5900c24fdc408406192f610ec2a2848f2679014632e86170c5e16f42db808880030c1400040138b460f3424f812b02164d7c0db821b171a4e8a000d2eb0026197430b862f0002046c028858518862e72028c11b00a201840778b9d1872117c621406180a2046c32e86170c5e42240308b9d1872310c22f80c302860444058406180a214d403080b880a3046c12f805106b652a43c380512112026430b809b04be52a41a6811b0cba185c3179089237e13fc0a1802f095602c49d183cf007a18142bb857906ba09d407e8598813301442e5809914ae197430b862f211200b44a18b9f0286035c5d6926f1739026612f811b2952070a028c08b00c2046c04c80af00a201fc03e80c5003a092a05cc11b00a102be04c8061211251b4057409980c2197430b862f2112026404d80af0236185c00d807d105e02c4177889c816312ac0bb8c42815f065c0a180c300fe1c5a04dc6030222528c06693348133046c30b8099113a370c0a38bca8133127c62184e1084e137a030c11b04be1974844876103e6088c78082251e1200740168031018a035406c807d007e050c0e488010cc62272000c01304be422400087610446096478082251e12007401680310b46031406a80d900fa050c1e7878109c600fc0e481ff0f0e0ff40f285c100c2267c19489a080c3438c96189ac807f02bc05880590cfd000632e86170c5e004c8448139007e0ba403086ad0002026c2c180b9266a026427040b9809e2f0c844825f0c2e0ba425580b906ae0c6405780c3044d02e6844825f0cba02e40cb90d106d102e6844825f0c2e0ba435684e30f0e03b40f2409b8002422412f861705d20184136835b01364cd42ff878704da097c1aa86ad0cba42240a180d501de0ac463085cb08be163a04dc0ef011a422430b82e90d5a197400d84ab065a527c05784db027a1734154850504ee0382000d08904be185c17480610d5a00040a6835b06aa02e42e582ab05520a1c5bc9335044e129c24f80d70546026c1f991f90f75026e3c381bf01361584a2781211c2d02e6844825f0c2e0ba403086ad000205341aa835b0cba18bc27f91bf044e006c255832d03a6136c5f185790aee0fcc1ae80b90a0e1de4603822d045102e635692070a8602e42a8822984ea2e4c476414da112097c0a6835b0c2e0ba452c865d0c5e15ec0e98a3f237e089e0a1878683a712ac9a84001a112185c17480610d5a1974317826d0002160c113822909c6136c30181d28453197430b862f0b064224174822918162e7c3c342298cba422402c828506d20a4c0e0833c844f185c12f90890eee07961ab855283a7185c32e862f2112097c17486ad1706161425584cf0286065c8688369171e0a74070c27516710006174826d0d5a030c000814309560262000c26d000216141478283045e33146638ccd0726332a030d4a927d2398c03f86fb296a03cc12082291c0500fe30b801321120154134803e80ab114409783cf272e127c5af403f8026015430b9089188600fc26884d503a6016403090890cba18bc0e980e117c6318c28c86ad03ca00b408886050af621420f2c65d2112050c0cb80d7054631841ca85610a5d074e35681d30286035c6c483ce83a700bc60583cf09fe09b2070c0c3018e0d8c0a140cd9ee2050a030d08904be018465b8073167102660888b8280c31ab41ad81b1032e03b413681d30036302c33680b0807f1ab40098055188604e4030865d04be422419f8787069e0d6c1fe826d051e08bc6668cb505aa06a401f804f24a6077c8bf825304f6241c65e852503ca048418a8a7f14f61f0c53e403f98c63324662800101c200fc221809921662edc1ca8ccb07ce29e204cc2530779) (q (ReplayFast.packedGroup 6 0x14c4802855900564e5c269856d0fe64d7c568803280570c849f7805d005629dc59d808300ce320a041d1570c262a82033cc7f07b631e202ec32117e60cd453b836f1675009e4248026805701645e09333037a124c3ca8c9d0b39009e27183ed09bd003e24f932500b20104295802b093e1f74041805d004a003c1848321066a29dc547868f004d003e24f912307420094042802b0a56206424f8067024e017402c87dd008200cc0468d871016430c57985cb08ce51bc003893f0502003c0588a6b060e0a646378c5e811b186c24f805900561f740938025010a00cc020805d1075021624f80c90f421f1486d825d0c364bfa041d03b00f603ac0cd406780560104012849f0c7217c46c387e9008642f45bb833516064fec26f86bd0d36086c77881a30e2245cc18b405d8a560104012849f0c2e30e40008d8700ba18f42fe8335205206dc021405da50614ac61c8025093e185c6c3837b024e000402e865b1eae202c0dc81f4805714ac012849f011e2f8c4348129024e061c0c080670c2e4a0c2708a4b06f60174019880b0c8a00aa033c869030e049c094808f0082009424f80670106186c414808d2022090c91682c903da430c042408d80b2009443481870302019c041808d06420cd40538a7718d1029e04788690252049c414861b030e009424f922d059207b4138408d82d60db4067408390d201044338083011a01040538b38811b1a1c03388690302061c093852b0082009402c829d091e023485288171462304407040a78082020c2df80670f91023607e848f0b9a2132041c02517c6023c020892310760342033c025060d017602c8c6080a739fc6a4804982923e62023d195051101061d48040804f0cd403340218052009c0104041808e009446e8bb30c8e3fdc0204047800201249418c43008e20d40fe811b1766191c01288dd093e42ac02c8307136a17543b180fb083a16b42bd86050c1a024437487730c4a2dd2024cc43008e014c941883503fa046c012849f0d0e31948558b8b0106255c046800105560c1c02485ad0af6181422891250c1a2e5c0838cfd208242fc422805d055a18943b4908b01230b440b1408da506310c023808300a62ecc3238025093e1a1c0ea8ff7061244940838cfc808f2ecc3238025008e3fdc01288dd171601c60038b74808f011c9418b8b05ed01265fc8418808f01645d9864b25062e2c6218647004a0a245f987190e4e030c3468cfd008e00041838cfc808f3fdc184402f8092090a015d0c311b50096046802f004a172c02c8a9f005604fc0538046805700ac0468bbb005e248a023c04724310096015808d177615fc343857b041600bc012856f0ae2127c917804700b21bec04880711896229c0668a3f2066280405f8491054e2ce2066c61f02da23c2048c57f0b9614ac04083330f9901c6017802b011a2eec4dd8922805f00ac0468bbb093e48bc023861f00b231141d48c7d0f264f049418647005e26ec97f819f134a03240da823306d201c2017c3a9250631145c5802b011a2eec2b885cb00b208fa012c02b011a2eec2b885cb00b202445c58c4507524a0c0178024812300ac24f808d245e2eec2b8856f008e251443c82f4811b19043c985f9230a007c31c863d0b9600ac02c849f12c2130c1d09273008602340488c5b05c60b841e689a504363bc40e087cd21f61eb43d780d104920824950408d8086127c0468091848642e403d408d808617e404840478056127c02383af07420ea4046863d0bf218e443692d724e6010c048cc5b05c61dd2046c5cb008e00ac02c849f177648bc2bf8a9f0349004e009812a808f00ac30f8059093e2ecc941909b1886192c32386410c5e2eec2d1802f8af608fa015c601058e00ac8c292830256310a015c2c70bfa00ac04680a6805700bc01582c7093e011c25b8deb086e3724095404780560b1c16285fd00b2172c05383a914b604b43d0858501222b448448d27109e21c441e880f06821ec2015c02b005f18048c2402b858e17f4023802b014e1a1a015c5cb005e17f40158bc903a900be02385fd00b200ac51882c70c02172c44380a70b1e077c017835b161e0332017c6010b96011c16385fd014e163c02c802b1462221c0ef80db01f2154c0179436808f00ac2fe80590192011c2e5888718d61f32023c5fd00b200ac2918c608057016424f864500561a1c32f8559103e0dec023402b8c8a016401587b70f9a0d84081402b8c8e19142fe805900560d6406f87f9161e373448f40df8c8e4ebc07786470c8a17f4015835906fe0b1430f8059093e06245ee8285268e036406f8e6d0f4a077206fc49f06f6130a015c2c5005603bc32282c70c0217f402c81d50216037c0c4812101aa05040da81b31b9a0bcc0d389a881bf191c0ea80ef0c8a016424f84a3070a037c0e28863024307646c580c50199042e32382c503aa19142fe861f00b2127c08540ef858e0b1402c835f020603bc019410b94b62bcc393810f070a037a081cbb513bd03be01582c70bfa029c3238bb281c305ac33040dfa6b64d8c94e402f82820bac16f8366804300cc5da812a8027004c1d4812e802712ac09f82c7005e006c013802d0c3e0cb4416858d0026086c91740138026163430f802f004e006c016882d027e0cb423c80df025e0b1c01093a91816161c1d783cb157a01644b190f71de2) (ReplayFast.packedGroup 6 0x422c4578deb0d0e321c08d80131bde230200dc01b121a09ac054401b8152006c291865b015e037c06440af815237ac00dc12f015e047c054865b0036261c2778bd108aa17142e1892912fe01644eb401b825e02bc08f80a90cb60f4401b8073003613bc580832b1591006e6668e6300fa01fc76789e31d12006c0618168815f02a401b8f33060202a449e8073287616b401b8a1b115e46341528705048a1a8c5198525015e37ac06fc0df176502be51e842509de0542054c0af015200dc5548a1b057a238c0728b0b0c1e502a072c037015202bc55488e3143625a4005873e815302a4505832301ca22d45268c970b9e0e02072c0a9141602bc64687070e92002c08540a98152243a05fc4f5068902a60548ad6815f058c01b8add160a242c054c32305b1017e3d48188806f058c01b8001015e039408e876913da02fc02f4037806e000405780e5023a468445a801f0152313451940a9800202bc01b801f000e07f430780a8806f00dc5b540bf800202bc30780a903fa04ec003403782c6151405f800301ca0004057811d0ee21d2401b40bf800202bc07280e70b8a170c07280bf004a4c8205fc001017e02ba083c11f02462402057c0af15b2041c4888a4d116a047c8cb86e92696007c5a540af949a2b6415e8107122203940128b5d015e429a0a2c5e916ea139c8fd8002815f2d749fc86e70e922db405785d10a9d041e4c989ef0b8a22d43329067149a4e3c56c40e580022dc40b1860f000222d407281070b6225fc1188c4c81cb0514072801f017d0516072860f0f52041c3fb8529075e52744a084c2821700dc0014107800e07f437285c31466434c54340e98b9621d441881c7148d03963d480e50b8a000445a915281cb03944d3925513c103963d480e50c1e2ba44d940118a461f841d481d107560042072c18902c502de039893c80bf3a6c5ad403d96c2048c0b1403387ce000a017c4eb005d000e59c800304d605ca001c0330216000c516803d093e26ac3fd805f0c8e1fb45d9405f806628b496b8172807b042c0c380030c82009412882af02ca1c42019c10b02e600cc01e908915d900f6019800302e6042c0c68205234a16dc2b687b31082015c51793d71262123c4258759093e1ffa019cb390c1625ec1529279000605cc2db8a2f10a900be2998032800700f40018b33145a2c945968145258e1ce43a78c568007042c0b9818d234a017c05b8c0b031a05cc8d281fd040a1864017856d0b6e1ecc4bd8107055e442c97c80031b4d02de0c68173234a042c2b681fd040a186402f802f107e19243d980570b6e082456888b10ae61eda02fc17325ae1924323863d021625ec0c691a50df61ecc02b856d0b6e081430c93750d9e017c9178bb91b72000c05b85a704a20abc147405f858a245c5688238807b00f4072819f02e6042c0c685210a2a1ecc8d285b70ada017c07440e5833e05cc0ce818d007a0c745a8862d02e606343d9856d002a03940c2403d833e05cc085819d12f60bfc0c6812f03aa00f40b187b3234a16dc9f481fd1c32209c36e85db02f638520cfc173021606744bd82ff145a2c945768145011e463a0cec1730216063459c87b3234a20fc02b86470a2a017c0c2cb7f23d1042e0b9800115de2a0c085897b064a05cc0c686270e06422c8d281fd0cd5042e0b98a81033a1974576819f02e619745168a8115da0c945928609201e27540c285c3163600544bd82a5021506760b9800115022bb40ce819fa3b22c6c2e18185145906765408aed064a2ccc5928609201e27544bd82a5145a042c11e843512a9062e0a9818a831b058c0c38aef0c16170431d87090319061e00081739676112c59d8173030e215400f8321023a1dcc3848aef031b46344bd4189a1a607ac0374173967605cc0c3c7a90c0e285c3a9818882e72cec3038b35031a2a0c08e87690ea6215400a88f702e6061a0c6c1630f5235ac869806f10aa07f408d8015174223dc0b98b2683131b943b48611023a2a0a0c3c025164d06163058212830316fc05d40cf803e197c21a820310b209cc06741779c42456c01b4173a48e058a069c31f01a505be0b18313009505b62e289c082d707f43a9815f82c622044cc414d96ae25ea046c79d011a1d446e74149825e00e44e9413d807613a4766413b8b9237cc0868529136e0ebc09d413982e6058a096c5c3026904ae0b18fe5251904a60b788cd0219049e3168d7c824316dc30a88f28223171410f4085a0e617b46144065810a0192085ca8111ea28b459291df15d9007e292801f28dd041e37d93e90b1d040e9c48b10805f17f40178c1e81df07f409a40eb912a491c4c640e18f9e012a06fcc870025036e7c58aa71f290346245822080a33c0402840cf8b96007c3b340cd8c1616cc241829f28e1018e502864f00c503264368001060102fe5b5890f248e2d6a054c7a90c4a1da4845888115ad029e97692df138d024e00380a9140e0432047c12320c502363ce825704b63c52042c085045e08ec7a94085939e3df2041c2df0222065a033c1cf0a4e197ca3581e10dd501760fe87368067024c280874f0a9100ae09191ec8033006413340278d0e37ac0078041004a127c01580330ac21a3c0134033805600948ec80411bd6517c34688de8057148c02c802523b21a1c02087b924e61db463083a10b96321c6f5800f093e)))) (q (q (ReplayFast.packedGroup 6 0x1e84528925b0a3a18e43c9896500310286003925b0f4218e40508019181642cc4b240a1800e496c250851d07522e9c2644093a7f2058a037c093000e37cc3d0812880bb009400c401382c6004c02e806f003204743b4908b014207f4168811b00be468430386b5189a2562050c1d100dd017e44081fd03a101760b1801300be03ac02e405f80be058c5c587a9000e07f457285a880bf058c02e84f30006017c0e887a903fa04d45c58041182d017e050805c80270174009805f014313a44c6405f80be00543d4888b2545017e00381fd00ba004c0b188c309d2256c39b897c80270adc02f800703fa058c00c811d0ed2422c440801312b1017e0b1805d0c4217245c583af0cae02ec00191cb09e629a202ec05d00de00948ec805e80df12944c6405f982e039a02ec32100ba017c47e899680bf01740b180a100de02dc5c5805e816f001c60b80b680df000c03085af03fa4234165405f8c1e1ea401c845680bb0c8402e805f0632181c2e5801f120a001c00881fd00de24cc4418939126a170c2f3406f8c0e028416586e9285618ea02fc05f00bb0c84033816300960054003805d1301017e0b1894f1122017c5b081250f5201ba05bc1fd002624e4446894900be17744be40af827a04aa040c89511b2136447440718722000a033c52728de005403887c50cbe10d40338e63019e0c6c0e782430ce62fea038c0150b96000404086e100e102063e281c70a4e51bc0e780810a6a073c18840a98dea465c0a986df0cf6144a053caa106522b8a04fcced09fa357204ac275082e000a040c31d278d01e679b814880ef13ac091881280b7187c9bd86048057000c2c487c901b615bc2b68bb68033018437d801900b649c43d4860700561b3200cc621060e090c190805b00ee018400180e9091e01e42c285bf07a6006455e8603098d00661048019106a25042cb4079891e1ea40018d4f1f3a0fd403c405b80ee14a402d407980c207f40b187a91fca183c57586e480ef003c0b1807724e201843d480ee80ef0ebc2e4806103fa1884001832100ee169404f81550bc901de3fb83af0102005432b807702c61e3402540778ca204ac279803a80c3001c0308077021a26f43fb88cc80ef001c03080150f52000c27c92a300d302e40b14061800e01846f98985137901860018621000e172490c838f00c20c8400387a902c6183c3128769211601a4549898d24f6279c00f84f916c215ac241905f00221c8429883b92142186c2538ff280d31ea430786250ed21ce43fa40618f52058c08b8b650d3a2462015c4f90005006e30c86308023006c0088b070152000c008801b00f22c1427a807725ae29d432291a50df625a42d98073024d006e00080768023058c01582530036151403080950056182c008806905421714a534011802214ac93591ec80d30184530401b80ee018400d8a950cb64b5c54b401b80d2029c5b4801b116d029e5b5826b00ed01a6053806100d22a52053c0770cb6018419f8ff6811313d4001402b867e01dc0088061015e196c0158203002a08ac0ad402b815e01844d9802b00ee196c044801080d3029c192860b23da0d0c56a87050dde30f40a385d100d1029e1928b610dc6483a04ac60b067e02542e2900f246232445f54095936600ae01589e080c3182c19f80770c32025405b86bb000602fc05382af125201cc2d980c913c213bc9a78d3b00c22762064c0770c321aec3f1865b0022149c96b81650e22069434340bf8022003c05b80770022005405f943b0b6e0b7205fc011002a01dc05b86190d76000c05f898712fe0e440c140bf8c16046205bc095015f02bc05480030022005405b8b470c16263c15285b3269d02de008800f002200540548b190006182c27a854f031e1d3c0478b3c815f01dc057800b000502be4f5833f014e02fa054c00b00ed02562e282a10c1649e203cc07700f216dc5b74079a87601de5b887a90de6468403b860713da199203bcb710022005400381fd0f52058c4328ad6806f11fc001401b864a1b8a009c7a90259004605480130006006c008801b0c0e01dc0838037000e07f492a82d104de2cf201bc013000600dc8fd890c806f01dc08380370152006c009800324aa499c54683a50b9204741dd8769012a1acc0bf4077806e006c3078a3d09e202da01bc0371611006e00980030152006c01b822a8037293401b8b0b1222047c7388ad88027004c00d803700ee2c2c057811f00f207f422382d080f3006c03b8013015e047c03c80c91696170c8718ad881930f444694077802602bc08f80790c1e13e406f92250a824454838821727e64fc40fe87690ee20afc16081090d66422c3528abf029e01dc0d480c902e9037e3078037244a07f40038df3160d02be03c80af023637ac05440b7982624f2057c01b149a183c27c90710ee21a9405b815080f3004c00d8037084a01e450d8a4d0c1e13e483887690ee21a0c90d86b30d4a05e40a781a3020a032203cc013015e0e3c06f860f09f2309c9f987690e7201e456440df815e0e3c009842500360f4407f8b5d2226023c10a807905760b043508741029e1ae40bc81a301930bec0b040af8026109400d83d1015e03fc5ae808f0d421a5a057c4f900261094307801b244a07f41e886ec8027006c457891109f2004c08391f51201004e054801b1222183c27c90710ed2) (q (ReplayFast.packedGroup 6 0x2047df4055812e0304053805481cf46344cb40e58246023c0f340dfa042001a06dc0db01be354c0498fa881bf01a40578d5681b73e946a880a91f45034e01b910e819f3f2c7ec80a91aed03360218477274503266a58f89015e3e4205dc0bb056602ac7c98ea909fa3e3204cce190bae382202dcf2100ce344202acebb1fba13f47ea402182963e6200bc017000d007e6b884fd1aed005e00b81ad0c2e007c24f802100aa091c89189910742035c34693de8043000400f8301041d005e30b8001003e4b5c2db856d0132191431e86490cb6055c6f385890b16008400b40259d1246bc0338790803f001c0d680cd0b6e1634012800123b2127c0f1805b0d0e4a0c5d989251886123c0ea801f023602542ef9397272649c4a3480c901c2438c0b1405b800e03340d681e30b6e16340128001055e476430f849f076a0e842bc858527322f944b28029223a016c473886d041e192401040cd800e000430f8025093e50ec31781570c8a18f43238649122e4f5c5d98e97004243d40d240c99dfa3be427e8e9e817f1edc30240bb81763e5a04bcd7f07ae33d2001c0031de63bfc04b8d04800702fc05580031a1102fe68180a11ded02ee7cd84fd1d5902e639280030eb102de292856480070f7400140b187b6000a057c3d9000502ae1ef800281530f8c00140a787d6000a050c3f70005025e1f2800281270fbc001407380e6000a048c3e9000502061f8800280ef13bc001406f8906000a034c3d50005019e1fa800280c30fe4001405f89ce000a02ec5b30005010627d8542805f13ec85140118a320042015c5090021009e29c8010803f147400840198a360042009c4a70021003e13c827680133dac75384fd1edd00160028008800f004c01585cb000e003c0138902802700ac003800f004e00ac003800f008201843e98025003d001e009805f0026003c020801900d200bc02e90670e76058c003923705a20e3c0fe849900cd004e007802f0c1218ec0208cdd002501a6191801280bb003c02087050c4e0172003c00710b5019e0038b7480c3001c8e3405f800e49da020c007162900be0038b66803f001c5504013800e2b8a007c007001e004c5b3400f805601040074013800e00ac0098b73003e2b8c017891b0c12199483380928027001c02f8011005e246c0078ae30056010429b8b66801f001c5718163057a182c015800f1236004c5b9801f0cca419c033885b0599007e00f806080cf001c571805f00220564015887d004a1ac455080a70fb1004e003800f15c6017c2a28012801f001c0b1860b0006017c015806701622dcc8e3848314ca44bc0078b6680c3001c9f7402f800e058c02f80110056019c5b9800f16ce01dc017848116a9017e003802b063221fc571805f16ce018448d816310b601a42e093ef120a10b428f80ab16e6129c9fc81450dce02a435b80a70fa21ff4097818b11e101a6003805f00c2058c42d90e315c50186003805f01622d9c57188ff02c5017e015800f000e00ac48d805f16e600940208aa1000605dc0b1405f8056147431c946e8057001c0b189f500562b8a02ec007133900ae088899c8033001c0584013800e2dcc0088003123622b4550816303562d9c01289f5019a2672006c29f054a272a003c013000e00642b6810d03fa0034012861d023a1da484588d10272004450e8bc7000500660068007003201bc0fe862100562e2c0c0402b823a1da484591a10c0e057c3324019801a04743b4908b000e1ea40e881fd061a01743b58090801b001c00c80410c1e001c00c8b8b0585001e003800d0056172c02f81fd0f52183c0b186250ed2422c09a90d305a22a4c5758125002a231a02fc6e100c100ae003800d00262874030816303fa1ea40578134801b12945b24007800e004c08e87692116058c02f802b09f213a4001804b001a4fe4489405f823a1da4003816321162b3c54c91968057001c0b18a9923e9001e015811d0ed2422c303801502d6001a02ec00703fa057a027c0c7020501360c98002805701a40734013809a00ac3d486f30ed2422c009830d02da058c9c7805f15a6480a026c04d003e001c0fe87a90de61da4845815f061901363d4860f0dca1ea437987730e121da48458163009a013c02f8c8d1601013e4cc91d9159d01363d486f30ee61c24015808102c60c842e587692116183c127812527f2000c048845713322abc8fd81fd0572016417286210642034c026402b802600ac0278067000e07f43d4816310ca2abc37987730e124632027c59500571ea4379876f0cee004c027800300560a7c2e285030bc500ae0b8801500564764008860f02c619e44f3404f82e2005401585c90caa0e941dd8489209a14d420b402b8c721ea437987692116004c2e4802b064216944508163271e2362015c02b091217241d283bb0a3614e489d8561187e043a015c51b0c4200ac54286750766013c2bc90df0fa1013e2e4851b0b1647342ff85f327ca188c3d3402b8b92146c31c8621012e013c2d2830b181607f42e486390f521bcc3b4908b094e187c5ef902f100e00ac2bd8a1105720b2c0b1404f894e188402e80f70b92302c0fe86390f521bcc3b4908b0026187c5ef902f100e083402781db08f6171c87a82b9059628e444c405d814201745c580190c3e23440e8405d97160172050c51d0f26017405080072166) (ReplayFast.packedGroup 6 0x1dc0138003003a01ec07f802b03124ae42e4800f08ce1e5c08c8064801f000c00e802700f603fc01592b90b0a00bc007402b809a00ac03380b11aa500be78485c9031205ac017807703123c24a2480471a2e34bc69d825500a605b2023c0ab1eee08d4793402f80ee03bc6ba400f8b0a03fc001801d00f64ae42e4802f0292011c3ac800f009b35547d380a91f55011e07f8003003a01ec95c85c9071e011c0158003003a01ec014802d0ffa06240b5804502520a2c08c81fb002a0ae405e8a5300b1011e07f806701621c946a9800f83120114094828b0232003c46d402f800a006407f92b1031200ae6ab80ab1f51009e001801d00f60252011c01d005200b43fe81470c8a163c33381fd02c6038493887ca8007000c00e807c803f012c0b18891113e0a6c09d401980ce02c46a240038062031c00c81612746008c0268003018600b4014801d002e04fc41c81e903de40bc51f8013023200bc00f8133010e00e404c4019804600ac06380472192009c00e803100521edc0a2802d0ffa05849d18605002e00641e78003018628d400982e7099e00bc1e08157026202ec32286470c9203f407881690502023410388a0808f009c00e8031005200ac3db8145005a008c3fe80c702c24e8c30280c5002e00641e782fd03f6133c009804702ca025402b838f0a66013e01e8070808f0314126808b014a02b2013c01d006200a401587b7028a00b401187fd018e05849d18605002e0f3c00180c303fa07a42c28a3f05fa025408c84d7026203c4009802f078202840ca804f0072220c44586dc80330074018802900561edc0a280c7004600b40b093a300320344861902f25410066061802d003200bc00e80170262051c063803100460f3c00180c50052009ca3a8b8f016e39e42b0864b0a4e4ae421880f1008e266c027c073012e013c5ce8ccc809f01dc034818b009d009e2678003003a00b400b81310f0d00660a38019004e51d2038c04b02c621ec5b0402b80e2008c063802d0062030c1e7813f005501c600b8147018e00c401183cf0006033c06180c5024e031c0188023079e03f424680ad2572036c0c4816b02da05dc038829f009d033e43992b9012902fe0c4817f02d6017c41740a382060432011c0490045013e69a8f7301523dd2011c0230206037a015c1431469007e30181510c92191c31e8199033603c40518a23012a1334230801f00250086108802100c90006037800102c6045c13e894e8043045402f816a800700c40638003079e012401880c7000640f41e7802d0052007408389f90c8a1e5a001c0f301f603b4010813f02a2005c3238645012a20e495c800308d1008601580c701f603cc04a80170b020074014802d0ffa4ae4076804f006204fc51a80bf0f6e181408f8021002502fe01681968057012406380c501f603cc04a80170b02161400e8029005a1ff495c80ed009e03e40618031028e0734812852502e20f040188029003a00ac03c8145017d01e6112810300f1015e06780571ada02c46bd405780ce02ac7e74045808a03a44174003812a0df402b85850afe015409f80d303a61f5481780130782057c00140458e9a01140548798800300044e4404f8002013a090c00112550036000800c813b000404e4007800e00040904075800201d2031c063000d06a600091b4834f000446b41a5a5ae001a0d1c00104c9067e000876c822b045400340ad815a001a0cec0011441064e0008a08831b4114003418b800227120c4c001078d061e53a800682f700040bd418591ce001a0c1c843000d060600088be82ff00045394179800229b20bbc00114b905d640d800682e71534003417180021c7205ec001017905b600089ae82d7000452f41698002510a0b2c001175d0586000938882bf000484e415b80024bba0acc0011845055e436800682ab18dc00341518c5e001a0a4c62d000d051e32d8006828b1864003413f8c2e001a09ec615000d04ee00088e482730004580413580022bda096c001067104ae00081d68253000415a412780020cea092c00103b1047e00081d4823b0004586411b800225ba08cc001055d045e000896a822300044b6410f8c6a001a086c633000d042e0008920821316f40034107a052001a068d09901a1041600a89148207000418040ff80020cd207bc00b011103be79482351ef503ae0008bce81a750ec0034059800247dc9a0405380b200041728050809316dc00340218782098a002c007000a005c7998f99003701dc0448b60800b3b8400080070036352401082d3009206c400b8f33208a04fc84e91b514063e642dd86d91eca052c6ec8e4725c61b3c11080051e3d0126029801b9dc231c402480af0002001c7678bd50a6a07548da944128a227440d9801b0b76210a024cbd506ee391c73f81471f31008677080491cfe1a3c0108e468017002c003405d80ba170c06940c180e6333205cc001000e030405c40e981620112060c00b16020a9402e80c10b6e2d92060c007000250ec5b081d500de3b740bd8efe81730004580893b007239c44ad40018002001a057cf33000d02865fe8caf015e46ba04fc02f0956476a04bcd6d1ace13f46774091825e01cc02e8cd081034a6c247405581721a4200fc055012e024404f8081003e33c204fcfb909fa3aca048c0a10122027a04bc097014202446b140979aee))) (q (ReplayFast.packedGroup 6 0x172c031875b018205d4009400d82c6002400e800d002d00760448163001201bc00e8005024601cc57d401d80120a9403780890201005e00b8b608037005c5a04019802e02e2009c017025d004600b89e4801f005c566400d801a01cc0724007800e38fa004c0010092266a000c0d3002e00240008163024604e401e860b001e0a9401c801512fa03dc0c7400f802e00240008163024604e43059279002e041454c4009802e00040b181230c163b34004400182c6034c00b8011000204e400784eb010a17042e1811b026a002c00a89310121004600b80010272003c27581810109003e000811c800f219c0398d3a8003005c069800f002e034c0008b61011e1c0c0734001802e182c0008011031e004c1a3918d000e069c05c801512f9004e38287070d461d240a78c570a9604dc00985311349004600b80d3001f002c00d40079922023c003400d801601da004c13924f202d409c400182060002003c74f06060d1a002c0170271000e006892d05420442000c1570c8a192400380030002061c0284001800e000ca2481570c8e19140c680af002e04640b980050022017c0048001001e023409080251ec500062cd8223003a0002007ce63004200640074009882205742c280088023001c08c8003289200446ed8729270d004608c8f670022068c085401182323d9c00180050c12174c15282131239001600b80af0232063409c800501ba52347b34005802e02bc5b08173023206342d6806f0b8a056c011400382e6061c002801f000e02bc00b822100060004809802700363e7a002c005018a05cc03f4005815e00140d081a902ae192400382ed04320a5406c80cb003e191c31e813f002e004430286a725ce17bc0098f9f013e0f0455d82b3025e052c7254011800e0a44146821d01b203140c680af002e04242bd8497005d001600381570c7a063409f859b074600a417684d105e200d40898605000a03644fb8173002100a60c680070b360e8c00f81570c7a009c0c180d9175a04240144027852a04b200fc00702ae19140c680d501ae007c013802b0b36445c5d683310b1d00ae013801f027e06f4355402781aa001c0c38224803f001c0ab863d027e05040c39444800f05cc0ab86470c8a02bc00f80070022009c0024029815e004400281570c8e1914013c187003a008600480c8800f001c0ab86451cc6007c01086fb0e8d008605781570c8a06343238237000a00dc0c380af02ae19140c68647046e398c33381630c1649c43a986cb00da16b44ee809b1335007e9f4818d015e001c2c28f37003e055c3228021000a116c3a38027276624ba013c017015e006a00fc47b09ba17640134007815e05cc0bd800502ae007c0c98187000d007e0c9801e804b02c403480a9000a3d848578d308047314c62f401d9ffe0072010c14d091e001200fc0f50f12398c0ce401d88e2318c0404011802200cc0338d4280233e240538d4a801f2b840024009801235140498f82801301a40548d42800f001c6a580a701563e244c88f90800f00cc03380b11a8626446a240018062003c0009397000e2e640048561010602ba004c00f006200049cb801d000e07dc0f68b990c0601041e780d901ae049c112813f18c6067c0c9800300f600b405f801f00220024773808300de0012004cb610c120022008caf3015900260258163007618ec3e586f902de50340a9801100120954090401f80f604cc0b3812b007e0094773827f003d001e020813f0146001c0208001001e00c41e780d9044a064c6318003003a01ec0168029004228fc056801500f100860a480050c8e19142b8801d049a07ec2c284630166008a003c041001e00c400083cf01b2035c09382250326000c00e807b005600844cd40018082000c00e807b0ae201240d2800708ce191408c87970b1607f407f8021031200047d68d5500c23eaa020c003003a01ec2b88031005a00a40a287b70082054428586450c7a051c3cb86050086169c17e80eb0f0d010e020814502a219143cb801d006200a43db800f0ae2318c02680448083007401880290f6e0514007800300f615c40168049079e4e5c63180d700820134021860509a2011a026c00f006201d41e74047826204943c34045828a0bf402184d10c0901060a3855f0a4e0272007c003003a01ec2b880310052025495c804d00a6003c0a287b70082051c29285eb0abe05442c281fb02b20bf406692b6808300740268053001e000c03d8095257217240278119008e01042c280448083036406a801d006200a43db81450ae201540fc810f0c0a004c14b80411145014e09e80492261011e02781190006007403d8095071e15c40188029028a1edc02980550c0a004c023817c80a70134027801d006200a43db800300f602542b88585049a07ea027c04d0006007403d8571006200b40148467147e012400787b703f609240948045808a266a026c003003a01ec04a92b90b9200c4014879703d207c4024800f043204a4017814905c201342e488730a4a17ac2af8179019a0efc0c887be809b0074001807b012a4ae42e4879700920074007802d000601ec0f481f1043204a4017813105ce138c3c381b50249011e044804e805f05140c28005021a266c02d892718ee038c5b2802704aa017c090402b82060552013c00500ce34c2007c003003a01ec07f802b02d6) (q (ReplayFast.packedGroup 1 0xa940038013002201ac15e800e80270004024801902c60024305801500ba006a003c1630012048c03b800d0232001a006c07702c6048c00680010012) (ReplayFast.packedGroup 0 0x5800100920024002800d0006001a004c163001201cc00080490b5a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35997 : (runProg 6 (evenMask 217) (s35997,get4 s35997 0) p35997).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [30, 34] [57] 0 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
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
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h12 h16 h28 h30 h46 h55 h56 h63 h64 h76 h84 h90 h93 h107 h108 h114 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u119 := (R u55 Z2825 55)
  have u53 := (R u63 (R u56 (R u55 Z2827 55) 56) 63)
  have u51 := (R u63 (R u56 (R u55 Z2830 55) 56) 63)
  have u39 := (R u63 (R u56 (R u55 Z2833 55) 56) 63)
  have u23 := (R u63 (R u56 (R u55 Z2834 55) 56) 63)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s35997 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4276 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z875,(R (R (R Z5323 u53 53) u90 90) u117 117),Z875,Z875⟩,⟨Z1845,Z6288,Z1845,Z1845⟩,⟨(R u121 Z2962 121),(R Z7064 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4904 u84 84),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1124,(R Z5449 u51 51),Z1124,Z1124⟩,⟨(R u56 Z2044 56),Z6584,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3372,(R (R Z7253 u28 28) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z389 1),Z5013,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5613 u53 53) u117 117),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6785 u16 16),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3614,(R (R Z7483 u16 16) u108 108),Z3614,Z3614⟩⟩,⟨⟨Z679,(R Z5141 u84 84),Z679,Z679⟩,⟨(R u65 Z1695 65),Z5956,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u114 Z2598 114),Z6884,(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3877,(R Z7739 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4354 u53 53) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5348 u53 53) u90 90) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1876,Z6368,Z1876,Z1876⟩,⟨Z3071,Z7086,Z3071,Z3071⟩⟩,⟨⟨Z287,(R (R Z4933 u53 53) u117 117),Z287,Z287⟩,⟨(R u56 Z1197 56),(R (R Z5504 u53 53) u117 117),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u121 Z2115 121),(R Z6673 u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3433,(R (R Z7303 u16 16) u108 108),Z3433,Z3433⟩⟩,⟨⟨(R u12 Z453 12),(R Z5060 u84 84),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1554,Z5664,Z1554,Z1554⟩,⟨(R u126 Z2384 126),Z6811,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3658,(R (R Z7527 u28 28) u108 108),Z3658,Z3658⟩⟩,⟨⟨Z705,(R (R Z5194 u90 90) u93 93),Z705,Z705⟩,⟨(R u114 Z1746 114),Z6020,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R Z2660 u119 119),Z6903,(R Z2660 u119 119),(R Z2660 u119 119)⟩,⟨(R Z4068 u93 93),(R (R Z7764 u28 28) u108 108),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4424,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1044 u23 23),(R (R Z5377 u51 51) u90 90),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1928,Z6452,Z1928,Z1928⟩,⟨(R u126 Z3198 126),Z7126,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4958,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1245 57),(R Z5534 u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2180,(R Z6738 u28 28),Z2180,Z2180⟩,⟨Z3500,(R Z7398 u16 16),Z3500,Z3500⟩⟩,⟨⟨(R u107 Z538 107),(R (R (R Z5083 u51 51) u84 84) u90 90),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5712 u51 51),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2440 107),(R Z6839 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3715,(R Z7591 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5231 u53 53) u93 93) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1791 u39 39) u43 43) u51 51),Z6108,(R (R (R Z1791 u39 39) u43 43) u51 51),(R (R (R Z1791 u39 39) u43 43) u51 51)⟩,⟨Z2772,Z6954,Z2772,Z2772⟩,⟨(R Z4150 u84 84),Z7810,(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4560,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,(R Z5423 u93 93),Z1088,Z1088⟩,⟨Z1969,(R Z6520 u108 108),Z1969,Z1969⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7168 u108 108),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z337 7),Z4981,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1372,(R (R (R (R Z5577 u51 51) u53 53) u93 93) u117 117),Z1372,Z1372⟩,⟨(R (R u107 Z2239 107) u108 108),Z6756,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3564,(R (R Z7448 u16 16) u28 28),Z3564,Z3564⟩⟩,⟨⟨Z625,(R (R (R Z5110 u51 51) u84 84) u93 93),Z625,Z625⟩,⟨Z1652,(R (R Z5770 u53 53) u117 117),Z1652,Z1652⟩,⟨(R Z2502 u108 108),(R Z6859 u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3833,(R Z7689 u28 28),Z3833,Z3833⟩⟩,⟨⟨(R u1 Z817 1),Z5269,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1826,(R Z6196 u28 28),Z1826,Z1826⟩,⟨(R u56 Z2897 56),Z7011,(R u56 Z2897 56),(R u56 Z2897 56)⟩,Z4216⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4298 u53 53) u90 90) u117 117),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u114 Z897 114),(R (R Z5330 u90 90) u93 93),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1851,(R Z6308 u16 16),Z1851,Z1851⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7071 u16 16),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4908 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1128,Z5457,Z1128,Z1128⟩,⟨Z2067,Z6596,Z2067,Z2067⟩,⟨Z3380,(R Z7274 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z418 65),Z5019,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5628 u53 53) u117 117),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2332,(R Z6791 u16 16),Z2332,Z2332⟩,⟨Z3619,Z7494,Z3619,Z3619⟩⟩,⟨⟨Z689,(R Z5150 u84 84),Z689,Z689⟩,⟨(R u65 Z1703 65),(R Z5972 u16 16),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R u114 Z2607 114) u122 122),Z6888,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,⟨Z3881,(R (R Z7744 u28 28) u108 108),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4374 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z971,(R Z5355 u90 90),Z971,Z971⟩,⟨(R (R Z1897 u39 39) u53 53),Z6392,(R (R Z1897 u39 39) u53 53),(R (R Z1897 u39 39) u53 53)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7097 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z291,(R Z4940 u90 90),Z291,Z291⟩,⟨Z1210,(R Z5513 u93 93),Z1210,Z1210⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6713,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3443,(R Z7355 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z484,(R Z5065 u84 84),Z484,Z484⟩,⟨(R u63 Z1566 63),Z5670,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u126 Z2391 126),Z6816,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3666,(R Z7557 u108 108),Z3666,Z3666⟩⟩,⟨⟨(R u7 Z722 7),(R Z5201 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u114 Z1752 114),(R Z6044 u16 16),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R Z2664 u119 119),(R Z6922 u28 28),(R Z2664 u119 119),(R Z2664 u119 119)⟩,⟨Z4084,(R Z7778 u108 108),Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4470,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1050,(R (R Z5392 u51 51) u90 90),Z1050,Z1050⟩,⟨(R Z1945 u46 46),Z6468,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u126 Z3203 126),(R (R Z7133 u28 28) u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4964,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5543 u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R Z2187 u122 122),Z6742,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3506,(R (R Z7413 u16 16) u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u12 Z555 12),(R Z5091 u84 84),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1633,(R (R Z5728 u53 53) u117 117),Z1633,Z1633⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6843 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3739,(R Z7595 u28 28),Z3739,Z3739⟩⟩,⟨⟨Z794,Z5240,Z794,Z794⟩,⟨(R u107 Z1799 107),Z6124,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u126 (R u114 Z2815 114) 126),(R Z6972 u28 28),(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩,⟨(R Z4164 u84 84),(R Z7823 u108 108),(R Z4164 u84 84),(R Z4164 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4582,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1105,(R Z5429 u93 93),Z1105,Z1105⟩,⟨Z1974,(R Z6536 u28 28),Z1974,Z1974⟩,⟨Z3321,(R Z7193 u16 16),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4987 u53 53) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1376,Z5590,Z1376,Z1376⟩,⟨Z2254,(R Z6764 u16 16),Z2254,Z2254⟩,⟨Z3570,(R (R Z7457 u16 16) u108 108),Z3570,Z3570⟩⟩,⟨⟨Z647,(R Z5119 u84 84),Z647,Z647⟩,⟨Z1656,(R Z5818 u51 51),Z1656,Z1656⟩,⟨(R Z2506 u108 108),Z6864,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3859,(R Z7695 u28 28),Z3859,Z3859⟩⟩,⟨⟨(R u65 Z840 65),Z5275,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1830,Z6216,Z1830,Z1830⟩,⟨(R u57 Z2940 57),(R Z7038 u16 16),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4238 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4314 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z938 u23 23),(R (R (R (R Z5336 u53 53) u90 90) u93 93) u117 117),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1860,(R Z6324 u16 16),Z1860,Z1860⟩,⟨(R u57 Z3022 57),(R Z7075 u16 16),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4914 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5468 u51 51),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2078,Z6632,Z2078,Z2078⟩,⟨Z3386,(R Z7288 u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z427 65),Z5034,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1464,(R (R (R Z5643 u51 51) u53 53) u117 117),Z1464,Z1464⟩,⟨Z2342,(R Z6796 u28 28),Z2342,Z2342⟩,⟨Z3642,(R Z7508 u108 108),Z3642,Z3642⟩⟩,⟨⟨Z693,(R (R (R Z5168 u53 53) u84 84) u117 117),Z693,Z693⟩,⟨Z1723,Z5988,Z1723,Z1723⟩,⟨(R (R u114 Z2612 114) u122 122),Z6892,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,⟨Z3886,(R (R Z7750 u28 28) u108 108),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4392 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z977,(R Z5361 u90 90),Z977,Z977⟩,⟨Z1919,Z6416,Z1919,Z1919⟩,⟨(R Z3119 u122 122),Z7102,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z295,(R Z4945 u90 90),Z295,Z295⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5519 u93 93),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2136,Z6720,Z2136,Z2136⟩,⟨Z3451,(R Z7366 u108 108),Z3451,Z3451⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5071 u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1585,Z5685,Z1585,Z1585⟩,⟨Z2401,(R Z6829 u28 28),Z2401,Z2401⟩,⟨Z3689,Z7579,Z3689,Z3689⟩⟩,⟨⟨(R u71 Z736 71),Z5210,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1756,Z6060,Z1756,Z1756⟩,⟨(R u56 Z2684 56),(R Z6935 u16 16),(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z4116,Z7798,Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4494 u51 51),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R (R Z5399 u53 53) u90 90) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1953,Z6484,Z1953,Z1953⟩,⟨(R u126 (R Z3210 u122 122) 126),Z7146,(R u126 (R Z3210 u122 122) 126),(R u126 (R Z3210 u122 122) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4969 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5549 u93 93),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 Z2230 107),Z6746,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3519,(R (R Z7430 u16 16) u108 108),Z3519,Z3519⟩⟩,⟨⟨(R (R (R u12 Z572 12) u16 16) u28 28),(R (R Z5097 u51 51) u84 84),(R (R (R u12 Z572 12) u16 16) u28 28),(R (R (R u12 Z572 12) u16 16) u28 28)⟩,⟨Z1640,Z5736,Z1640,Z1640⟩,⟨Z2482,Z6848,Z2482,Z2482⟩,⟨Z3760,(R Z7623 u108 108),Z3760,Z3760⟩⟩,⟨⟨(R Z805 u76 76),Z5247,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1818,(R Z6156 u108 108),Z1818,Z1818⟩,⟨(R u56 (R u55 Z2881 55) 56),(R Z6988 u108 108),(R u56 (R u55 Z2881 55) 56),(R u56 (R u55 Z2881 55) 56)⟩,⟨(R Z4182 u84 84),(R Z7828 u108 108),(R Z4182 u84 84),(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨Z160,Z4644,Z160,Z160⟩,⟨Z1113,Z5435,Z1113,Z1113⟩,⟨(R u71 Z2010 71),(R Z6552 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3328,(R Z7211 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z364 71),Z4994,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1387,Z5596,Z1387,Z1387⟩,⟨(R u12 Z2258 12),Z6774,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3589,(R (R Z7464 u16 16) u108 108),Z3589,Z3589⟩⟩,⟨⟨Z652,(R Z5125 u84 84),Z652,Z652⟩,⟨(R u1 Z1663 1),(R (R Z5833 u53 53) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6869,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3863,Z7703,Z3863,Z3863⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5294 u53 53) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1834,Z6244,Z1834,Z1834⟩,⟨(R u121 Z2954 121),Z7042,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4254 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4340,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z954,(R Z5342 u90 90),Z954,Z954⟩,⟨(R Z1868 u108 108),(R Z6340 u16 16),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u121 Z3048 121),(R Z7080 u16 16),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z268,(R Z4921 u90 90),Z268,Z268⟩,⟨Z1182,(R (R Z5484 u53 53) u117 117),Z1182,Z1182⟩,⟨(R Z2082 u120 120),Z6656,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3424,(R Z7298 u16 16),Z3424,Z3424⟩⟩,⟨⟨Z436,(R (R (R Z5047 u51 51) u53 53) u117 117),Z436,Z436⟩,⟨(R u126 Z1541 126),Z5655,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2347,Z6804,Z2347,Z2347⟩,⟨Z3651,Z7517,Z3651,Z3651⟩⟩,⟨⟨Z701,(R Z5176 u84 84),Z701,Z701⟩,⟨Z1740,Z6004,Z1740,Z1740⟩,⟨Z2648,Z6896,Z2648,Z2648⟩,⟨(R Z4058 u90 90),(R (R Z7759 u28 28) u108 108),(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4408 u53 53) u93 93) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z986,(R (R (R Z5369 u53 53) u90 90) u117 117),Z986,Z986⟩,⟨(R Z1923 u117 117),Z6432,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7107,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4952 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1235,(R Z5525 u93 93),Z1235,Z1235⟩,⟨(R Z2161 u46 46),Z6734,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3458,(R Z7388 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u12 Z499 12),(R (R Z5077 u84 84) u90 90),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R (R Z5698 u51 51) u53 53) u117 117),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u107 Z2428 107),Z6834,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3708,Z7586,Z3708,Z3708⟩⟩,⟨⟨(R u71 Z745 71),(R Z5222 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1765,Z6080,Z1765,Z1765⟩,⟨(R u114 Z2695 114),(R Z6939 u16 16),(R u114 Z2695 114),(R u114 Z2695 114)⟩,⟨(R (R Z4128 u84 84) u90 90),Z7803,(R (R Z4128 u84 84) u90 90),(R (R Z4128 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨Z87,Z4514,Z87,Z87⟩,⟨Z1080,(R Z5418 u93 93),Z1080,Z1080⟩,⟨Z1962,Z6504,Z1962,Z1962⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7158,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4975 u53 53) u93 93) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1364 u28 28),(R Z5564 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2235 107),Z6752,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3545,(R Z7439 u16 16),Z3545,Z3545⟩⟩,⟨⟨Z609,(R (R Z5104 u84 84) u93 93),Z609,Z609⟩,⟨Z1646,(R Z5763 u51 51),Z1646,Z1646⟩,⟨Z2490,Z6854,Z2490,Z2490⟩,⟨Z3823,Z7641,Z3823,Z3823⟩⟩,⟨⟨(R Z809 u76 76),Z5260,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1822,Z6180,Z1822,Z1822⟩,⟨(R u56 (R u55 Z2888 55) 56),(R Z6996 u28 28),(R u56 (R u55 Z2888 55) 56),(R u56 (R u55 Z2888 55) 56)⟩,⟨Z4196,(R Z7843 u108 108),Z4196,Z4196⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R (R Z4696 u51 51) u53 53) u117 117),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1118,Z5443,Z1118,Z1118⟩,⟨(R u71 Z2021 71),Z6573,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3337,Z7241,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z368 71),Z5000,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1391,Z5606,Z1391,Z1391⟩,⟨(R u12 Z2262 12),(R Z6780 u16 16),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3596,(R Z7474 u16 16),Z3596,Z3596⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R Z5133 u51 51) u84 84),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u1 Z1678 1),Z5898,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u114 Z2589 114),Z6876,(R u114 Z2589 114),(R u114 Z2589 114)⟩,⟨Z3873,(R Z7719 u108 108),Z3873,Z3873⟩⟩,⟨⟨(R u65 Z856 65),(R Z5316 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1838,Z6260,Z1838,Z1838⟩,⟨(R u121 Z2958 121),(R Z7049 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4266 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4284 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z878,(R Z5325 u90 90),Z878,Z878⟩,⟨Z1847,(R Z6296 u16 16),Z1847,Z1847⟩,⟨(R u121 Z2963 121),(R Z7068 u16 16),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z194,(R (R Z4905 u84 84) u90 90),Z194,Z194⟩,⟨Z1125,(R (R Z5450 u53 53) u117 117),Z1125,Z1125⟩,⟨(R u56 Z2047 56),(R Z6585 u108 108),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3373,(R Z7255 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z392 1),Z5014,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5615,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6786 u16 16),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3615,(R (R Z7484 u16 16) u108 108),Z3615,Z3615⟩⟩,⟨⟨Z680,(R (R Z5143 u51 51) u84 84),Z680,Z680⟩,⟨(R u65 Z1698 65),Z5960,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u114 Z2599 114),Z6885,(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3878,(R Z7741 u28 28),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4355 u53 53) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z967 u84 84),(R Z5350 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1893 u39 39),Z6376,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R Z3092 u64 64),Z7090,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z288,(R Z4937 u90 90),Z288,Z288⟩,⟨Z1199,(R Z5509 u93 93),Z1199,Z1199⟩,⟨(R u121 Z2117 121),Z6680,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3434,(R Z7322 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u12 Z456 12),(R Z5061 u84 84),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u63 Z1557 63),Z5665,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u126 Z2386 126),Z6813,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3661,(R Z7529 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u7 Z716 7),(R Z5196 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1749,Z6024,Z1749,Z1749⟩,⟨(R Z2661 u119 119),Z6905,(R Z2661 u119 119),(R Z2661 u119 119)⟩,⟨Z4072,Z7769,Z4072,Z4072⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4450 u51 51),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1046 u23 23) u53 53),(R (R (R Z5378 u53 53) u90 90) u117 117),(R (R Z1046 u23 23) u53 53),(R (R Z1046 u23 23) u53 53)⟩,⟨Z1931,(R Z6456 u28 28),Z1931,Z1931⟩,⟨(R u126 Z3199 126),(R Z7128 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4959,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1248 57),(R Z5535 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2183 u108 108) u122 122),Z6739,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3501,(R Z7400 u16 16),Z3501,Z3501⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R (R Z5084 u53 53) u84 84) u90 90) u117 117),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5713 u53 53) u117 117),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2451 u127 127),(R Z6840 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3733,(R Z7592 u28 28),Z3733,Z3733⟩⟩,⟨⟨Z754,Z5235,Z754,Z754⟩,⟨(R u107 Z1793 107),(R Z6112 u16 16),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6955 u108 108),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨(R Z4152 u84 84),(R Z7812 u108 108),(R Z4152 u84 84),(R Z4152 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4562,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1095,(R Z5424 u93 93),Z1095,Z1095⟩,⟨Z1971,Z6524,Z1971,Z1971⟩,⟨Z3318,(R Z7178 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z338 7),Z4983,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1373,(R (R (R Z5582 u53 53) u93 93) u117 117),Z1373,Z1373⟩,⟨(R (R u107 Z2240 107) u108 108),Z6757,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3566,(R (R (R Z7449 u16 16) u28 28) u108 108),Z3566,Z3566⟩⟩,⟨⟨Z629,(R (R (R (R Z5111 u53 53) u84 84) u93 93) u117 117),Z629,Z629⟩,⟨Z1653,Z5772,Z1653,Z1653⟩,⟨(R Z2503 u108 108),Z6860,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3835,(R Z7690 u28 28),Z3835,Z3835⟩⟩,⟨⟨(R u1 Z823 1),Z5270,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1827,Z6200,Z1827,Z1827⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z7027 u108 108),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩,Z4224⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4300 u53 53) u90 90) u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u114 Z909 114),(R (R Z5332 u90 90) u93 93),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1854,(R (R Z6312 u16 16) u28 28),Z1854,Z1854⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z7072 u16 16) u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4909 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z5460 u53 53) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2069,Z6604,Z2069,Z2069⟩,⟨Z3382,Z7275,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z421 65),Z5029,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5630,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2334,Z6793,Z2334,Z2334⟩,⟨Z3620,(R Z7497 u108 108),Z3620,Z3620⟩⟩,⟨⟨Z690,(R (R Z5152 u51 51) u84 84),Z690,Z690⟩,⟨(R u65 Z1704 65),Z5976,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R u114 Z2608 114) u122 122),Z6889,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,⟨Z3882,(R Z7746 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4380 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z973,(R Z5356 u90 90),Z973,Z973⟩,⟨Z1898,Z6404,Z1898,Z1898⟩,⟨Z3102,Z7099,Z3102,Z3102⟩⟩,⟨⟨Z292,(R Z4941 u90 90),Z292,Z292⟩,⟨Z1222,(R Z5514 u93 93),Z1222,Z1222⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6716 u16 16),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3445,(R Z7356 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5066 u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u63 Z1569 63),Z5680,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u126 Z2393 126),Z6818,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3668,(R Z7562 u108 108),Z3668,Z3668⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5204 u53 53) u90 90) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1753,Z6048,Z1753,Z1753⟩,⟨(R Z2665 u119 119),(R Z6928 u108 108),(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z4096,(R Z7787 u108 108),Z4096,Z4096⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4474,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1072 u117 117),(R (R (R Z5393 u53 53) u90 90) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1950 u46 46),Z6472,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u126 Z3207 126),(R Z7134 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4966 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5544 u93 93),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2188 u108 108) u122 122),Z6743,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3509,(R Z7414 u16 16),Z3509,Z3509⟩⟩,⟨⟨(R u12 Z561 12),(R Z5092 u84 84),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1634,Z5730,Z1634,Z1634⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R Z6844 u28 28) u108 108),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3754,Z7603,Z3754,Z3754⟩⟩,⟨⟨Z798,(R Z5242 u51 51),Z798,Z798⟩,⟨(R u107 Z1805 107),Z6128,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u126 (R u114 Z2816 114) 126),(R Z6978 u108 108),(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩,⟨(R (R Z4172 u51 51) u84 84),Z7824,(R (R Z4172 u51 51) u84 84),(R (R Z4172 u51 51) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4624,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1107,Z5431,Z1107,Z1107⟩,⟨Z1975,(R Z6544 u28 28),Z1975,Z1975⟩,⟨Z3322,(R (R Z7198 u16 16) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z361 71),Z4989,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1379,Z5591,Z1379,Z1379⟩,⟨(R u12 Z2255 12),(R Z6769 u28 28),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3572,(R Z7458 u16 16),Z3572,Z3572⟩⟩,⟨⟨(R Z649 u93 93),(R Z5120 u84 84),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1657,(R (R Z5819 u53 53) u117 117),Z1657,Z1657⟩,⟨Z2507,(R Z6865 u108 108),Z2507,Z2507⟩,⟨Z3860,Z7699,Z3860,Z3860⟩⟩,⟨⟨(R u65 Z843 65),Z5285,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1831,Z6224,Z1831,Z1831⟩,⟨(R u57 Z2941 57),Z7039,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4239 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4316 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z940 u23 23) u51 51),(R (R Z5338 u90 90) u93 93),(R (R Z940 u23 23) u51 51),(R (R Z940 u23 23) u51 51)⟩,⟨Z1863,(R Z6328 u16 16),Z1863,Z1863⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7076 u16 16),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4916 u51 51) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z5469 u53 53) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2079 u120 120),Z6636,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3388,(R Z7293 u16 16),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z428 65),(R Z5037 u51 51),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5645 u51 51),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2344,Z6799,Z2344,Z2344⟩,⟨Z3644,Z7510,Z3644,Z3644⟩⟩,⟨⟨Z695,(R Z5170 u84 84),Z695,Z695⟩,⟨Z1734,(R Z5992 u28 28),Z1734,Z1734⟩,⟨Z2642,Z6893,Z2642,Z2642⟩,⟨(R Z4052 u84 84),(R Z7751 u28 28),(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4396 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z980,(R Z5365 u90 90),Z980,Z980⟩,⟨(R Z1920 u117 117),Z6420,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7103 u108 108),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z296,(R (R Z4947 u51 51) u90 90),Z296,Z296⟩,⟨(R Z1232 u120 120),(R Z5521 u93 93),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2151,(R Z6727 u108 108),Z2151,Z2151⟩,⟨Z3452,Z7372,Z3452,Z3452⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z5073 u84 84) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1600 u93 93),(R Z5688 u51 51),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u63 Z2404 63),Z6830,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3690,Z7581,Z3690,Z3690⟩⟩,⟨⟨(R u71 Z739 71),Z5214,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u114 Z1757 114),(R Z6064 u28 28),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u56 Z2685 56),(R (R Z6936 u16 16) u28 28),(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨(R Z4122 u84 84),(R Z7799 u108 108),(R Z4122 u84 84),(R Z4122 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4498 u53 53) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1076,(R Z5401 u90 90),Z1076,Z1076⟩,⟨Z1954,(R Z6493 u28 28),Z1954,Z1954⟩,⟨(R u63 (R u55 Z3228 55) 63),Z7147,(R u63 (R u55 Z3228 55) 63),(R u63 (R u55 Z3228 55) 63)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4971 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1341,(R Z5559 u93 93),Z1341,Z1341⟩,⟨(R u107 Z2232 107),(R Z6749 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3521,(R Z7435 u16 16),Z3521,Z3521⟩⟩,⟨⟨Z599,(R (R (R Z5098 u53 53) u84 84) u117 117),Z599,Z599⟩,⟨Z1641,(R (R (R Z5743 u51 51) u53 53) u117 117),Z1641,Z1641⟩,⟨Z2484,Z6849,Z2484,Z2484⟩,⟨Z3762,(R Z7628 u108 108),Z3762,Z3762⟩⟩,⟨⟨(R Z806 u76 76),Z5248,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1819,Z6160,Z1819,Z1819⟩,⟨(R u56 (R u55 Z2882 55) 56),Z6990,(R u56 (R u55 Z2882 55) 56),(R u56 (R u55 Z2882 55) 56)⟩,⟨(R Z4184 u84 84),(R Z7833 u108 108),(R Z4184 u84 84),(R Z4184 u84 84)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4654 u51 51),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1114,Z5436,Z1114,Z1114⟩,⟨(R u71 Z2012 71),(R Z6560 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3331,(R Z7217 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R u71 Z365 71),Z4995,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1388,Z5598,Z1388,Z1388⟩,⟨Z2259,(R Z6775 u108 108),Z2259,Z2259⟩,⟨Z3591,(R Z7469 u16 16),Z3591,Z3591⟩⟩,⟨⟨Z657,(R Z5127 u84 84),Z657,Z657⟩,⟨(R u1 Z1666 1),(R (R Z5848 u53 53) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),Z6872,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3864,Z7705,Z3864,Z3864⟩⟩,⟨⟨(R u65 Z851 65),Z5296,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1835,Z6248,Z1835,Z1835⟩,⟨(R u121 Z2955 121),(R Z7043 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4256 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4342,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z958,(R Z5344 u90 90),Z958,Z958⟩,⟨(R Z1869 u108 108),Z6356,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7082,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z269,Z4926,Z269,Z269⟩,⟨Z1193,Z5486,Z1193,Z1193⟩,⟨Z2083,(R Z6660 u108 108),Z2083,Z2083⟩,⟨Z3425,(R Z7299 u16 16),Z3425,Z3425⟩⟩,⟨⟨Z440,(R (R Z5052 u53 53) u117 117),Z440,Z440⟩,⟨(R u126 Z1542 126),(R Z5658 u51 51),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2377 126),Z6807,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3653,(R Z7518 u108 108),Z3653,Z3653⟩⟩,⟨⟨Z702,(R (R (R (R Z5183 u51 51) u53 53) u84 84) u117 117),Z702,Z702⟩,⟨(R u114 Z1741 114),Z6008,(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨Z2649,(R Z6897 u108 108),Z2649,Z2649⟩,⟨(R Z4060 u90 90),(R Z7760 u28 28),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4414 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z989,(R Z5371 u90 90),Z989,Z989⟩,⟨Z1924,(R Z6436 u108 108),Z1924,Z1924⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R Z7118 u28 28),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),Z4953,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 Z1239 57),(R (R (R Z5528 u53 53) u93 93) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2162 u46 46),Z6735,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3489,Z7390,Z3489,Z3489⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z5078 u84 84) u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1604 u127 127),(R (R Z5703 u53 53) u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u107 Z2432 107),(R Z6835 u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3710,(R Z7588 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R u71 Z746 71),(R Z5224 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1787 u39 39) u43 43),Z6084,(R (R Z1787 u39 39) u43 43),(R (R Z1787 u39 39) u43 43)⟩,⟨Z2700,(R Z6941 u16 16),Z2700,Z2700⟩,⟨(R (R Z4136 u84 84) u93 93),Z7806,(R (R Z4136 u84 84) u93 93),(R (R Z4136 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨Z88,Z4516,Z88,Z88⟩,⟨Z1082,(R Z5419 u93 93),Z1082,Z1082⟩,⟨Z1963,Z6508,Z1963,Z1963⟩,⟨(R u126 Z3302 126),(R Z7159 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4977 u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1368,(R (R Z5567 u51 51) u93 93),Z1368,Z1368⟩,⟨(R (R u107 Z2236 107) u108 108),Z6753,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3546,(R (R Z7440 u16 16) u108 108),Z3546,Z3546⟩⟩,⟨⟨Z615,(R (R Z5105 u84 84) u93 93),Z615,Z615⟩,⟨Z1649,(R (R Z5764 u53 53) u117 117),Z1649,Z1649⟩,⟨Z2495,Z6856,Z2495,Z2495⟩,⟨Z3829,(R (R Z7648 u28 28) u108 108),Z3829,Z3829⟩⟩,⟨⟨(R Z810 u76 76),Z5261,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1823,Z6184,Z1823,Z1823⟩,⟨(R u56 Z2890 56),(R (R Z6997 u28 28) u108 108),(R u56 Z2890 56),(R u56 Z2890 56)⟩,⟨Z4206,(R Z7844 u108 108),Z4206,Z4206⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4702 u51 51),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1119,Z5444,Z1119,Z1119⟩,⟨Z2030,Z6576,Z2030,Z2030⟩,⟨Z3341,(R Z7244 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z369 71),Z5002,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1392,Z5609,Z1392,Z1392⟩,⟨Z2295,(R Z6782 u16 16),Z2295,Z2295⟩,⟨Z3610,(R (R Z7479 u16 16) u108 108),Z3610,Z3610⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z5134 u53 53) u84 84) u117 117),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1689 65),Z5910,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u114 Z2590 114),(R Z6878 u108 108),(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3874,(R Z7723 u108 108),Z3874,Z3874⟩⟩,⟨⟨Z859,(R Z5317 u90 90),Z859,Z859⟩,⟨Z1839,Z6276,Z1839,Z1839⟩,⟨(R u121 Z2959 121),(R Z7053 u16 16),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4268 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4286 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z885,(R (R Z5327 u90 90) u93 93),Z885,Z885⟩,⟨Z1848,(R Z6300 u16 16),Z1848,Z1848⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7069 u16 16),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4906 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1126,Z5454,Z1126,Z1126⟩,⟨(R Z2052 u39 39),(R Z6588 u108 108),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z3375,(R Z7261 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z398 1),(R Z5016 u51 51),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5625,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6788 u16 16),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3616,Z7490,Z3616,Z3616⟩⟩,⟨⟨Z681,(R (R (R Z5144 u53 53) u84 84) u117 117),Z681,Z681⟩,⟨(R u65 Z1700 65),Z5964,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u114 Z2602 114),(R Z6886 u16 16),(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3879,(R Z7742 u28 28),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4356 u53 53) u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z968 u84 84),(R Z5352 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1894 u39 39) u53 53),Z6380,(R (R Z1894 u39 39) u53 53),(R (R Z1894 u39 39) u53 53)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7092,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z289,(R (R Z4938 u90 90) u93 93),Z289,Z289⟩,⟨(R u56 Z1200 56),(R Z5510 u93 93),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u121 Z2119 121),(R Z6696 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3437,(R Z7333 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z459,(R Z5062 u84 84),Z459,Z459⟩,⟨(R u63 Z1560 63),(R Z5667 u51 51),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u126 Z2388 126),(R Z6814 u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3663,Z7547,Z3663,Z3663⟩⟩,⟨⟨(R u7 Z719 7),(R Z5198 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u114 Z1750 114),Z6032,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R Z2662 u119 119),Z6906,(R Z2662 u119 119),(R Z2662 u119 119)⟩,⟨Z4074,(R Z7772 u108 108),Z4074,Z4074⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4452 u51 51),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1047 u23 23) u53 53),(R Z5380 u90 90),(R (R Z1047 u23 23) u53 53),(R (R Z1047 u23 23) u53 53)⟩,⟨Z1937,Z6460,Z1937,Z1937⟩,⟨(R u126 Z3201 126),(R Z7131 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4961 u51 51),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1276 121),(R (R (R Z5538 u53 53) u93 93) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2185 u108 108) u122 122),Z6740,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3503,(R (R Z7407 u16 16) u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z5088 u84 84) u93 93),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5715,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2454,(R Z6841 u28 28),Z2454,Z2454⟩,⟨Z3735,(R (R Z7593 u28 28) u108 108),Z3735,Z3735⟩⟩,⟨⟨Z787,Z5237,Z787,Z787⟩,⟨(R u107 Z1796 107),Z6116,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6957,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨(R Z4160 u84 84),(R Z7813 u108 108),(R Z4160 u84 84),(R Z4160 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4564,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1103,(R (R Z5426 u51 51) u93 93),Z1103,Z1103⟩,⟨Z1972,Z6528,Z1972,Z1972⟩,⟨Z3319,(R Z7184 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z340 7),Z4984,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1374,Z5587,Z1374,Z1374⟩,⟨(R u107 Z2241 107),Z6759,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3568,(R (R Z7451 u16 16) u28 28),Z3568,Z3568⟩⟩,⟨⟨Z632,(R (R Z5113 u84 84) u93 93),Z632,Z632⟩,⟨Z1654,(R (R (R Z5779 u51 51) u53 53) u117 117),Z1654,Z1654⟩,⟨Z2504,Z6861,Z2504,Z2504⟩,⟨Z3854,(R Z7692 u28 28),Z3854,Z3854⟩⟩,⟨⟨(R u1 Z828 1),(R Z5272 u51 51),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1828,Z6208,Z1828,Z1828⟩,⟨(R u57 Z2933 57),(R Z7032 u108 108),(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z4228⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4306 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5333 u90 90) u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1856,(R Z6316 u16 16),Z1856,Z1856⟩,⟨Z3018,(R Z7073 u16 16),Z3018,Z3018⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4910 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1161 71),Z5465,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2071,(R Z6616 u108 108),Z2071,Z2071⟩,⟨Z3384,(R Z7283 u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z422 65),(R Z5031 u51 51),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1458,(R (R Z5634 u53 53) u117 117),Z1458,Z1458⟩,⟨Z2336,Z6794,Z2336,Z2336⟩,⟨Z3633,Z7499,Z3633,Z3633⟩⟩,⟨⟨Z691,(R (R (R Z5153 u53 53) u84 84) u117 117),Z691,Z691⟩,⟨Z1706,Z5980,Z1706,Z1706⟩,⟨(R (R u114 Z2610 114) u122 122),Z6890,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,⟨Z3883,(R Z7748 u28 28),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4382 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z974,(R (R Z5358 u51 51) u90 90),Z974,Z974⟩,⟨Z1899,Z6408,Z1899,Z1899⟩,⟨Z3115,Z7100,Z3115,Z3115⟩⟩,⟨⟨Z293,(R Z4942 u90 90),Z293,Z293⟩,⟨(R Z1229 u84 84),(R (R Z5516 u51 51) u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2126 121),Z6717,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3446,(R Z7357 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z5068 u51 51) u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1574 u23 23),(R Z5682 u51 51),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R u126 Z2394 126),(R Z6819 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3672,(R Z7568 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R u7 Z725 7),(R Z5208 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u114 Z1754 114),Z6052,(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨Z2666,(R Z6932 u16 16),Z2666,Z2666⟩,⟨(R (R Z4108 u53 53) u117 117),Z7789,(R (R Z4108 u53 53) u117 117),(R (R Z4108 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4486,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5395 u90 90),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1951,Z6476,Z1951,Z1951⟩,⟨(R u126 Z3208 126),(R Z7135 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4967 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5546 u51 51) u93 93),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 Z2226 107),(R Z6744 u108 108),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3512,(R (R Z7419 u16 16) u108 108),Z3512,Z3512⟩⟩,⟨⟨(R (R (R u12 Z567 12) u16 16) u28 28),(R Z5094 u84 84),(R (R (R u12 Z567 12) u16 16) u28 28),(R (R (R u12 Z567 12) u16 16) u28 28)⟩,⟨Z1637,(R Z5733 u51 51),Z1637,Z1637⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z6845 u28 28),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3756,Z7613,Z3756,Z3756⟩⟩,⟨⟨Z799,(R (R Z5243 u53 53) u117 117),Z799,Z799⟩,⟨(R u107 Z1808 107),(R Z6132 u28 28),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u126 Z2818 126),Z6980,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R (R (R Z4174 u53 53) u84 84) u117 117),Z7825,(R (R (R Z4174 u53 53) u84 84) u117 117),(R (R (R Z4174 u53 53) u84 84) u117 117)⟩⟩⟩,⟨⟨⟨Z141,(R Z4630 u51 51),Z141,Z141⟩,⟨Z1108,Z5432,Z1108,Z1108⟩,⟨Z1976,(R Z6548 u28 28),Z1976,Z1976⟩,⟨Z3325,Z7203,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z362 71),Z4991,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1381,(R Z5593 u51 51),Z1381,Z1381⟩,⟨Z2256,Z6771,Z2256,Z2256⟩,⟨Z3574,(R Z7459 u16 16),Z3574,Z3574⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z5122 u51 51) u84 84),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1658,Z5821,Z1658,Z1658⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6866,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3861,(R Z7701 u108 108),Z3861,Z3861⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5288 u53 53) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1832,(R Z6236 u16 16),Z1832,Z1832⟩,⟨(R u57 Z2947 57),Z7040,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4240 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4322,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z942 u23 23) u51 51),(R Z5340 u90 90),(R (R Z942 u23 23) u51 51),(R (R Z942 u23 23) u51 51)⟩,⟨(R Z1865 u108 108),(R Z6332 u16 16),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u121 Z3046 121),(R Z7077 u16 16),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z247,(R (R (R Z4917 u53 53) u84 84) u117 117),Z247,Z247⟩,⟨(R u71 Z1172 71),Z5481,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2080 u120 120),(R Z6640 u108 108),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3390,(R Z7294 u16 16),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5038 u53 53) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5648 u53 53) u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2345,Z6801,Z2345,Z2345⟩,⟨Z3645,(R Z7512 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z699,(R (R Z5173 u51 51) u84 84),Z699,Z699⟩,⟨(R Z1736 u50 50),Z5996,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2643,Z6894,Z2643,Z2643⟩,⟨Z4054,(R Z7752 u28 28),Z4054,Z4054⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4405 u53 53) u93 93) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z982,(R Z5366 u90 90),Z982,Z982⟩,⟨(R Z1921 u117 117),Z6424,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R Z3121 u108 108) u122 122),Z7104,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z297,(R (R (R Z4948 u53 53) u90 90) u117 117),Z297,Z297⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5522 u93 93),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2157 u46 46),Z6731,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3454,Z7375,Z3454,Z3454⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R Z5074 u84 84) u90 90) u93 93),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5689 u53 53) u117 117),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u63 Z2417 63),Z6831,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3691,(R Z7584 u108 108),Z3691,Z3691⟩⟩,⟨⟨(R u71 Z740 71),Z5215,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u114 Z1758 114),Z6068,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2686,(R Z6937 u16 16),Z2686,Z2686⟩,⟨(R Z4124 u84 84),Z7800,(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4506,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1077,(R (R (R (R Z5408 u51 51) u53 53) u90 90) u117 117),Z1077,Z1077⟩,⟨Z1957,(R Z6496 u28 28),Z1957,Z1957⟩,⟨(R u63 (R u55 Z3229 55) 63),(R Z7148 u108 108),(R u63 (R u55 Z3229 55) 63),(R u63 (R u55 Z3229 55) 63)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4972 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1358,(R (R Z5561 u51 51) u93 93),Z1358,Z1358⟩,⟨(R u107 Z2233 107),Z6750,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3522,(R Z7436 u16 16),Z3522,Z3522⟩⟩,⟨⟨Z602,(R (R Z5102 u84 84) u93 93),Z602,Z602⟩,⟨Z1643,(R (R Z5748 u53 53) u117 117),Z1643,Z1643⟩,⟨Z2488,Z6851,Z2488,Z2488⟩,⟨Z3763,(R Z7633 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R Z807 u76 76),(R Z5253 u51 51),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1820,Z6172,Z1820,Z1820⟩,⟨(R u56 (R u55 Z2884 55) 56),(R Z6993 u28 28),(R u56 (R u55 Z2884 55) 56),(R u56 (R u55 Z2884 55) 56)⟩,⟨(R Z4190 u90 90),Z7835,(R Z4190 u90 90),(R Z4190 u90 90)⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4660 u53 53) u117 117),Z164,Z164⟩,⟨Z1115,(R (R Z5439 u53 53) u117 117),Z1115,Z1115⟩,⟨(R u71 Z2016 71),(R Z6564 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3333,(R Z7223 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z366 71),(R Z4997 u51 51),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1389,Z5601,Z1389,Z1389⟩,⟨(R u12 Z2260 12),Z6777,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3593,(R (R Z7470 u16 16) u108 108),Z3593,Z3593⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R Z5128 u84 84),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R u1 Z1672 1),(R (R (R Z5864 u51 51) u53 53) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2548 121),(R Z6874 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3866,(R Z7708 u108 108),Z3866,Z3866⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5308 u53 53) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1836,Z6252,Z1836,Z1836⟩,⟨(R u121 Z2956 121),Z7044,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4258 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4344,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z961,(R Z5345 u90 90),Z961,Z961⟩,⟨(R Z1870 u108 108),Z6360,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u121 Z3059 121),Z7083,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z270,Z4927,Z270,Z270⟩,⟨Z1194,(R (R Z5490 u53 53) u117 117),Z1194,Z1194⟩,⟨(R u57 Z2089 57),Z6664,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3427,(R Z7300 u16 16),Z3427,Z3427⟩⟩,⟨⟨Z446,(R Z5058 u84 84),Z446,Z446⟩,⟨(R u126 Z1546 126),(R (R Z5659 u53 53) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2380 126),(R Z6808 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3654,Z7520,Z3654,Z3654⟩⟩,⟨⟨Z703,(R (R (R Z5188 u53 53) u84 84) u117 117),Z703,Z703⟩,⟨Z1743,Z6012,Z1743,Z1743⟩,⟨Z2655,Z6898,Z2655,Z2655⟩,⟨Z4064,(R Z7761 u28 28),Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4416 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z996 u28 28),(R Z5374 u90 90),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1925,Z6440,Z1925,Z1925⟩,⟨(R u126 Z3195 126),Z7123,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R (R u7 Z317 7) u23 23) u39 39),Z4955,(R (R (R u7 Z317 7) u23 23) u39 39),(R (R (R u7 Z317 7) u23 23) u39 39)⟩,⟨(R u57 Z1242 57),(R Z5530 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2167,Z6736,Z2167,Z2167⟩,⟨Z3491,(R Z7392 u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u107 Z532 107),(R (R Z5080 u84 84) u90 90),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5709,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u107 Z2434 107),Z6836,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3712,(R Z7589 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R u71 Z748 71),(R Z5227 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1788 u39 39) u51 51),Z6092,(R (R Z1788 u39 39) u51 51),(R (R Z1788 u39 39) u51 51)⟩,⟨(R u114 Z2706 114),(R (R Z6942 u16 16) u108 108),(R u114 Z2706 114),(R u114 Z2706 114)⟩,⟨(R Z4138 u84 84),(R Z7808 u108 108),(R Z4138 u84 84),(R Z4138 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4540 u53 53) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1083,(R Z5420 u93 93),Z1083,Z1083⟩,⟨Z1966,Z6512,Z1966,Z1966⟩,⟨(R u126 Z3303 126),(R Z7163 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z334,Z4979,Z334,Z334⟩,⟨Z1369,(R (R (R Z5568 u53 53) u93 93) u117 117),Z1369,Z1369⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z6754 u28 28),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3550,(R Z7442 u16 16),Z3550,Z3550⟩⟩,⟨⟨Z620,(R (R Z5107 u84 84) u93 93),Z620,Z620⟩,⟨Z1650,Z5766,Z1650,Z1650⟩,⟨Z2500,Z6857,Z2500,Z2500⟩,⟨Z3830,(R Z7650 u28 28),Z3830,Z3830⟩⟩,⟨⟨Z811,(R (R Z5264 u53 53) u117 117),Z811,Z811⟩,⟨Z1824,Z6188,Z1824,Z1824⟩,⟨(R u56 Z2891 56),(R Z6999 u28 28),(R u56 Z2891 56),(R u56 Z2891 56)⟩,⟨Z4208,Z7846,Z4208,Z4208⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4704 u51 51),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1121,Z5446,Z1121,Z1121⟩,⟨Z2041,Z6580,Z2041,Z2041⟩,⟨Z3351,(R Z7248 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z5008 u53 53) u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1393,Z5610,Z1393,Z1393⟩,⟨Z2310,(R (R Z6783 u16 16) u28 28),Z2310,Z2310⟩,⟨Z3611,(R Z7480 u16 16),Z3611,Z3611⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5138 u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),Z5918,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u114 Z2592 114),(R Z6879 u108 108),(R u114 Z2592 114),(R u114 Z2592 114)⟩,⟨Z3875,(R Z7728 u108 108),Z3875,Z3875⟩⟩,⟨⟨Z864,(R Z5319 u90 90),Z864,Z864⟩,⟨Z1843,(R Z6280 u108 108),Z1843,Z1843⟩,⟨(R u121 Z2960 121),Z7055,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4270 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4296 u51 51) u90 90),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z887 u50 50),(R (R Z5328 u90 90) u93 93),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1850,(R Z6304 u16 16),Z1850,Z1850⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7070 u16 16),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4907 u84 84) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1127,Z5456,Z1127,Z1127⟩,⟨Z2058,Z6592,Z2058,Z2058⟩,⟨Z3378,Z7273,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5017 u53 53) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5627 u51 51),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2323,(R (R Z6789 u16 16) u108 108),Z2323,Z2323⟩,⟨Z3618,(R Z7491 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z683,(R Z5149 u84 84),Z683,Z683⟩,⟨(R u65 Z1701 65),Z5968,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u114 Z2605 114),Z6887,(R u114 Z2605 114),(R u114 Z2605 114)⟩,⟨Z3880,(R Z7743 u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4373 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z969,(R Z5353 u90 90),Z969,Z969⟩,⟨(R (R Z1895 u39 39) u53 53),Z6384,(R (R Z1895 u39 39) u53 53),(R (R Z1895 u39 39) u53 53)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7096,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z290,(R Z4939 u90 90),Z290,Z290⟩,⟨(R Z1203 u23 23),(R Z5511 u93 93),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6704,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3439,Z7344,Z3439,Z3439⟩⟩,⟨⟨Z473,(R Z5063 u84 84),Z473,Z473⟩,⟨(R u63 Z1563 63),(R (R Z5668 u53 53) u117 117),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u126 Z2390 126),Z6815,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3665,(R Z7548 u108 108),Z3665,Z3665⟩⟩,⟨⟨(R u7 Z720 7),(R Z5200 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1751,Z6036,Z1751,Z1751⟩,⟨Z2663,(R Z6913 u108 108),Z2663,Z2663⟩,⟨Z4082,Z7777,Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4454 u53 53) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1049 u23 23) u53 53),(R Z5390 u90 90),(R (R Z1049 u23 23) u53 53),(R (R Z1049 u23 23) u53 53)⟩,⟨Z1940,Z6464,Z1940,Z1940⟩,⟨(R u126 Z3202 126),(R Z7132 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4962 u53 53) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1277 121),(R Z5540 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2186 u108 108) u122 122),Z6741,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3505,(R Z7412 u16 16),Z3505,Z3505⟩⟩,⟨⟨(R u12 Z550 12),(R Z5090 u84 84),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5725,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2459,(R Z6842 u28 28),Z2459,Z2459⟩,⟨Z3737,(R Z7594 u28 28),Z3737,Z3737⟩⟩,⟨⟨Z788,Z5239,Z788,Z788⟩,⟨Z1797,Z6120,Z1797,Z1797⟩,⟨(R u62 Z2792 62),(R Z6961 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨(R Z4162 u84 84),Z7815,(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4576 u53 53) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1104,(R (R (R Z5427 u53 53) u93 93) u117 117),Z1104,Z1104⟩,⟨Z1973,(R Z6533 u28 28),Z1973,Z1973⟩,⟨Z3320,(R (R Z7192 u16 16) u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z341 7),(R Z4986 u51 51),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1375,Z5588,Z1375,Z1375⟩,⟨Z2253,(R Z6760 u108 108),Z2253,Z2253⟩,⟨Z3569,(R Z7456 u16 16),Z3569,Z3569⟩⟩,⟨⟨(R Z646 u93 93),(R Z5117 u84 84),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1655,(R (R Z5784 u53 53) u117 117),Z1655,Z1655⟩,⟨(R Z2505 u108 108),Z6863,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3858,(R (R Z7693 u28 28) u108 108),Z3858,Z3858⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5273 u53 53) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1829,Z6212,Z1829,Z1829⟩,⟨(R u57 Z2937 57),Z7037,(R u57 Z2937 57),(R u57 Z2937 57)⟩,(R Z4234 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4308 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z917,(R (R (R Z5335 u51 51) u90 90) u93 93),Z917,Z917⟩,⟨Z1857,(R Z6320 u16 16),Z1857,Z1857⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7074 u16 16),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4911 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1163 71),Z5466,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2077 u120 120),Z6620,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3385,(R Z7287 u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5032 u53 53) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1461,Z5636,Z1461,Z1461⟩,⟨Z2339,Z6795,Z2339,Z2339⟩,⟨Z3635,(R Z7502 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z692,(R Z5165 u84 84),Z692,Z692⟩,⟨Z1712,Z5984,Z1712,Z1712⟩,⟨(R (R u114 Z2611 114) u122 122),(R Z6891 u28 28),(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,⟨Z3885,(R Z7749 u28 28),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4384 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z976,(R (R (R Z5359 u53 53) u90 90) u117 117),Z976,Z976⟩,⟨Z1902,(R Z6412 u28 28),Z1902,Z1902⟩,⟨(R (R Z3118 u108 108) u122 122),Z7101,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨Z294,(R Z4944 u90 90),Z294,Z294⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5517 u53 53) u93 93) u117 117),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u121 Z2128 121),Z6719,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3447,(R (R Z7358 u28 28) u108 108),Z3447,Z3447⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z5069 u53 53) u84 84) u117 117),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1584,(R (R Z5683 u53 53) u117 117),Z1584,Z1584⟩,⟨Z2396,(R Z6825 u108 108),Z2396,Z2396⟩,⟨Z3675,(R Z7578 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u71 Z733 71),Z5209,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u114 Z1755 114),Z6056,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u56 Z2683 56),(R Z6933 u16 16),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z4114,(R Z7792 u108 108),Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4488,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5398 u51 51) u90 90),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1952,(R Z6480 u108 108),Z1952,Z1952⟩,⟨(R u126 Z3209 126),(R Z7141 u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4968 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1312 u28 28),(R (R (R Z5547 u53 53) u93 93) u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 Z2228 107),Z6745,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3517,(R Z7421 u16 16),Z3517,Z3517⟩⟩,⟨⟨(R (R (R u12 Z569 12) u16 16) u28 28),(R Z5095 u84 84),(R (R (R u12 Z569 12) u16 16) u28 28),(R (R (R u12 Z569 12) u16 16) u28 28)⟩,⟨Z1638,(R (R Z5734 u53 53) u117 117),Z1638,Z1638⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z6846 u28 28),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3759,(R Z7614 u108 108),Z3759,Z3759⟩⟩,⟨⟨Z800,Z5245,Z800,Z800⟩,⟨Z1814,Z6136,Z1814,Z1814⟩,⟨(R u56 (R u55 Z2879 55) 56),(R Z6982 u28 28),(R u56 (R u55 Z2879 55) 56),(R u56 (R u55 Z2879 55) 56)⟩,⟨(R (R (R Z4176 u53 53) u84 84) u117 117),(R Z7827 u108 108),(R (R (R Z4176 u53 53) u84 84) u117 117),(R (R (R Z4176 u53 53) u84 84) u117 117)⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z4636 u53 53) u117 117),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1110,Z5433,Z1110,Z1110⟩,⟨(R u71 Z2007 71),(R Z6549 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3326,Z7204,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z363 71),Z4992,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1384,(R (R Z5594 u53 53) u117 117),Z1384,Z1384⟩,⟨(R u12 Z2257 12),Z6772,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3575,(R Z7461 u16 16),Z3575,Z3575⟩⟩,⟨⟨(R Z651 u93 93),(R (R (R Z5123 u53 53) u84 84) u117 117),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1659,(R (R (R Z5828 u51 51) u53 53) u117 117),Z1659,Z1659⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6867,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3862,Z7702,Z3862,Z3862⟩⟩,⟨⟨(R u65 Z847 65),Z5290,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1833,Z6240,Z1833,Z1833⟩,⟨(R (R u57 Z2948 57) u61 61),Z7041,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4332,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z943 u23 23) u51 51),(R Z5341 u90 90),(R (R Z943 u23 23) u51 51),(R (R Z943 u23 23) u51 51)⟩,⟨(R Z1866 u108 108),(R (R Z6336 u16 16) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z7078 u16 16) u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z267,(R Z4919 u84 84),Z267,Z267⟩,⟨(R Z1177 u119 119),(R Z5483 u51 51),(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R Z2081 u120 120),Z6644,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3422,(R (R Z7297 u16 16) u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z431 65),Z5040,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5653,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2346,(R Z6802 u108 108),Z2346,Z2346⟩,⟨Z3649,Z7515,Z3649,Z3649⟩⟩,⟨⟨Z700,(R (R (R Z5174 u53 53) u84 84) u117 117),Z700,Z700⟩,⟨(R Z1738 u50 50),Z6000,(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨Z2647,Z6895,Z2647,Z2647⟩,⟨Z4056,(R Z7754 u28 28),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4406 u53 53) u93 93) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z983,(R (R Z5368 u51 51) u90 90),Z983,Z983⟩,⟨(R Z1922 u117 117),Z6428,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z3123 u108 108) u122 122),Z7105,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨Z298,(R Z4950 u90 90),Z298,Z298⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5524 u93 93),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2159 u46 46),(R Z6733 u16 16),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3456,(R Z7384 u108 108),Z3456,Z3456⟩⟩,⟨⟨Z493,(R (R Z5075 u84 84) u90 90),Z493,Z493⟩,⟨(R (R Z1602 u93 93) u127 127),Z5691,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R Z2423 u39 39) u43 43),Z6832,(R (R Z2423 u39 39) u43 43),(R (R Z2423 u39 39) u43 43)⟩,⟨Z3696,Z7585,Z3696,Z3696⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5218 u53 53) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1760,Z6076,Z1760,Z1760⟩,⟨(R u114 Z2694 114),(R Z6938 u16 16),(R u114 Z2694 114),(R u114 Z2694 114)⟩,⟨(R (R Z4126 u84 84) u90 90),Z7801,(R (R Z4126 u84 84) u90 90),(R (R Z4126 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4508,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1079,(R (R (R Z5413 u53 53) u90 90) u117 117),Z1079,Z1079⟩,⟨Z1961,Z6500,Z1961,Z1961⟩,⟨(R u63 (R u55 Z3231 55) 63),(R Z7154 u108 108),(R u63 (R u55 Z3231 55) 63),(R u63 (R u55 Z3231 55) 63)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4974 u51 51) u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1363 u28 28),(R (R (R Z5562 u53 53) u93 93) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2234 107),Z6751,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3524,(R Z7437 u16 16),Z3524,Z3524⟩⟩,⟨⟨Z606,(R (R Z5103 u84 84) u93 93),Z606,Z606⟩,⟨Z1644,Z5761,Z1644,Z1644⟩,⟨Z2489,(R Z6852 u108 108),Z2489,Z2489⟩,⟨Z3764,(R Z7639 u108 108),Z3764,Z3764⟩⟩,⟨⟨Z808,(R (R Z5254 u53 53) u117 117),Z808,Z808⟩,⟨Z1821,(R Z6176 u16 16),Z1821,Z1821⟩,⟨(R u56 (R u55 Z2885 55) 56),(R Z6995 u28 28),(R u56 (R u55 Z2885 55) 56),(R u56 (R u55 Z2885 55) 56)⟩,⟨(R Z4192 u90 90),(R Z7838 u108 108),(R Z4192 u90 90),(R Z4192 u90 90)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4666,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1116,Z5441,Z1116,Z1116⟩,⟨(R u71 Z2018 71),Z6572,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3335,Z7227,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4998 u53 53) u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1390,(R (R Z5604 u53 53) u117 117),Z1390,Z1390⟩,⟨(R u12 Z2261 12),(R Z6779 u16 16),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3595,(R Z7472 u16 16),Z3595,Z3595⟩⟩,⟨⟨(R (R Z674 u16 16) u46 46),(R Z5130 u84 84),(R (R Z674 u16 16) u46 46),(R (R Z674 u16 16) u46 46)⟩,⟨(R u1 Z1677 1),Z5878,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u114 Z2587 114),Z6875,(R u114 Z2587 114),(R u114 Z2587 114)⟩,⟨Z3868,(R Z7714 u108 108),Z3868,Z3868⟩⟩,⟨⟨(R u65 Z854 65),(R Z5314 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1837,(R Z6256 u28 28),Z1837,Z1837⟩,⟨(R u121 Z2957 121),Z7046,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4260 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4352 u51 51),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z964 u84 84),(R (R Z5347 u51 51) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1871,(R Z6364 u28 28),Z1871,Z1871⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7084,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z286,Z4930,Z286,Z286⟩,⟨(R u56 Z1195 56),(R (R (R Z5499 u51 51) u53 53) u117 117),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6668,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3428,(R Z7302 u16 16),Z3428,Z3428⟩⟩,⟨⟨(R u12 Z452 12),(R (R Z5059 u84 84) u93 93),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1553,Z5661,Z1553,Z1553⟩,⟨(R u126 Z2382 126),Z6809,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3656,(R Z7526 u28 28),Z3656,Z3656⟩⟩,⟨⟨Z704,(R Z5193 u90 90),Z704,Z704⟩,⟨(R u114 Z1744 114),(R Z6016 u108 108),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2659,Z6899,Z2659,Z2659⟩,⟨(R Z4066 u93 93),(R (R Z7763 u28 28) u108 108),(R Z4066 u93 93),(R Z4066 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4422,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1023,(R Z5375 u90 90),Z1023,Z1023⟩,⟨Z1927,Z6444,Z1927,Z1927⟩,⟨(R u126 Z3197 126),(R Z7124 u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4956,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1244 57),(R Z5532 u93 93),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2171,Z6737,Z2171,Z2171⟩,⟨Z3498,(R Z7393 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z5081 u84 84) u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1606,Z5710,Z1606,Z1606⟩,⟨(R u107 Z2438 107),Z6837,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3713,(R Z7590 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R u71 Z749 71),(R Z5228 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1790 u39 39) u43 43) u51 51),Z6104,(R (R (R Z1790 u39 39) u43 43) u51 51),(R (R (R Z1790 u39 39) u43 43) u51 51)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6949 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨(R Z4142 u84 84),Z7809,(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4546,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1086,(R Z5421 u93 93),Z1086,Z1086⟩,⟨Z1968,Z6516,Z1968,Z1968⟩,⟨(R u126 Z3306 126),(R Z7167 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4980,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1370,(R Z5570 u93 93),Z1370,Z1370⟩,⟨(R (R u107 Z2238 107) u108 108),Z6755,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3563,(R (R Z7444 u16 16) u28 28),Z3563,Z3563⟩⟩,⟨⟨Z621,(R (R Z5108 u84 84) u93 93),Z621,Z621⟩,⟨Z1651,(R Z5769 u51 51),Z1651,Z1651⟩,⟨(R Z2501 u108 108),Z6858,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3832,(R Z7683 u108 108),Z3832,Z3832⟩⟩,⟨⟨(R u1 Z814 1),Z5266,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1825,Z6192,Z1825,Z1825⟩,⟨(R u56 Z2894 56),(R Z7005 u108 108),(R u56 Z2894 56),(R u56 Z2894 56)⟩,Z4212⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4716 u53 53) u117 117),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1123,Z5447,Z1123,Z1123⟩,⟨(R u56 Z2042 56),Z6581,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3353,(R Z7252 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z387,Z5010,Z387,Z387⟩,⟨Z1427,(R Z5612 u51 51),Z1427,Z1427⟩,⟨Z2313,(R Z6784 u16 16),Z2313,Z2313⟩,⟨Z3613,(R Z7481 u16 16),Z3613,Z3613⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z5140 u84 84),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1694 65),Z5942,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u114 Z2596 114),Z6881,(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3876,(R (R Z7737 u28 28) u108 108),Z3876,Z3876⟩⟩,⟨⟨Z866,(R Z5320 u90 90),Z866,Z866⟩,⟨Z1844,Z6284,Z1844,Z1844⟩,⟨(R u121 Z2961 121),(R Z7058 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4274 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35997 ok35997)
