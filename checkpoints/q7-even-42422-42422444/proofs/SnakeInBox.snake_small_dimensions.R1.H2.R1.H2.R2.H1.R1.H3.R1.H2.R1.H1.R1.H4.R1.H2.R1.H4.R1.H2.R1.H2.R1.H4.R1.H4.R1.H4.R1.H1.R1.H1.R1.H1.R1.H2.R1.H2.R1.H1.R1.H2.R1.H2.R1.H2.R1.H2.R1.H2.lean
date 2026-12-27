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
private def s31253 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 475147) (lf 57349) (lf 57349)) (node (lf 88253503491431971867082756) (lf 1117009263874179124) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 120410282221763) (lf 936853183950094398) (lf 120410282221763) (lf 120410282221763)) (node (lf 2105581) (lf 1044917583902081046) (lf 2105581) (lf 2105581))) (node (node (lf 109960357789828) (lf 85765799706652) (lf 109960357789828) (lf 109960357789828)) (node (lf 8707709976289488437388) (lf 126458467663930) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48933972254741) (lf 6493992579054663139336) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326247) (lf 101166881636400) (lf 3326247) (lf 3326247))) (node (node (lf 1812111379) (lf 1008900880973791272) (lf 1812111379) (lf 1812111379)) (node (lf 16644513974) (lf 119860995244116) (lf 16644513974) (lf 16644513974)) (node (lf 6510338139) (lf 6493920523659648335884) (lf 6510338139) (lf 6510338139)) (node (lf 3277151) (lf 8560289163674697580624) (lf 3277151) (lf 3277151))) (node (node (lf 1286173) (lf 864785690750566444) (lf 1286173) (lf 1286173)) (node (lf 14295834821) (lf 1130514567211335702) (lf 14295834821) (lf 14295834821)) (node (lf 136904835915977) (lf 6272631656766815633428) (lf 136904835915977) (lf 136904835915977)) (lf 116557292929064))) (node (node (node (lf 1597573) (lf 1008916276754251848) (lf 1597573) (lf 1597573)) (node (lf 1035927981531652230) (lf 12214288438) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912724082885) (lf 1130531063375659082) (lf 114912724082885) (lf 114912724082885)) (node (lf 3195139) (lf 1044919782925336602) (lf 3195139) (lf 3195139))) (node (node (lf 81000834017446539126980612) (lf 1035927980322766876) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11215908654132547092496) (lf 8265060184905422045248) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 16577716423) (lf 7305676339897124077576) (lf 16577716423) (lf 16577716423)) (node (lf 3522869) (lf 936853188446388286) (lf 3522869) (lf 3522869))) (node (node (lf 46732801122323) (lf 12214255656) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228341815) (lf 138003608412254) (lf 4228341815) (lf 4228341815)) (node (lf 123710025212113) (lf 6272586616372495335436) (lf 123710025212113) (lf 123710025212113)) (lf 3473785)) (node (node (lf 253979) (lf 8043699245025388494892) (lf 253979) (lf 253979)) (node (lf 15503843527) (lf 1130496975964553252) (lf 15503843527) (lf 15503843527)) (node (lf 1657384043480219696) (lf 765693306419363860) (lf 1657384043480219696) (lf 1657384043480219696)) (lf 954857688331354156))) (node (node (node (lf 4630618117) (lf 1008926172627337306) (lf 4630618117) (lf 4630618117)) (node (lf 1342104577746755594) (lf 112162400469046) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 14966989007) (lf 6124985639985762959368) (lf 14966989007) (lf 14966989007)) (node (lf 3260681) (lf 855774095059959844) (lf 3260681) (lf 3260681))) (node (node (lf 1187975) (lf 1035933477880987676) (lf 1187975) (lf 1187975)) (node (lf 12282388627) (lf 1117019164310962240) (lf 12282388627) (lf 12282388627)) (node (lf 6510288969) (lf 101164197281800) (lf 6510288969) (lf 6510288969)) (node (lf 3440961) (lf 127555697705048) (lf 3440961) (lf 3440961))) (node (node (lf 10256632915856606773254) (lf 981894675969933352) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 141300197695665) (lf 1130525561388253192) (lf 141300197695665) (lf 141300197695665)) (node (lf 15638225061) (lf 792710506137124876) (lf 15638225061) (lf 15638225061)) (lf 3506559)) (node (node (lf 253981) (lf 864791188308672564) (lf 253981) (lf 253981)) (node (lf 57730333745221) (lf 137999850078246) (lf 57730333745221) (lf 57730333745221)) (node (lf 991349) (lf 891794095985967124) (lf 991349) (lf 991349)) (lf 116557292929076))) (node (node (node (lf 73735) (lf 864776894657396764) (lf 73735) (lf 73735)) (node (lf 11068532859376786243596) (lf 1008911876090232890) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 941365585509941392) (lf 828744803935240200) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3195163) (lf 855775194571587622) (lf 3195163) (lf 3195163))) (node (node (lf 139277) (lf 9150539909450900865052) (lf 139277) (lf 139277)) (node (lf 135802505339063) (lf 9150593976835685220424) (lf 135802505339063) (lf 135802505339063)) (node (lf 9224371956933029675162) (lf 891787498916200456) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3375437) (lf 8560199085085080240196) (lf 3375437) (lf 3375437))) (node (node (lf 32437673631771) (lf 126458870366248) (lf 32437673631771) (lf 32437673631771)) (node (lf 15235326147) (lf 1130488178797658132) (lf 15235326147) (lf 15235326147)) (node (lf 128108608413863) (lf 828744804740546580) (lf 128108608413863) (lf 128108608413863)) (lf 981870486713761799)) (node (node (lf 3422904355) (lf 126456722620468) (lf 3422904355) (lf 3422904355)) (node (lf 114912455598217) (lf 1130514568956166192) (lf 114912455598217) (lf 114912455598217)) (node (lf 1693419988264583256) (lf 7231916392896497319958) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 1008906381418037302)))) (node (node (node (node (lf 548871) (lf 900825487650652224) (lf 548871) (lf 548871)) (node (lf 94569074278532) (lf 126458870366260) (lf 94569074278532) (lf 94569074278532)) (node (lf 981896882577490058) (lf 1130525565012131902) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1941693) (lf 765696604954247194) (lf 1941693) (lf 1941693))) (node (node (lf 106507) (lf 954848888547082268) (lf 106507) (lf 106507)) (node (lf 11745452199) (lf 15033172026) (lf 11745452199) (lf 11745452199)) (node (lf 12544308436063486509076) (lf 738665111585325064) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3244331) (lf 8191210149419573297200) (lf 3244331) (lf 3244331))) (node (node (lf 12013707411) (lf 100059182432296) (lf 12013707411) (lf 12013707411)) (node (lf 32439015923739) (lf 15436775508) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101321435) (lf 7305577262904345001996) (lf 15101321435) (lf 15101321435)) (lf 3490145)) (node (node (lf 1946329101) (lf 7379562415175108132908) (lf 1946329101) (lf 1946329101)) (node (lf 13758931077) (lf 1130531059885998102) (lf 13758931077) (lf 13758931077)) (node (lf 893005) (lf 8191093040436098662420) (lf 893005) (lf 893005)) (lf 1105960))) (node (node (node (lf 1204363) (lf 1117002668079775816) (lf 1204363) (lf 1204363)) (node (lf 57727112241189) (lf 7822284278442500816950) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306155323589) (lf 1130531064717836382) (lf 130306155323589) (lf 130306155323589)) (node (lf 3285391) (lf 747687704002871332) (lf 3285391) (lf 3285391))) (node (node (lf 95118293049477) (lf 900805692213379100) (lf 95118293049477) (lf 95118293049477)) (node (lf 105564995961004) (lf 8265096213702441074752) (lf 105564995961004) (lf 105564995961004)) (node (lf 122059885166742) (lf 7010555456314998652936) (lf 122059885166742) (lf 122059885166742)) (node (lf 3522871) (lf 107764488273988) (lf 3522871) (lf 3522871))) (node (node (lf 46731190509573) (lf 116553870164008) (lf 46731190509573) (lf 46731190509573)) (node (lf 105565935550622) (lf 1130488177992351752) (lf 105565935550622) (lf 105565935550622)) (node (lf 140752589668572) (lf 7305604284502109274124) (lf 140752589668572) (lf 140752589668572)) (lf 3219847)) (node (node (lf 2080595991) (lf 8043735273822407524396) (lf 2080595991) (lf 2080595991)) (node (lf 48933166964805) (lf 1130512369127571492) (lf 48933166964805) (lf 48933166964805)) (node (lf 13651122103079349665842) (lf 792714904183635988) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 1008900883859898412))) (node (node (node (lf 9463472261) (lf 15033171979) (lf 9463472261) (lf 9463472261)) (node (lf 95669055742090) (lf 9150539923744552026166) (lf 95669055742090) (lf 95669055742090)) (node (lf 1712209) (lf 7231790284410349322248) (lf 1712209) (lf 1712209)) (node (lf 3260685) (lf 936838888352776228) (lf 3260685) (lf 3260685))) (node (node (lf 1302667) (lf 7822320292945868685340) (lf 1302667) (lf 1302667)) (node (lf 11363716796102272647188) (lf 1035940077903642696) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 52232909905947) (lf 7305766411889671651336) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195205) (lf 7674737351848366751806) (lf 3195205) (lf 3195205))) (node (node (lf 819742003734659206) (lf 954875276826345512) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1153027620231119024) (lf 1130488178260787212) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15906709669) (lf 1044936278015803404) (lf 15906709669) (lf 15906709669)) (lf 774704906874748956)) (node (node (lf 794653) (lf 1116992771199516724) (lf 794653) (lf 794653)) (node (lf 48933703852041) (lf 1130507971483648042) (lf 48933703852041) (lf 48933703852041)) (node (lf 991351) (lf 936830092259754004) (lf 991351) (lf 991351)) (lf 15436144692))) (node (node (node (lf 1122439) (lf 1008892084880736284) (lf 1122439) (lf 1122439)) (node (lf 103915460059277) (lf 918844280247222330) (lf 103915460059277) (lf 103915460059277)) (node (lf 1728595) (lf 7674521149379438624776) (lf 1728595) (lf 1728595)) (node (lf 3490077) (lf 936839987864404006) (lf 3490077) (lf 3490077))) (node (node (lf 3288473609) (lf 9150566931048665137180) (lf 3288473609) (lf 3288473609)) (node (lf 105015642742935) (lf 8265096220299510841420) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305051) (lf 8560199052099731406856) (lf 15101305051) (lf 15101305051)) (node (lf 3211601) (lf 999906875724726340) (lf 3211601) (lf 3211601))) (node (node (lf 50031738740763) (lf 16643981352) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161633475) (lf 1130507970007253012) (lf 14161633475) (lf 14161633475)) (node (lf 1108013067185963174) (lf 8559964871516177481748) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 10469212167)) (node (node (lf 12013838499) (lf 954873077803057204) (lf 12013838499) (lf 12013838499)) (node (lf 936859236700815496) (lf 138001461477438) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 141303956185273) (lf 936849887629803542) (lf 141303956185273) (lf 141303956185273)) (lf 12214255627)))) (node (node (node (node (lf 286739) (lf 1008911876090232839) (lf 286739) (lf 286739)) (node (lf 1324087979945549830) (lf 16643981364) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 59928820162635) (lf 1130525565414785092) (lf 59928820162635) (lf 59928820162635)) (node (lf 974911) (lf 909828290133966874) (lf 974911) (lf 974911))) (node (node (lf 1155211) (lf 10469408796) (lf 1155211) (lf 1155211)) (node (lf 1450033) (lf 7527172407557188288576) (lf 1450033) (lf 1450033)) (node (lf 120960574963908) (lf 7010510420318724866056) (lf 120960574963908) (lf 120960574963908)) (node (lf 3178801) (lf 7674737344151785357360) (lf 3178801) (lf 3178801))) (node (node (lf 14161207443) (lf 15435464744) (lf 14161207443) (lf 14161207443)) (node (lf 1414162721943142426) (lf 9150593986731289870426) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14967070879) (lf 8191020978444014092300) (lf 14967070879) (lf 14967070879)) (lf 3482023)) (node (node (lf 103914386137229) (lf 1035933478954729516) (lf 103914386137229) (lf 103914386137229)) (node (lf 1468213065706651654) (lf 1130500273828397082) (lf 1468213065706651654) (lf 1468213065706651654)) (node (lf 1941677) (lf 7231871355800711905300) (lf 1941677) (lf 1941677)) (lf 136348770959400))) (node (node (node (lf 1597587) (lf 13691347020) (lf 1597587) (lf 1597587)) (node (lf 26940786647049) (lf 9150449851752004452406) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707854109071898132676) (lf 6051162634893771505672) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 3416479) (lf 765702102512386084) (lf 3416479) (lf 3416479))) (node (node (lf 6346382602072256233604) (lf 1008892084880883740) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105564995944592) (lf 8265123235300205346880) (lf 105564995944592) (lf 105564995944592)) (node (lf 1108007568218308758) (lf 792708307113869320) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3473723) (lf 108863999901766) (lf 3473723) (lf 3473723))) (node (node (lf 85771907383428) (lf 954868679756480552) (lf 85771907383428) (lf 85771907383428)) (node (lf 1581121) (lf 1130500272620437512) (lf 1581121) (lf 1581121)) (node (lf 1859683) (lf 828752500785184780) (lf 1859683) (lf 1859683)) (lf 3441021)) (node (node (lf 6375596055) (lf 9150539918246993887276) (lf 6375596055) (lf 6375596055)) (node (lf 57729796874311) (lf 1130496976098770982) (lf 57729796874311) (lf 57729796874311)) (node (lf 2023603) (lf 101165002588180) (lf 2023603) (lf 2023603)) (lf 1116987273641295883))) (node (node (node (lf 10000375941) (lf 1884171) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 9150566945342316298294) (lf 26941055131685) (lf 26941055131685)) (node (lf 6510223433) (lf 666607517547266056) (lf 6510223433) (lf 6510223433)) (node (lf 3244303) (lf 7010555472807673069606) (lf 3244303) (lf 3244303))) (node (node (lf 1433735) (lf 109961632350236) (lf 1433735) (lf 1433735)) (node (lf 11437512784544503578662) (lf 1035944475950219336) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1558297154224275482) (lf 7305793433487435923464) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293511) (lf 8560226103384309628990) (lf 3293511) (lf 3293511))) (node (node (lf 188425) (lf 13690830888) (lf 188425) (lf 188425)) (node (lf 5033730115) (lf 1130500272888872972) (lf 5033730115) (lf 5033730115)) (node (lf 129757943185572) (lf 882782498684698636) (lf 129757943185572) (lf 129757943185572)) (lf 819740903416971292)) (node (node (lf 794689) (lf 123151745237044) (lf 794689) (lf 794689)) (node (lf 99135754527527676485861384) (lf 1130517867088445482) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2040055) (lf 693636811892932630) (lf 2040055) (lf 2040055)) (lf 1138740))) (node (node (node (lf 1122313) (lf 7084324429206577840156) (lf 1122313) (lf 1122313)) (node (lf 130304007577741) (lf 1008918473160097850) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916739) (lf 828747002958528520) (lf 14295916739) (lf 14295916739)) (node (lf 3293473) (lf 8560081977201117233194) (lf 3293473) (lf 3293473))) (node (node (lf 5436219409) (lf 15436316700) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651925142) (lf 119860458373196) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305045) (lf 999873890375893000) (lf 15101305045) (lf 15101305045)) (node (lf 3473749) (lf 8191291226307494019142) (lf 3473749) (lf 3473749))) (node (node (lf 85232590957989897410068490) (lf 1008900880973856812) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 46734412161093) (lf 1130493676490096662) (lf 46734412161093) (lf 46734412161093)) (node (lf 1108012517094375590) (lf 828747003763834900) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 1116978478823964700)) (node (node (lf 15235080355) (lf 981896874993221684) (lf 15235080355) (lf 15235080355)) (node (lf 1663051) (lf 138002669437008) (lf 1663051) (lf 1663051)) (node (lf 136905708339384) (lf 7305793441184017317910) (lf 136905708339384) (lf 136905708339384)) (lf 109955995090955)))) (node (node (node (node (lf 1106053) (lf 12886007872) (lf 1106053) (lf 1106053)) (node (lf 127005875364007) (lf 954863182198292534) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388872717) (lf 1130525565549002822) (lf 44535388872717) (lf 44535388872717)) (node (lf 17249018049) (lf 8560172040397571784730) (lf 17249018049) (lf 17249018049))) (node (node (lf 1155085) (lf 7527091322972686172188) (lf 1155085) (lf 1155085)) (node (lf 3288702993) (lf 1035937878343483456) (lf 3288702993) (lf 3288702993)) (node (lf 120960574849172) (lf 8191102041038283653128) (lf 120960574849172) (lf 120960574849172)) (node (lf 3391797) (lf 999895880608448560) (lf 3391797) (lf 3391797))) (node (node (lf 1220629) (lf 918834384642424872) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 16644882552) (lf 1564735) (lf 1564735)) (node (lf 6510338137) (lf 6493929530858903093260) (lf 6510338137) (lf 6510338137)) (lf 3375481)) (node (node (lf 990895282651873420) (lf 7822320301741961707564) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 13490512067) (lf 1130517866014703642) (lf 13490512067) (lf 13490512067)) (node (lf 860209) (lf 747678907909849108) (lf 860209) (lf 860209)) (lf 864785690750451723))) (node (node (node (lf 2483101701) (lf 14227767307) (lf 2483101701) (lf 2483101701)) (node (lf 10920940892388331913224) (lf 109963377180726) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 8707854107422429315212) (lf 630578720528236552) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3547567) (lf 7674638258362913259556) (lf 3547567) (lf 3547567))) (node (node (lf 7527046286980775231620) (lf 7527136358968959959068) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3557187619) (lf 1035951072483213376) (lf 3557187619) (lf 3557187619)) (node (lf 66526426865737) (lf 882806691161735176) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277119) (lf 114361558040656) (lf 3277119) (lf 3277119))) (node (node (lf 954848892909928580) (lf 12885426216) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691421873) (lf 1130512367248523272) (lf 106115691421873) (lf 106115691421873)) (node (lf 15504007363) (lf 828755799320117260) (lf 15504007363) (lf 15504007363)) (lf 3359103)) (node (node (lf 14966579355) (lf 1035951071141036076) (lf 14966579355) (lf 14966579355)) (node (lf 57729259986953) (lf 1130511269750145062) (lf 57729259986953) (lf 57729259986953)) (node (lf 1859795) (lf 8560145015501272629268) (lf 1859795) (lf 1859795)) (lf 9328607284))) (node (node (node (lf 13221666949) (lf 16643981323) (lf 13221666949) (lf 13221666949)) (node (lf 59926403964941) (lf 900825483422728250) (lf 59926403964941) (lf 59926403964941)) (node (lf 123709085556881) (lf 6051207670890045292552) (lf 123709085556881) (lf 123709085556881)) (node (lf 3211543) (lf 8560081975002093977638) (lf 3211543) (lf 3211543))) (node (node (lf 1695919) (lf 8043735265026314502172) (lf 1695919) (lf 1695919)) (node (lf 101717107957927) (lf 1035947774485151816) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245066907) (lf 8191237149027105013768) (lf 122610245066907) (lf 122610245066907)) (node (lf 3490121) (lf 891820484265033796) (lf 3490121) (lf 3490121))) (node (node (lf 729109) (lf 14227767336) (lf 729109) (lf 729109)) (node (lf 6644392003) (lf 1130514566540247052) (lf 6644392003) (lf 6644392003)) (node (lf 128108608643271) (lf 6051207677487115059220) (lf 128108608643271) (lf 128108608643271)) (lf 864776899690758172)) (node (node (lf 2617548835) (lf 918839882200645684) (lf 2617548835) (lf 2617548835)) (node (lf 128107132035271) (lf 138001058758704) (lf 128107132035271) (lf 128107132035271)) (node (lf 2023607) (lf 828753600967917590) (lf 2023607) (lf 2023607)) (lf 900819990092513334))) (node (node (node (lf 79791760605864921497911300) (lf 8264916049926136627228) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8707709976289488486564) (lf 126458064961594) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1728659) (lf 693629115311538184) (lf 1728659) (lf 1728659)) (node (lf 3211559) (lf 1044928579018358826) (lf 3211559) (lf 3211559))) (node (node (lf 11879456905) (lf 864785690750451752) (lf 11879456905) (lf 11879456905)) (node (lf 136902151184567) (lf 9150593979034708475980) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832803997) (lf 5682263784414951669772) (lf 14832803997) (lf 14832803997)) (node (lf 3391835) (lf 8560226109981379395658) (lf 3391835) (lf 3391835))) (node (node (lf 8043492070650799079562) (lf 7379517379178834346028) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13758931139) (lf 138001058545686) (lf 13758931139) (lf 13758931139)) (node (lf 7047028777) (lf 7674539170375017906196) (lf 7047028777) (lf 7047028777)) (lf 105562176487464)) (node (node (lf 1351717) (lf 981901273039798324) (lf 1351717) (lf 1351717)) (node (lf 1486237360156401674) (lf 1130511271360757822) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 2105595) (lf 8191246163922941165590) (lf 2105595) (lf 2105595)) (lf 119856096297018))))) (node (node (node (node (node (lf 155653) (lf 1138746) (lf 155653) (lf 155653)) (node (lf 10773096719422698307588) (lf 126458467663924) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8043708269824413548682) (lf 1130517868430622782) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2105565) (lf 738675007189975066) (lf 2105565) (lf 2105565))) (node (node (lf 109960827576454) (lf 864776894657495068) (lf 109960827576454) (lf 109960827576454)) (node (lf 11879702699) (lf 14630469690) (lf 11879702699) (lf 11879702699)) (node (lf 12544308436063486623812) (lf 828752500516749320) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3408169) (lf 1044936280431722544) (lf 3408169) (lf 3408169))) (node (node (lf 1812127763) (lf 126455380279336) (lf 1812127763) (lf 1812127763)) (node (lf 136352328261814) (lf 1035951073825390676) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690034719) (lf 828743704692031500) (lf 53332690034719) (lf 53332690034719)) (node (lf 3318163) (lf 1044957166320730200) (lf 3318163) (lf 3318163))) (node (node (lf 1946378261) (lf 900814488306401324) (lf 1946378261) (lf 1946378261)) (node (lf 117111478853765) (lf 1130517865746268182) (lf 117111478853765) (lf 117111478853765)) (node (lf 16712016073) (lf 6493992585651732906004) (lf 16712016073) (lf 16712016073)) (lf 123154362794024))) (node (node (node (lf 1204359) (lf 1008916277022687304) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 1116992771199549494) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724082829) (lf 1130525566220091472) (lf 114912724082829) (lf 114912724082829)) (node (lf 3219847) (lf 6494001601647080685604) (lf 3219847) (lf 3219847))) (node (node (lf 95118293082253) (lf 100066027552796) (lf 95118293082253) (lf 95118293082253)) (node (lf 106114751783085) (lf 112163071557696) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966907031) (lf 765686709349597192) (lf 14966907031) (lf 14966907031)) (node (lf 3359031) (lf 104465953390654) (lf 3359031) (lf 3359031))) (node (node (lf 3557007381) (lf 105557411708968) (lf 3557007381) (lf 3557007381)) (node (lf 11732417495893935570974) (lf 1130480481410842632) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 141302345490641) (lf 828747003226963980) (lf 141302345490641) (lf 141302345490641)) (lf 3506553)) (node (node (lf 253975) (lf 8265060173910305767468) (lf 253975) (lf 253975)) (node (lf 8486430125394151096454) (lf 1130500274499485732) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 974931) (lf 8560054943508725055508) (lf 974931) (lf 974931)) (lf 981879282806915079))) (node (node (node (lf 2483200005) (lf 14630469643) (lf 2483200005) (lf 2483200005)) (node (lf 1342104577679573002) (lf 8265096208204882935862) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 13893198023) (lf 6493920521460625080328) (lf 13893198023) (lf 13893198023)) (node (lf 3178765) (lf 8560145024297365651492) (lf 3178765) (lf 3178765))) (node (node (lf 1302673) (lf 105563585773596) (lf 1302673) (lf 1302673)) (node (lf 100067571941522) (lf 136352327729216) (lf 100067571941522) (lf 100067571941522)) (node (lf 8120967257) (lf 999900281473581064) (lf 8120967257) (lf 8120967257)) (node (lf 3473729) (lf 7305793463174249873470) (lf 3473729) (lf 3473729))) (node (node (lf 10671546515) (lf 1008916274136809512) (lf 10671546515) (lf 10671546515)) (node (lf 869299194305118384) (lf 1130531058946473992) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15906660549) (lf 8560081960708442816524) (lf 15906660549) (lf 15906660549)) (lf 3539327)) (node (node (lf 532511) (lf 981884780365135924) (lf 532511) (lf 532511)) (node (lf 48933166948361) (lf 1130525563401519142) (lf 48933166948361) (lf 48933166948361)) (node (lf 958549) (lf 7674755343157132083220) (lf 958549) (lf 958549)) (lf 116557561364532))) (node (node (node (lf 188423) (lf 900805692213231644) (lf 188423) (lf 188423)) (node (lf 97318390292645) (lf 126456722620474) (lf 97318390292645) (lf 97318390292645)) (node (lf 1008921229322190992) (lf 7010438362724686807048) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3244315) (lf 8560145025396877279270) (lf 3244315) (lf 3244315))) (node (node (lf 3288473613) (lf 8265123215508996046876) (lf 3288473613) (lf 3288473613)) (node (lf 101717107859607) (lf 15436677192) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029609626) (lf 8191246156226359771144) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3391821) (lf 936856480538820676) (lf 3391821) (lf 3391821))) (node (node (lf 32437539397651) (lf 15033172008) (lf 32437539397651) (lf 32437539397651)) (node (lf 13624729795) (lf 1130493676355878932) (lf 13624729795) (lf 13624729795)) (node (lf 127008828350631) (lf 7010438369321756573716) (lf 127008828350631) (lf 127008828350631)) (lf 981870486713761803)) (node (node (lf 6644129827) (lf 12885426228) (lf 6644129827) (lf 6644129827)) (node (lf 128106595131529) (lf 1130517867491098672) (lf 128106595131529) (lf 128106595131529)) (node (lf 1693419988130267224) (lf 7305703369191469744150) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 126456052146230)))) (node (node (node (node (lf 155659) (lf 900825487919087680) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 15033172020) (lf 1368103) (lf 1368103)) (node (lf 981897982089117834) (lf 1130531062570352702) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1810621) (lf 7010555466210603302938) (lf 1810621) (lf 1810621))) (node (node (lf 221195) (lf 981870486713958428) (lf 221195) (lf 221195)) (node (lf 12819226795) (lf 1117015860944044090) (lf 12819226795) (lf 12819226795)) (node (lf 121510330785989) (lf 8560027915313891016712) (lf 121510330785989) (lf 121510330785989)) (node (lf 3260715) (lf 8560145030894435418160) (lf 3260715) (lf 3260715))) (node (node (lf 14161191059) (lf 3892740136) (lf 14161191059) (lf 14161191059)) (node (lf 1414164371814629418) (lf 136353669906516) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101321423) (lf 7453151215494289850380) (lf 15101321423) (lf 15101321423)) (lf 3514795)) (node (node (lf 1279038238836817932) (lf 7822284272944942678060) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14295801989) (lf 1130493676758532122) (lf 14295801989) (lf 14295801989)) (node (lf 892973) (lf 6494001592850987663380) (lf 892973) (lf 892973)) (lf 1138728))) (node (node (node (lf 1335435) (lf 954875280248963148) (lf 1335435) (lf 1335435)) (node (lf 26940786663433) (lf 8043645207327418089526) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724033677) (lf 5460866824533992112136) (lf 114912724033677) (lf 114912724033677)) (node (lf 3293443) (lf 8560036937906308562980) (lf 3293443) (lf 3293443))) (node (node (lf 112710479093893) (lf 918820090991296540) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318457409680) (lf 1035944475413348416) (lf 97318457409680) (lf 97318457409680)) (node (lf 135254830104726) (lf 7231916385199915925512) (lf 135254830104726) (lf 135254830104726)) (node (lf 3359035) (lf 1044942878038360132) (lf 3359035) (lf 3359035))) (node (node (lf 46732801187861) (lf 119852807700520) (lf 46732801187861) (lf 46732801187861)) (node (lf 105565935485086) (lf 1130493675550572552) (lf 105565935485086) (lf 105565935485086)) (node (lf 1153045214564942032) (lf 7453178237092054122508) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3375485)) (node (node (lf 4228112411) (lf 8265096202707324796972) (lf 4228112411) (lf 4228112411)) (node (lf 57729259987013) (lf 1130514568150859812) (lf 57729259987013) (lf 57729259987013)) (node (lf 2056439) (lf 8560081965106489327636) (lf 2056439) (lf 2056439)) (lf 126455381024812))) (node (node (node (lf 10000343173) (lf 15033524320) (lf 10000343173) (lf 10000343173)) (node (lf 94569476931722) (lf 8265123229802647207990) (lf 94569476931722) (lf 94569476931722)) (node (lf 53331750395977) (lf 7305577260705321746440) (lf 53331750395977) (lf 53331750395977)) (node (lf 3293453) (lf 999889283538681892) (lf 3293453) (lf 3293453))) (node (node (lf 1433739) (lf 8043681221830785957916) (lf 1433739) (lf 1433739)) (node (lf 1387172460461588500) (lf 112163608428616) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 52232909840411) (lf 7674701293364533772296) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211591) (lf 891817185730150462) (lf 3211591) (lf 3211591))) (node (node (lf 188437) (lf 981896874993221672) (lf 188437) (lf 188437)) (node (lf 1153027620096901296) (lf 1130493675819008012) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15637979301) (lf 855760900920426508) (lf 15637979301) (lf 15637979301)) (lf 774704907143184412)) (node (node (lf 6509797393) (lf 105557411708980) (lf 6509797393) (lf 6509797393)) (node (lf 57729796874249) (lf 1130511270018580522) (lf 57729796874249) (lf 57729796874249)) (node (lf 8121147447) (lf 999880487445659668) (lf 8121147447) (lf 8121147447)) (lf 15436177460))) (node (node (node (lf 1237127) (lf 126454306504732) (lf 1237127) (lf 1237127)) (node (lf 103915728511141) (lf 954873077803057210) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107603027) (lf 675614716802023432) (lf 6107603027) (lf 6107603027)) (node (lf 3178785) (lf 1044926379995103270) (lf 3178785) (lf 3178785))) (node (node (lf 5435957257) (lf 1035951070067294236) (lf 5435957257) (lf 5435957257)) (node (lf 135801968320663) (lf 1035944476218654796) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832853205) (lf 936823495189987336) (lf 14832853205) (lf 14832853205)) (node (lf 3244369) (lf 1044942872669519940) (lf 3244369) (lf 3244369))) (node (node (lf 85231410240267290920763402) (lf 900814488306352172) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235375299) (lf 137998642118676) (lf 15235375299) (lf 15235375299)) (node (lf 1044962122311188646) (lf 6051225691885624573972) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 10469212171)) (node (node (lf 15235063971) (lf 1008916274136809524) (lf 15235063971) (lf 15235063971)) (node (lf 1044945627757707400) (lf 138001998348358) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 140754200477928) (lf 101165136805910) (lf 140754200477928) (lf 140754200477928)) (lf 12214951990)))) (node (node (node (node (lf 548883) (lf 1008911876090232843) (lf 548883) (lf 548883)) (node (lf 1324087979878400006) (lf 864791188308705334) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 44535388921869) (lf 1130514570432561222) (lf 44535388921869) (lf 44535388921869)) (node (lf 778303) (lf 936849887898239002) (lf 778303) (lf 778303))) (node (node (lf 1269899) (lf 1116978477548339228) (lf 1269899) (lf 1269899)) (node (lf 35737416605737) (lf 7822320312737077985344) (lf 35737416605737) (lf 35737416605737)) (node (lf 120960574963860) (lf 7305658325498614562824) (lf 120960574963860) (lf 120960574963860)) (node (lf 3211569) (lf 891809489148756016) (lf 3211569) (lf 3211569))) (node (node (lf 12013756563) (lf 426024) (lf 12013756563) (lf 12013756563)) (node (lf 12953559213) (lf 15436824666) (lf 12953559213) (lf 12953559213)) (node (lf 1008928926708908190) (lf 8559955859918876213260) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3359091)) (node (node (lf 846763051944411276) (lf 105564659515436) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1468213065706651654) (lf 138001058578458) (lf 1468213065706651654) (lf 1468213065706651654)) (node (lf 15906480301) (lf 7305658332095684329492) (lf 15906480301) (lf 15906480301)) (lf 94567060111404))) (node (node (node (lf 1597603) (lf 1117004866834595916) (lf 1597603) (lf 1597603)) (node (lf 57727649128485) (lf 7527172402059630149686) (lf 57727649128485) (lf 57727649128485)) (node (lf 8117504253868195217548) (lf 6124949611188743929864) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 3449251) (lf 8560054952304818077732) (lf 3449251) (lf 3449251))) (node (node (lf 7526974222789667537028) (lf 10469457948) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1466419) (lf 1035947773948280896) (lf 1466419) (lf 1466419)) (node (lf 53332287332425) (lf 8191147077034557440008) (lf 53332287332425) (lf 53332287332425)) (node (lf 3506491) (lf 999907981276201030) (lf 3506491) (lf 3506491))) (node (node (lf 954848892909928580) (lf 981890277923356712) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362592305) (lf 138001058430984) (lf 4362592305) (lf 4362592305)) (node (lf 1892579) (lf 7674584201973245181964) (lf 1892579) (lf 1892579)) (lf 3473789)) (node (node (lf 6375858207) (lf 8265123224305089069100) (lf 6375858207) (lf 6375858207)) (node (lf 44535120453641) (lf 1130500274633703462) (lf 44535120453641) (lf 44535120453641)) (node (lf 2056419) (lf 999900282278887444) (lf 2056419) (lf 2056419)) (lf 1116987274916986924))) (node (node (node (lf 11074117765) (lf 1884299) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131661) (lf 123157516910646) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396644407632368042000) (lf 8191020976244990836744) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 3260687) (lf 7305703377987562766374) (lf 3260687) (lf 3260687))) (node (node (lf 1695879) (lf 9150485866255372320796) (lf 1695879) (lf 1695879)) (node (lf 11437512784544503578646) (lf 116561655005256) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1558297154224209946) (lf 7453367386077380771848) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3342663) (lf 999903577189843006) (lf 3342663) (lf 3342663))) (node (node (lf 729111) (lf 981901273039798312) (lf 729111) (lf 729111)) (node (lf 6644342851) (lf 1130507969470382092) (lf 6644342851) (lf 6644342851)) (node (lf 127558517031076) (lf 999876089399148556) (lf 127558517031076) (lf 127558517031076)) (lf 85765799510023)) (node (node (lf 6510092305) (lf 475188) (lf 6510092305) (lf 6510092305)) (node (lf 114912455614661) (lf 138000118513706) (lf 114912455614661) (lf 114912455614661)) (node (lf 16712130743) (lf 6272631657866327261206) (lf 16712130743) (lf 16712130743)) (lf 136348502523956))) (node (node (node (lf 40134925950981) (lf 7379472334386467536924) (lf 40134925950981) (lf 40134925950981)) (node (lf 103915460010125) (lf 13690830906) (lf 103915460010125) (lf 103915460010125)) (node (lf 14295916691) (lf 7231817306008113594376) (lf 14295916691) (lf 14295916691)) (node (lf 3178789) (lf 101166478983210) (lf 3178789) (lf 3178789))) (node (node (lf 9731940489) (lf 136349911810076) (lf 9731940489) (lf 9731940489)) (node (lf 9076626847213796245654) (lf 9150566957436944203852) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101305037) (lf 1044909887320686600) (lf 15101305037) (lf 15101305037)) (node (lf 3490133) (lf 8560226107782356140102) (lf 3490133) (lf 3490133))) (node (node (lf 120407194837147) (lf 11543150636) (lf 120407194837147) (lf 120407194837147)) (node (lf 97926090784102505085681668) (lf 1130494776001740822) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1908841) (lf 7010456383720266088468) (lf 1908841) (lf 1908841)) (lf 94567060045864)) (node (node (lf 12013887651) (lf 1008918473160097844) (lf 12013887651) (lf 12013887651)) (node (lf 50032947060803) (lf 16845832280) (lf 50032947060803) (lf 50032947060803)) (node (lf 140754200363192) (lf 882787996242837526) (lf 140754200363192) (lf 140754200363192)) (lf 116557292929082)))) (node (node (node (node (lf 1138821) (lf 12885426187) (lf 1138821) (lf 1138821)) (node (lf 819750800901554310) (lf 981884780365168694) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12249124497688531386436) (lf 1130517869235929162) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 17248821441) (lf 891797394520850458) (lf 17248821441) (lf 17248821441))) (node (node (lf 42334217805837) (lf 7822239228152575868956) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362477609) (lf 109964048269376) (lf 4362477609) (lf 4362477609)) (node (lf 14967005383) (lf 8560036922513145774088) (lf 14967005383) (lf 14967005383)) (node (lf 3424565) (lf 1044931877553242160) (lf 3424565) (lf 3424565))) (node (node (lf 1946329107) (lf 954863182198259752) (lf 1946329107) (lf 1946329107)) (node (lf 35738356244535) (lf 137998105485324) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510338129) (lf 675616915825278988) (lf 6510338129) (lf 6510338129)) (lf 3408249)) (node (node (lf 8117414155484147122316) (lf 8265042159511796252716) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13893181639) (lf 137999044771866) (lf 13893181639) (lf 13893181639)) (node (lf 663601) (lf 8191102047635353419796) (lf 663601) (lf 663601)) (lf 900814492802809900))) (node (node (node (lf 4630585349) (lf 14228217940) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 7822338321638029361206) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898083468) (lf 5534689829625983565832) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 3383707) (lf 792723700276658212) (lf 3383707) (lf 3383707))) (node (node (lf 253963) (lf 7822284264148849655836) (lf 253963) (lf 253963)) (node (lf 3557187603) (lf 123158187999296) (lf 3557187603) (lf 3557187603)) (node (lf 5973385289) (lf 891813890416492552) (lf 5973385289) (lf 5973385289)) (node (lf 3350935) (lf 999913478834339920) (lf 3350935) (lf 3350935))) (node (node (lf 116558702747780) (lf 1116998268757737512) (lf 116558702747780) (lf 116558702747780)) (node (lf 106115691389105) (lf 1130514566271811592) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007331) (lf 765688908372852748) (lf 15504007331) (lf 15504007331)) (lf 3383707)) (node (node (lf 12819095703) (lf 123156845821996) (lf 12819095703) (lf 12819095703)) (node (lf 48933703852101) (lf 1130512369261789222) (lf 48933703852101) (lf 48933703852101)) (node (lf 1859763) (lf 7453367392674450538516) (lf 1859763) (lf 1859763)) (lf 105557411659787))) (node (node (node (lf 13221798021) (lf 16644137080) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 918839882200645690) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085524113) (lf 6124994647185017716744) (lf 123709085524113) (lf 123709085524113)) (node (lf 3227927) (lf 936849888703545382) (lf 3227927) (lf 3227927))) (node (node (lf 7600842271574581133446) (lf 8265096193911231774748) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 101717107957911) (lf 119860189937736) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610245001371) (lf 8560172030501967134728) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195211) (lf 8191246189211708604484) (lf 3195211) (lf 3195211))) (node (node (lf 5972860937) (lf 1008926169741606952) (lf 5972860937) (lf 5972860937)) (node (lf 13356277955) (lf 1130517865075179532) (lf 13356277955) (lf 13356277955)) (node (lf 128108608643239) (lf 6124994653782087483412) (lf 128108608643239) (lf 128108608643239)) (lf 954848888546885639)) (node (node (lf 2885984291) (lf 954868679756480564) (lf 2885984291) (lf 2885984291)) (node (lf 114912455614601) (lf 1130507971886301232) (lf 114912455614601) (lf 114912455614601)) (node (lf 2039929) (lf 747680007421476886) (lf 2039929) (lf 2039929)) (lf 954863185889493046))) (node (node (node (lf 79174032212100) (lf 94568469331996) (lf 79174032212100) (lf 79174032212100)) (node (lf 8707655931444491223180) (lf 14227767354) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698569923) (lf 8559982879317617229832) (lf 14698569923) (lf 14698569923)) (node (lf 3227943) (lf 882806693846089776) (lf 3227943) (lf 3227943))) (node (node (lf 14026940553) (lf 918828887084204072) (lf 14026940553) (lf 14026940553)) (node (lf 12886417590) (lf 15436709964) (lf 12886417590) (lf 12886417590)) (node (lf 14832738461) (lf 6051198665889813790732) (lf 14832738461) (lf 14832738461)) (node (lf 3440987) (lf 1044946171204403274) (lf 3440987) (lf 3440987))) (node (node (lf 981871590655615114) (lf 8043600165833586163756) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 14295802051) (lf 1130507970141470742) (lf 14295802051) (lf 14295802051)) (node (lf 66527500509225) (lf 693635712381304852) (lf 66527500509225) (lf 66527500509225)) (lf 105557411561483)) (node (node (lf 29139809902627) (lf 1008922871206674484) (lf 29139809902627) (lf 29139809902627)) (node (lf 1486237360089219082) (lf 891817187676307518) (lf 1486237360089219082) (lf 1486237360089219082)) (node (lf 2056429) (lf 8560181045397803286550) (lf 2056429) (lf 2056429)) (lf 123154631229498))))) (node (node (node (node (node (lf 286725) (lf 136348502523962) (lf 286725) (lf 286725)) (node (lf 11611185315) (lf 14630469684) (lf 11611185315) (lf 11611185315)) (node (lf 927853687049044106) (lf 104461457096766) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2105533) (lf 828753601236353050) (lf 2105533) (lf 2105533))) (node (node (lf 109960827576452) (lf 900805692213329948) (lf 109960827576452) (lf 109960827576452)) (node (lf 11879702695) (lf 1117012562409111610) (lf 11879702695) (lf 11879702695)) (node (lf 12544308436063486623764) (lf 7305649318299359805448) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3457321) (lf 7453340386469849055280) (lf 3457321) (lf 3457321))) (node (node (lf 10134659219) (lf 11543085096) (lf 10134659219) (lf 10134659219)) (node (lf 16644571321) (lf 123159530176596) (lf 16644571321) (lf 16644571321)) (node (lf 6376087583) (lf 7010429357724455305228) (lf 6376087583) (lf 6376087583)) (lf 3408225)) (node (node (lf 1946378253) (lf 1008900880973905964) (lf 1946378253) (lf 1946378253)) (node (lf 13490495621) (lf 137998776336406) (lf 13490495621) (lf 13490495621)) (node (lf 136355080093896) (lf 7010501419716539875348) (lf 136355080093896) (lf 136355080093896)) (lf 123151745089547))) (node (node (node (lf 1335431) (lf 126457260073032) (lf 1335431) (lf 1335431)) (node (lf 26940786663461) (lf 7379562420672666271798) (lf 26940786663461) (lf 26940786663461)) (node (lf 112713566560397) (lf 1130531063778312272) (lf 112713566560397) (lf 112713566560397)) (node (lf 3227907) (lf 828753601907441700) (lf 3227907) (lf 3227907))) (node (node (lf 112710479126669) (lf 9150404801462079504412) (lf 112710479126669) (lf 112710479126669)) (node (lf 106114751766673) (lf 9150503900445091135552) (lf 106114751766673) (lf 106114751766673)) (node (lf 16577716375) (lf 8560054936911655288840) (lf 16577716375) (lf 16577716375)) (node (lf 3408183) (lf 891820490707484740) (lf 3408183) (lf 3408183))) (node (node (lf 5704491029) (lf 109955995090984) (lf 5704491029) (lf 5704491029)) (node (lf 106115691372703) (lf 1130484879457419272) (lf 106115691372703) (lf 106115691372703)) (node (lf 1153045214564942032) (lf 7010456379322219577356) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3539321)) (node (node (lf 516127) (lf 112161729380396) (lf 516127) (lf 516127)) (node (lf 1646665) (lf 138001058660388) (lf 1646665) (lf 1646665)) (node (lf 974899) (lf 828759098391920660) (lf 974899) (lf 974899)) (lf 981879286095626284))) (node (node (node (lf 4630683653) (lf 14630871130) (lf 4630683653) (lf 4630683653)) (node (lf 96218878664867) (lf 1035944474742259766) (lf 96218878664867) (lf 96218878664867)) (node (lf 14966972619) (lf 828743704423596040) (lf 14966972619) (lf 14966972619)) (node (lf 3195149) (lf 7674737337554715590692) (lf 3195149) (lf 3195149))) (node (node (lf 1433745) (lf 9150449837458353291292) (lf 1433745) (lf 1433745)) (node (lf 1387172460461703204) (lf 7822338331533634011208) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 8120901705) (lf 1044936277747367944) (lf 8120901705) (lf 8120901705)) (node (lf 3522881) (lf 7674728344649111994430) (lf 3522881) (lf 3522881))) (node (node (lf 12282159251) (lf 126457259556904) (lf 12282159251) (lf 12282159251)) (node (lf 1153027620231151800) (lf 1130484879725854732) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15235326117) (lf 855785093665898508) (lf 15235326117) (lf 15235326117)) (lf 94567060045835)) (node (node (lf 6510092319) (lf 1008906378532012084) (lf 6510092319) (lf 6510092319)) (node (lf 57729259970569) (lf 1130500274902138922) (lf 57729259970569) (lf 57729259970569)) (node (lf 958517) (lf 909808494495481876) (lf 958517) (lf 958517)) (lf 119856096297012))) (node (node (node (lf 319495) (lf 918820090991149084) (lf 319495) (lf 319495)) (node (lf 97318390292621) (lf 12885426234) (lf 97318390292621) (lf 97318390292621)) (node (lf 1008921229322158224) (lf 7231799291609604079624) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3277083) (lf 7674737338654227218470) (lf 3277083) (lf 3277083))) (node (node (lf 5435957261) (lf 1035947771532361756) (lf 5435957261) (lf 5435957261)) (node (lf 135802102669479) (lf 136352864600136) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224362949183415074970) (lf 8560181037701221892104) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3457357) (lf 8191291225207982391364) (lf 3457357) (lf 3457357))) (node (node (lf 50029725442067) (lf 1117015860944044072) (lf 50029725442067) (lf 50029725442067)) (node (lf 14161600707) (lf 1130494775867523092) (lf 14161600707) (lf 14161600707)) (node (lf 135805189808295) (lf 7305586274501646270484) (lf 135805189808295) (lf 135805189808295)) (lf 1008892084880637959)) (node (node (lf 11208532131) (lf 1116998268757737524) (lf 11208532131) (lf 11208532131)) (node (lf 128107132035209) (lf 1130525564072607792) (lf 128107132035209) (lf 128107132035209)) (node (lf 141303956300009) (lf 7674638250666331865110) (lf 141303956300009) (lf 141303956300009)) (lf 12214255623)))) (node (node (node (node (lf 286731) (lf 918839882200645643) (lf 286731) (lf 286731)) (node (lf 10846928731713944436742) (lf 1117015860944044084) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1679437) (lf 1130512371275055172) (lf 1679437) (lf 1679437)) (node (lf 1153058959399813308) (lf 792718202718519322) (lf 1153058959399813308) (lf 1153058959399813308))) (node (node (lf 352267) (lf 1008892084880834588) (lf 352267) (lf 352267)) (node (lf 12819226791) (lf 1884218) (lf 12819226791) (lf 12819226791)) (node (lf 117112149942421) (lf 6494001586253917896712) (lf 117112149942421) (lf 117112149942421)) (node (lf 3309867) (lf 7305793455477668479024) (lf 3309867) (lf 3309867))) (node (node (lf 10403111059) (lf 112155286732840) (lf 10403111059) (lf 10403111059)) (node (lf 1414164371814629402) (lf 1035951074228043866) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101321375) (lf 7674512144379207122956) (lf 15101321375) (lf 15101321375)) (lf 3285391)) (node (node (lf 86322065875085) (lf 8043645201829859950636) (lf 86322065875085) (lf 86322065875085)) (node (lf 7822338331541218279556) (lf 1130494776270176282) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315497005) (lf 828753600833699860) (lf 7315497005) (lf 7315497005)) (lf 136348502523944))) (node (node (node (lf 1597579) (lf 1008918473160097803) (lf 1597579) (lf 1597579)) (node (lf 57727649128487) (lf 8265006136212335362102) (lf 57727649128487) (lf 57727649128487)) (node (lf 130306155323533) (lf 5534653800828964536328) (lf 130306155323533) (lf 130306155323533)) (node (lf 3318163) (lf 828755800930730020) (lf 3318163) (lf 3318163))) (node (node (lf 112711552835717) (lf 954848888547131420) (lf 112711552835717) (lf 112711552835717)) (node (lf 864788446912544912) (lf 116561118134336) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 135254024700054) (lf 7305703361494888349704) (lf 135254024700054) (lf 135254024700054)) (node (lf 3391803) (lf 909835988728627270) (lf 3391803) (lf 3391803))) (node (node (lf 117108525670547) (lf 123151745237032) (lf 117108525670547) (lf 117108525670547)) (node (lf 864796144030826654) (lf 1130494775062216712) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 140752589668560) (lf 7674539165976971395084) (lf 140752589668560) (lf 140752589668560)) (lf 3391869)) (node (node (lf 6375596059) (lf 1035944474071171116) (lf 6375596059) (lf 6375596059)) (node (lf 40136939708425) (lf 1130517866685792292) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023651) (lf 855785094202769428) (lf 2023651) (lf 2023651)) (lf 11543830572))) (node (node (node (lf 11074084997) (lf 1117015861950873696) (lf 11074084997) (lf 11074084997)) (node (lf 95668988559498) (lf 1035947773277192246) (lf 95668988559498) (lf 95668988559498)) (node (lf 5436448841) (lf 7453151213295266594824) (lf 5436448841) (lf 5436448841)) (node (lf 3162383) (lf 1044925280483475492) (lf 3162383) (lf 3162383))) (node (node (lf 1695883) (lf 8265042150715703230492) (lf 1695883) (lf 1695883)) (node (lf 1499191) (lf 9150503904843137646664) (lf 1499191) (lf 1499191)) (node (lf 50033349713947) (lf 855758701897170952) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227975) (lf 936853182003937342) (lf 3227975) (lf 3227975))) (node (node (lf 1543675913) (lf 1008918473160097832) (lf 1543675913) (lf 1543675913)) (node (lf 1597507) (lf 1130494775330652172) (lf 1597507) (lf 1597507)) (node (lf 15906414757) (lf 8560145011103226118156) (lf 15906414757) (lf 15906414757)) (lf 85770967089180)) (node (node (lf 6510092317) (lf 109955995090996) (lf 6510092317) (lf 6510092317)) (node (lf 57730333745161) (lf 1130512369530224682) (lf 57730333745161) (lf 57730333745161)) (node (lf 974903) (lf 1044916484390453268) (lf 974903) (lf 974903)) (lf 1105972))) (node (node (node (lf 1368199) (lf 10469310492) (lf 1368199) (lf 1368199)) (node (lf 97318390243469) (lf 1008916274136809530) (lf 97318390243469) (lf 97318390243469)) (node (lf 1745107) (lf 8559964864919107715080) (lf 1745107) (lf 1745107)) (node (lf 3211553) (lf 828759099868315690) (lf 3211553) (lf 3211553))) (node (node (lf 401425) (lf 123155772080156) (lf 401425) (lf 401425)) (node (lf 7010591510958326464662) (lf 116561923440716) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832853197) (lf 8191291192222633558024) (lf 14832853197) (lf 14832853197)) (node (lf 3391829) (lf 8560289157077627813956) (lf 3391829) (lf 3391829))) (node (node (lf 85232590831888008332066826) (lf 954857684640104492) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8338874188302428700867) (lf 1130525562193559572) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076843046387410583718) (lf 6125012668180596998164) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 10470121500)) (node (node (lf 11476983971) (lf 126457259556916) (lf 11476983971) (lf 11476983971)) (node (lf 1044949476249747592) (lf 138002266783818) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1153058410315186360) (lf 855766398478565398) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 105557411708939)))) (node (node (node (node (lf 548899) (lf 126456723202112) (lf 548899) (lf 548899)) (node (lf 100617059360931) (lf 900819985864540214) (lf 100617059360931) (lf 100617059360931)) (node (lf 42336231399437) (lf 1130517868967493702) (lf 42336231399437) (lf 42336231399437)) (node (lf 210014640521278) (lf 101165405241370) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1400971) (lf 819740897981153308) (lf 1400971) (lf 1400971)) (node (lf 3288703017) (lf 8043681241621995257920) (lf 3288703017) (lf 3288703017)) (node (lf 117112082825364) (lf 7674593206973476683784) (lf 117112082825364) (lf 117112082825364)) (node (lf 3309873) (lf 8191246178216592326704) (lf 3309873) (lf 3309873))) (node (node (lf 14161240211) (lf 100059450884136) (lf 14161240211) (lf 14161240211)) (node (lf 12953559197) (lf 136354072559706) (lf 12953559197) (lf 12953559197)) (node (lf 1843297) (lf 6051207673089068548108) (lf 1843297) (lf 1843297)) (lf 3391859)) (node (node (lf 990878240020267148) (lf 9150449846254446313516) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 179225227747334) (lf 1130507970409906202) (lf 179225227747334) (lf 179225227747334)) (node (lf 892977) (lf 7453232284685629177876) (lf 892977) (lf 892977)) (lf 94567328546860))) (node (node (node (lf 7158066364012550996100) (lf 1117004865827602443) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 8265042165009354391606) (lf 57727112224777) (lf 57727112224777)) (node (lf 8707800064226900869260) (lf 6272523563778688778248) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 3482023) (lf 828759099465662500) (lf 3482023) (lf 3482023))) (node (node (lf 7527046280383705464964) (lf 1116978477548388380) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3691421747) (lf 119859653066816) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769429) (lf 8560081958509419560968) (lf 66526963769429) (lf 66526963769429)) (node (lf 3522875) (lf 1044943977549987910) (lf 3522875) (lf 3522875))) (node (node (lf 116558702747794) (lf 1008911876090232872) (lf 116558702747794) (lf 116558702747794)) (node (lf 175926223028272) (lf 1130507969201946632) (lf 175926223028272) (lf 175926223028272)) (node (lf 1859779) (lf 738667310608580620) (lf 1859779) (lf 1859779)) (lf 3506557)) (node (node (lf 10671579287) (lf 119858310889516) (lf 10671579287) (lf 10671579287)) (node (lf 57730333745223) (lf 138001058676774) (lf 57730333745223) (lf 57730333745223)) (node (lf 2056403) (lf 1044936278552674324) (lf 2056403) (lf 2056403)) (lf 100064886702132))) (node (node (node (lf 13221601413) (lf 136354877988984) (lf 13221601413) (lf 13221601413)) (node (lf 24741897609229) (lf 15436529718) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085573325) (lf 8559955857719852957704) (lf 123709085573325) (lf 123709085573325)) (node (lf 3293455) (lf 792724799788285990) (lf 3293455) (lf 3293455))) (node (node (lf 1433759) (lf 112160655638556) (lf 1433759) (lf 1433759)) (node (lf 11437512780695877238806) (lf 9150539933640156676168) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1558295504352788506) (lf 7674728314962298044424) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3408201) (lf 1044939574134636606) (lf 3408201) (lf 3408201))) (node (node (lf 5972877321) (lf 1008922871206674472) (lf 5972877321) (lf 5972877321)) (node (lf 5033746499) (lf 1130511268005314572) (lf 5033746499) (lf 5033746499)) (node (lf 129757540286628) (lf 1044912086343942156) (lf 129757540286628) (lf 129757540286628)) (lf 85770967138332)) (node (node (lf 10625756967207314882576) (lf 136347495383092) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 128106595147973) (lf 1130525563669954602) (lf 128106595147973) (lf 128106595147973)) (node (lf 2023655) (lf 6493992586751244533782) (lf 2023655) (lf 2023655)) (lf 136347495333899))) (node (node (node (lf 2751602697) (lf 7822194192156302082076) (lf 2751602697) (lf 2751602697)) (node (lf 130303739076749) (lf 981901273039798330) (lf 130303739076749) (lf 130303739076749)) (node (lf 1794259) (lf 7305604282303086018568) (lf 1794259) (lf 1794259)) (node (lf 3195173) (lf 1044936280029069354) (lf 3195173) (lf 3195173))) (node (node (lf 11879456909) (lf 94561490010152) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651826838) (lf 1035951073288519756) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101304989) (lf 8560289124092278980616) (lf 15101304989) (lf 15101304989)) (node (lf 3539285) (lf 999907975236354118) (lf 3539285) (lf 3539285))) (node (node (lf 120407060603027) (lf 819749694074175532) (lf 120407060603027) (lf 120407060603027)) (node (lf 13490495683) (lf 1130496975025029142) (lf 13490495683) (lf 13490495683)) (node (lf 8121032777) (lf 7231817312605183361044) (lf 8121032777) (lf 8121032777)) (lf 94567328481320)) (node (node (lf 15235113123) (lf 126457528025140) (lf 15235113123) (lf 15235113123)) (node (lf 12175256454401242972170) (lf 138003608961118) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 2056411) (lf 7674737329858134196246) (lf 2056411) (lf 2056411)) (lf 116553870163979)))) (node (node (node (node (lf 1204357) (lf 918844284206678088) (lf 1204357) (lf 1204357)) (node (lf 1035923583015338118) (lf 1008906378532044854) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249124497688531386380) (lf 138002265997386) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 141303889002688) (lf 909811793030365210) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 80999653353768227677749252) (lf 8043600157037493141532) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288670225) (lf 9150485886046581620800) (lf 3288670225) (lf 3288670225)) (node (lf 14967005335) (lf 6494019600652427411464) (lf 14967005335) (lf 14967005335)) (node (lf 3473717) (lf 882809992917844030) (lf 3473717) (lf 3473717))) (node (node (lf 29139004465171) (lf 1008906378532012072) (lf 29139004465171) (lf 29139004465171)) (node (lf 4362592315) (lf 137999716098084) (lf 4362592315) (lf 4362592315)) (node (lf 6510288977) (lf 6051225687487578062860) (lf 6510288977) (lf 6510288977)) (lf 3424633)) (node (node (lf 990895282651824268) (lf 1035937877001306156) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 15503794375) (lf 1130525562596212762) (lf 15503794375) (lf 15503794375)) (node (lf 7315726385) (lf 8560036929110215540756) (lf 7315726385) (lf 7315726385)) (lf 918828891312324652))) (node (node (node (lf 1409392645) (lf 1117009264881107028) (lf 1409392645) (lf 1409392645)) (node (lf 10994520700901422022666) (lf 8043699250522946633782) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 14027448523) (lf 5682263782215928414216) (lf 14027448523) (lf 14027448523)) (node (lf 3178761) (lf 8560081973902582349860) (lf 3178761) (lf 3178761))) (node (node (lf 1215988393138274310) (lf 8043645193033766928412) (lf 1215988393138274310) (lf 1215988393138274310)) (node (lf 3959873587) (lf 9150593972437638709312) (lf 3959873587) (lf 3959873587)) (node (lf 8120901717) (lf 909828288926007304) (lf 8120901717) (lf 8120901717)) (node (lf 3375425) (lf 1044949475108126800) (lf 3375425) (lf 3375425))) (node (node (lf 1237015) (lf 918844280247222312) (lf 1237015) (lf 1237015)) (node (lf 141300197744817) (lf 1130517864806744072) (lf 141300197744817) (lf 141300197744817)) (node (lf 15906709731) (lf 8560054939110678544396) (lf 15906709731) (lf 15906709731)) (lf 3408255)) (node (node (lf 14966579351) (lf 9150593961442522431532) (lf 14966579351) (lf 14966579351)) (node (lf 57729796874309) (lf 1130514568285077542) (lf 57729796874309) (lf 57729796874309)) (node (lf 1728691) (lf 7674728321559367811092) (lf 1728691) (lf 1728691)) (lf 109960223064116))) (node (node (node (lf 7231862348606289805445) (lf 85765396955164) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926403915789) (lf 954868679756480570) (lf 59926403915789) (lf 59926403915789)) (node (lf 1008921229322191048) (lf 6272568599774962565128) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3277079) (lf 101166210547750) (lf 3277079) (lf 3277079))) (node (node (lf 1187857) (lf 1035944472997429276) (lf 1187857) (lf 1187857)) (node (lf 105015777091751) (lf 1035951073020084296) (lf 105015777091751) (lf 105015777091751)) (node (lf 120410684874907) (lf 7453376393276635529224) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244363) (lf 8560181070686570725444) (lf 3244363) (lf 3244363))) (node (node (lf 729097) (lf 14630469672) (lf 729097) (lf 729097)) (node (lf 13624713411) (lf 1130525561656688652) (lf 13624713411) (lf 13624713411)) (node (lf 135805324288199) (lf 6272568606372032331796) (lf 135805324288199) (lf 135805324288199)) (lf 954848891969896476)) (node (node (lf 6644080675) (lf 981890277923356724) (lf 6644080675) (lf 6644080675)) (node (lf 128106595147913) (lf 1130511270421233712) (lf 128106595147913) (lf 128106595147913)) (node (lf 13872496543863466164312) (lf 6494019608349008805910) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 981884783653765174))) (node (node (node (lf 900799099506311300) (lf 9150359765465805717532) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707709976289488486540) (lf 1117009263874179130) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698569875) (lf 6125057697579801018376) (lf 14698569875) (lf 14698569875)) (node (lf 3260711) (lf 891813893100847152) (lf 3260711) (lf 3260711))) (node (node (lf 14027202705) (lf 954857684640038952) (lf 14027202705) (lf 14027202705)) (node (lf 136352328261814) (lf 136353133035596) (lf 136352328261814) (lf 136352328261814)) (node (lf 8265136760400524181660) (lf 6124985642184786214924) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3490139) (lf 999913472794493008) (lf 3490139) (lf 3490139))) (node (node (lf 981870491076804746) (lf 8264961094718503436332) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 117111747322053) (lf 1130511268676403222) (lf 117111747322053) (lf 117111747322053)) (node (lf 16712016103) (lf 8559982885914686996500) (lf 16712016103) (lf 16712016103)) (lf 105562444922920)) (node (node (lf 29140078370853) (lf 126458064961588) (lf 29140078370853) (lf 29140078370853)) (node (lf 113813212455107) (lf 1130512370872401982) (lf 113813212455107) (lf 113813212455107)) (node (lf 2056413) (lf 936831191771381782) (lf 2056413) (lf 2056413)) (lf 475143))))) (node (node (node (node (node (lf 548869) (lf 136347495383051) (lf 548869) (lf 548869)) (node (lf 11611185285) (lf 1117012562409111604) (lf 11611185285) (lf 11611185285)) (node (lf 981897982156300426) (lf 138001460691006) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1941725) (lf 828755800259641370) (lf 1941725) (lf 1941725))) (node (node (lf 1138699) (lf 918820090991247388) (lf 1138699) (lf 1138699)) (node (lf 12819243183) (lf 126458870366266) (lf 12819243183) (lf 12819243183)) (node (lf 12544308434414017740820) (lf 7674584199774221926408) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3195179) (lf 855780692129726512) (lf 3195179) (lf 3195179))) (node (node (lf 10403094675) (lf 1116987273641295912) (lf 10403094675) (lf 10403094675)) (node (lf 34638576050203) (lf 9150593983432754987092) (lf 34638576050203) (lf 34638576050203)) (node (lf 1576312652513886238) (lf 7231790286609372577804) (lf 1576312652513886238) (lf 1576312652513886238)) (lf 3440993)) (node (node (lf 15944730714125) (lf 11543199788) (lf 15944730714125) (lf 15944730714125)) (node (lf 14295867589) (lf 1130525562327777302) (lf 14295867589) (lf 14295867589)) (node (lf 1941613) (lf 738671708655091732) (lf 1941613) (lf 1941613)) (lf 15436177448))) (node (node (node (lf 1597575) (lf 1117002667811340360) (lf 1597575) (lf 1597575)) (node (lf 22542605918217) (lf 7527136373262611120182) (lf 22542605918217) (lf 22542605918217)) (node (lf 121510062301381) (lf 138004279394392) (lf 121510062301381) (lf 121510062301381)) (node (lf 3252619) (lf 7305658340891777351716) (lf 3252619) (lf 3252619))) (node (node (lf 112711552868493) (lf 864776894657544220) (lf 112711552868493) (lf 112711552868493)) (node (lf 864788446912544912) (lf 8043735284817523802176) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 135254830104774) (lf 828759097586614280) (lf 135254830104774) (lf 135254830104774)) (node (lf 3424567) (lf 936856486981271620) (lf 3424567) (lf 3424567))) (node (node (lf 5704687637) (lf 112155286781992) (lf 5704687637) (lf 5704687637)) (node (lf 105565935550638) (lf 1130485978969063432) (lf 105565935550638) (lf 105565935550638)) (node (lf 123709958095056) (lf 7231817308207136849932) (lf 123709958095056) (lf 123709958095056)) (lf 3187075)) (node (node (lf 778271) (lf 9150503889449974857772) (lf 778271) (lf 778271)) (node (lf 44535120453701) (lf 1130507971080994852) (lf 44535120453701) (lf 44535120453701)) (node (lf 679987) (lf 7010555462912068419604) (lf 679987) (lf 679987)) (lf 1008900880973791243))) (node (node (node (lf 4630814725) (lf 126458870685792) (lf 4630814725) (lf 4630814725)) (node (lf 783720904639398026) (lf 116560447045686) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966972615) (lf 7010429355525432049672) (lf 14966972615) (lf 14966972615)) (node (lf 3244301) (lf 891802892078989348) (lf 3244301) (lf 3244301))) (node (node (lf 1695889) (lf 7527172387765978988572) (lf 1695889) (lf 1695889)) (node (lf 1387172460461703188) (lf 8265060189303468556360) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1794139) (lf 7231979435594699227144) (lf 1794139) (lf 1794139)) (node (lf 3547567) (lf 882809986475393086) (lf 3547567) (lf 3547567))) (node (node (lf 12282224791) (lf 13422362664) (lf 12282224791) (lf 12282224791)) (node (lf 1153027620231151792) (lf 1130485979237498892) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15906709701) (lf 101164465717260) (lf 15906709701) (lf 15906709701)) (lf 85771235426332)) (node (node (lf 532509) (lf 12214255668) (lf 532509) (lf 532509)) (node (lf 57730333810761) (lf 138001058709546) (lf 57730333810761) (lf 57730333810761)) (node (lf 2023543) (lf 8560199058696801173524) (lf 2023543) (lf 2023543)) (lf 123154362794036))) (node (node (node (lf 581639) (lf 954848888546983964) (lf 581639) (lf 581639)) (node (lf 95119232770189) (lf 1116998268757737530) (lf 95119232770189) (lf 95119232770189)) (node (lf 1008921229187940496) (lf 7305586267904576503816) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3375389) (lf 891803991590617126) (lf 3375389) (lf 3375389))) (node (node (lf 139273) (lf 119857237147676) (lf 139273) (lf 139273)) (node (lf 100617327796375) (lf 8043735291414593568844) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956382669815962) (lf 7674755336560062316552) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178833) (lf 8560226106682844512324) (lf 3178833) (lf 3178833))) (node (node (lf 50031738724379) (lf 1884200) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235342531) (lf 138001058529300) (lf 15235342531) (lf 15235342531)) (node (lf 1108013067185963206) (lf 675621313871790100) (lf 1108013067185963206) (lf 1108013067185963206)) (lf 1008892087766876188)) (node (node (lf 11476967587) (lf 918844280247222324) (lf 11476967587) (lf 11476967587)) (node (lf 1044949476249747652) (lf 1130531061630828592) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 141303956299961) (lf 792716003695263766) (lf 141303956299961) (lf 141303956299961)) (lf 12214919222)))) (node (node (node (node (lf 548875) (lf 954868679756480523) (lf 548875) (lf 548875)) (node (lf 1324080283297005574) (lf 1884212) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 44535388921925) (lf 138001863344196) (lf 44535388921925) (lf 44535388921925)) (node (lf 974943) (lf 891813891624452122) (lf 974943) (lf 974943))) (node (node (lf 614411) (lf 126454306603036) (lf 614411) (lf 614411)) (node (lf 855780697969082534) (lf 16643981370) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 121510330671253) (lf 828753600028393480) (lf 121510330671253) (lf 121510330671253)) (node (lf 3457325) (lf 882802289893998640) (lf 3457325) (lf 3457325))) (node (node (lf 12013723795) (lf 116553870114856) (lf 12013723795) (lf 12013723795)) (node (lf 1414164371814563866) (lf 123159932829786) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14967070927) (lf 666609716570521612) (lf 14967070927) (lf 14967070927)) (lf 3457393)) (node (node (lf 103914386186389) (lf 8265006130714777223212) (lf 103914386186389) (lf 103914386186389)) (node (lf 1630279) (lf 1130496975293464602) (lf 1630279) (lf 1630279)) (node (lf 1941709) (lf 7010510426915794632724) (lf 1941709) (lf 1941709)) (lf 136347495235595))) (node (node (node (lf 1335443) (lf 13690830859) (lf 1335443) (lf 1335443)) (node (lf 57727112241161) (lf 105565330604086) (lf 57727112241161) (lf 57727112241161)) (node (lf 121509793800333) (lf 5682227753418909384712) (lf 121509793800333) (lf 121509793800333)) (node (lf 3350935) (lf 7674611236765148987428) (lf 3350935) (lf 3350935))) (node (node (lf 112711552966797) (lf 981870486714007580) (lf 112711552966797) (lf 112711552966797)) (node (lf 105564995960976) (lf 9150539929242110165056) (lf 105564995960976) (lf 105564995960976)) (node (lf 135254830006422) (lf 7674638242969750470664) (lf 135254830006422) (lf 135254830006422)) (node (lf 3440955) (lf 936857586492899398) (lf 3440955) (lf 3440955))) (node (node (lf 117108525670533) (lf 475176) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015575691422) (lf 1130496974085505032) (lf 105015575691422) (lf 105015575691422)) (node (lf 140752589652176) (lf 693631314334793740) (lf 140752589652176) (lf 140752589652176)) (lf 3416479)) (node (node (lf 4228112407) (lf 116559775957036) (lf 4228112407) (lf 4228112407)) (node (lf 48933703852103) (lf 1130525563267301412) (lf 48933703852103) (lf 48933703852103)) (node (lf 2023635) (lf 936849887495585812) (lf 2023635) (lf 2023635)) (lf 11543863340))) (node (node (node (lf 13221568645) (lf 1117015862219309152) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 119858981978166) (lf 1417261) (lf 1417261)) (node (lf 6510223437) (lf 7674512142180183867400) (lf 6510223437) (lf 6510223437)) (node (lf 3211535) (lf 828759099599880230) (lf 3211535) (lf 3211535))) (node (node (lf 1302663) (lf 1035937875927564316) (lf 1302663) (lf 1302663)) (node (lf 34638307581975) (lf 8265096218100487585864) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154224275530) (lf 8560145008904202862600) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260743) (lf 8191291221909447508030) (lf 3260743) (lf 3260743))) (node (node (lf 5972877333) (lf 126457528025128) (lf 5972877333) (lf 5972877333)) (node (lf 4765294659) (lf 1130496974353940492) (lf 4765294659) (lf 4765294659)) (node (lf 129757943185604) (lf 7674728317161321299980) (lf 129757943185604) (lf 129757943185604)) (lf 85771235524636)) (node (node (lf 532497) (lf 116553870164020) (lf 532497) (lf 532497)) (node (lf 99135754527527676485877828) (lf 1130514568553513002) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16712130791) (lf 828747003898052630) (lf 16712130791) (lf 16712130791)) (lf 425995))) (node (node (node (lf 1630343) (lf 774704901304713244) (lf 1630343) (lf 1630343)) (node (lf 103915728511117) (lf 954875276826345530) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698586323) (lf 6493947543058389352456) (lf 14698586323) (lf 14698586323)) (node (lf 3277089) (lf 792726998811541546) (lf 3277089) (lf 3277089))) (node (node (lf 663569) (lf 9150593952646429409308) (lf 663569) (lf 663569)) (node (lf 9076653869361651925158) (lf 8265123241897275113548) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832853149) (lf 8560226073697495678984) (lf 14832853149) (lf 14832853149)) (node (lf 3424597) (lf 936857580050448454) (lf 3424597) (lf 3424597))) (node (node (lf 85232590957989897477251082) (lf 981879282806980652) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1613893) (lf 1130488178931875862) (lf 1613893) (lf 1613893)) (node (lf 1108013067185733798) (lf 6272586620770541846548) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 1116978478555529244)) (node (node (lf 12013854883) (lf 13422362676) (lf 12013854883) (lf 12013854883)) (node (lf 1044949476249731208) (lf 114361558278224) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 140754200477880) (lf 8560145016600784257046) (lf 140754200477880) (lf 140754200477880)) (lf 109960223064122)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126456723234880) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 918834384642457654) (lf 127005875298467) (lf 127005875298467)) (node (lf 59928551710733) (lf 138001997561926) (lf 59928551710733) (lf 59928551710733)) (node (lf 17249018081) (lf 7674728324857902694426) (lf 17249018081) (lf 17249018081))) (node (node (lf 1663115) (lf 7084369465202851627036) (lf 1663115) (lf 1663115)) (node (lf 4362477613) (lf 8265042170506912530496) (lf 4362477613) (lf 4362477613)) (node (lf 990909030104334484) (lf 747672310840082440) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3375413) (lf 936845485422542896) (lf 3375413) (lf 3375413))) (node (node (lf 7748434236364146507923) (lf 900819985864507432) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12684992669) (lf 136354475212896) (lf 12684992669) (lf 12684992669)) (node (lf 53332690018385) (lf 6272568601973985820684) (lf 53332690018385) (lf 53332690018385)) (lf 3252619)) (node (node (lf 990895282651873428) (lf 7527172396562072010796) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 179225160597510) (lf 1130514567479771162) (lf 179225160597510) (lf 179225160597510)) (node (lf 860241) (lf 7674593213570546450452) (lf 860241) (lf 860241)) (lf 819749699509993516))) (node (node (node (lf 872488965) (lf 1008922873824018516) (lf 872488965) (lf 872488965)) (node (lf 57727649128457) (lf 1035937877672394806) (lf 57727649128457) (lf 57727649128457)) (node (lf 8707854109071898132620) (lf 6493884492663606050824) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 3514795) (lf 7305703376888051138596) (lf 3514795) (lf 3514795))) (node (node (lf 7527046286980976582794) (lf 7379562406379015110684) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3959857203) (lf 9150566950839874437184) (lf 3959857203) (lf 3959857203)) (node (lf 6510288981) (lf 855785093397463048) (lf 6510288981) (lf 6510288981)) (node (lf 3244351) (lf 936859785516154954) (lf 3244351) (lf 3244351))) (node (node (lf 116558232961156) (lf 126456722620456) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115691421881) (lf 1130511267736879112) (lf 106115691421881) (lf 106115691421881)) (node (lf 1859747) (lf 8560027917512914272268) (lf 1859747) (lf 1859747)) (lf 3539325)) (node (node (lf 12819095707) (lf 9150566939844758159404) (lf 12819095707) (lf 12819095707)) (node (lf 48933166964745) (lf 1130507971215212582) (lf 48933166964745) (lf 48933166964745)) (node (lf 2056371) (lf 855765298966937620) (lf 2056371) (lf 2056371)) (lf 9060171828))) (node (node (node (lf 11074183301) (lf 136354878021752) (lf 11074183301) (lf 11074183301)) (node (lf 59926403964965) (lf 136351656640566) (lf 59926403964965) (lf 59926403964965)) (node (lf 123709085556937) (lf 5682272789415183171592) (lf 123709085556937) (lf 123709085556937)) (node (lf 3326223) (lf 8191147093527231856678) (lf 3326223) (lf 3326223))) (node (node (lf 1695903) (lf 9150503880653881835548) (lf 1695903) (lf 1695903)) (node (lf 105015777091763) (lf 8265123239698251857992) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610379350219) (lf 882780299661443080) (lf 122610379350219) (lf 122610379350219)) (node (lf 3457353) (lf 7674737355146901635140) (lf 3457353) (lf 3457353))) (node (node (lf 172041) (lf 126458064961576) (lf 172041) (lf 172041)) (node (lf 5570650179) (lf 1130512367516958732) (lf 5570650179) (lf 5570650179)) (node (lf 129757942939812) (lf 5682272796012252938260) (lf 129757942939812) (lf 129757942939812)) (lf 85771235573788)) (node (node (lf 1335331) (lf 900825483422728244) (lf 1335331) (lf 1335331)) (node (lf 110514274869385) (lf 101166881873968) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781943) (lf 738672808166719510) (lf 16577781943) (lf 16577781943)) (lf 100064886734902))) (node (node (node (lf 4899282953) (lf 8043555121041219354652) (lf 4899282953) (lf 4899282953)) (node (lf 6936768500368374268044) (lf 1008922871206674490) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728707) (lf 7674539163777948139528) (lf 1728707) (lf 1728707)) (node (lf 3162407) (lf 882798991359115306) (lf 3162407) (lf 3162407))) (node (node (lf 14026940557) (lf 819749693805658152) (lf 14026940557) (lf 14026940557)) (node (lf 9076653868811560468630) (lf 123158993305676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832804045) (lf 5534689831825006821388) (lf 14832804045) (lf 14832804045)) (node (lf 3359067) (lf 1044943972181147718) (lf 3359067) (lf 3359067))) (node (node (lf 711654513434574986) (lf 7084369473998944649260) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 117111747289283) (lf 1130500273559961622) (lf 117111747289283) (lf 117111747289283)) (node (lf 8121032745) (lf 7305604288900155785236) (lf 8121032745) (lf 8121032745)) (lf 9060122664)) (node (node (lf 8338730055520019054755) (lf 13690830900) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1486229663507824650) (lf 138004280049768) (lf 1486229663507824650) (lf 1486229663507824650)) (node (lf 25502318700) (lf 891795195497594902) (lf 25502318700) (lf 25502318700)) (lf 119852807700491)))) (node (node (node (node (lf 1335429) (lf 954873081225707592) (lf 1335429) (lf 1335429)) (node (lf 1035927981061849222) (lf 126456051482678) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12249124497688531337228) (lf 1130525565817438282) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 3187075) (lf 8560226083593100328986) (lf 3187075) (lf 3187075))) (node (node (lf 81000833945388945089052676) (lf 8264961085922410414108) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4362477585) (lf 7822338327135587500096) (lf 4362477585) (lf 4362477585)) (node (lf 14161600663) (lf 828755799051681800) (lf 14161600663) (lf 14161600663)) (node (lf 3506485) (lf 891817192172601406) (lf 3506485) (lf 3506485))) (node (node (lf 46731190509587) (lf 126456051449896) (lf 46731190509587) (lf 46731190509587)) (node (lf 4362592311) (lf 138001460928574) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401457315920) (lf 6125012663782550487052) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3449251)) (node (node (lf 1302559) (lf 109962706092076) (lf 1302559) (lf 1302559)) (node (lf 15503777987) (lf 1130494776941264932) (lf 15503777987) (lf 15503777987)) (node (lf 7047094321) (lf 6494019607249497178132) (lf 7047094321) (lf 7047094321)) (lf 954857684640038923))) (node (node (node (lf 2483134469) (lf 1008926169741606919) (lf 2483134469) (lf 2483134469)) (node (lf 1342096881098178570) (lf 8265060179407863906358) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 14027448519) (lf 6051198663690790535176) (lf 14027448519) (lf 14027448519)) (node (lf 3227913) (lf 101166076330020) (lf 3227913) (lf 3227913))) (node (node (lf 1187979) (lf 8265006121918684200988) (lf 1187979) (lf 1187979)) (node (lf 12282388643) (lf 15436611648) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769417) (lf 936849886690279432) (lf 66526963769417) (lf 66526963769417)) (node (lf 3408193) (lf 122058139484248) (lf 3408193) (lf 3408193))) (node (node (lf 3691241495) (lf 954873077803057192) (lf 3691241495) (lf 3691241495)) (node (lf 106115557171377) (lf 137997836812296) (lf 106115557171377) (lf 106115557171377)) (node (lf 15638225093) (lf 828759097855049740) (lf 15638225093) (lf 15638225093)) (lf 3441023)) (node (node (lf 14966841503) (lf 136350985551916) (lf 14966841503) (lf 14966841503)) (node (lf 44535120437257) (lf 1130517866820010022) (lf 44535120437257) (lf 44535120437257)) (node (lf 1126035161941164210) (lf 882786896731209748) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 112159246352436))) (node (node (node (lf 1105927) (lf 819740897712603164) (lf 1105927) (lf 1105927)) (node (lf 11068532859376786292748) (lf 981890277923356730) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8265082710607389065360) (lf 6493929528659879837704) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3293463) (lf 1044936279760633894) (lf 3293463) (lf 3293463))) (node (node (lf 1140957193) (lf 116558702215196) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091735) (lf 123158724870216) (lf 105015777091735) (lf 105015777091735)) (node (lf 9224371956933029675210) (lf 7674737322161552801800) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260747) (lf 7674755369545411149892) (lf 3260747) (lf 3260747))) (node (node (lf 1269787) (lf 1117012562409111592) (lf 1269787) (lf 1269787)) (node (lf 14161584323) (lf 1130485979774369812) (lf 14161584323) (lf 14161584323)) (node (lf 135805324288167) (lf 6493929535256949604372) (lf 135805324288167) (lf 135805324288167)) (lf 954848892238331932)) (node (node (lf 2886000675) (lf 1008911876090232884) (lf 2886000675) (lf 2886000675)) (node (lf 128107132035269) (lf 1130512369932877872) (lf 128107132035269) (lf 128107132035269)) (node (lf 1693419988264583272) (lf 765694405930991638) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 1008906381149601846))) (node (node (node (lf 900799099506311300) (lf 819740897712701468) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707709974640019669132) (lf 1008926169741606970) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1744981) (lf 6272631650169745866760) (lf 1744981) (lf 1744981)) (node (lf 3309863) (lf 936849889374634032) (lf 3309863) (lf 3309863))) (node (node (lf 1204243) (lf 981879282806915112) (lf 1204243) (lf 1204243)) (node (lf 136352328261814) (lf 1035947775290458196) (lf 136352328261814) (lf 136352328261814)) (node (lf 1826911) (lf 6272559594774731063308) (lf 1826911) (lf 1826911)) (node (lf 3539291) (lf 1044949469739286608) (lf 3539291) (lf 3539291))) (node (node (lf 981871590588432522) (lf 100067101294636) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13758963909) (lf 1130512368188047382) (lf 13758963909) (lf 13758963909)) (node (lf 15638257865) (lf 6125057704176870785044) (lf 15638257865) (lf 15638257865)) (lf 109960223064104)) (node (node (lf 29139809902597) (lf 14227767348) (lf 29139809902597) (lf 29139809902597)) (node (lf 120410416455883) (lf 1130514569895690302) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056381) (lf 999881586957287446) (lf 2056381) (lf 2056381)) (lf 1105978))))))
set_option maxRecDepth 524288 in
private def p31253 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe5280ac1d70499404e0ef820ea023403c5ef4fc9812217d47e4500f86aa0e5a806cf95051600bc126500786aa132c1fd4fb781263eda802cf5b18311e8e07f81031fa62e3a004c0090f460a3403685ff0bf20d2c193832b05d2030c5bc9005029601ec0258b669e6b013479a4ff78b362fc2349c09d0542191439486929f4b012c03d47a39fd63ef4146806d0bfe17f42fa82dd065e086c06480d7033e06fc0db803303ae07940cc840b0f463e945c88b5117462f145f28be1030a132c12a88769f4b018c7d28ffb04a2094c5a54fa58bfe17f40cc85f5169e2e845c78bcf17aa096c0c284cb10ed1e8e0dd80c91f7a3fdc5ba4009851a01b400481e50f46002414686311f4a06ec803500b8e2e196a803d00700a6082a804c7170ca1401e5bc900582a22cca7d2c28d0bfe17e47d25003817a1944313865b028140062cd8b3c8d2b18b434a4b998b362e627ffc00707253ff6045808d171d3fe607880e916793f7e0f280530411002614685ff0bf20024195832f05ba0d2a5b1cb9103522dda004c0c3037600240368b71029605445b18b2b00a201ea004c1bb018600245bb815116620124105c06d00f5002614680911fea002410581db0376067c03682510f462de40318ffa97b30a3403687a385ba086a105c28d00da086c16e8bc6801317fc2fd828d01223fd413c85f5003e00bc0198fd304162f6406180d7033e06fc05a80b1081610340c0800903761e8a004c02f1fa6075c0468ff900c600247fe8b9117ca2f8408184cb07f23f7c0b64ffd84a23fee046823f0d0e188c32780ed017900265d18b8b175e2eac08180ed00112f66146806d065e0b74318807b174a2f641188b329ff317fc2fd828d1fea09e47fb832f05ba0ba45bc4ff7805e3f4c01985f501ae06fc0dd840b16ee2dc45b78b81170e094426589b48f473fdc5ba420b8416085c4b346318bfe17e40618fa4841700bc7e98033003e17fc2fd828d01223fd413c820b0bea0c641938fad065e0cc405a80b101ae067c0df81bb081a0604205863116ee2dd45c38b7116de2e0404680ed099609443d18fb48c6317fc2fd827900c63fdc7fc863112413fe60468be1175609440768fb48c6317d4482892f12ba0af42e682d10d4a18c4356830d09962ebc1288be49fef2f145c78bd5179e03b404581030013132c0044ff583da09327f9c33b05ba0c9a7e7c065017a3ed432883310c4e0c9c33d82cd041919de7e786769fe30a341794fef8e4e19da7f6c7290cc13fae2ff85fb1fd309f4140809505163f927f3c2811fcb079c1264fe380ce06b47f0c0bd0ca2189c36683908dbf1984314c7290c9d00260b686610cca188c314864f0dbe02f400483f49fbf199438686de9f4f17fc2fc8fa69fbb17d47edc09302f53f662ff85f9064e0cbc143834a9f6316dc2d5806b00da0bcc7d84fd780a63f56079807a9fa706dc7ca4fd1820a05227e7c7270c793f3620683f49f7b02547de4fcb830a1d2a7e4c423080d3d0604b8f409f8f18b433f4fc59eb612c27e1c04900f53f0616f81489f7f19fc05e862d0ca93ede2fa8fb69f7b0a2c1244fbb81263eda7dcc1df04193ede086817e9f6b0a8405e86910e4e19327d9c05101613ec606780d1065d3ebe7d1807a9f5b030c062832e9f570a347d4c1e504351c3e03480808c6b18d43874fa7818a03e47d2c34b06553e8e2fd85b3009a013c2aa4fa1804200cc1044f9f809e3c7a7cec7390c763e6e39585f69f3317f42da8f97870212427cac5f51f27024c0bf4f918b6a16ac1d1844709550ca62da85ab09590c9e19480d5064d3e3e06b832a8e0f12fc22885750e0d3e361be86a989ee124231cc6390d513dde7bb86aa9f1707bc0f885be9f1316042f54637890a1bcc2f086370e453e1e052843a9f0b172430a4f838e361a6639786988c671c7431986c106693e062e9861905f217ba7bfcf4500693df62e686148d471cec3514f7b8a3e1bb439787049ef31ce47bbc73b0d2d3d1e163869b8bee3d1c34d4f758b821782377c71f0ddd1bde39d86f69ee718cc35382d29ee31c7c34d4f6f862a18327b6c289048d3dae27b858f070e10c2383c5dd08cf147c38e871f0e0d117622e80c708cd3da62a78f678c0e12427b2c5cd063e0b427b1c01d00620e327b0c0691ebf03e403d4f5d821204c27adc09708860d8c2054f59820a04c27a8cf5119d60ec46704f519ea233bc1da8cde9eaf030c06385129eab17442f84f53862618327a8c3c7075e33927a7c06f0baa0e8a32ec70d0cb93d3603784431e970e8c2aec5590aba16fa7a4c0cd01a600d27a3c71f0e613d160f481eb0b7d12a62ea84a900de110c1d14f43812e2d047a0c44508153cfe2e885ea9e7b16b42dc84aa9e77173c2f84f3980d201ea79bc4f308753cd603483e500fd3cce2c9860c9e6311042324f2f80d203e403f4f2d80d20f8c03f4f2b8b5612aa257c4af0b5e12a2794c5230a421832793cb3b09962d02792c4ab095217547914f1d812e0d7478e4f23887e01bc1e9835b07453c86034843f07b60e8a78fc06901f60f8403e4f1d884210f42014f1b8bee0cd4396872f0d7d3c662e584c30bc13c5e27d83170c193c5639d872a9e2713cc3064f118e761ce2787c5c10b961782786c47108e600d2785c58b052e1682784c2bd06360c2a783c1ed0512088a2eec5c10bb93c16226845115f1) (ReplayFast.packedGroup 6 0x274c2fe85b50232049c2498a7a808b01143958b95027a04fc0a58b68827f16d4040c1071f2a06e479540459fb2020451089d3064e178440187ff008a04fc2ff85fd16c2065c09188b2808b17fc2fd906717261aac5c886bd171607f41128045171a09e41468ff48d7b419c3558b911f5a3eac02b8b8d045601ec59446ab86760c9a040d083010207e405d89c681031aac35e90830e7602040db832f051628bc19d85e10bfe17ec13c89c712fe171415b81fd207d0206517833b0bc22d9c1468081010d2d9e2d585b520d20cbc0df84aa8e771aac5b390848d57420c4e38b1f0e560adc18686ab0e761a5c163814f180d413e2e485de9fb33f640db8b9281032e441158b29209e0202845c0930bea05fc0bd85ff0bfa00bc00e8107041209b40ce4087810e2eca37cc72f0df142262d585b50955421e2be8550a107420c84386a4a1070af42e682d3027a420c7be873d210f1cbc3568ff6a0f70f64230413f9f6e0cec7e98fad003a01ec83d813f02a20204598507ba10e055c593505f96c2052c0ab8b6f1652013482f46bd8bc241ec15e86bca10716ac2da84ff095541ee2f089c7056e1af618686ab0e761af4830c29b06693e6626885a30c291c7638f871c9e4f09e448247898caa02f2395cb951f6e2dea2f0c92f0bfe17e43958319063a0c8449c8921068e0d1417c8969122617042e482b71e4e1e2416386a10d8e1c942f084bd098a25647cc89468f131e242ff85fd0b6a0464093812302ae25644368497032e067402a8fb701ea01ec5934f2785f225a42e0891320f63e0c841472b9e4e1cac3c4878b0bfe17f42fa9085210e04640ab908905be2dbc59381b71fa605ec00e9060a11324bc49082bd0b9a0b4c352872f0d5a0c32843d08703763edc16f8149020a2d82843cb6f20ce2d7a842cb791f6e2e4a376c72f0dd92d9e0a58b9320ce2d9a841c5c502960b1a793c92f1e4e1aac39d8697122642060a5907f8b8a0adc163472b972a3edc5bd872b0f1205440a58b3516d241f607c8fa4a0f70be44b485c902a61782395cbdb0e563c9e793892e8e571aac39d872b163e16542fb5075849a2f22839c33120ea41ca83cc987063a264a83bca6520eb0c8418e8a2ea0e70c7c5105071856e0b12836c09320d941be0db832ea0db092c124802f01aa3e527dbc1b51f6d41ae04985f5020e06340be4ff7857a0c841864f27861a0adc48947398e761ce47c24bf7920a0a440048045176a0894115822d174a2ccc5fb8f271f4f030c7d34f279e6a3fda3d1cf27165114160b48505173906c60318bd50f4606c40a0404585220114043506983760b7c1975067820e3f4a832c1e504113ece06180c91f652d268328b4503062d22832c189030a2d8205dc5c50175418e0a58b249f8301ac0dd8fc0808b3f3c022904f033e3e54083801d012617d40bd80690bfe17f4830cfd50339413e034819f20c200747e0904ea0c301a4830505f80d2417a830d04f20bf0b7c7d6807a81770adc81f40459f9e02ec0cf80651f7a17d44da8905130e08ac116904102d214145978b431652077c7ca823f006203fc08386891e862c9438b854b1676189459b8351008a005a827c1a303422dba7e7c29101013c5632980bc984b08fc5d0c0bd0c521a1a311cba11e2a2d3a040c5ab0c46021c3b480810b6a12b2040c0691f4601ec04080fb07ba3092311c0870ed2413c07680651f9e2cbc04680bd0c4e193c3118687052a077c82ec08d047d414e0ef808d049e08fa7e7c09505160924126824f1fd6099c01781d720823f4c7e7808b1651413e076822b20a60254145824d005e3f4c827808b20ab05445b75053a0aa414a82dc151170141660a88b7ea0af17d45e78f5b179941560469050a0a708ac076862720a305445ba462780ca02f432886270cf6404a827c09505160924126824f03ae3f3a826c5f5080e40e42068037013d412e0ef8212a093019410850478e2e19ea822c10320054106112822b16552e8612d825317411da60dd82df1f5a1da231fc7170c7d1da63b48fb700d6052400e810500f62d845b2c15716511da67db806b0bfe17f42fa8149003a041403d81970ed22c94115892f12ba059c436476982ae056459f461f8bea2cec7ad8b38810f00248208087208a01ac0dd82df064e0cbc19880cb01b205247db8b8d034217fc2fe85f5006204142058b65032e2ef40c1876911ce02f4265864d1786187c289866b0a2a0752806c59b177d021e043808b011a2e345d881b72019410606e80e9165a01a482050458012410e5b981531781400e0319002a08303a40718b2d1f862d32078c0f1017940fe1628f77061940f639d86aa984b166c2cc8c249ff303a40718ff91f922c8a81dc0d7065d40e62fa80971eb6101c5ab842318293c561288b4a8c8b1ca432247138b5217dc78a8712a06f3e7430a50358b823e747c2463b8c761ce430a5033982a128c611503196ae128c5ae502f80a602c2816c08d00ca077c809823f0cf240ae3948686a013402433d502980ca404a813c1a1030a02f404f90258c9a1c9c321407d80d601f4811c5ff0bfa0124025819a9f9310f47e4462f8da602f43178656a043189c80fc651017940762cd8bd09fff02f432686510c3e189c31e86cd1ffe01e280dc7170d99406633f87030da1405e0328067177518b62cd8bbf182a404c33f862d0da2)) (q (ReplayFast.packedGroup 6 0x6ec85550b583c607842c68712a1670c1c857c015048542b62f0861317ca06f4855c15116ed3ffe0308ffea15318bc1ca50a5860e299284dc61317a93c9e8228b74972b01cc83e8bc91fb23ff40ed823e8bc301cc83e85ff0bf217ec004834721361784199829b17d22e540f28f26972b01cc06a80cf04360b8c84a45e180e600242fc85ff068e426c5ca90771fb201cc83e8ffd033e018405e86530e1a1ae4166832301020c1c5e382e30bc12e567ec807320fa3ff40cf8061172a3ed284dc295052e24e25cac231172a42560a88b7aa02730240de8b7aa00b193405e4fa99f922ffa5cec333060e26025cacba717d20b8c7d44b8d860e146c5304b6f8072080a039c0e7215206ec5b78fd900e62f0c6048b9d171a2f541838b949747401460f4b95971a2f540ef8fd9173a022c8554b8d9fb22e74045819f01aa0324030824d03ae079c5d78b55844e1c52039c0e7215206ec5aa8073171a426c06a9013172a08ac1138ba2a02706ec3099074972b067c030808b0e292e3685481bb1fb2184c5ca407396aa3f640cf808d00e62e345c881df045642925aaca4f01ce067c030808b017a01cc32687270c8642a40dd8613011603540648bc904924234127909516a501ce073819f00c2022c05e86510e2e19ec366864f0e521b6c343864d0e4e190c85481bb01ae03242fa90ad1eb6101c205840d069a42bc1ae84491f922d540398b57030a41325aac08b17722d3401d8185013d01ce045806120260e4c03983ad204e2d52858c3b3072542be85480c90bea035c0dd819f00c2022c05e864f0e521a1c36d90ad080e10347ad864d0e4e1b9c3098c0317fa146c1d98452a15b022c2fa8613176e41d458f8bff0996429e541823f07f20fec184860f214d42a65b79088a14f16341ab83590e252dbe0a881bd16e6429c1158b771fb22dbc0df8b7b044e2dc482f8b75060e42a404580e72157067c0308ba19742090a853c151037a2dcc8548061214e083a854c0d50192075c0ef824d16e9429e0de815101ce3f645b7808b033e01847df50a580c203a438ac0bd0ca21c5c33d820e8b531cbc38a85a8a147079c140462b813a18ac33f50a1863a245284fc1df060e4276127823c94370c7c50d4a2b8bea28ac1908a5ea137184c5db509980ae04c284bc307064541d606a80c903ae077c83a5095806e061404e4fc58bea16ac2da808d011e3f145e74fa981aa033c7d45093875a0e4a804c331055d3f660a88fd8842340241084a1b8bea0c7450d500b818603541574fd99f6e06dc7ec8b7a9fcb0a1c8374663a016198a314c017017a18a4310468d8e061a325f9c15d17e52e8e5d18bc5012a3f9282fc1e720bd42460f3827c8da704147e046bb8d761b4a847c33b055d423604882650491409681280bca10b014c13381e704111b7e05e86df02d5420e5e2830717b541f604a81faa0bf0254131824a97b307945ec505580ae4192827c1b7050e0caa81fc08d047940be2e0904e9feb3e54083819c97370c7419a4b99850609325c9c5a50c292e2e3948b658c9e02f25b0c73d0d5b1cbc356468b8e1a1a2a527c08100e23edc5b347ff81860aba2f0c07116cd020602285e10ffe2e440408b2904562e4c5c682e320a902063ff8b9101022d84034804b00f603ec5cc47ff81022d843f287e980d241f23f2cb2902ba2e6a395c68d0c571c0c32541ff8b921404383417b812203d4136902e810302045c5817b023207fc59480690c5601347ea807b1692031406188c311660cac18e8b9483ff056c5cd4081808a17840ff8b9301022ca41138b8d05c605345b74081823217f42da862b09260202315c0690bfe17f40cd90231fa907fe0bd804513a6278c5c9831d172a0b7c315417b82ae2ca45c980450bc205ec5c581ff172208945c682e30c572dbc0a78b9a83ff01a40ff417b82ae2ca45c9811920be05ea0ffcfa31ebd07ee0f68289049905ee2ff85f902f63d841a3417b823217fc2fe85b500b6014c24b819b027f02044ff812511210206091812711bd01160228081064217e42ff804520e641dc18c834702f604fc2fe819711462d2407a8b6101021ffc5b2417b8bf217fc022907320ee0c641a3813f010217842fe85f5012607ec0ff81b902f6067407a862b0ffe0544592462b8bc20114040813f029607ea0ffc5e1008a020409f81fb0c26052c5b641fb86423edc0fd872b0bf217fc83990770632422c1a341fb8bea293c3f487e51f6e024c2fc85ff20e641dc18c83470bfa2dc44e381fb03fe07f44bf8fd902f63e540ce80af006203fc1328a4108122dd45c0823f07e61a3400b87030c553f667db872a9f5f0a1410d4fab8bbe2e162fb871b0e5e1cb234ec69d0d0b1c4434247ff8ffe3eba35ec01d009206740be413f8d7a3edc09f4b6796ce054c0ae8b2696cf2e140a88b3e8fff0c843f346bd808a41cc83b83190bfe17e435e8b6f0ffe2ca4034804b00f603e41a347ff82aa2e6a39dc0c3019e3e9235ec04500d62d9a040c0450ffe020435e8b6f0e762d9e0828149037a184c5ce473b8d7a2d845b3873b14f52d9e2ff85fd032e2d9a795ca7b16cf0494459473b8bfa16d424946bd9f6e020402286bd020e3e54395c1b90c262e1a35ec5fd0b6a124c53d8fb701022d7c09389d28c6f170423584bd0c6d020604081531735020609e85b501021af40a98b6a8d7b) (ReplayFast.packedGroup 6 0x75c38a43f3812a193c39486210c9a1c9c32181b101160184141908d049209345ae824f03ae00dc1c9d0d1013a0fcc191c165002d06c607381b121960e4c3098097035a022c03085f5017a193439386430cb600245ed859b18062d6c19146b984a61ae232dc08b035a432c1c9861300c202f432887170d9a193439386e700e60a147ec865b18063fcc5f84b5b84a610f435cc6b921a10e4e86583930c26408407480df01d60c8c1438b5aa043432c0d883930c26025c2fa80d908160d741a68f5b035a022c03080bd0ca21c5c3669021050e430c869502180c2401c8498bf88727039c0d886130bea432c7ad8097035a022c03080bd0ca21c5c33d90cd21a642f48108f1d087a102c1a68392a17b022c0d68061176b02f432887170d9a42f2043c0871769434e5dd90d317bd433604581ad0362184c03080bd0ca21c5c33d86cd0c9a1c9c37390cb00e63f64810865b8bea3d6c039865b21832ff4195833b17d52ee60398bb717720caa85ac2cd065d3f6604b85f51fb140860398061177e300c0ef832f059a084a7ecc43d01fa42d4205465b80c20ecc04b85f50a020e44229834d081a10220d8c5f521963d6c03985ab0b6a184c0d8907d17920a3419782e9096106c630990cb012e06b404585f50362196c06c828b0506102c8038bb717b60d74074822b21822fe232dc1b1219608f432d4bb986762ed232dc5f5012e09340198409081a102c21e81e70492093c2d58f5b0b6615c40d6808b00c202f432687270c86434486680af0c7f2a340b388f08363184c86581ad011601845e4863f047a40840d8463f8c262f245be90cb012e17d406c828708160d341ae8fd90c7d06c632d8073065e0b340d88b7520d22f1a5adcbb91f922f8a11ec09700e6037407480df01d608f4126802501b610f45f1908d16b5434601b80a0a19b2d6c5a68b5716960ecc1138ffea197132c0d6808b219643345e7861317fe0a3414380e721a9433686584cb0516184c5ff50cb899606b4045807300c243345e7861317fe0cbc07380bd0ca21c5c33d90d12195435e06382aea19b132c0d6808b219a03a406f8be1211a2d6286acbbd17c2434e1158626a1a30ba40a88b6ca19f166c5f050cb80e62ef43098bff065e0cac16690caa19b018404a81fb049a2ef40eb81e716aa2eaa865c0611f7208ac5f6833b17c1432603090b186aa42c2863c0612161431619d8bf49f5301840fd824d1786079c7d48baea18701848108392977303a406f8b5087270184366867b07260eb45dc8bdd1797077c115820e8c7f132c0d6808b00c208f45e2905717622f2c06f803704560eb431f80bca1830eb47ff4fe3812a09340128fe2973b094c5ce4fe38bfe17ec04a8249049a036c0f38fe2a17b01841d98394a173004c1c850b5804e036a856c25117ed3f8e07b82809fb3022c07583b31fc53ea605e8227007218fe328863f00f12e565ae8fc918450c8e6048c0316a6132c7d4423d97aa2d3c5e884cb1f922f3a039c0e700e6293a0b7c30702e101ce1918fd900e641f47fe819f00c208f40df81bd172a42f40b78b69971619820b7c16d02de040c1838b7a8bc33fcc5e3423d80e6178411e83231fb241f47fe819f00c202f45b48ff303762de25b4c64f0e521b6c3308ffd033e17d45b4816f02da004c7d9830717fa3d6c1fd8bfe96d3030c06485f503023ecc84e8bfd1eb6060c0c28bff16d22d4c02883f9081a02ca84ec5f520270c1c5414fb3a1362f2232bc65701792e1e3098c1e96430c1c26584cd2166090412183f71642184485a4b6d970e132c5c04b5f8c263062191c32316da3f64039907d1ffa067c03080bd0c9e1ca43308687217a3ecc5b690bd037e13fc18390128c4b1c5c312432396da3f64039907d1ffa067c03080bd0c9e1ca43438167030206f42f08fd900e641f47fe8183030a05445af8b4702f60c8a5b6cb6d213a05445c3509d96da17d4265909d1eb6416a84ec23d20b12db6039823d20fa2df47ec8ffd033e01840dd9007060e02f45b6864f0e5219843438fb382d600441214b6d830201cc83e823d16fa06ec80383071fb23ff40cf8061017a193c3948687213a060c0c28b6d16ba3ecc1278240a13b184c803c5f517fa30247ad84cb17fd2df682b84cb17a908f65278b951fb201cc83e8ffd033e01845be80bd200e08f42f08fd900e641f47fe819f0c9e1ca4330816d020642b45bd4b7d9fb201cc83e8ffd033e018405e823d16fa13fc0df901382a2404a5bec151200e035c06485f5170e132c5c0840b21720d745be5007847a3f64039907d1ffa067c030813d0376404c05e864f0e521b6c84e900717fd42767ec807320fa3ff40cf8061047a02f406b80c90bea402620590b906ba2fe25cacb95037617840398ff316f305445bc4b95830208f42f08fd900e641f47fe819f00c2060c0c280bd16d22d4c327817b1f661ca45d3824f0d0e2e5235cc40d080d0c8e5ba8b4716e23ecc0ed909c847b01cc83e823d217a426a11eca4f1fb201cc83e8ffd033e018405e864f0e521a1c1838323047a093c8604323949e0c1c7ec807320fa3ff40cf8061017a194c38686b90bc2030c06a80cf03ae086c1669009064543062f090bf8186035415550bd80e641f40de9050a17716ac2da84b0a173194438b86cd069a018484950b79fe62fd2856cff316f117862f090ad17b6))) (q (q (ReplayFast.packedGroup 6 0x57460b4bb9801205925bfcbb90a25059604f81b102ca0e4e5fe84a32129027e0b2809f16fe00240ae8c06813f0e3c2fa81b100e6027c2898165011601842d585b516fe2c8414281a1017a0e4c5e98bfe97db0ba4197439386aa01841c94bd3865e0ba42564bb98bfa17e42974b7f813e022c030834d0d9a1c5c32880bd02d207ea1a6c06116fe0d341aa865b0c220e5232dc5f50817025c20542418e2e1b341ca409f8362111c04f8b1d048218b62cd8bde848301cc06c81650362111c860809f82ca06c422384410b6616ac04f8c0304822f8c0048bbf0ae208ac4b3424180e603640b281b10882027c601832b06762fc204fc1650482027c004859b17b5027e0d884410482027c1d98445088e022c03085b30b5615c4316865b178202f2316c06117c22ef4115862c8cb7194438b86cd219109060b281b1088a196c1208bff1fe62fb2120cbb9013e031c06c808b21921b2c1558729049e1a1c1204bb98cb606c422280d902ca01cc5dc8bff065e0ba482d4bb9811601840b480bd0ca21c5c36690b08cb7196c0d885ab088e16cc33f465b82ca06c404f844501b2022c039806102d202f432887170d9a19ec5dc81df2192084c85a8bfe813f059404f865b20fa00245e4465b8362027c22284470b6616ac2b8865b178305a4546465b8cb6433a2f0d01d1789027e0b2809f20fa17845e4409f8362111c2d985ab0ae2027c54643238bfa17ec04c8413086e29ca04fc16501b2022c039816902ce2f0404f83230a0a2f24195833b178d0c8e0d8844506462d3a5e0c1b1088a0c8c5e7409f806e0d54209809f0c8e1c5c36690c682cb039c0b24baf859e288258ec441088e3052266c06d050a036a0f0c6610d0e1b6c0f041fb871e1c0a0b2c5f5036201cc26684450a26145404b840b06ba0d34203840d1eb607ec0d5808b00c202f432686510e4e1c5c32186e70d9a2c74606803b02ca2d2c5908bdf172a40e412980a0972b0efc2294b21812e17d4205835d004e101c2fd82851fb2036c07a8f3682cb133404b85f503621114205835d1eb601cc2898407081a0d340fd808b0356018405e864d0e4e1b9c32887170d9a2c74606803b0c9e1ca431086430a2a077c00b8165209a305c1e48452963b01841c883b7075a303a58dc33314c913360fd81ab0362022c03080bd0c9e1ca433086870db613340f08c130946416a339d033170508f60d5808b047913360fd808b0356018405e86510e2e1b3432787290db61a1c330830703c2184426683908c230edc60e44cd8d0e022c857420d818e036415541e1860e06ac04584cd21660fdc1218803048210342c6801103b6078c0f0824f0c2205ac0c0809b0e262c6c58e8053017107ee0d581b1011619cc2fa8445012e102c1a6802700663d6c0308b2103f6093414180bd0ca21c5c3668b7f041a2eea5bfc061072d2c862fa8445012e102c1a683f100c2415c3178b208ce706ac0d8808b00c202f432887170d9a19cc83e8bcf16aa2dbe5e684a320a12d5683e8355164301841c883b717a519ce0d581b107e60c8c59081b10356022c3398b4b9776128c5b98155178119ce04a8061017a19343938691063216dc2d5867301a2083425182f7215608ac5a5824b049e41cc1504b4b8ca21c5c33d806103ae083a106c0950ca21c5c33d864d0e4e1a44039806117be08ac5a5824f049600bc0eb820d059a0b3c0a48b7e96970ccc1504673812a01cc2fe85f50bf20924126824f03ae079c33984470a263f8c29746738c9a1c9c3398bdf175208ac5b74b21811606ac03080bd0ca21c5c33d86cd0cb62ef45f0822b041e00541cb465b81160d5403080bd0727194438b86cd072d0c8e04a808b00c202f40d880730506417c2828249049a093c01281d70646189c1c98c128c4f17f42fa85f9088e144c06d80fd0a5d0e4e32787290c4219343938643011601845d48b5700720e4a191c08b00c202f432787290c42193439386430c4e00e432d8bbd169a0d54191465b80c22d52313c64f0e52188432687270c86022c0308bab16960d5401b8323864602721f9c08b0356018405e86510e2e1b345e78bb10c4e2f3425183f28c4f018480743f396ea08f608182cf200506c60d883f3047a2c8432a8c090342189c045806103be196c60887148cab2c8404581ab0ca92c8606f80eb172919562fa8f5b175e018405e86510e2e1b3460c8061072908f60d883f301162f5411e8655181206ac590423d83622f541f980e9047a0a0c5f24b21812e07ec5e18baf0bea3d6c60c8b211ffe30461158be4975f17d47ad8c19075a0ecc6088f1d18452c862fa8f5b1832025c03982831f523f641d98c2287e7039c1f947038b6616ac33fc57115191416141908c87e706c460f83f318121414313cbc3216e0022282c1b10caa2f54045815f0cb62f9411586270a0a24ba32dc073050e43141954655811601cc030809503f60a2c5e1824d065e075c0f382cd175e089c106867f0e0619540d080bc87e706c40458061035602f432787290d0e1b6c1f9907d16422f521f9c1b1011606ac03080bd0c9e1ca43438bc307e62f5418381df04850fce0d88bc3011606ac03080bd07e62f94115859b0b32308c614865b018a03648108c1907b2118420680bd0c9e1ca436d83f7002a1c52810c08b035602f43288b5b8e2e1b34807465b97ca08ac04a8061049a) (ReplayFast.packedGroup 6 0x2ee45ff80971f9210f435c8b5280e701cc01dc03b20fa2f1c01d907d179206840b2809f0bfe17e41088a1b068e28aa108d07d01160b341718f26807706841a6808b00c202f432887170cf61b7401d4073813e427201dc2410c1e06840458061017a1934393863d069a059404f80730bea08446018bfd06ae2edc5e48f5b1fc608ac5ff80c507e63c8c5fc803b00f20f0c60343f3817a193c39486db0b6616ac2b4871507b218b2108c24104222d2c5f842118342022c030834d013e08ac1088241013e415c1f883f30821084604a80bd0c9a1c9c34882110e2a0b340eb8a1b0496093c15046dd8dba0c1c5e58bb68dbb027c2fa8a828c5b118400a8fcc869b183c0b2809f0bea2f8c1a68009176618b45ef895d045e2f9c1ec807715b518b60048c0c869b0594389816517b606ac0458061017a194438b86cd0c1e2f8c36e84410699183e2cd860e810f08ac043460f8c1e059442280090c5a022c0af806117662a0405e81ad16c6128c5f24a818c9e1ca436d85f51eb62f8404f808b07f60fe44ae8351045e11345ee8be707aa2b6a422c59b02ca183c389cbdb17be195425190aa8dbb2f6c32ac61317c9183e04f8165048241f4004859b0bea420c5414241871e2d7a0b7c307151905960d0824102ca0a14036809f00e617d40b7860f065e0ba436e865501fa211406d46dd8caa10fc82c465582a22e0a307c16f04820594142907d00da027c03986110caa184c3074655980603f45e980da8c232c741ab84118c260d621abcc03087e2ff20b7c165050a022c039816f065e0b34822835686130c2405e435782de05940398285065e0ba4120809f011601845c18fd9170202f45dc8309976a193a0b7c24102ca0a1404f808b00e601842fa8357017a193c39486db0612184c0b784110a262c845dc861086af0904045806106ae02f432a8c030882302232ac64f0e521b6c120809f0116104422084451772306a1abc24102ca0a1404f808b00e6018405e864f0e521b6c309830998063f645f54241834209040b28073050a0d5a120c165050a01b404f807304820c243078c0917fa2f4c313460fa0fa027c2fa835920262dba1acc5f520262f52184c08b00c2059412080bd0c9e1ca436d907d013e17d43098b1f17922ff47ad830917fd09061208165013e022c03980610bea0ecc1ac80bd0c9e1ca436d816f18122ee42898b2117fd05be32887170d9a193c39486db0cc2059404f808b00e601842fa84110a262c841c88b55002605ba208c09f011619545dc8c1e86b3090404f808b00c217d405e864f0e521b6c3098bb917fe025c804424182ca0a14039824106af0cbc7f982e916f10906120835703560e4c2238bfc86af09040b2907d013e022c03085f5017a193c39486db0dba2c7c5e48bfd1eb6111c5ff8c0906130fec54183f906ae0d64184860f08221c4a36ec16520fa090404f85f50c26404c5ea84471799090604f808b00c20ecc54081ab072611145ff835507f6090436e4beb97fe2ee61aa83fa96ab194438b86cd20fa2d545e74a818766022c03090a8872706ac0d68c0882cb01cc0b2828706560cec5f94211842202f20b2ca81013e05941c98c0882cb05945408c0301fa2c7c5db809f011601cc03085f5035a2ee405e864f0e521a1c36d8c0d17fa01bc7ad8bff17a6036c1418bc903be429a5e9c5f510892ee60b28a811806027c2fa85b30b5610fc5dc4a819502303c0d5808b00c202f432887170d9a0d340388beb17a5303e04f85f50b6616ac2238bb895030594540809f0bea2d7c809806f00e6184c6118bd501fa2ea25afc09f16af17d42d985ab17712a060b28a8116be10fc3098c22950316cc2d5838f0ae22fc40d5808b00c202f432887170cf60364066809f0bea2a0418383210c262f5480a821282cb2d5c0b2809f07270e4c606c5f50b6616ac1c78bb98ae22c4a5dac7290db52d5e0b2844900e617f42fa85f916ae2eae29785129753025414180da880f025c2034b57835605940458061088e111405e86510e2e1b345ab8bbb21922ef25abc08b0356018405e864f0e521b6c3438445088e027c5d483b318262d5c1fc4ba9811606ac03080bd0c9e1ca436d86870c9a1c9c31e8447088a027c5d58c1316ae2ea41fa4bab811606ac03080bd0ca21c5c366864f0e52198404f8bab060e42e40b84bab811606ac03080bd0ca21c5c36683f320be3ffc86482271755059604f808b00c217d40b28bb518122edc5fe81ad1eb62ffc05e864d0c9e1c9c394863d0db60fec00a8bb918192ed60b28b5f011606ac0308bb501792ee603b8714976b17d47ad864f0e521b6c04f808b1772193c39486610356027c0458013176a05b2002c061017a1934393863d00f2001438a4c0d8bea3d6c5ff8061000e0d4403c8bf9045e089c605854b174d2fc63098bc29773184c1fd8c1e976b11242fe85f50bf214ac0e48b0e96af031c066808b081a103c2098c0d16ae141402a8bcd213e02d25d4c08b00c2001c8598079179a089c82f8ba88ed32ec42828b4c82cb0ecc045806102ca30240d690a883632d4c2828bc882cb022c03081ab1769027e073809f1772027c0398071050a059419782e916cd027e04f81b100e205945f8876917d7128c5b347698b5616d45dd8bdf095a1da45f54bf182ca027c0d880730b6e16ac143832b065e0cec17984a317a7)) (q (ReplayFast.packedGroup 6 0x32400985b30b56022c0b2807d166a2edc032907506462f240d8905f049a2e9c0198a1b0ad2302c79082291806039438a432380fa00ec5db907500262cd40b2819f0186033c19183db06ae01940098b3501162d4c07080bd0c9e1ca4343807f047e013412a8ba6864700ec03e8165176e16ac83a806500262cd4045819f01ae030c06780c90bfa16cc2fd834d017a193c3948687047e093c1918049016a2574218856906b60f5c1d1432398062ffc2ff85fd0bf62d4c21b81990826061446a407d82ca00ec06a80c9002616dc2d985ab00fa2cec5de832305ee2e041678691179e09340198a1b0ad23084790859718350c8e03e867f007501f60b2803b01aa03242ff85fd0b6e16cc2d5807d05ee0c8c282824d033200cc1c9835900262cb459383f916450e4e01d80d501920c8c1268249049e141482f81650116067c2d985fb0726286c2a84323807616dc2d5807d05ee059406180cf0c1e0c8c1ed83570b6e16ac17b860f0bfe17f40cc8411060e22cc39d8b4888232ec45a78b7507f30b3c0c288a28647183c06180cf0b6616ac191804912ba15a40b783f886b3286c2b48f2080fb059401d80c301aa03240de83590ce60f6c03e8611003e012412684108c23030c067807e8823426c183841109962d741f9c18511650d6601d81bd02ca0e3c0cf80d5019219cc0a3862d01160fcc183861306b2308c0f080ef0e52193c3fe80bc87f32f445d88b7501de08f2191c5ff0bfa17ec21b819907f20c1c5108611059e2efc1918b4c8c232e0c1918b4687f32f445d88b4f16ea104c0c282cf11310fce2fc85fd0a5617d45e88b7d17aa146c525832114fd0c8e0c284131155059601d81650b56004c59a85b30ae217fc2fe8b57151a059c478873b032d05962d5803b0b6615c42db86b9064600ec2d585b30ae2405c045819f0186035406780c90bfe17f42db83f905ee059411d905f0a0a09241268199049e075c30883f317762dcc3b48b9f06aa040c0c2803f01c2005c312809c87e7004c1678b2716e22d1c1f980e1171208a438a46118bea287c5268167114105962d585b30ae20594308816f17610c8e2d5803b0b6615c42db83230d732ef433f82f717020b3c52a467f837a2e1a191c03b0b5616cc2b890170116067c2fa85b707f20bdc19180990a0a05943088769177e0c1c077867f150518461678a8d060e2dd2307c013165e0c1c30843238b5616cc2b885ff0bfa17ec21b81990c1e2efc5a684130646061419088988c1f1b6c52a43f98076035406481bd0ce6183c3168fb280770fe4009803b165118b635c824c87f318b40098b35007703e401d809505060fe4126462d811600ec04a8283049a0094124824f0a0a417c0d5862d0e261c0c4224a1b81f2009400f895d87ba01fa422c01307262cea389c0fd087e036a381c03b012a0a0c12680250c5a007c07c80db073601fa1c9c013165a01941c946db859e2e0c5a38321064518b604581ab202e00ec04a8283049a0094124824f0a0a417c36d86dd0d7218b236ec0fd0882036a36dc03b012a0a0c12686730d7303e41fc46738026184c5a046258c4a191a316c01307262cea1fcc025003e01ea1c9c013167a2cac591803f08260394108d025014100ee2d985ab007602040d581a907262dec251857117822d5a01dcffd002617fc2fe85f50bf217ec01d8081042219cc03786b9166a03e41fc862d0a2614bc1ed807f009601340249023169209fc5d38b5304aa21ea316c013166a0e3c03785f5200e18b41ed807f009601248118b4911cd0fe622383f88d7316dc2d582f7060e1ae45de8baf17011ae618385b70b560bdc2fa86910db62a0c18386110d2217d435c8513208603e403785fd0bf2019416781e10e52193c05e852f07b6038403f8049168d1b6e22384110d73132c5b682cf17851a461838a208ce700ec1944643912a0c7c453461180262cb45d78b26842302042db85ab00760bdc0098b2f17922ec45ba806901f20b3c0b2909b047a08441ed80e1169e0d5e024807e842317d42238b7e82cb16cc2d5857114a900ee0b280810c22128c1c7835701f217d401d90070c5a0f6c03e821111ce06145a9462d981217f42fa85f90a56190c601403b89460e3c0408ffd0c5a184c01d462d860e128c1c7813d0bea1ff454184cb03c21ca432780bd01c203bc5ae867307b60842308c5ab0b6615c41ab80f900d6183c5fe8c0d151a059c478902300f50fe61fc838f087e18b42fc85fd0a5618446048bc318460d6403280ef0cff2e2c0f046118bea132c30886438a362c3a1fcc3f90c5b2e1c5ff43f987f23024307c3070e050fe62658b5687e70f947d1807e86af004c2fa85b30b562cd41838a830f46128c33f434d81de300a120c01301de2cf20b2cbcf176201940098b2f01f201ac7fe8165017a03847e18b4e8423012407c806b00fd05965d880650ca21c5c3668fb30946403c5e64085809e0212073c0491fa9027e2658bf4810f413c7f2833b05e5004e52780e7002501ce1998a5e807717d45d1401382ca027c1a680130012021c2fa895c80270d34307809f011601842fa81a1017a193c39486610d0e1b6c01d8073213a300c5fe8f5b17fe2f4c1fd83f900260054206816d047e0604127825316a603dc05b40738076183c0d0808b00c20d3405e864f0e521b6c32687270c86027c2fa80731806) (q (ReplayFast.packedGroup 6 0x24405840b7812202da03fc06900fd05e6049817882ef024c0bb417d812605f2273c5f509cd01ee1f8807a8ccb02545cc461f8026187a330c04d1e5d195607d8f348ca701b4783465180262d02327c013167d19360098b3c8c7f004c59d462d80262ce2315c013166d189e0098b308c4b004c597462380262cb2308c0131655183e0098b268bc3004c592441180262c8a1fcc01316690fce0098b4286b301ac7e843498e221a3a0cac58f0c19064e0ca860b03250d0e2c98278841702340d58307041605aa191c593086108fe01180310745082e05e824281cf144c23a84e4817b1a2c332409f80ca06ac84b8fb90cf61c5c35b4087869218141a1407b807616dc2d5807b1f6e021a03dc07b00760a1c19781bb037e422203dc0bd007616ac2db807b05e63ec42d980e7013e128c2b880810bfe17f40cc80f90bea3e945a4863f11cd027e04085ff0bfa066407c8fb10bea3e945a4809f11cd039e01d8fb101cd02f61a6807b80760a1c19d87ff065501160718fb904a618aa01dc03b1f6e01ec0af85b70b560bc4022407d8112038c12d803f013901ee01d8013041601f405e907d0bf217fc1a3803b00f63edc0098b2720c6004c5978b310bfe17ec8358b2304fa094c83c420b80f62cd205ec03b1f6e16dc2d582f70bf217fc03e834705f501ee05e832300d217fc2fe807b1faa030c11f40bd820e1cec7ca407d80fa00ec05e8013166a0c8c0368f5e82ff09fc07a82ae817b01f405e80f900760c8c10540bd80fa0a1483e806d0076004c59d8b2f00263edc5938063034a023c0bf80bd02960384592906b16450d5e04981b90db905fe32787290c42004c7db8b2700c6023c04985f50c262d040dc862702fe422c59c80ff020e2cac1aa8b2503b6010c00b434d80262cca03ec03b1f6e16dc2d582f700f90c8e02580930bfe17f42fa86bc847f06747ee41e180c601945b9407d82be011201dc081007641f403680130bfe17ec0f0807d166a2f6c11f80fb064601fc025804d0092408c13c8623169221ea191cbdb00262cd41f28410847f01f40f0835880fb17e42ff81e1068e00ec83e807d17c20d345e7407d807607842fc85ff068e08fc03e8323060e0fcc2fd80fb00da16cc78f807f07ca153a191c0fb0bf217fc1a3907d00da2f14199832307b60d5c1fc4323a0fa2f14199861317aa110407681ab1ffa17d42d585b5179a019c05e864d0e4e19ac2f080910646141428945e1978a0ccc1fcc5ff0bfa06641fc8b4e80fb00ec0f085f90bfe0d1c11f907d0bc20c1c1f9807d00da01ec2fe85f50bf2030c0638baa80fb01f4309830716362f921f9c04b0092408c5a488b2847f41f400983f3166107860f0803b002608fc59a41e183c2004c59d823f007514160de84ac83c300ec83e8ffd047e06ac83e80130bea2cbc1838a830ffa0784394864f0d9602f406e80e11646141459c801320fa2cbc1838285151a15842d985fb055609b42a8450586aa1ff41cb4393817a194c38687010a0d08fe2ff807301f20a1483e806d0bf60aac7e1827e80e701347b0403b810201cc01d808b034214145ed80ed176e019405e864f0e521a1c0098b3500d20d6407d83e5047e01fc5e4801b072508fe0098b3500d2077c11f825104a62e9c7eb8b528a0b2f6c208c59918150e4e07d80690bfe17ec1f28f3500fe007c024828104950d665ed859b180506c6034804d00fd05c6009900080e701cc2fc85ff00760d1c0b881bd036107ee8509076836316dc2d582f720e641da0b8c03b03621952039c5f90bfe00ec1a381ab0116004c2fe85f500e62cec5de8be100ca0ccc0768171012a184c60f81fb0726144c29783230cde1c3478a41fb8bfe17f45ac819907f105c65f083330bf217fc1a390a5179d01ce2fc85ff00760d1c0398171036207ec04a81ab0116004c2fe85f50bf20ccc0768359165a1044289852f064619bc3868653017a018c80b84a316e51046220900c86b303b419980950356022c2fe85f50bf2019405e864d0e4e19ac1ac83930a260c8c297439380ca025406c84410492093c133859b1f6a08945d643598356022c0768065017a194438b86cd002608f459384a3201e2ce2191c51501e6012403481d503020d6405941fb89fe17fc2fe8199066603b40fd83f9169907ee0d5808b00ca230c0c2823d017a2d1c3288b5b206106c601d81b102ca19ca0d8c5f90bfe0d1c2fe81990666184c1fc8b5c82e32ecc3098be5064601940d5808b16a2038405e86510e2e1b3411e8b7709464042078c0950bfe17ec7f3824880e717e42ff803b068e06ac045828f072601cc1f980690362024407980db0882111c80b901d060e07ec078864f0e5219843438243002207840b841b18bf217fc01d8347036107ee0fd8c1487f3061446143f380260d3459743938bea2ecc5e290830ffa2a0c532831f03c21ca433c904a86b3115c03f43238026059459841b18bfe17f40cc81b106460d361838b1a86470c1c1f98b5083632f145a781850666230a039c5f90bfe00ec1a381b102ca17fc2fe85fb04fa06641918307069a01cc2658b9d16b901ce2fa8072869b17d45a88be5030a132c45743238bea2f145a78bd5030a0ccc26588bc8363004c2fa8b2f16621e8c183807282cb01240348fd480fb17e42fe852b0bea2f145ea8bd10666132c28d8ab08077020401d819f01aa) (ReplayFast.packedGroup 6 0x2ce43fc846b1fb3054c2424fd783921fea6abcd57030a33da6aecd5d060e355a7a8c029003604c406580c9065e0c847a84fd5890a3f461638fcd8d421bd2593c0910052006c0498b2703253f1623784e49f87006c01582089adf0abc13b4d21812202540498d21031235ba7dcc27d019602fc1574fb38a6616fa7d8c0970f4a2ce43d447af8b161eba7a8c091012634967a88d248c73172c31c4f739ee61cfa6b9c6a11ae518e61698f750c721c927d7c465086d3ea615b8f469f4b14042684fa3812e024c7c8c47509c91cc62e582bd058e1cc41694f6d805203240a44d2d8312060c6964f61819602fc1554b8b971618827afc60b06953d760c28d469ae71c942ef4d259ae606246924f51830606146824f4d851207b410e4f4b83e607d42df4f43811a1e2279ac1e504392c861ad8b209e5b13b45be4f2785060aaa39cc7390e313c8623584d09e3f0e6401a4c1d80d6307278ac413081e341a783c5c1170a3c3a614c2971e35308e31a87209843185c60fc5d105f617ba60ec06f095d306e02b8136983306a4081816a982f025414580da982b0a3410d4c13850e0cb2608c1131f25303e02d8034981b076c12a903e981715542c78591017130260ed825120b9301e06c80c7043a007c03f4be188862f82158c0f501690aa615880c50551300e7b886c097ff13ec057819c97fb0a1c1974bf98696287c2974bf582ae33325f9c6190c192fc627884908277041c0bb41358276007409a4beb8b063cfa5f3c4910b72153a5f2c46f09212f861b183a297b716443064bd3978e12225e8c68f0c6a16825e6c0f701692f2e02a842506ba0e325e4c2b50d420b125e3c6d90d6d2f16275846f09252f0e2378496861f0c741874bc18b1218825dfc387092d2ef62ec84b0977717641784bb987022ede236849497670e0424c4bb1856a0c7c1694baf8b7215442a7805b06be0e325d6c46d09252eae1c38554974f1abc7b8907e97470e047b44ba18a6e00d25cfc6d90e463dd25cec08b011e2d8c5ccc46b172b1bec5c5c6ef09092e262e48f74970f0a2c1954b838e363dd25c0c44f0b12107259dc53716752dfe224851e96fb11d4270425f852e097a5bdc12b03152de67cd82b7207a0c425b9c2b706212dbe047808916dd2dc65c28f7496df113c20e4b6d8e3a3dd25b1c46b09a92d7e145906e96bb0194368901b1f8e407c006820e8d8f023c3634b5b803a08225abc6090c1610c25aac4ed09c92d4e02a80b296a3101c205835d1e6d2d3620a804104212d2e27a819c96930eb41db8e8e968f0124059450f8a1e11d426f4b43836a04340bb452d8b2610e2293c52d0c06149a5a0c0f9167f013c7964b3d836a052259dc53500692ce623a84e90a12137a59bc0e5008210640504b35855603642304b3381860aaa598c26f0c192cbe27c860c86cb0d9c1b285be965b02341838ba096571ccc1c64b29887e0e8a593c13709f20662592c46d09212c8e07e82ae96430f541d14b1f80d606ec06d4b1d8dfa2c6e017813095b70cfc3064a8d837a0522540cfc114ff007479c4a5f87b601fa52ac0fd08c1293e27b860c840719d41014a2b860e06ac0b54a1f850e06fc36e4a1b88da3e324aec51d08a51cae0768189007a1caa450c2b7061522662a285be908b0f8c387472b84a61caa3ffc2c50d321afc19a427584ea09cc30647fd8a8216fa3d1d03d1f3519de33b868a8e4f0d6c1d146898e4e1a223b4c34f07210a6614c902c84f706ec1ac427784f6182413b46e78dce114a39bc3d50e211cd607b842b01691cae04e872b20b91cce1b0835f0b7d1cc635186968e5f012c79c420b830e082a396c6b70dcb1b9428f4693844a19f6071803f04b61a4a32ec5450921050633e865d02811ca608290988e4f411c34542f58bb20bba105c10104150bb617685b105e91c7e80c83908e2f040c0a0469381121a4a022c0890089084604482108e2b019438a471381c2409a388c06f1e9512a625484aa8e1b0d8c7a640eb81d62e52385c4ff1f890fee04783fa8e1301bc7c847038ae63d42380c06f12b91bf602b82088c63031431840798bea3d0a030c06100f105ae045816a81430224050416d811605b204ec08901390fde04783f68723019c1c8439780ce0e5a1cac0670729084e0328212841f0194107414180c605021fac08f07e90b262e282c8858f171416342cb8b8a0b2a244c5c30911121e2e18486890b170c24242c58b8a0b12121c08d0485177e2e085de8bc717042f144838b86120a379c06b1f491a9e38f86a68d231cbc34846e38e5e1b8a363c72720091b1636386c48d6b1b1c35a46a18d8e1a82372c70b0e111b6e38586fc8db31c2c37946d78e161b62334c70b0cd11b3638886e48d931c4436b46bd8e1a1c02337c70d0cdd005e39480168d731ca436446758e5219d22fbc7370bed1ade39a85f68d231cb42fb468f8e6617da310c7310bed005e31080168d1701947dc468780da3eba33fc5c520e119ee2e885ee8ce702547b6466b80ae3d72201c097080502e604880b8816b024405a421b80da086a202c0970809102604b8408844701b4111421f80da087a10ec06d043908860368220849b02541264247812a091a124c0950491092e04a824a89c317d427044e38bea138a272c5f509c9137e2fa84de874701bc1d1414980d60522041c069010502ce04880b28163))))) (q (q (q (ReplayFast.packedGroup 6 0x313c3898c48a0e301a4629883d00d242841d783b50752313c62a8c490e261314426471380d20e9402f8027003214247f28f1d0a960e346268c3f081a10ac838808f18561c4c61e50a180d2314241ec5151079427e18a8130a13b0eac66a508988ca33aa41ed089074a034c06084651079409e29985508e2700fc3894c9b8b7216b42564723a04e326a36bc6d70e4520f6228903300d233ac25f883d10a9426e2c285330aa9425626d8512a127022c3895089a12615cc2289095076e422484a83b7075a424c22883a52066034c060806d08ca39a4771854b1c92089c3c65095a066426c84a84bf10a9425622883a52129426e22883a52066425441ec4bf096620f42ea9044a12b034c060806f212d424e22883a501a603040379093212a0f3484bc4651ddd42561d280d3018201bc2328ef2a1270edc1dc8451074a034c060908d88ca3bfa845c699059515ae2b785ad0ad5422623385e2a1070eb47535079832202c2694c189030634a283bc5470c192cc62178b30977f11b427b8bbea0eb164c057843aa0e70c747c25071819e008c7c9506f8e361a641624fb19f62178a617cc2f185641ae0c28c3c985f06240c18c2ea0c7417c65d4dfb82a237ea82fc3b3077e3a92169c5d305f20b4a82ec12709111ffe15a87fe9ca701bc03680691926389e71382311ca5416e037806d00d20ebc1e48c92a0b308941138cb0a073034c067806f00d640e282bcdd702a23222828c22b02b6360a827cc5f029e310a826c5d12089412e036806b00d2412c62d815b1ab5412e036806902aa053c620504580de01ac821c46d095940e625684750a253a665918e98a067307406980cf00de01ac28985d108ea12b2818c06b00d23186660815318c135860a58c608e8305440ab8d608283050410946e58046006409b46158c2a1b943a0502d863e3df419a86c50e85409e1128cb497ff0c5c5ff502581a20304157502389de1832810cdab188608bc6c5501d9f9a41fa80cc22b044e38d280ac015072d404e299856ca023034c0608464a01f13bc0ce500d869e0ea41c8500983b2083a7f1c13702623f6627c8490853b012414e4fd58042009c01680331e1a12527c6cf4907453d4e2b08f3497db0a345f644d989b23e4a38bc1a90e2d3c6623b836b0b7d143e27683ff0a1d0a76079807e8533023c0ef829d05321c5214ec29520ba40ac14e8b649c230e2c02b85549c0f063c09d4e05862e06645a581071f25373e6e7874d024e1d726e7c12502461f026b8c06d043a00ac06d4d3988da212e2ec85be9077186c7a9483180961c3a2d1c5a30b4a3f523f5c4f50a551f8e23a84df17c212c23b6c5330ed91f6e34786cd083d1f5e2ec84a68f97140426747c5862e164c057827c8f5f0dd41c280348f3b015405c47878b8a3f6212bcf5104ae18642f785d104af1e1c40182570626024404a859104fe07e442b87e30bbe1c6c34c867f0f951e1e3ce87af0aee1e1a3d7c79d0ae6215c3d4c6191e7d1e763ce85cf0f16216a3d0c533073a15b23cec79d0f1715dc3c5479d9ea215cc42d82d38c3217b212bc80304ae0b4c42d476d8afe153a209c25b1a710df61aa862884b3186433d42578fd63db47a8841304ae0df43ce876d04b2162c3a887c50b8217dc3508fe320fd09662e080cb01220254015809302ce0af47038d231b9e09642fb86b5061a0b3c10d8e048f3b20ec2e585c10f5e1a4438d84bd1ee91d7e22b852e8e9f0244014801b012604dc0cd437d8fba212a12bc41303921fac12b876d0a2a17043ed84f9019a02fc04b80910b0e1634418843906fa10da12bc7d704ad097627d843684af3d443f585cb0b82024404a875f096a1d3c7ba871b0d321a4433f825d04ae34e23cbc58b0d21104e3cb84130f411e566b881851a05104e3cb8f511eda104c27c84f10f51104e3a887a5012e024404987950e96059c6918e111b9e11b43d48bf11c2a13140aa879b18e23e341f0879d0826384a3d4c74b03921ea23cac5c10122024c18a87dd03361ea408c8f190f2a3ec638d869920fd1e863ca82bd0b821e8425e8127058e1a7c35086d90e4a121478c846b1f610df61be8464a00f0b1c802c6a10e4a3dd2800c091012a3ff62c8827c9fe70ad409182c69fcf0ad416347dd862a024404987dc9f8b07f415a8fc505893f962788bac9fc71d5c3a881230f893f760c28cfa8fc7172c3f14fd98d3619fa7ebc71b0d3219fa7e2c6a10e4a1f827a8c2d3060135762e587f98b821fe2690cd21030a34840488095030633fa6abc0cb0192025c197803a8ff32e143f0c5770bbd1f7627a81988fb72e1478c42d385a61f5e18a8b268f87049c1638fcd0f7312dc3dac46b09090b4e0158029058618647b682d30052006c09880cd005a1cde2368bad0ba22edc25685fd0e6e17aa3a8c097012613ac7e242d38052006c0988f6d0122024c3ab82d30fae1d443da87db056e0b1c34f86d91aae3f6404b846b0fba2ce40e487e08eaf1d5c09281230f851d5e3a781270ebd0b4e1698029003604c47b6875f017e006c79c80910126355c0a9815118a10b4e014801b0262032c015821b017e3ce47b680c9012a024c3dc87570e9e0af416386970d3e1a8c36c82d3188230ec167832f188d0b4e15e815102ba357416985a309091ee6014801b02623db47a887b9056a0b1c34f86d91fae025c04880931aae) (ReplayFast.packedGroup 6 0x4032323c34f166e191c56dd01b0721009e56d802702ae01ac034815918d531a623584828f5b07643d6419589f60652632c3410609316626d81788d1b40fc3468f42985b06240c18d2e969301ac03784af01a6033c5e2851295b7052c013484d909a0efc1e28ef2909b3b5c1e58edc906f089c71b4819967205e23bcc4f917591dce2a787138b72125a381c3b12139028612d80a08daf14cc2a7434186822b6a213c6d7079d0ab635082ca804f009c27f8c1c847b177c7c182c681d30ed41e08cd080bf017c76c83cd1db9017e1e183c51ded00e61d683b9076e3baa013c3a50e261c0c11e8039084e0ecc1d683b7004e017c29783a507660eb41db80270072004c06880c10046006407487790c1a148c84f82ac81d3034c06880c11d522c8c41b8460804f009c77485211dc5017e11e8427076e0eb4035805f02a237ca02fc23d084e0edc1dc806b00be0544700405f8e261c0c11e8427076e017c036806b01d2379c6ed854b0456375c29188191a36096c3b945238046006462c40e982a208f202fc039109a0edc1d68013074a034c06880c100d6017c012860d0ef237cc5a480e908c2068c2068593085a091c6a885231ced21361db83b9075a0ecc0098eff20ee3b8a213c7130e0608f401c806f00d6109c42683c902aa37d2426c06f074a3bbc1df8c651db1109e11e806f00d6109c0a88df6884f08f41e6806f00d6109c6fd477981a603046b24427847a0f0c2138778906f0cfc79982aa8ef301bc03581511be1148e01b884c884f03041d280d308c21c0c389823d084e148401c80130a9610a43068523185a20dc63483170ee60a5c3bc4c698e26008c00c8130906f0a441158e528a47004c30680230032427c037806b204a05546f1442780720e940378ef507860f2476d8ef1084e14a201cc0d100de186c01c883718d2148c5918e9498d301bc8128e9107923a4a41bc61b01a20ecc1db88370a46409474b48379d323bf201cc3a501a60304035805f01d231a41d983ad07720edc6378ee91dfa37fc781854b08c2392c206842b0072068c41b8d5298df01ac29181511bf931a60a8806f00d637dc6fc83c90a4637d211ec7030e260e940378069047a31a46708cdf07763344632861b00d201bc812859b195931a603483a518d233ac1d38cd7004e14bc034861b204a166c6584c6980d201ac1d7815318d1319e39c902e98cb14bc013c0270032123c279838c847b40c41d280d3018208f4230474599ca0ea466d423d8e061c4c60e823d0e8920de12d82109033030400c90788e8b1d1420685230a420ca406880c100d601a402f8025103231ac6448cd70346011c41b860d0b2610b41558247187232c40709005042120de0348c8900da325c0688023003220dc6588225185a1de414b877318b30c5c0984c2d8046006484f481980de01ac034881902a6319a41bc33f1645206603580690752054c63247ad844a1c523a2c32900460064012858f0dfa3ca418b81390c9711b45f8423d8e061c4c60e832908523ca411e80230032009437e8317202108f63898703183a10342158429047a192c06880c10e8a0abc037806910311d1611e82910e261c0c60e840d085610a432583291e521eb482683048c970ca43a288370c950ca6037806b065120de290802510761bf23a2c06f00d21d14794833f103332d465683b5196108f6214842b081a1c0c3898c1d019e01b403580690a96206432587451e520cdc19f8e071952323462f8c3718de038411e474580d220dc313464b86620a4432583130501192e819806901da01ac3a28c2d0c9630ce62c81531911192e036806b00d200fc050864b0d2a0a841128c9702a6316a616c06901da01b4035805f186230cc61681a3044a3ed2819c0d100d200941278247200a30c41288c34a0230e1c09c4e459ae63f9a40cc71308521c0c60e84211c8a3ca40688b230a9610ac40c500584a6096c63f4819870e1eb60688069004600640128139062e091c3d68819186e320412a8c9c90330a5c40c4e4581a2033c195803a884f009c00c8427091e0e326b2c42908c1312e020884d84a6084241ed0ad0c4920de069806d00d2009c32d87c780f618fa3c1d00520fd1c0e381883d20e11c0e3e3883d206621341d280d3018201a441b84b90f061c0c66b83a721111c0e41e9033109a20dc25c80690f060e94037836f20221c0c62585e28f0720f4819884d106e12e43e383a501a603041d983b91aca423406980c100da152c2328e690f0639226b2c3ad07660e9406980c108ca3b8a3e3c83d206621341d280d3018201bc0348d650f8e20dc25c8ce11db20efc84b47c79aca01bc0348e4519c233441e087c69c8b35941d280d3018201bc7228ed9077e3bbc22f8e6589ee2c92722c3cd0f8d359641e90a11aca0e1c2249033109a01bc03488370972391482d4d65907a034c06083a508ca35923efc5a5058d1f1e41e9033109a41143e385d9205e1f7c38d86991fcd3596037806d00d239946b28cdea1430e940138019071a41c682285d5108d39166708d659aca152c3c18e44a0b701bc0368e6720b63992722ce47079239126b2cd6507920f2c77b4d659dde0f347794c4b8e361bb424447138e2601a40378c4b00d635940aa8dc08f07089c3c147138e260edc0358c4982a2359a389c06918a641c481985d10c2e31442f583af0752)) (q (ReplayFast.packedGroup 6 0x115406d519989f2124a8cbc2b52311465608c914aa31346242495193943626828c8c5d50b7e2cde29c8b3686ef0ddc24b518f8b4e134239cc5c90e710f9e1ce83e6a31b0a5411c4f218dee3c825c1c5cb1705462e7e68486a31304647a350b3856a42ca8c3c15f032d46162c08f3ea11b12dc09386211e8e1bbc8465183829a379a8c0cb8f1ef2439a785c5c5206e16947a346c3852e3c2c3618334a2ff12ac25684470a25106e226841aa2fb065c0cc8051026d45ee15a87c2a2f3153c02d820895ab130456a46c38c6a1b0a8bbc0d708bd24c614b82951261262614d8988a2eb11dc1cc836c9bff17046ff5173852e0a5449951718b061ea28b7c445080d45b61b7909aa2d711dc2df5169887a101a8b3c577052a37e28b2c6fb0dde31a28b1c29b11fd458602a819aa2bf1ebc2a7515d870a154a8a8d1511203263c14d8900a2a30a5c8a8515b8ba245662be85eaa2af0ad48aac1271e8d454e09382caa2a30a5449a514f888a10128a2c53322891ee609387b8a29b0e741f6514b856a3d1a8a4c6010aad43b625e90eca28f14cc2a95145873a114a5cfc5cb173e31a2233c4671ee9450e576858d135d44ae8958972a283007c019838ca27f12742df4b718bee1a8416285a516e13e962358fa4a27b2bdc2c689baa2773d6c25340ab89f6163c01080ab0712430a89cc4b709762b8289bc2b50b960b42899d133155144d61498334a26712fc5494faf8122025c05f80cd1f5d44c6227845113cd44be2ba89eea25b17045c2512b8b1a27da767c5190a3a3b3a769cecd0a363b4a894c53703ed3d1e2e28f46a187430c21c5127887203dc23251258506091a891c38722430d74202511f8b921714310871d09863dd24dac58b136944762be85f0a237162c4bf511985660b1288bc1fd0589445629b85331f19444e27c8b24a13f163c84f511182322efa880c4f92201443e7a2820889ab057c26a510d83fa439a86ac5cb21a9442e2c589be97cb13ac5f25109870e1242883c35d081144162c4858b1349440e2369088a2030e1c5924e65870e3992838d0710bc543fe08c8baca1fb175c29d85bea1f316e42d790f89e07170478150fb8b822dc287cc2170ae143de08c8fe69e07435431085a51e0543d607687aca1e713ac237805b00ae125a5e4c5c5179143c618f8f1aa00b401412346338c66177a3ffc31f0ffd3e1e27d8f86a00b14dc80250ef8d4243ba5c1c2b50b522e0a877c5a5058943b609390949fa33f442444ba18aae15441c48ba0a1d7172486a506f88ea1f5a7d9c5d91f653c3e8378f0ea1d317541ce84a6a1cf0ad416242ad855a17da5e4cbc90bed439625a90e382564252870c0530165437e25a90958b46425286ec6b70d360b1c36c90db8b4e121a86cc0f7016538167028486a1ab17145b850d386c6110c20250d19d9a3b2c1d38ec6a0df0ad483750cf8a6643362ea85bea1970da408a8f490815432627b8421087a1244238846f0815431e21e8464a18b41c47ba50c3881610f421d4b6d81ae0cb2357c6af0b922db2860c31317e5209e01388269013009c40450bda136155a85cc02f0062093406c840aa14b035406b90a4a16f046483f50b58062008409b42c9856a0b22859c127058d42c62e48636a15f185c30650ad88ee00d231bc1270c6d42ae1b5840aa15317542b84fa98b8a3ea2853d07f1f073e0c81741f583ea079c2a850a5849a00cc20550a18b7216b4253509f86fe1db284ec1b5021a05e284bc31f138d42567ba8e778e361a643768e76a11b169c24247df8d22188438d8f710fbe177a845c57d0a6641e236bc57d0dad42262e884a6a0f3173c2b350778b3636ba83acf71059541c6845871a8f9711ac3e5505b88f216fa819c10d096140c62dc8145022d40960a28479022d404658b85011629403601280d104993dde152828096e72dcc7bb867e8e731ce47ba500583ce15527dac0d100693d0e1c48f33840e15526d9cdad0c2636ca781cf71058d3bde2e085c314013ba63488edd8e3640ba3dec0270f793b6e25984b515c93a6614d8bd0903f009c40f4e95818a030c126802f02ed3a4608381389b97372428d8dca9cef1214702c5a7058d37fe2e48b70970b2e142f14d53968612c2596c4f51c091c2e0d58b2c808b019402247038892354a050c03f0141017e1dc8702807300e402f413d827a1c2a0f7c1ef1bfd1b2e0dc86ca98b306e462c4b499fca2d225f6c4fb20e92e5e0dd8bec971f0c7c7be4b3d821a2cf2540c0f915011c0607c87008c6303d43184079802601e25b7c08b0bea023c5cb8f5b011a2e3c83e85b30b562dba729c5f502fa00c47ed80d7081606dc01d44d983721362725c6170cf5389e045808d16e52dbe2b88850883b1f3c725808f1c4e181c300858701122dbc20e8849089214ba725c6cd0b8a161c3474e3783ca086a713c58f105d381e14282209bff0b6410f4dfb83ca087a6fcc5a11846178a6fbc5bd05e537d60df85129be7077c1094df18b1626ba6b2c0fd0a4d354e1d9884c9aa3175c697c5330acd25162bb894489b3045426c4b4781e62d1a65ac46f09c131be0dc813a81cb03941084b378a7600d21fac351081e0fd2339c1ed0ce520de713822b106d1b2e22290948d7304347e044538baa159a1b9c3bb08320104072834f201a1b2c80d86b90dd60dcc25b84528c5f022c03381ad0c5e) (ReplayFast.packedGroup 6 0x4986930921fa43e310a943c05b06f600d2942c61b09e24a0e7cf852ea503013410485910a9d49fe47581d11181232e4668501119549f607d83e508ca0a7422e843d08713b4e30b852e9d9f3b3c76950878a66421a93dc1ed0512086a39dc1050e76052271bce37009a031479c5279a4d2088408880d502912d76025813694bf03f452f400f96ba0e4400780150e2949de23684aa92bb0ebc4ae436b86d61394270855306ba453a16ac06300ca0b525c1c5c5170549d630b8f3ea4e717d4306436b8b721384272836b229d49c62de85b1095526c64d884b7137949be26184bd135549b62268ebc884f109c2ee526b88f212b289dc5c11dd13d067a0913a8dbf016c6a0451f8e0a165c28f40038c2e17aa000c08b0002000c36f49518b1225427b9c5cd1ee63df2934cf8b043d1dd604a809104ee1dd2933c561164149961aa8390a4c703dc21e842301660084201526182ae05446af4cb589d632d26ebc1511bad497e7bc907ea4bb04ac7f34c1da1ee125242ac2b7061920761d68ee68fb30ca406780230c1a0c540bb47c98b5e175442a87c924ba1aa442a802724b620742c488550bb217543e485af24b6009c3ec919701a6033c275851318394976013925b0bb21f642d7838724ba465c2478b48a4bb162440e525b81a6033c60e851324b30e045f24855904221540358069004600642618137189121562ea85d110a9308e61185dea4af16ec2d682f2a39314cc037806d2391211e2c887130aa92086423806d00de15ac013857f104149561c0876ca4333d2c12651c7815e471a7a1c5931e852eae2c78baa8143038c0504c4589d23112828c591243110d61139050886710d430384328e3f1c7c1075253809a3dfa5e9c5c317a5494615282a301b5493e02c8f6302654936091907ea4973d8c8e75249809601fa923c12b20fd491602c838ca4870adc920c123200d48fe2c48afca47b0a0413f82a3049948ee2808f7c9eef028c7bb5239809e1c3a91bc0930122066291ac091012e10e2919c093012e13928e8c03919ae47446795231828a326a917c145245b12b48f884aaa457051417952299cae416a913c5bd1775489607980b4a44714d41bd854ea443155c2a8853507193ed60658fb4a43f055c0a58c5e9047130c2628822a43b16ec2d682f0a42713bc9094b4b862a2d2a90dc1bf065515b62eb856c88e711bc2398f92a43314dc1028550a42f07d41265215833a06640838c1aa4273e8c8e28034a2ef45dc289516b8bb245aa8b2ce4d19e6089c73547cba2ca1f2a908c4c315d1358627f8528988b14245be47418e8235846224bf78c4e2fdc208520f856e4832601c1fd180548261288334a4071424294513586f611c424b4e7384762282737c605033938c618e9134882739b42098e2c9a8f39cc74082531a8d1e6e3ba80770f35350604b92029a7717d49044d359a6a39bc6a082551c7534d669a825104b634ea69acd3504a638c24bac31f063a25d2906c31d061920f6313803b107a1842905c30505dd482672b884aa40f0a0c124484b88ea212a7fac60d1fea0662271c0e709c545de0619176a40b38fc6a3825b1d012fde7de8bf704a618928bcc5bb03d245e20dbc1b71f252d6e0178b5aa0cf0ca40cc819d012647ec083906700b200ec901c35d006929ae5358a6d097229da535c4b514d54806204853506ba1552624d20118923142900c14b02ae31aa8ffc28b049920f67de883ca3fb1c2425651fb806600bc2fa8f931fa6035c8fcc65b00750da61b4840289931ab42d484c906193bde2e28ef6a3ef40e460e51f5851a08728f9cbe1229e129a8f8c4470745300e89a8c030cfd47461d58ce0a38b13bc8e24ebf9d46184c75f51c588fa05d48e2914f09c9471627791c509c210140ba8f48a39b05cc27050198bae395c2df4a31a39a28c250ac31d1429248e2c6826083f7248c0fd4e25a3a2320c80c8e2494d712fc53551ef83fa19fa8f6c1bf095d47ae06280c3065547a67408e3f04a239ca8f3c2db0959416e2ec905a9caf0afc72b51bb80da03448dd473580aa1cd28f2c0d70745476623a91c4a3a347648e84e57858200d2659ce8b199e08ac7314c999966395c11b8c98996708b41178cb292470c7c1908922a3c7009c3bf51e1897a130c56751df9cf23b541838e20a3bb0c141a64a3194ce0c8451851399cba38fc1138cc095ab44e456a8b06a3b705d427251d9846208946474e5f998a3a0c1158e5ea3af1ebc8eac5d908f20b042df51d389f23c3401a812d09250976057825c96f317145bc5133896a286254ed133153a2abc2598abca26744cc25c84b5152d47467279019194d473e02c8136945329741908a28a39b0c7c18e8a22977b051c5de473f8d4e1cfa857c4f5215d472e084810b0b7d47262be85cf0ad946c68d88e4f045e329a8e3c4fb0a59471627784dea3870adc15a8a1ca3833f5c81751bf8b7e043c25651bd889a46ca5a8c44b16a146ee03580cf06560bb28dcc5890bed46de0518198a36b036c0518b2ca36716245e851b1845a08dc64751af93820c844e551ad8b121fe25a8c37109663b8a1fec43716a20ff47a051ab897a131456951a98baa15a28d3c4ad151a129a8d2c0c501860cb28d1c4ff171d46861ce83eaa33f175c2b4519d863e0cd22f6c2fb0bd9466e5ca84d08dd32ed43744f898b9e185c7c4445588b2))) (q (q (ReplayFast.packedGroup 6 0xc145dd4c8191ba049c4474b95a362397a267c46b172a133a63ec31d063e2872430cc7d03a207244304c7d926a071c4344723a0421c8c62a822b1b3930d608981768e4730d41168c40846b1c8c11a8e2318fa1c8c11a8e231901285618f8a14846b1c8c11982350452323263ec22d18f93c5e1d983a719b53c0e07c8084993b03e40414c998256436c7a34c37863a3c6a616c46d21992ece1e9854e90b7118c1f7479b82563d1a3a3c58f0e8d1a4e61686928f23024404984f9252d1e2e25e90948eaf048c781474789ee0e1c91a40e789e22eca016c78b10b632740168029003600ac2b9879b1f1a3cfc30180e7026711b47cb40e7819603242b9801b005600a43cd80cd1e7e18642fc87911a420cac05f80970126180c0738f5502661d5c17d8747043a30dc79c8c351932184c623479b8f3615cc79f8d218c06181491b479b8b9e1e4406485730f361d4423685eb22fe180c62c4c7f81220254300860504fd1e6e3d480bf01960abc3d48791003600a409987571a423c5c01585730f36082480086051e7d30d611782371b151e6e00d80bf00fe024404a8277186a1e6c42b8c7e9a4334843ac81d10ecd30d604a809104ee024c61e8c351f9630aa3d4c5730f513c5e1ce8c9c90af09541298d828f2315cc93a87909053164c78b479190ae32741ce88290af21e42614c58b185135ae04d841e909b15cc1dc884c8efb3f746b547478ba600a400d874702622c9c30285ea8e8f1df40488093038e064c3a34e23845e08dc11a8e229f5f032c064832a82c7406c932416182c2058c3144d298b1e3ebc1bf9234986f032c05f8573055e0b4c42b466d9a5219b261ac091012a30c661a91091862094461b510984a609546404c9d90b6422c4294c7f8122025467f8cfb04a23402271c0cd0192025c04985d1000617ac30184e290331aec40c4c35986a31fc12d8c9c9743163c5d050a3806600c4161500d8b1e153a389c4f7070e1c4c5d54437a01a2ea21ffc03108f62d5494484de82e70c5c057859302ea05cc01a83ff21461f121ffc593054649441ff84df0dba10da799c59107163cca864c27f1e4f03d40594e598a6e08145d54e2b870e2fb486491c69ae7172c6b990e69bd7108c07b843d08c1377e2158b529baf130c5814d7791c2049c4494d758bae0bda597c317165d349e63784de9a47014405c4c2398462eb268fc5910aa1329627b9108991748a401a436988ea0da2391cca50e46322a652cca50456089c71e4ca59c5608c472c42b985720b1a650c5ff0bf609e441e4c6b853623f2630c4e909ea05e2024c0492449317e0298bcc8e170c1c38581cf14c931768fc835d007531662368bad092201647ac4b9f896a2e7a619cfe509e2308e02c84908407172c3f0400784b6005400382030cf122662c7855690fb041c08584e090e713e424b43df83120f7a06fc1890306347a030c0df00c120660d280ef0cad1d2e2e186908e3f060c0c48d268cdb19b468446958c9233f2349cd0f030a35ea33ec1851ae919b60c28d768c9306146b646419a0e33f468481d9069e0ea438f43df8306348a1dacc230b410a862c58bd0813b186c19884f10a2a0384942881925322d9c07f809d062a18342a6867105420cec214807d0cfa192411882330cde07540d1854718d90a86942929909e202745b3861b062a14a429780ff08820d1c1c08c58813b4a1494c8b6709e202740b5c591107502769429299013a0a8433840ff9942318204ec16b253213c430d8fe50a5214bc40c92850a2a02741ef80fe813b0cc401f809d04aa2d9c220805918b204c401791251942327a07fc5150662038494288190c3613c42978529253205ac01f809d04aa03f407f83b502a2054c7938ca2876b0ed47938c5c876b0cc40ae8e011bd608d419d80611bda19040d283b4813b03843a4874b013a287c324866f03aa06940d18c6302ba37b20b5c0ff2532186c278852f10324a14198842902d60a84338825b0cfa21cc118823307be31b2150cfe500b22c720b5c0e1250a3f9494c805910320cc428a81a303aa19b4322807d163a19c207fc0e1250a3f9494c8b670c3613c429785290882123440c83310a2a0e9407f82a106b63d3c214869303460754336816b0c8a01f43384693874a0d6c7a7869516ce31ac262816b0ce2096c349887d18b6499c93a469596ce01dc33e816b0ce110a6214815d02a2379a214cddf18bd05ae335889881ff0e945b3844100b203841988c59085204c4637802f01fe4a440d081d50cda3fb40b58ca1224a327c1838cb685434a6c30d85290a2a0a82338cc3302ba375a1dac66f03a90a8602c80e1066231bc0989291005e06840ea866d0ce2191434a807d194a092c15083b4a5374a6c0a88ddf82a632c21dac3b502ba05446ef4ca580ee2d6c61943b598fe152c1da4ca182ba05446f543b5994632841da8ca485cb088410e82e51f154a76017824aa537379c62f83b71bc54a662788fe50c3614a42848105037a016404c8fbb02624a5e18a8198a52b016409842a184a60a82214c33908514a4e2ad85be98b30cfc2144a559ca61f92214c60d0852295240ccfe503024a14949810709e2186c2948c5903722062949c059030a0604098810525234a440ae815318ad4a4663c81511ba14a3e06180d708c1448621e9120a51b13c4297528b857a0c32944c1b902ed) (ReplayFast.packedGroup 6 0x3e2c10e400d809e3ce2005c07f180e388a002c00f1a26002c0068d0d1f3e343c0028cfd013e33ec1148640813f0034686800b1a12003c6898f9f1a0e0eac1a783910da23f1c0028cfd022603ec8998d01013e33fc81488191a0633dc1678d05050e0fda089c0fb001e344c8248df3045a08a467f8d0119f6027e14181ae800b0014428800b1a12003c689800d1a1a3e7c68383ab069e0e4435d80fb00ce027c174865701da3404142821d20a20aaa04fcf4d19fe003c6898e071bf6340413b8cfb0466094448140058016003c689802d00d200142b5809f009a079401a853908a5027e007800d1a1a3e7c8a3400b801610fc686800d801e044a005c00f1a2600b40348005001a002c680822d046633f467d804d03ca00d41ad83672501002e006800f1a2600b4034800b01f22ea478a84cd19fe0a1c67e808d03be20646828065028233dc0d283db059e343410980ef1f7d00360078d13005a002c0068cfd013e340407c84cc813f003c892400d801a34441a8800f1a2600b400585991a020a1c78a400d801e344c006800f1a2600b4034800b01f22ea478a8cff050e341404f82cf0ed233da04fd0290cf22ed407c809f066240a433c902b03be0c7481f824f0551027e002800b013e33e47c984c709b6342c8d883fa801f003c0b18d0d03ab0f940dd4163800a002c0ea81a70342344467c84a31a12058c86d8d0a83ab002c0ea8d01168203e491483950486344422284a31a1e1a048f0866119f50e566858163072a3422121c4ff03aa34045a08d07048611241cb83dd0e020d8c6878527246e0eec4a1926719f90e5e0ea8d011682341c07c850701050e560ea8d0101f249920eac00500162d140ea8d091a060f7404181490e1e031c24f82db00421c420eac1d51a0e0c1e02788448487147468741d5869e0e9c0778d0f0a3a340c033800500163f04682839106661b3c80d866f203e07540458181181d044e2cb8d1282231184279846480eb069c3634015822604542ad4005801e044433c8015000a34041428cfd00ca043467c828319fe077c1ca808b16ca083c40c8075185504460868cf9002a001468082871a0a0a0c67f8307050a33f40ef902b04850016088810f005e2d140028cfd072e34242ad8145043d0e5e0028cfd01da0e5c615802f021e04442af8d03021a33e40878111005e0b8c1dc821e8abf2d1411b8d131a060b8c10f855f25250e5e00a80c514fd001689080ed072a043467c808b000a30ac07687ad19f6166c8998d0c800b0e54032810d19f2022c80f901b0f123f1c0028d09202a083a002c395021a33e4045801501b204440878031168a00141d287111a260f346874395821a068467c40dd898e102a00ac00b002a34140a2832e802b008c014800b002a037407780db1a1a11043094015821a33e40d5856519fa0194045901f20361da46848c19072a0e5c68383a5002a1c5491c807718551da625186138c2634422b2d1cd0ed1156e2b185650b7d0ee65a2808b0baa16fc2ad8d13077243347ff4769805e086a35ec02f049918be15f90f921f9141e28d81a709fe34241a783a501de002c1c886cf0d7a343c28384c70c5e33e47dd84ae8d03341c684834f00ce025c1d280ef00161114340806901f23c545d4828719fe34140d28adb12b91a0622483e887ef03e484741bb81f6020a0a0c229045a33ec3308d008017002c68281bb001f050467b400b80160fdc67b400ba3da33f40078d0d01de002a007d1ed19fa49bc61592991a26003c6808a81001e34049378c2b0d0247b467e8073201233ea340c6810d764a449378c2b074a0f6c1f08d090ed2341a007d2991a2649bc61591ed19fa067c11680ed25220e941ed800f1a114a46937929118554a669378c2b07ca4a460618082a513158410e51ed828233dc06180d524de30ac79c801f239a086a823c1bb23d90fde0de8d1103760d463098d04835f098c155414182a6343a008c35107ed00362cc8d00801706bc03182cf0016407c80190470022084a005c00b001a0502174c1a3034a33dc1748d04a50b30ac937c15d1a1d499e0268cfb044a3274680526587ba020a91bc3dd0ac2301c1d152298036025c05f802d1a16344c03f83e51a1a0f740b18d089e2b01a407c80da981f05dc67c495d811a407a375c733181d058e91b922916823c540778d0f12ba058c3755237874e341c02783a50e1d48a62cd8d00a44b0f9404151e180d213345d48cfd0c82206467f51cd85c6340a8d8c35506a2342468383d7010944ce32a91258b32344a890c22d044a08ac6898cfb1856166c32a8d0ca213108489050db89b63e4a866c1a1167a33e240cc8191a262a06114807319f5206664e83dd1a122d0468380f9011a01941a78d031502341404183a507ca0e4440c8d0c98330d3c1cb46638e2e198c60c4ad58afe164484d49819302335c1d98ee293030e9c1d68cea92ef2b543cac4c523c10f7e1ef879492eb25d44bb8321130137565188dd5063a31f418f91329bab28a425a8a2d945a0c845304d159a2a09541288d189a2b34541298dd4a04312d44ef84b5025622fa7eecaaf118a04ac4f249b1a4de26c27e5ce5717753e5e0a3896d8bb212aa43ac96d10ea049c437496d824604944b64e5f826a01726e1c4ef2399106678a8dbc882b10646e184151a19106620c840f1a15388e01083a2991b)) (q (ReplayFast.packedGroup 6 0x7344514d098c1618146849203147d3426305860514a633fe1ff8b390a12149422b8cfe9a0f2d0c255455b8ab60bca57cc31306092a962e88c59095921f646b8aa5039a2be2175c60b062e2f941c3837b08ea2f1417586eb229e21f20b9c1731576071c4764cff88ea33fc5be44a9826611d42e88b25175a3cfc1c5837b0dd63d642be84a923e212b2682d25f20e5340e18e87389867274483989de8f931f2481c4bf98c160c5c43e82ea884f15d4213440187623c5a1ffc40107fd27be01789ee97ef0c547bb49d389ea274a5f9c61b1a1114e62ea853886ef13dc1bb4b719fd62fda030c6191f5d00de01b8060942311b461941b5836a3eea507c0f71bbd282e03492528c8f0e9c3234a05862648f24fbc5c516e127be00e91c493c717fc83349d38c0a480a4e3c58b22cd0a660328298909717d4425475f89e61d7a4c0c535222925ce15f90fc9123137486547d18b821714503433d80ae3dfa175c131026a01645f24223806200cc175814901aa0e7c11142eb85ce0bac1b2433986720cf430647cd8b5e37da08ec11d13020edc1d783a919a9047608e87cd07860eec66f47cd9dae0f24668411d823a3b623d4d0631d5d1e5e279858f08ae0ee61bf843087570a3411041738392074446140818102282c0b981d113c505ce1d589ff02e611b468289ef077228445fc90e9141d19e681e928a877305cc682917113dd0eae1dc8173938e1ea450886790f5228442e085e30e3605cc3cb897282e71ea45088bf91a0e224418a89c70bc61c6c37686f90756281423a8dc323b2100427d84e10a1e1f343e88593015e49440b9820705010eae2e484fb0102282c280870713de340c1d547a98c322fac3d48d071122271c4f789d313fe27dc1b7858f0dae283a4fbc0811416114430c84fb062a27dc36a83d10026055c5f9858717a527de3768c69140a163c93949d39a0e224488089c793ee342c5088d0d09fe271c4e94d0d93ee342c50886190102282c2278d0d140a1404507918508ba3bf2686c9f71a162844683889123b211d486990889a1716246ff49c78b9a283c05089c69a0f02040e48a0a8c2b140430a4d05810213045054bf989fe17244e9c0811416274c5088d05141e15fc5fc4d05941e274c50885d51a5e0204505839d17f31c1c4f749d3941e17440408a0b0f9a1f442be853313a627bc260908b073e126c2f586010bf2186484386d70b7e278c02d8e57064e271c84b8ed50b3240b24e9c5330afa0e7483c43fd842e07da1dcc081096e282a1d5ca1b13fd0d5e2c180028103020450886171a090b4e30d84f5062a2fe41dc408187560202100c4f50a5d02062e082d309fe40bc633871b0632274c18e89e30c3602040d28ee9062a13d416987cd0b0e162c2c4820112e627dc2fa82a3015e0ff41ab81988103170404082010d21340e23587b509a2244e08c91868fc314cc5d542d385a6185c50885c90c36278c489829b0fc21c943628b9b13a5157e2e1855e8403162410084f313ed0b4e68488911a0e0b4c508852909e227fc09a81251a06283c2be8dcc9a0712ec5f589ee85a7340c4f18d091a0e02042e08d0b12e6164441d84f305a63ba2685c58b2275341e68383ab1421342627a85289a0f15cc2f585cf141d34168ad8a0e9a07071c29484f5112119e6897909f141d19d62ca83348c8b162c31043ab8aee244a169c58913ed08062c3858b107625ca040c8910bea394c04089d302ce281208ec3ab1ddd02862be82d280fb04ac244401789da163c20083790871001e11281d900ca096c01f80890cf2001c3228675002e01f405082010576162408e8f469a0314446e14c25811a30924dec9bd1a2a345a67fcb43095133f6851836499f712b408291a699f30a6c8ce4cf785e20bcc146800e99c3048c8a54b8b8b862e2a640c5cb187317047d54999896e2662615c2bd0b51266626089990b0614544d84c09a06a146487540bd9142483405e8c088c77172433f8c0f0d2e146431d4c19856e182c8c44bb19ee61cf434c90808d4b173415a85c50d223d1c352814b1761303e7eb8b88980f17148464bb582a2054c61c4ba98246049c45d4ba38cfe0b2c5b2c123024e22b25a2cf431a752b6e1bf8898950325b43eb81451e3d29fe7c289f98e7a1ab437c918f061926f604c8d151ba6096c6ee49a78132094c209495d805e00cc5d09140908b3204092812313f9206653681d114b11e2630586050a511da60cc8051032d1c5602b805303350df6047837c8e03042c85646eb9a4e3e42368c05121b11b3e02880b28d8f013438746bb9676154a340c589227519be2e28f1a8caf48c459d46418a6615fc8ae46138c0610ea2b5c317032d14e629c839f0acd0b6616c821717b2317482d86ea8acb048c7a3455f824a2e2a28ec031004204c2283c125024e223226dc4db11b2048c4fc44db824a049c4454425937a113c4d343fb897a375a0b1c1631a8634dc1288d3c87ef115c79b43b98c360c541a243ab93020efc67043978b261182089c06d02250e5607e8f3087230ad492043518b221552174c5ad0b5e2e8a167cf791ef902f605e816c84bb180c30084310872090e07b80b08453164c12e42138f9247da0d7c425220d069618a834682c7058c73882551c79058e12d82531c6505063018e6e82270794375409f88c204442328593107500160029284801f) (q (ReplayFast.packedGroup 6 0x12ac2928f3d095e17547928be107b2153a00ac313062e02f400a84750c160bac2ec83e50422138428f855f039a30648cb88948abf37fc25f81cd0ab704cc442451f86260c5c00a80bd05d617641f282110b82171c28f89cb13820c8481b8bc509fe2fe228fc4750c161f248cb8a1289c3005417585d907ca138417585d51411138630584750f92465c50e4211842223bc0e38abc8423138428f88c50422299a28fc1cd0ab5138644981cd13c90f9617585d90b8e02f41898317002a138477b851f07ca15942af8c088acb23142adc6a511490f963058f9b207a07342af903709fe2df40af83e510aa37fc25a8a5c8a3f147c0e6855a8abf28c46ea8dfe8ab7224c2ad84b51111147e4f28dff096a276a270c2eb0baa282417585d923860c5c00a85d509c21e6c47544e185d6175458142eb8abe02f418980150a3e1adc43e860b08ea138427f80bd06260c5c00a82eb063a15942e28a0d039a224a2b2d0370b4a0744506856511dd21f653389e50f9317143108f71216e2f1235bc0bd06260c5c00a8ef70c423dc435b865714cd1ade18b8015017a074477b86211ee22c1c5068a8b248e23ba28fc6b709861adc2e0860b08ea157c27084ff002a1a4428f912c8d6f1adc2e48313062e22fc53089df056e490418986b713be298415b8317117e182c00a87c90f362aa23e4c133098a2a5a35bc5c10c1611d42af84e109fe0c4c00a86b70f923e7461947c98d6e182c23a855f09c213fc18b8015110e0c7481a46b78c1611d42af84e109fe005481a913b063a1adc2bb892c8d6f005488f455f86260c5c00a847502be2d0c2af84ff18de1adc2e086910e7a21f43e488ab21d612b45e28a6b073a29e425a8a86915730cc443c1cd110121f600a86b70b820c4c18b855f09fe31bc348873d110e21f46198dff096a2f144ed4887917e37fc25a8bc5117521f61898015017a0c5c5a1855f18de1adc43e85c908ea12b45e290fb153a12d41ce8aaa90fb298415b879b178a2aa23edd07316c2483a35bc3170abe31bc27f815f017a0c4c00a86b68f930c747cd9037207a169490646b7978a3bdc34886211f361cf47b8903d0d6e0bae1758a8a8d6f195c18e8b932419195e7ee907f13c9157e23a83171a0d156e6ff88928a2317fc2ad450f8f463fda1f2c3e5144628c442a43e59fee0bae53381cd116902f618b80bd0ba211d462285091a0d02f618b80bd002a0c4c17583e513962204254c1cd13a10f961898317002a02f417586050c1612a41f2850f062e181430584a9062629740e68a768a1f181430584a905d60f942e286b70db232646038a7106e22fac53643e59162301c45642eb8c0a182c175436595420dc454b42eb89520bac1f281c713b2277c4ed836508472fac4eb43658b860dc422584b317a606243ed42eb89520adc175879b06c90bae17583ff856e455205ec5d10c0a02f42f543e5911a074444143659f52048c175c8bb03a2236a13ac1230abe169c7a340bd86260c5c00a80bc824316ec67b40bd8afa18143058cff00ba143c1ff85d108ea131c1d18aa5094e12b427f8b431f2202f44f085c50bee1a845318aab248e230205ec081168602f453d88df17620c7433d8ad1148a0b7c09a8bcb1a4902f613a88b3063a0adc2e28f9b0bee40f436286a10f0e41fc9078b9b0242068405e427582563d1c15b81cd1511084615b8564815b170c2e2890e80bb18145f540158c0a00545f5805d1a1e142427f831705d6162418980ac817716ec160915e815b02b443e84bd242102b6108887d0b923dd438d8699015a296c92689d8815b340c0e68a7080bb0c5c30583ff002a343c28480bb05d60c4c2ff8609213e09d41bf83650aaa0174218843b0d9602b428485bb08ea48cc3e486571676128c09a811680bb0dfc1ff85110a1211d491983d900ba0f943e48f910cae108c72f43658c160c5c05d83ff1a1e14242ec84752466081c2a090391a7509d618983170176343c2888015213e182c1ff8475246617fc304827500ba3e4421085570a9e081c1b2806b0946195a1b2c5bb0bb20c14688405d8bb2017213ac0150c1617fc302860906fe2b6c13a843a80bb2d0c61a830519ed005668785110176176423a8317062617fc302805d168630d40bb84ad10960d948f880150ab20bcc2f5830480bb343c28484ff062e02ec175858908ea0c4c30586051f220174443867b0bb217fc8a790d323ce3c6202ec60b1f220c5c17581350176343c28487c908ea48cc30483ff168a14cc5f086572462081c1c480ad00ba2e8493e843a910f04d41828977042238540c18db0842322ac45c88870422235a32bc6571a75084615b8a6e81c7038c1084bcb853a108c5e5811c94df1724681900714de04ac4554d119f6633da687c0bb08ea182c18b8b7d168625b2357c6af241d34260e388b0957f2d9484a40bb8b120c5c189860b0c0a02ec5328abf115607349018a70957f18143058cff059f2a240e688b281773424189860b062e0bac2c486091a1e2afc1908a9f13b222e405d812b09fe0b3c83f4abf85d60c4c3058317064e343c68483210c0a33fc55f83130c0a175484f915905fa2a747514d0f862e182c68480810c120c6c05d84ff17630c6c15e8bb1171d02ee23a8b7d09be057c5a180bb09563cf425781f906c6110c7a78d0d8aaa0f542a84d09862628bc18b85891a12) (ReplayFast.packedGroup 6 0x3c448d1405d8846046c189805d064e0bf46d6411b8382108c0b4831702323f9408d831f0f1213fc1be902c8237275408d88b482d3070402e8317002a00042118a21063a1e2427f8169090a34144528a5102ce105c9074485863a05a408c8fe5090905a64e1887f02d22722242c485025629240c187da890b229425e889a884701741898c20882f1acc35a86db0e863e621b0c29b17350bfe2868f96839f12f426288c8817b054c61d405d862e00040e081cf00ba0bfc1b080bd0f1213fc18e8f850e861b145cd837d98ce167481a4361839e070418b800100ba0bfc30586051ac20d841be84bd038e22221bec1c711250d8618e907f0d321afc5cd85951e150bfe2ec860b0bfe18142368a111fca192c08c8131020a475482184ab0a16156417f907f0d3205740a986bf0a5e2e6c7cf859918d90bfe0e38893098a156a15cc5890d35017618b860b0bfe01745088fe5057209be014813080bb0c5c09a80011c9649d40e781c100ba0d541b0826f05fd0d864fe84bb13d90d562be927485ff071c46e426f863a182c302812702ba054c29781d5188e0b7c61d41cf80020c5c30585ff0c0a073c40182b904de22b425d8beb11510ae693a85d908da28447f2864b208a31642558aa50a3a0f542858e570e2109be0e381c0839f200c0e7426b8b7640c20e7caf90bb20c5c18985ff2376073c2368a111fca147409882bb1cae0414918851119ed073e00081c1062e071c45684bd116905862ec8160838317fc18981c104de0ae41aa860b062e00540e78fe50232284413582c70d2e1a8481e872506c20df417f88c486fb3e0c1634361a05e299a1aac2b3056a0adc69c8a1285ff2adc0b3885514620aee8ea813084d700b42b982b90bfe182c18983170382073c3258fe51422182409990510aa20dec404803504d619ac36391d5060a30b410f8b95126d0ae629981c10c960d8430583131fca284440b85ad208a11b40998b3b020a12ac139d1f1193509be18983170bfe182c0e081cf13ca09bc2ba813313ad09be3408e6513b1073e3258fe5142211b42e881cf24e907060e0878884d341448af421187b22eca0e0c001002a0c5c189860509fe14347ed81c1154e12f425d8ab717d62a520e0c1350c0a070452e89db1176059c15b812304222abc26282c71e8e2a4c34b869f0ebe1bdc3348a9f09a6105c0c542118246182c302927502ba14bc0ea8c3c838318140e084bb04222fac45b41c18c0a070425e84bb14ce2fac52c41c188d6059c26886fb1ee2070425e86568383491c25d842282d3059c53f4161895a489c14687cc808f032c72b8046823704ac53e40438c860c7402140478bb23fc47e540438642225a000c3170c1618140218a111fca192c0988105020e00046e8852f1f3e054463c400180860c5c00083131fca2844098864b0c1617fc30285290a5e011c2508f230a66472a023c64b0a5e283c7f28a11026204142368aa52086176417f8f5c8087000400a83170c16181412781350f1214347ed82b90946010c6bd8dc10116019c297869324c609a4139826f141e06846e28da11b0e36a46df835503b6011c07681610d19010e18b8fdb02d2136c0b38e1b00ce0c5c0b484db02ce3f6c09a860b0c0a14bc349926304d209cc1378e1d1c1a382470180ed0086076c0e0811b06f90ae600a83170f1214347ed813500020c4c15d832706560a1c166848502d20ae40b384da890b35ec6b38da90116068408180ed20050aee3c4850d0002005418b8fdb026a0c4c349826904e60aec6bd8db71ace361c6d0806303b61c2a15dc1830573052c6e84169824604944e74001862e0c4c00086051102220c30585ff0572224c2e8927502d204d42368bf11422073e5528c590abd05a629781cf02d10ae630586050a3d073e4408883063a49d472582fb05be36dc0ab86b682d322044418529189213fc07d8d031126489493a4001862e0c4c30586050f1213fc0008319064e47ac29781690e7222d40e782b882d3182c3028789062e0c4c00a800123d614bc19384ff02d2340c0e78fe509c20ae693a8e4b05be489462441cf8c1618143c4850d062e0c4c2ff80010a5e0cac14380d101960c9c2ec8b87026a14742368bf11422395c50785bf0a8a09da0b4c60b0c0a1e242868317062617fc00a80010a5e0cac1438327170e171c2368bf114223f94507813104ee15148ea4001802a0c5c3c4850d0a1618142ff860b0626093c297800108da2fc45088fe51f3e0464291813100520414084816920fe1a843928b89039e23142e89275154a15648e541cf863a070a0b4c8a702d2070e66681511bd905a6199831f0852225436e85d9050a0bda000c50d1fb613fc09a8169115e229c3a988ad16ca16940e181cf08d612146bd84cf09461bd46e086a1058e0ae400082bb06f905a609a85c7063a05a46db84e102ae49d435bc1d51999171e45e88bb17520baa2d2c8a716ca359c6db8d7b063e198a2acc559164115962368f2517e1157e255851d07aa04c422381090e21147e6b08d0289c323a405e88e105d622d20b4c5c91eea1c6c34c8ba302d22afc45641698b923dd438d86ad0d320adc18e907f0d5e0c2c09384db02d2073c0ed875b18490f962ba912c85d740743da4211917a22ec46290b1110502f66bb81250246280200ac6050c16005418b8c451686142459c84750c12)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11442278a688c87163c1c384f70ee518ee0fc8ada822b04540cb46398b060e042f586010c062f9a314c5832292160c2f585ad0aa5171e8e5848d0679169629b81e50aa106260c4877c830b06140c18004831306240c18d1c8b3b186c294436988860da22cccf930325158e1288d308abf0004140445388a61b1a2adc5890f0d0d3e1d3834e8a3702240478d2a80eb146c03a45238bb212b464d85b50b7a147a28ccf0d092d0d3e1a785188a3f45ac645451980ce3f82288c27d0c0214ba23ec5f50b7e11ee23e847b006912162cd8e8088a712140058452890b38dc0268f39018a121479a4453809a3ce40628f3508a607942b1928088a70f8c2294503920e0a5c49d445383ca01a42298503043a47d406580d918ba15148eb44539bf60f5c2a284528a0f0d741bf84048a070f5c6a8430b9646036418544e189d2185c901442f885e2d4a268c1a10346315a267c5c502560ab2264c5831ea912a66ff83c7227512162bf8d50884711f408b400b87ba48dc2b080330016031410e407581de01d4373437d8186035c23242539c5e34cc1298e3884e709cc79e436588ea12aa1a9c85700090c462cc8e96861b064c80781b4861703f423242d5933226aa119c69d0471074e30d834b05c2069208dc1b9088a3e54018865a80bb16247cd4015994a16e45d54001862e000402e81d3002a046c0e888ee8237071c0e9401583a6074400a8001062e046c0e9823305aa0bae0e388e285ab181430581cb1a1218140e388db024e0bac25d8beb1199074e119811b00ba000400a83170626182c302860903a6298455888bf157a059c0e58aa917d6491c095846b0d2e1a7c37b86690db22d8c5bd848707e202641b7843906c9074e0e9801506260c5c167c1c91179074e189805d02362b04302860b06260c5c08d81d303962aaa15ec167248e1464790869683a70c4c18b82330f721bd4350812720fe074a15dcfcd0f6908ce0008317062608cc44181c913bd08ce0e3823283973cfc2368bad164a2a940e5851d07aa47c2119c3170236223a0e5c5d108da072a0bec17d1fb6427408a803101ae0e8c25841b386b6479a08dc05d036608cc08d831313ca00040e68a0c84d706e47ed423380ba06cc1198313158508ce0d9805d0466046c00081cd151508ce119800100ba00540d9811b20fe1a5c81e920f02ce073458842338246046a0e5cc590955046e00a83170236017447481b38c0a456a08dc5d500ba000418b860502364564477411b862e1814189800100ba17fc30581d10235047e09382ea8237229c44188c5117e0adc60f88830f8622ec2368bad164a2a9479f805905760e842ac40e18b9608f202ec11f03960174853857501c2074408d416d889e168208dc313062e038408f805d0c16046c09981c9116d046e86f8aac81c3047c0e582b700ba000400a83170626182c127811b152e2ac445f88110266059c554846b20fe1a5c34f86f7207a19a436c8b6309a20c340c58487036603845a6411b8002208408f81cb056e017400a823304d6059c56b88410b92401c08d8a4b02da2c32135c11f00ba072c0008821062e182c46687670266236c84a811b113e05b44754233823e01740e5907f0d2e40f490741e38b821f7a0e5c00103962a220eec35b23e1072e18983170396074e0e488a683970c5c00082ce82533d2c13b411f823e00041898129038e277a094c1c9023f000418b888d09860c5c00a888b000222344408313025104067cf927c80bb040400a831700ba047c26d405d862e000402e810103960c4c0e889da823f017418b80010202072c25b811f06260494094c1291105072e28389fa8203182c87f405d80ba046400a83170626182c2ff8101039611b424b8133226a0e2c0ee880903a6048c44b41dd82461d620e9c46d1cae34e47d98b3b04d63f6c06b81b907462ef20e5c31302020c5c5d44101824604020e2c57f204d05b62bf816c838338fc74082251cb9040608081190c162eb408f8015062e0c740e084b50c76219c0e2850111b1071618e907318ce1d0c362823317350706000831711d9040608f82b70b82000400a8317049e04040e08765063a17246818b89181e1abc0d0871b0e4a1ab426486c5061607747fd8b9a83830c5c00a8001023e04a4080416d8bfe1824828876d0a66475a080c7610ec6238c35781c503a604045b4816c82d314cc1a841298a02340a08fc1190c162eb418b8f2a80bb000418b805d0252047c25a88b10256274208fc12906260c5c02e811f000205a409584a882d3005418b8001116222bc4408b9f08d63c3c1b78b8303f214c41a841298c160c5c02e811902522eb445641298c16017408c8123175a273a08fc8a70246272a02ec5cb00020c5c189805d02d2408408f90fb0b12070409589d9213e278208fc313062e000402e81692042005415e85cb0b823dd438d87190d5a1bb435182d50382047c095812913be27743dd89d702ce11ac6348707062230ac1a9850303c6072c31441c1862e0c4c461416980ba04643058313175a2ab202ec2bd063605640a58638800305a40e0805d0c0a182c000831b057a14a427f81531ee5046e18d81530e6101760b486050c16108c0e0811b06fa017429484ff063e3e14633873d0d3215d40998fe7139901760e08169062e0c7c09a805c882f142c294437d93aa3f9c17ec6970a52) (ReplayFast.packedGroup 6 0x41442ed802d100625dc3f1864f06f21e4a16cc5330bae00b42b9888716b63e8416c846d0f5e00943a647af805a15cc2a785fb0c0e1eba16cc88703f244bc29985d70bb615cc4bb82d92026085c104805b11010b661d088870bb625dc0fc912f0a66175c01685731112223416c91a8911b15cc440c8810a9d222644386c70bb625dc3278fa116b614cc2eb802d0ae622242a6805b22f21d64089849f0f99222644385330ae6153c2c386c70bb625dc3278b5b183644bc2e086211ee2222424f8740911307e488c8fb2910f14cc01685730aa2451c2fd888706f630b415f87bc910f176c4bb85330ae61544441c5871bfd22062c389f68f7b14cc1c587bc90ff15cc911802d0a9e16e42d985ad0f5d21f640f813090672e2438d85c11065215e096887290832c942758827095520ce09f86ed0d2212248a1482b828a0bda413c1bf22fd20962eb82090b4a1e82410c3d708a6404a40fc5d9245d20760e3927e902f244443590e512ad20563598d389023176423687c29013140456c42f18b760bc2402c02d0ae6155c2a8838b0ea91f9e2dd87e690071b1c91c855685e316b417847e7a2f21542178c2f30fce0bc23f9c53504e51fbe14282e48fcf16948fa47e38a720e323efc45307d51f6e274860c8fb312d44ab47d3a44e003a222ccb5088a1baa3e4c4751a011bae23784eb0dd51f0e2df85fd09251f062fa846f0b7d1efe3e38b708f7b066c3ac47b9800209fa3dbc493184620c41a6875888cf172428084668adb16e424f856c8f5f0cf424b4523828a148a3d5c50920dd1e6e10b856c884705d421147938d66147a035c06b15890ed614883b48f1b113c564478ba1ee3f923c1c321247614040b389f8813b3f94325811901391e06235918b20fd062e2788528813b02740c5477f89e614ba3bec30105a51dde05784fb0331143e0b3850e8ee7186c0d242d38fba0b4c5f940c189f603023b7ca15144a28541908a588ecf3d2c12547659522113c54b47639f264a5a037c31700dd05fe0bf82788b8f2cf40cb40b781ea02da00cc0190b8d146600c85188a470064291447d803211f223dc01908f5147e00c851e867b006419e40478032011a134c01904d102ee00c80ba85a7006416946bb80321aea3b0c01912b90b6600c82d88e030064380475f80322cda3aec01923211d6e00c8a808dbf006436f4759803240623aac01916751d3600c92868e93006490947398032350236ec0191a751ade00c91d288ab006422a46b38032395a338c0192369192600c8ba089ab00643d744cd8032305a194c019143d074e00c86dc81b7006406d4035803200d20cdc0191e19034e94787ea81a3164c86040c1862e02bc8e3819b07e21352037c593015e09fa035c44f159d01a67768ee109963862013c53f0b7d009610b919e804703f426640198032009c01191c91049008e0699171003301ac01291e300d2008c00c925b026d01ae324802500d61b643c0406b80d2008c00c847f026d01a603580690e8219c4012806f1fca1e0406080250f1a11fc35940c181a60ca406880c109ea2d2c0e983408ce300943c68821098601ac0348c4884270ad408c823c80df192410980250f1a01bc03483eb070201ac0348023003204dc3c084bd1891084e3388573042600943c680d3062a186c5f9834709fe0c646334671804a1e3401286710d67373c3bb878b0f0119c6011801902622d22324c02523c5033e30d8315069500960128827019e009435b8027103e12f43f787bd0b92049c3c143b9992a321c1128cae83a709c41554025804a084a036c58f07710096067806d0d6619c40e98119004a006410480d101820aac32441d38032034406082ab01a6008c39c831503a6411409b80d3062a186c06080191696065c05a858f0fb11ce601280190412008c3a481310e9a07f43ac46b389e213d43b7874d0eaa1d746e78577097a3ec2338c0d3065205aa324c06900d610a43388c49044a412a067c6b30fcd01b639c875b0032008c0c0813101a60ca406780c100da01a42c880e71076373c63084f301661924002475b8032034c011818102621ce419481f90b22039c41d8dcf09e61d6c40287f30f6e12f4871475b8eb61f4c3e087bf0aee12f42c4912c8eb71e1c2c48833105615dc25e90708e73034406082ab0302008c00c8025041204c439c875901ce373a39cc0190e7201b403480d101820aac0128209046a07f42bf87aa8eb301b40348d7f187e08ac6c14649a0d6192411381888e73060439c86d91b9d1ce60c080d101820aac03680690046006401282090e7204c43a9cd8b1886089c6c147438b960ed239cc2950f251ace35982cd06011cc62758bc28e17460c6d4470382b605546af46fb885205740a9869f8ce2089462d468d986234d40aa89bc81a701a406980d101820abc359868d00d60a6c182869f24c1100e26384028def164459746e78a121f8a069c6e7004e034c3bf85830f19034e373878d23c601bc03483eb06fe0fb406080d324ea118a37ac31b24123c22373c6b30bb60c12070c2b501c11b9618b80af0b260a0236dc3170b2242ba36cc4f102651ade035806f0bb2410a359c06b00d203fa357c5cf0bdd1a7e82686e48d3b08c464b468d80de01ac64d868c8d37160c93a468d902a01bc03690a88cd301648b04401880233bc40e8ef288031c0c2008ce48caf)) (q (ReplayFast.packedGroup 6 0x26ba488c095120f02447dc48ef8e260e1c72c82070a3103063da8c690232030246bc095012209fa453d10519011bd62ed85848db30a745a082808b8f16148284493870e1cc218dc58f21362262149c2930636131425e84c31472291c36c8a5286370a4c25e831b09262ab40e388de89270c6c14984c3098a124c2e386d90c67071c46845c78b9618ec2ef871b0d32229c476449395361b6455d431b8526130c25e84c50b9618ec2e0831b155a2b4c58285df0e3a0c7c63384ff0a4e115c5e08aec8637172c31d846d09f2124c1098080852718ec18d8921145e171c4bf82930101171e18d8a2f0b8e071c45145c7863602042e390ed148d171e18d863b0bc61c742e08e2b1782290218dc31b0b8e18ec2e585dd0e321a8c38d869901023fcc436831f0c65171e18d863b0b96177438d8699114e230a18dc5c711ae18ec2e585dd0e4a1b1438c86a30e361ab434c808121ce18ec37a8633221a0c6a37ac9050dea24ba2e3c08111ae18ec2e585dd0e4a1b1438d86992166171c67c89588b8f176c31d85cb0bba1c6c34c83030b8d235e31d85cb0bba1c6c34c893911ae264c886808091af24e431d85cb0bba1c84364871b0d3202048598fe721ce2ab408c81f909f2211c389836f07022a8c46b8a9a8527178c3908685052607f411c815720e1238e0e4898e91b714cc61646338b96439c3198225226d171e8738fe703f2046427c8317108e171c1c092390e81235e03b844d07a1231614e883103392306097812d0ea922ee1d68cc4910b04940938884914f3fcc04047f38a661fca44ac313236d1d8601587608c93146c324488f8afe45123d0c57f0f41080630d8200891b123444742e98b060ba243fc03113dd1cce2fe89e28a3714d443f44718116146a1bbc47106ed1bae0d08b9103463edc5bb46658502199413f45ed8c2e17b21c8c5cb0721138e14889a6888b17d4271431b8636261a09dc6eb080a035c09d84448a5716fc399848d2489115622a852a9127053470047e3873e15c23ecc5f51f4622523e6c031073e22ea2cbc39d0baa11b467d8bb68623165c188464389ea2d2c0839296822b181c2fd85bf23960452060c36f018118ee2bb863b023e236c48f463b914e235c2b988a70aee1f643e6811f0fc6190c31d47d992ce427c4a847cd8f9a229c08f8893118a1f6478348938f9a13d42bb88a7112604cc4ab489391261f8a3ecc577114e15cc8a284bd12ad18ee2e588a70ae61f644608f0f0c760b62460c7d921f52296300860504f1217e27c8132856309b415847cd8102217c453811f0ae615dc477885f0f9a229c278811f1181217e42f857712cd217e453909f0aee254442f8ce122ae219a42fc8a7213e15dc4a8811f0b8215cc42f891b178e22923e6c7cd11c61f8a3e6c7cd0aee229c08f857311c623be50d82d90c85238e45387cd24aa181c09988a6919b130c46646438702190c48f48a5899e229464c46438b8217dc15a86a10c860b123e6c8a70ae645143e648db914e235e2b9914487070e0c02b84988d2b077c61240df81be1a5242bc5b910ae1d52466c4bd1485231627c88c18baa0e742368cfb175912c60df84b0917b00c445dc477234d1e862ea87a08ad30e1c2b448b7862e164445b48b982563f4245bc6e5050202a491048b586021b1c1a648af8dd62f122c6c99f0b1a2b2a456c593149d2136299874c80bf213402f8cd1077a337a455c0f721c1229e2ba8577128d22960fc836f228d226e02a8b4a912f162c4cf489588ea1d72449c5cb056a049c25e9006911b0dec35b4889862e2f6a43fc3792019205e7a688168fbf1f7c80948638b122bb2412c05300ae06723f1c57712211f362bb87e28f7b04b409786ba8f6f11e440f475786f61ef23a6c3872019190e0fc88868ad313e42b9858f0c862264096887e881313d430d8f6e86532ce486987aa85b3162457d411f85b2047c278802d0ae61764099846d142210246528bf10a660dec36e8759220e00ec3db82dd0ad1047e2bb811f12cd09a660d91cf0aa5085e1a28529065214ba08fc5730bae14cc446811f042e15343a691a0842f047c44685330bae00b42b9821704d20e7426cc479028a12b210bc76d00b6209208fc88d0a660b642ed802d225e085c182861b023e161c2fd86070c12163c2c887571f422d6c90a917d18be014c29584d90eb1047e16c85db042e0c1430d8889111a14cc2b9854f00b61f348a08209023e0c4c2fa84e917b51f3644685730a66153c02d88890bae00b41bc86b3023e009423e4217911244bc2998573042e218c2a74217911a1b1c1a685330bae15cc10b835b216a1ccc80982e70e81047e8978575127e250408f8924804b14cc0124217805a016c3598573069a1d643e682170a3d1f362b687cc911f042c8e7475791121d5a446c573228e409c2fd8533005a223432083750d66009428f488da25e218c444c4bd098a24fa431c58721d51d5e2ba875710c50b662bb82d8910f154c2ab85b91ecd1f662bb87d912c122062c8826885b30b644b34827818a2d4a40bc21d050a09e23f1c81712c11ebe8828dfe8f27031406c8462881315d44a242d988120b623a6c4530ad110262eb8573073a34ba16cc2d90ae614cc68f82070b22153c82885d7005a1d342369223070e1d6401a86dd028a102401d882712d91d3616c85730a66347c10385910a9e) (ReplayFast.packedGroup 6 0x1fe4340c58914e5168e04085cb1f8a168c2ed80811362441486a45a3816e0a4c1a2c61b062a176c1808344883f0c8491d43918256168c73b85dc816f02dc31d841f0722251431d88a3010204ac0f1441f8c76172c05b841f10c630e220fc63b0b96177c38d86990102497420f858911a90e463408a3a8383113411a416d860229fa05bc6cd02da02dc2618a52816f172c05b83810c76177c38d86990102229c1a885b9183905b605b8381127e1b3431d85db127a0d442dc85b30b5a49a449081c10522178c38d87210d3218d41c88a5314822a4c0b643918bc61c8431a871b0d3202041c889a30b1205b21c8c39111d52486490863b0bc61c6c04086991526435249ec63b114e24f249fc57f228d24f6882892101022a944bf41c18602070248bd10518711d0e07c8280816f1b3431d80b70e861a0449f4743816e1b3454a841f8c7632021dac5891ab908d62ed8234816f342c5208d0b016e164414983130bb642f41c58a0d24f61b340408743076a2b2c31d85e30e361a6487387210d92176c2c890bd06de117422883cf07a20e3c038822713850ed668586cd15ed08d61da828104f2026414e927b083e45b411a47438e861b3431d8917097e227a48bc93d0b12245a44fc9511bfd1d0e3668962816f1b343d7896b052218ec2e080b7097e1d0c51989cd23651d0e4cb8c80816f1b3422e89650f5e25ac05b82910c761d0c4b8897d147e227c51a81fd089a026c69949718b96177c38d8699221a44f44bc474393ce27cc4e28aa70e8525ae4b286cd0c7644144b5912d12e225e654084bf190225e2540cc8112f925c6366845d0c760a540fe8e3912e212fc64089cc92e325c46408a3492e31134540496b8c76170455089e7154e2f4414a896b097e25c2553c44d226227aa552c1fd13ed2a8631d912b225927ce2c489f2922f44b4640891d097e245a4b2c63b0d9a259254fc63b153d259651485db153e25946408916953f28a48964a9d9c7e33041188e809523164414046cd89e204cc2ed830109e20a4c30d86cd06262f6c2da834d24721242366c63b220a1b345484a958b122b2c25f8af6952716244d14a9199022902366cc81147211342e08c810d1e25fc45186cd0c960dbc6b54a81990228fa4f3c9f3097e279a4d1c08111aa3fcc52049978b12162c4d1899694ff48e4712417f9e9a08540bf4a7d8bb216fc25682df007529be50686cf018a0932413ca05104e0932534c58510620fcc29547758a7e1dd43aa458d8b1a12e48a145538b0a154a3edc61b0fb501161178e54807b35546798dcd1cf239ac74d803d045601124cac197033a014c50c44dd964613741144503932a140a3bac0c9012a02fc06580cd1ae23ce43ba41f183e21d54065821c94cf02543ba447d8eaa11f23bac02d01221dd252eca5d0b7d298e04a8091017e032c6b7477582c608d43ba4a5d83ee066a455c8ab0f2609f252dc16500e609f23c9c7931645296641b8c93044a32b24cac29b132929461bc831a949f381c0d242b180a60ac24cac2951329146608c849389261462524ce6b1c9a459411287e91d3528a62c5858911f5289e0ce8a27032d1c7e2298a2900fd19f638f867d00091b46368852e8e0300d438081050955290e8618051048602c421880c7215528be882912c945b0d4c6c04a29a3d60bba512c1d11449289e02a8a18944b071c43c4a2398fa28b2510cae908ce2b9a4d1c4bf134527560ae815318c510a64de814d186106264ea905704b610a20a8c1510312315250bca1706420c7c52d4a17942e0c745134439a18e10e250fd0d1143e3b141d78ec2943f0ea41dd8ec89433067405a80c31f25285606c8b6c942717d48114a0da19209e2504ca29063a0c7c50c49cf9e0a273a500c6170bdd1f6e2fa87da93f33b3466683b31d9527be8f89270880317f42fa85fb0076317420049cd939a28ca4f2d1f10746276e4ed84aa884b095421241a38342068c3f28fb70c1d277e2978529139703f42208460912737344498cf292473d6c8d380311e811d160dc84ae883314bc293850d18c10f1e04d892281bf037c61743c1899633a20a8c15702a235a2074c9df13960f341e083c719a900e68e8803901d21d1220ac415083236ea4f1d1ff1941278661f82251881277e4e589df07860eec67749df99b60f2477349db81ae0d624ecc451089a25324ebc4910c0e15524b2c4c5098225924eacbb51a35272e4e589d5077a0efc67949d599d60f1477f49cf959a113c5704189829631b206fc189044e037a4e6c44f146920ee278883a93973bac77183cb19ad27263438c15068d1a7634e9059191208ac71d469d9caa1a74714470b939208ac38549c99b3205346ed49c3992e399c1d98e68938311341b8809b1a9d100621d840680bf017c200474580721d124d5c0fd16690e9e326862b074e18b24ccc99913560f2c1de8cb8935733141df8eaa8f531ea44d59083197d0c461888e9b0b363bfa4d5d05f074e32e24d3c0d92075267e8fa82f293333af465f83c51d4d0d161a5834517fa0a1c599498f8bea13bc5ed48158eaa205242bc747070e215a28cc7130e8e0e1c27b858f226a430c02985191cb202c406380f708163daa4b0c64b16721424884852692bb1b940378283243125162c48a408307483c0c1907e9283162c61c493f946612fc51f493b82322ee2492c87b0256))) (q (q (ReplayFast.packedGroup 6 0x2142c88313007a09e2090c5b90b660482125c24b002601241c0863b010a0bc62c88351054a16e429b84950d9e2812042c0851db9092e31d824b1db90bbe50286cf1771092e0098049070202142c88313050209e41a885b90b6616b490c80c50d9e0d1c3018846810b170404240a9897a2c22024c0490a8502168828690809318ec89d84bd10c500f61a8853723fd004e01e806b0bb6004c0248315010a02a42c890bd12ee0e2c1bd82ef0122099435b802f0c1902a601e80130092176c042806b0c76481c3ca84f910462c942ec8bad07160dec09686b30d6e1d541fe8a68810b08044e58bf28093004c02482a50bb6164485e8b53062601ac17782f08093004c01e806b0bb602140248823240e02a412542e188da0dec40f813a8497176423690bf041a45fc28981450fae092c29983fd073e275c1c58034849716141d1837b110d04ee1c5837b102902a64578bc517ca0d7409d4049810a004c278861b135614ba009c06b05e2004c18a80490b2209e4140809520fa02a42b5837b0d6e1acc29b829d10964804192404989f200f403585db0092208c59285d9175a0e2c1bd812d0d661d5440a87c10bf6480491c883c80930124170401385e201ac2ed824b0b220c4c13c82810b52409c04a8b470a66175c56a8f3306f62d4c35980c71d2a1f04203801284970bc401e806b0bb611cc411846d091614cc12589d6891711b419c85850c0e221c2a892230716207c3ba447380d60bc47f28a110c96168c098802904950bc68d5803c810b00f42c68212807b11cc18a803d00d618ec2ed854309f21ebc2c882a5217a02141c5837b0aa64804177809104ca1acc306814505e2122c46d42f18b0a0fcc1a082f08c1b229c01a8d1f07fa1612177c591217a0a9404282a304fe0bbc2c292168aa7164485e837b071617d443f875108de229c3ac86a2891700ec19d834c88e700f403584730a661ebc152835116a602142a182ef8b220c4c13f80950a660d442eb8f3306f61acc502907d0f8248043e38f4b09160bba2a1c63b225a218c268d0ed010111ce01e85db0f5e164418982a5054642f42c28b53242e09fa01ec06b007a14cc2eb84d1062a1ebc2c8827905020d4480080a9053a0b5c1bd907d0d661f0488383259a72189c308863f0c46023c0d190f485af175c1c6835b20fa15c2125d23907160dec2eb85330d661f04883883d0eae092c1fe404989f20c542eb8533019e1f743b982d7064a0b747de87c108ce01242a185fb14ba3ecc239876889a301ac01e85330f5e1644189827905020d448008b4716a60154063855306f6448c3598e950027031461680130c4e00ec318906909a23f3a2a9d141104d150e30d860d0fb6480441e43fd857e0ff2125c5d71f7a19cc125876703e618bc24f8d74807b01ac2ed803d0d560c543d7859104f20a0405480950ad60dec359907d0b0a347c82885ad114e47fc41542e1862a13e430d80cf0fba1dcc16b82e105ba3ef42c286430a86154c2dc87bd10e5150e2fd838b0a862972355c5db0b521eba351c5851a3d190e2a885b30c190ce62368bad18460ce22eed2010075168e7f28a1108da0ce628e887c807b176c2d1803d0b0a22da01ec5db007a161431d8ec0807b0ce42d1831500d618ec2ed845d0b0a3bfc2c28e9b1c9a06042ec803d0c0e1d3c2ee824b1cf2094432185531dd616e429a87f323e60b8c77d8e6b081e089447d46438c0e3d8c92585432472224c0cb82db028e212c7c945dd803e00bc8a086ba807b17642c28c27059a42f42ee8551175e200c92587f30ece0b8c01e45dd8b0a42f402a92208b47176c2d185a98b220c4c13c8585217a414441342f185e215422d1c63b0bb604d42c28e9b1b9a21d414a8a9e8a6342f42c3821288cf13d4321876286bf05141af433991060ce21afc4e90dcd0ce619c86f50aad0ce60358f6306720c5427a80cf0ee645f416b82e1239e3f4c44d8b2a8673450423385910626209c13c42ef86720d0417741b386be06ca233c36f1065107e2ec913f17750ed6180834c80d701ac4a28212846b4414109c63b227501ae03585cb0c76254461c416d8c76245a05bcf33111901ae2e580b70c7602040358293076a084c0b684670b222fdc90085df0e321a8c35586f718fe15ac1c08a951ab905b610980b705260c5403580810b9618ec2ee871b0e321b8c78886a308ce16445fb92010d561bdc63f856b070205b411a85cb0d9a107c578416d816e02040358293076a084c31d84670b2248042e585dd0e321a8c5fb86ab0dee31fc2b583810a62164414986f718fe15ac1c083150bb609e483e816c8ad713e41a888c1108d084e03580810b9618ec1098bc4846b162422782348a630a4457b85891bf2113456f4467a20a35721dac0b70526176c3be41c188a2119a035c5cb038212f42d1806b06a214cc584863b0b96177438d85c101020ad42d1806b06a214c42d4856b08d60ed457841c190c61fe2035c56b016e0a4c2d18591010248045fb863b0b96177438c86a30d56102431d85dd0e361b8c2c880b7062e23544318b09038a01ac5628ae908a22882035c235038201aa46ac36f0c76177438d86ed18d246b457846ab8b6600ec1a88d1f06322cfc89b834d20821aac31348a78b2214dc3aa80a9140915ae040863b016e168c27785cb0bbe1c6c3568e45023215ac0af8ff70d9b) (ReplayFast.packedGroup 6 0x1f8c5714419853a01fc06380fb1f5a10021f3c5db14a2004a1eec5cf22390dce2fb90ef18710c360fc911120e10be65d5874d03f215cc8e042d18b9a0b4439f8f7c85af11b42e8911323320dec4f28cfa845f1a8435a8182845b3ca48bb420f840e081401a41d985f6174c18241cb8b5a16ec16b921c809f32cc0278237045e3942027cca9045a3242025c6010c25001e0b28007009603ec75181591b5a20c40278f548097001c79c804b1b5a0564751404f87ba0c1c7518d451d423a741b98e9e800f013c00384530d8e072c2c085cf07ae15ba0e5c04d1e7203ec363858107cd001e0038573009e173c2f58601210d001e0278165039616043b6883101061cec07c82e303b2083c0ac85a91a96001c720420f800a369c0038d8483b339840ac8d8e839705946a68e4303963a2c0038e631daa1ba40a982e31bdd072e3f48898800f07640038225041d013e0e580831e72013c026862883970be42e981cb02ca02fc18685eb0c02180c302814108321f64418430d83960be4063889b1f0217a42c1830c883306740cc810716b90c3607d8307143e0594418870f0e76064c00e8419061a0c5c40c88af116f074454c48af9286266c54b8c0313d50c360b288310619226e2e9889b0bd60f74711870e91370594301860502820664418810707ae444c5ae42f98396059417c87e911360bea453c4ad095e11d47ab489b8c32069217cc73b167a064a0e5c1cb24ea072c30b816503aa0c1c297852709d2160c418873b213a128c6928a1f119d072e0b2838d05f218640e5889b0e762cf45468d251e7e075476788ea9137186400e8beb0e1d072e1c68619026a1fa41a3860b0395226676a81591b710e3693f838d03922ae23cac79517ea36da3cac15902ba311a3b6c0830e1e20c4061801d02921cee39d814b02a636da39dcd6302b237b2374ced502ba05640a98ccf1b721cec6f7439f873e1db221bc6050c020aa4805843704fd16a60ac8e868b4715f468f40e9997a330c2658c70807303a4594803889870c9c01d42ad8b8a0ab225ec59d0b52167426188cd097a047c817871b0d32176c37489b123de168a374c59d0986233408f87950b22168c8e081f9038a0fea261c59d0b52226437444bd898612f44aa489983f2172c87386a10e4a224e31d85de8dd31e54009909f07f5167628484e90b39129624e84a51e890fd6250849b1e8903ae07586e907e9103e8e58c1a81d7103c075443582b610d40aa8d5a817b31240ac815d0179223614d82951315221e0a98de31bca34641b98de0838727540e146fb8df61a72441ccc9075e332a43ec0d921ad1a363468974908f07547694841845a32c241bd27b1c0e09da3a1c1650e86020a419c08301f614ba415c6010bd2155a413c58f1e25054693081510e4608dc116814b18b5208683b8da4822b045440fc387113120763898114902f180c7af47f980ca1a523f7cb230f891f7e3da87af17e104862d68120808f0e141ba804709a91f661c080850a9d1f5e3da87ca8fa70c5c2c980af09f63fd20c2c1851a5a35e23e5c5910cc91f062dc85b30a6a08ea3ded051006a081c324423b8bb21acc11d8034808f051435b804704391ede2c88207071642f23dac5910a6e08142aa47af8b723ccc0cd47ab8a3a3f523bec5011ef61ed2320cf450c811ade2ec86b68ad70e1c2b54775a2de1d6a3b3c2c120491d8e2e98a0089b704ac5cc84da85df17d45f282ef05c11d5e23785f521e6443a3a7c53f01091c662c589928def153c2a8805b0a3d1b9e27d858f1fe91b4e2c589048d9b23cc0958b0a8d77489c25646b997da08a41b783f10f9510e621c845c85db174c3e982ec86a700141a9825b1b3d1ade160922a8d5711746e443778a3a0dda351c6010c120d2a334c4f9025e19a4439464389764172320cf4b141918c604a809104f918be07d843a8c1b02bc18b84fb17fe066408391ce8b5312f426189fa8b47130c25e8a768b1b41fc48988548aa71b4c35c819681a706e40694543a1ce020226dc1671f49123625f912c80a30144332448b96722f843d5447380621eda174c2e90c71085e2fa8f5b0076111c6fa85f90bfa06fc29785ff050e486c19d8217005a16dc25185ab065e0bcc00d8a5f07e60f6472585610b090ff6236884087c715fc3ef439f87c620821c6c33110390d760c084da81770afc05d42d78fde0bda051c4b90721015615a82b71229004e2ed806b0026045411a80550a663ccc1a8837b0b22298c35981c51a3e236c00086d923b9015608a8533046a0d442c881c5002601ac00091410bae199402a82d7071a283413c835b01460abc10c8570864b0c5c4c742ef8bea1d442378be512e61d5a125c5d9028a11e48bf423b828a33da0bfc17f102d01460288a6e822b18ec16c913a81532c2425c8ae2809303647c7403d906e2964642401380d6004c01e80490a6624fc2bf8641038a347c30385fb06ea0e042eb8533062a1d3c3ac86b3091a04540cb87d91431012600980490702444c01e40858b7223044394049807a0214024833b05a6092a024c03d0092021418c8591062a0a0413c816504763d34054863b0bc61a7438d86ad125e22840404085807a01242c8808504970fec2a14085862a10243ed85dc809318ec0548a2e807b004c0248381007a08d42c882a506a214dc177403d802601241c0824b0c76)) (q (ReplayFast.packedGroup 6 0x180c2fc85d10c72186407880ad064e018408b8211081e4754036816f132902b607880411e7e181430185f90c0217440838d210176045c2a791d5022602b208bc5b91e7a14dc3ad81b50e29041e79f861905f63d52056c0f100ce010479f86050c0218642e883d70a8a041c02784ab055211e40b7406780823cfc30286030c0218647aa806701e202b42a785b91e7a14dc0da8715022d02b607881f90ba218e40568f3f0c32180402086050c060dbc1bf8545020e12ac234847902de289c51481190c423dc437782cb090e27fa0b7c9111101041e1cc8f3f0c0a17e430086190ba23d5424f810681e3010479f86010c323d542ab80f11a1a0e142dc811785f634843ad40679e7e186493a88608083019c251804100ae013405e40419eaa174479f86190c0217e430283990936019c083839b0c0618e493a819f0082036c60d801710fe3d5c397885a80833cfc30c8f5500ce067c17d86010ba217e430283990936041c2a785bb07ea128c1ce92750c0605c48bf92330082045c21186cb02de0c8c1ed80bc835b2114391419f9e7e17e403383f5041105c606481b9022e00d20b7c5bb041205bc7a691ff05ed05be52d88ab07dd041e1c285450b7e45e417d89110d65019e24d84a3073a0e6c79f86050c0618042e886390c3249d42ab80f11a1a2b6c1eb83850b76019c0838f570a2637d45a9843701aa0934332821d05ee070a083c36b1d2202f2033c3d51e7e17e430086191eaa128424d84a307a60f5c8a6835b088e3484033837f0702042c0788d0d020e00d417d85bb049637d417b80d505c9042e2a2840e820f03c43a4406787aa3cfc69086050c0617e430084a10936128c1ad819703721b2c8bf80671e8a03c629b8d0c81df10b41cb8bcc81cb10fc1ec871081c710fc83d40db826a04c4085849080f3036c03c8c8f01c637640a5872f1b19038e0718d8d02b23972071c079191e1bcc06dc0e31c9e03e406d40e381c6166c72d40e381f6036e647807982ba3972037c6bf1c61019e23d91db0069018e3da90510b064502020c205040e11f201fc8851192048c4f4402390ce048c48740118d660bd2004c5b31e86005c2c880091a3e153c1bf801102f610ac14e86270c9a167c1f940118bfe004403f8f03018a03c413e40118bea16cc2d583f300220fc47ad84210c3e19341d8856715c5004601d87bf17b20d32004c5fd0bea005c2068591049e002483e801104c6152c133852d08763d6c32a90170c5629543138411008206840714011801241f400b85ff0b6e16cc2d585b5081a1644127858106fe0de436c8a550c22188c0328011050210443e3803f084201e432681ad01c90046215826500cd00262d98f430bfe17d400b8591049e002413f8c0b068606bc2158b4100761f1c31286110482068c5cb81db0c1e018c61240098bfe17f42fa85b30b56005c2c8854b246a0044004827d0a5a10ec7ad843d01fa195406d802314aa1894143857102de0fe2033c1710c4d002600b85910b663d0c053824f001217d42fe854b08623d6c0bd8e5316de019c5ef8be30dd62f74077834e80cf3ce40b8400982f63f2432a803b14aa189431381a101da00243fc8622802316442fe854b246a005c7298b6f0bea103406a80c301ae067c0338031218647e4205817b163e10c432a862b0c4e183c31f801101da018c184406781aa16442fe854b246a08142d98f43002e17fc2d585b5049e083c033817b020e10c4037836306960d1c83484b0820f067c06b80c301aa16cc2da8fc90caa0db401d86250c4e4a2458f80ed03c21a54311406f8a9605ec06b80c301aa17f491a843106c61dfc0378107163e06dc52a86250c4e0fe4328864d06662e320dbc0c31e71041e85d806f8b5616d428240678a9617f400b840d0b2214b421d83f10caa104430f862b14aa019c0209092802f0c5c057809717fe1ddc083801710520c9437381b723f6035406b8401049a1fba00bcbff062e1ddc083801700de38ac60d4017845217e45ff83170eee041c04980af06a2083c1bc8017238e3c648528c1086a32ffc18b8777020e025c372860d0dca0a0c18b8777045217e404b84dd243108a62fc8bff062e1ddc08380930b5e16c42d68f43045219241a885e506fe1d742c2460da0163e4a114c22917fe0c5c3bb8107012602bc1078379002e471c8528f9284532ffc18b8777020e024c04b80af00de1f14107900b002e3e4a04bc0970452152c8e38205040e0c5c5ff8777020e22447f1456ba14a3e5204bc0970ad60c5c057860d0fad08a63148097812e02fc06687dd045118a628d83170f7a2ffc0838776845308a48e3837f08c9184e2e190dc8b5313dc47745818aaa17ec2df456f85be12ba214c5891595086e4fc821b110510667348e97045633aa08bc5b90b76045a0e1c3270d1a070a1a9c42906a628b21d3c01f1635086e1e483b71d9106ae412820880f706ac2b78021083200c401983a70f8e01ec10d43a7804210640d5862300ca15bc0198627074e00ec8ff8625194203b40ef8fa10346093c61243a7804200c401983f104371ce430f862b0752193a0d5c56f004210642fa8031006641f43438c150436189431383f90076035406c8ff907e23d6c39c8f95080e187c1d3862b0fca10340338deb0356312c208456f804210642ff85f9006615bc60a83f913921dba2b7c5b30b56) (q (ReplayFast.packedGroup 6 0x7f4119911680d7001c56e4047808e01ac0038a8a80d7025c03589d0812f025c5458007008d025e4e88097013622c4091811f13a2011c50d8a710b12078a04dc09710be011a04bcb0521da2742023c097160a29b404d8047151629ac2ba89d1072222c44fb85890b1629c400b898480d701ac49640478136025c5828a6d033624b40238985052a01dc11c86830d32454c4e84047925a066c04b8b0514da164454385cf0afa421c36b89d1100601dc09383f3008d066e53685791259026e4e8809b03f22a1c299892d03fa26142d1801700262a2a04dc9d1013622c40fc819b033e2a2a04dc097160a22c40958a6d0b22163c04d898514e2493c691845d1381026e4588097160a29b42c8858f130a29c422e809b06e21134002879d1b79067e8438a868337025c5828a6b0c760e444e84097950e066c5458a6d125a15ec04b85e30e361a644e8819b151629b4496857b012e178c0cd8a8b0a6606840fc85c10ff61c7416581191782191453885a91309025e04b8a8b0337174423687fb033e2a1a04bc4c514d901ae50e82030e4a1b140358a6114464182035c5db143a2a2c101871b0d3244344c285910aee2a1c3fd8ff3060222c404b8a7100d607e41038205059204640938b0524aa066c4398a6d08ba152c93641ad8c32288a0d5c305133d06865d58012833f15f41ee85330bd63da42fc861907160dec3ac82fa82f30a6c61b40078b06001a0b9c305002105c65e884491da505be0e788d3097623820b1c1411f422ca20a0cb291e4605020a8cc9f1cda08c4716414186ce155208bc5d92415042e5af827c81e31d341c38747010903be0cc876901ee03ba060c4591f0d02ee6c48d9b044e314a03cc46b0181010608f804080db1b1c3a1404782163152020d02f0e4a1b1433a40378b1626ea008c06d0f42001c08b804100da01e4166800d074a331400880371a92054473a4041801a0d34036804102821adc2ec80530eaa22047d082090d663d14179849f07da1cd41f5403780220034662806d008201e416683a5210a352401b863d1fde4122008c0bb00da00345ca8141069a17640208047003e00cc8288f450022083424f8287163e03f41f64047828201b435b87a10082011c10387c11101011e03687a10282011c75580410412015c5dc8db51612120476040bb80da1e8402081410d6e176492b82f311020afc05d82090c0e182402b81ab026603c20a8c677006d050603687a110a501b644780411bf600341a68f3501960794023806d0a9e164482a87410bb20b9c2df849f07d501b60208dfb001a3cd406581e5000e1f0402b806d022f047c58c406d998a36d40ad8ec08083451456d8013000e2c62006c00700822b6c009800d012a024403680fb8b221ee2036c02d012202547b081630f65003607d8117070a0f5c0208007001a03e418083050bb2041c03686010c0e182494183471f82229a08bc04115b6001c009811681f7010456d8013000e03ec08bc93f163103ee07d816500822b6c009800707c20e1400680f9021a19cc08b86010c0e1a8c29785031cfe38d473684251a7d045e2a890270b4a1f0410f410d80022a4207dc04115b6004c00387a116310106020804d1e7202fc3aa810d0a9e181c099860108a61e8407d8073000e2c642978116821b01040268f39017e03ec06380c300e6059422987a1000e0e0426a81e7239e05042838b190c7604342cc88451b8e05e44228da31b5636746be81a105310506003804d1e7202fc02083050702473c26a81e703ae01cc0b284530f422c64030811f1b6a352473a872b1d05010622987a1000e01040a0804d07ae041c0304141809a01041eb8107000e3ce403983011f5a021a08bc3fb0621043625e8310820f00a401785228083114c02086b70f420134003816500e62d6c0008061102e04cc90a80db163218ec078c8451b6901861498b18808300c40148453009a001c02085d9028a1acc17b816500e60c1401791ff066e3ff45ad40418602001e79f8f550ba21864003804124d6051417d4041800e3cfc2fc86010ba23d5493a80610b4a03c422983eb0082135425782e31ed903c62ab90870aa20e140f84061a4ea174431c8f3f00c22d7430c8165028205ca036c5570aa20e1400680bf0ea901860038f3f0bf218042e8863924ea010485085511836001c1f687a124ea0fac1bf85d11e7e18042fc8041070a186430290a102de2f343c9863902820182020c3eb070a0dfc1f6844108c602fc45384d50eaa12747a28550800f3cfc30185d10082001c1b28b7d00da2cf2056cc97108233ca036c0411e7e180c003847509be17441b28b7d021a11141ce8399073649d431c85f90c323d5417182db109614dc3aa84d5080a20ac3de833d1416014c154814100cf06b44b181c910d9001e0208f3f0c0a18042e886191eaa001c18c8067095649c479e84790aa2153c0b7838505f6419417b4067820e127c79f86050bf2180430c85d11eaa0b8c0a282db0b7e14dc0338095003602fc06589071e720a9c1048a6680cf14dc7aa8f3f073a01041cc92750ba218e430286030bf2186426a882b022e282c1078c1b055201860d68860800f019c03085d10c7204d4003879480cf3cfc30c806100ce180402085d10c723d54302832705be0b7409a84ab1e7a11e42a7816f07ae0aa40a840619e7e18047ad80410c0a) (ReplayFast.packedGroup 6 0x96419f85e10c323e040a480d501ea0aac5ed8591085e155205cc0f501223e042e8822d0bc2186400e847924d63c9c05884a70286164c15181d3166202e204fcf8104b2174411680650bc203340a5833f0282164415282a304fe1af48d380eb08ea11b406b809f0176037c84e8744817702f40de80bb0a4e232c47581251b9505067c082590ba208b403285e1019a052c19f86190bd6083485f80eb003a11e49358141094e2cf429f853d01be0d040d784d70b3a2d541ca8154835f17848558513035e14840aac11d082a231a0a5cf8104b23d442e8822d117a18642f585410282083c85f80ea828311e48df40cd9f021744116806505e6050425784a70b7a03320a0c6190ba217ac2a48f81045a05045ad8a8d0179050630c8f81000209f41a3828b037e0cba066c5d10c3217ac7c08259045a17843fe854b08f212740a48fc1068e1e241be80b9823a2b8a032cc9d24720a74041870f0d8e06ec061801d0292052c1128d8702a63562010c5d100d63e0401381550041009e28e8135074647c423689da804301ac01380050ba23e045db80bd093e128c05c800100423e0430c85eb0172019459e8be109ce1784066802f021e16fc2a087ca819b18647c0814901ae027c5ed84330a4e13f205cc5e10172052406b8cfd074502e60188b5b0746083417940658186031c11f814880433e0412c8021093e009c5f086190ba217ac03280b10172090c07a8b570199008600e802100eb47940a440659f02096459e8be1093e128c27385e1004e2edc03286190ba217ac00080cd02f609c405d81410682149c27e840d00ea01dc571407598a23134627812500e903362f082f3068e3f0402cc10f0ff9009e30c85d10bd63e04590835b019a035c22380590bc2009c075c1490179009e23c84ab021e009a02cc3a700b21c02002c5d100d6001491c862301d60d6c10582732529082e91c820a81d748e42e88f8104b500162e8806b1f0203ac002825b841608b61688134800b327414e88310d8e06ec6c580050696096c6bf40eb81d60556041870f018e388a075cbe1045a2ca41d191f101ae03ac09a835924ed03ae6c88c411b32365c6ca8d9b02aa145c6ad80eb167a132c6b6422d8a3a082e620815d1b31075e29f87c2834b48e4418849880d70d9c03541758d3a0564179414d85ca1a72035d1711f0218642e885eb05ae05d40a68315034a1174035820b03ae07c63e48a1308ea0d920ebc1d7024e07c2105c4510f1907c625b820b00ee1df456c41d78c323e045688aeb148a2bfc22780770982173430a8ceb0632075a0d2c259062a13d430c820102ea45c45f9850b08c203f40d285530b3a0d3c7c08351118a17442f5822d0a921bea035caf500d61174582844d00ee049c092820a82eb45c403dc619062a01ec2da8194829b186418a8f8106ce2fac2e885eb0ae627b403b82d713fa12ec19b819513ea11341b883d10daa1b8c37681f118d2120c24483f1140611a408c87c909de139459c81750292231422e814c86cf18648ad407b862a18640ca84fb0bea01ea1b2c5490a8e14f42c0887f234e052485189ee86c7056c61843518756293a1a7c5b50bfa01ea1a5cd97000a364c3238d9080f709647c0807b0b560c54491803b0aa647f2139c10504e6472a19bc5fd118a193a191c5d106450cce18a8f8109ea08040cb81d5167a02f2191d11308da46641ea82d086130a541e3430786ee290a17ad21f0e061c2a172c2f3086a0b940a7869e85e71d4c4f08231045635fa172c435209d0b8614a829b13250b6e4a3829513110b462368cfa8297221c6f3814b1b510b3651288e310e10ad615a9181063e40b411282d085930c1c4188bb6841733ac4188dc883bf049c30941878cfe011a081c5611bf502567608093012a02447108e791aaa040c70082e305be39ac76a81df030e082c6e641879d82040c70082db012a39e417182df0126477c0488d550052309c16681870e52306c27c846d0cba34e20c3ce6b1c9a29243448c0c820702446aa80951cf2024c71080291d820b3438b81030cb240ac7f681871b9a0b2416e8ed523be28ac606818121323932164c0931c421c5c32f8fc70cb240ac04a8e79005639ac3458a4920a61bf20c3c2cd0126388438b865f1f8e02446aa80951cf23b040c3866323be0b746f98e6a8367153c8ea85d90dee06cc01a42bb8c2e160c2f581d90be500561c38493002a015c15d42bd8e3a224a15dc0db09310a9e15e84da853f07f43c342998b8a19bc3c385f7052207e435a8e7304f1049626084bb1609008e0118125024e21720a6cceb1bfa05346e441b78d221cf431086a721e20a7c0db4287975a180c33d426b89ea2222133c2e92226084416b426583f20464389801284c70054009425f85763f9a0d6c6170359041e00e810684bb17d42b5424f873e0712125cdfb106d09061c087de846714ec3cd42298a66168a113c3630886196c386404d809a1c7a108c38105c1080e32583fc82fb09ac0be41f18b12106a0f3c58b04bd078e1f1893e83c311ac4a380ef0976057c8cd41db8b160f920ebcc9d0349073e5d686031e7d070e2e08372801317e400441b98b8a19140fe9074823f047c81741b7856a2e3c5e48f65034e1eb20b8c29b02e101e637686f900f106d608f913a835f0974413419f8a361ef20cdc29d010648e4317409b852a))))) (q (q (q (ReplayFast.packedGroup 6 0x2b8a04ac64b00e61de40c6812d09f20144008800106fa117404a8f950f8a22b45af80b881670144048858500e6266204ac0fd08ba164c21c409180222cf404980510fe6171c05b407380220c02030c00117b5015e848828080a30e040284029805600a4059405180a200442cb8b250c06307c0304051800a014459280110602205a028cbb700a2015c008846d00e6025400283010121027e1658080812b2edc028807300ae2c94301801108da307c18180919fc6041407f4051964a180c0088051183e00442cb8a1b00bf004c58c405180a2444c50d82f080a3000459286072226286c5db860300220a045a386cf01860d6407f8051000a0c0407f4051983e0c0a026c04d069900b67a587b8802302ec02880110b22000446b802d028a04ec02f402d805a02ec69c80510fe5017e04a90bc802300b405d8d390a8a192c2a0820700a2004429a853708da433c04a80010d8e027c0488bbf0e6203341078f49130202fc22f805f15c503362ec817d0ecd027e2a2859109f2021463286308123014401680bb1a721ca43f94051805a02ec69c846d219e02542ec800117720e045f8813324b2444c30180510e5245fc10180c903960d1c04f40518702444c5dc8a1b005a02ec69c85370b2200040284011805a02ec69c85370b2200040668a1b17720e04889809100210336016846d0176433c69c85370a6a02543db8853047502ee2fe81330b663ccc00485f50bf21644016800108da2044248837b220e00ec05d80cd14fa0b7c16e83a112da085c6fa81bf0c623fac3688671016e09141029128817700ec23680bb019b0d347d3807e817700ec2d980cc812b00b42368095070e0dec1c080bb0bf216cc2fa867b22b6441c01d80cd94fa0b7c38440bb8b220254016800108da34e4867854511ae0842018c0310261025601685d9000211b459291130d522edc30386030bfa17ac69c83a701231504028402d8b760b040168f33222604c45db402d858216dc0168091027500b605d82c108da00b417f8fe512c22cb4098402d85820afc2db80010b2204ec1c08665005a152c04a89111f021e44411884f03921dc205dc5bb1e6502e6043861c816700d45938130807f0514160802f0bb206ac646403180620e0409a403188f205141608031003a00a401785d924d61c04239803f042e433a01fc03f08e617640188029003a00bc380814524d6111c059813505822d6c2a682ef11b600047f48df50bf2283c94640b388f20b0401891f9219d00fe00e870f028a0b040188029005e176409a8387091e49ac38083390fe6434c295803f1a3e085c41e40b1a1da37c204fc5330a6e081c18287c0801b17641ce81e30afe427c0838375070a08cc0068f4909aa453405f846280f748fc00b910a80eb07f48c6406b8baa1f32032c4f30d36163c0cd4059a4f6381c13c4005800a18642e885eb01020164032806b177e15f44ab86190ba217ac2c189470afa01947c0806b177e008c435807509e613b425d807b0392256a03dc25f0392247203ac94709762dac2c78f8101a2066c628805511720efc1d68dc902c63702035ce650269019630c85d10bd615f40324027804e08b2032cf8100ca16244a7406590d6338448f405981020014032805900d6049c7c086190ba217ac03a8bf3066616742868359040207545b3840917e613fc30c84f5082e0ccc18a858302d615244a381e113be03bc25d88ff031a062203ac06b1f0224744a8915680d73e0430c806b0ba217ac582891b12920ccc2c4919480d717442f583230afa0b5a032c6190ba217ac2c186190ba217ac0028f8100ca15f416b895680cb0c54002894709820cdc0408619032a01947c08919062a18642e885eb0afa07c48bd894a80cb049c23f89470982145430c85d10bd615cc7c0840d08960dc482e86f10d920f3c1c788bd00ca49143554065928e103428a845d16a1016630c85d10bd6160c2be807a800b0d9c002403f874e0e8423681310212472c113821713c647e2002d17100d618642e885eb000a046401f854b176e211201fc119007e016407a8845175a10bc5db4059807e046430c85d10bd63e0402c8845175a2edc21780c30292043c0584059807e059402c80b2807f04640328c9d017a01947c0809f0ba201d412c8c9d0676046430c85d10bd63e0485f820d029200c423c80b123f20e8c01f85bf0a7a14fc1a0811d01fa044204fc0650b22027c50286190ba217ac7c0802f0f6a2a340a480d71642440c422409f8232327405e4065821a016408c8065013e0534041870f018a007c12340b38232053204fc06500b23e0408c929d013d019602c81190c3217442f58f8100ca01d404f81190ba20074387869d01620d8c43a40b188f2075c5db409f8292030c041817480eb16f408790a300ea469a032c1190ba2019443a8d35029e26f2032c46d176e12b40ee84aa80b3046412c86191f02194c0f7821f1bf60884703801f005e00cc06280d501b21c3c010814904961cdc1a98874800b01ac7c08005043e088400f802f074e035438780ea804302c405980010685001630c85d10bd601ac7c08005004208b403285e1013e02e405d91a700b212b205dc05302f63e042e8822d08f202ec18980b1018603aa05dc2590c3202ec7e0834681773e042e8822d017902e604f8f810ba208b403282f30172469c2dc80bd05e6) (ReplayFast.packedGroup 6 0x11743b2864d08da1d62066c1d1024a02640408add009a024c36b9087070e07e456385890f0e025a030c50100c1013604c8125009a2b747c088b6809b02640928093210e03440968b5b0126049484381f90142174c02685330afa1b5c4a380cd05523f0c8bc8113172904b60498125210e026429981f90142174c068804d0d5e181436b805b0afa081448886f70a721aca068c12522b6181430185f90132251c04990870d8e1b5c02d85330afa02842e991d5183603448678b2b1a52044c0cf856d05b60aa417a40d1857e1f9c48881b2813304940028a9b147202644a3831f024a024c83086bf0d32421c0fc85428133049451b80990c322a6409681250c3227b451b8a99063e2b442e18c29133a1a942c48ac9002e034204cc125000a28dc54c8099025b399456485890d4a27b204cca3715320c7c56e8ad10b8630a44ce894713da034415a83251011024e040812d1536181c30485fb025a18045ed858f0b8a161c4a382db02f202640498aca8133182430085fb0c0e2f6c4c140938b8a161c30486070d1e0d240fe809304c20ab404c8119033a22a2096c005024b2b941098ae5024a04b421480091536005c319412f9ae60994070412595ca0494096c63b0b82225c348812e824b2b942e08adf026228e408f871b0d2210a400b88d1024a04b2098c0810c7632046b980e1085207e408c80170e2623440928ad2825f30e438d85cb023e28e2096c01115a504a62c280f08157002430d832504d61dcc15880aa824b439404041178632045a08dc0811142011a08ac58b130d04460fc8691021f020433f8680821727644a34079882601e42b18d3e821304d40118820820f00dc25a8df081ff163c3f081a109ee20741c3830681f7061c04040f58b12070a079c0811e1e446a077c1150e9e0682075c5e919e5000e2e9800281bf15f42e785ec81a7162c14f40ad9e8e169c5c54045808a02b2068c8cf15ba073454c400989e600240b540cd8d8e48e42aa404d8b6e01345d240c983f2070a05fc86d21ca256202ec05d036d02ee02e83928173195c02340b7942200c2059ceab11763ad2057cfb5043901666fd80588157164400485dc812b17142bc84510121024e0fe830881230a54150406d908e182c036408f8cf6001417d408d961e239c8728b00811718ec2ef871b0d3219fc5414089a2e6458c4c64087802602ac42b81a080f3104c27182551c690116022822b046e39aa022c0451d3501ce27a861b252e034c233406f83f2156a030c0790d721c145bf405d80ba018444985c900b9018638d86ad0102389c400405d80de018402e8073038e204a030c8590c2e0184043808b011e210c5b184d3107213fc0c540878dfe1ad4039808b011a024a02ec05d0ed501be02e806e80c30174030806f8ed60734039881a80c32164270884880bb018440380610faa171403787b11c4e021c81e811917fe017441a406f80c2022c04687d5100e2dcc0fe878e80c301cc0488061012a01bc044409580c21e643f6808b011a0252037c08b011a0744544830f0d5a01bc3c240958f762dcc0fe877a81131e9c0e8879880c3005c03080950112022c046882d15122c142c4830f0b861e8a04ac08b011a20343f6858916f21eea044c82f0116023c044808d17021b8481e809390020c3c40d4091812a0c5c048808f011202342fa8b6f015e2d3c0498b58815f2dbc8fd85f5015e02cc8ff824d0076036420340b396de3edc047808d16ea2f3c09e811b17a9025630b808f0112023404a8b6f20da2d3c5e78fc902361faa04ac073012a3e2442840958f9e024404a8127010e1fc425d8b9d09c21fda04ac089011a02cc407879f012a1fd2059c9d309ea185c5d6864b0322063c2978f1d08e1025671386b10692079a049d0b904b9024620e90ae810f2e9c7134073800a216200dc01b04dd00d601a8527006a004473280511fca4a3c1ac8564806b13c400080111cca192c0288961220e130c1bd859114223f94016846d09fe3ca403991f1094214cc32091cb122200d2039c293247e021c0398a3115ca024c0488c04812740dc2e68a56812330041d78bfa810f0a4c5a383271462086c5724073800228548d2904708c213346098510805b11b48cc800100a213e4016846d0cd2021c030801100e60c0c149832714623a8c0ae8cb680e711b47ec837b0022024401684f9112a11b4039812d00c200043348051006a024c67d833d1e9625742c8905102d6004c402827901c601ec4e7830105222fbc5e840938baa11b4000802d0cd204b40088091006a014403085c6812311b406487510fba3db412b85d522fd021e03f80f3033101ce0168051002211b42fa85ab19f6248c01d8fad04f60c9c4d392490956183c3f282171bea06a43138fcf05a5018627c8051002211b42e88bad000a33ec03085f90b6e0c9c79f82270075018688984f9175a004423685d119f60d6c09680611a420cf41148266805b13e4008846d01262cf43bc812f025a063403985d1222612b4399835b00c200d419e8601005901ce3bc818d025a04bc0498051002211b403980910baa1d7c0438f2f069a30b416181e91e9603ea043c00100221de40c680730122021c1498327012a28c45f4409581261de4097812d0ebe17540c6801108da30b416181e90251021e04386a3021502463bc80511062024404a80510166)) (q (ReplayFast.packedGroup 6 0x4c0fc8081002a047c38d86990cfe00c4493406f810201542ed858f14360e1c2b480f1009a426c25f830c80ab015405d80111cca01ba05dc4d112b1023600b832880df28a40da4055852601bc02a834512c50156037808100aa030405d8a1b011902ee0098a290175030602680890aea07e47c182c4811b172431d8023047901be149806f011a0c4c2e0859100121f6c009801d03f20304484885d121a242c2c4850e8183170402a82c50d4225442fb408d811a01be149805f0102011c00b801300de2532046c081123a21a40468b05025618ec07040bb83f200c448688651232023426789488157041c07940a190da22cc1b088c280e70dc4026405f89ea05ac00b805f0c360c94039829d01560c541a6855316cd017e00b8591000a02840e2805e81431f7412084f502d602840b2826d019e1dcc0d18fcf0c4d02de2e28f9a8167295c1908a8e816331cc2658cd2815304741f4804c81430c5c90a40999c4a0422042c4b7024e1df2032c5d923ce16fa00dc04d0a9e266405985350a662ca200ac0890d8e006c00a91050c7617040328b848037176c180834d052600540428089009a034422e80990a9616143d4801b11b616f424a401b840a006c33587af0ab9026622e863b009a331475e83c90131005604284f70029026604481f9010218ec78785c9128a30e2042c02d0102021488280890c760322042c3870b1e02240fc85db009a0a4c0428409018206c41da40858e8e0e1c04280170ad2026404082f9008d026624680f3097e00da044c013011202640d0881f0e8e1d3a04cc0130112005c31d804d098a44b4045c0b10101022600980890fc21bd440f4089809a176c009858f217a0dbc0448293002618ec04085c90bbe1c6c34c808b148e256488689af0012131458281c108a21c1c00e842709fe0e3c79685d508ea354a045c63b0b92177c38d86ed0c85022631d808101522c241c888f080cb1314026401d80ca007455980a1009a0074032809915621304045915b07ba180484386c7126615e403b80ea80cb0014045401d810207440458065003a292c30b915b1499007600e808909f2022c05b8b0d0c2e0bf43c540b7961e0d540454089816e01940448a4a816f022c30b80650662307a04bc4c1009902260e8831f107e2c1485986970d323c4435f8b8f066a069c07680ba80cb1714198808b0ba6025c05b8357009a033404482a911fe01dc2bc80e7135212ec8de8cb100ca2682073c08b0ba60d5c3d28617003a13d48ad81a50c4e084432540cd803a00b405b808b003a005c06692750afa0b62066c01d002e022c05b85d306ae0134066895312960dc40ef40cd816e007404585d30c2e13d42e285eb0ae605c205bc097016e0284026801d002e074457785c512b60a6c2bc91bc816f07444d940978132025c02680a1800e022a04bc0970af207444ad409781420c7404b8095125502863618451161d026604580990afa2c4a04cd2750115023e0ab823881172c5431d902f0e3a022c2e089b50c41022e58a801d002e004c0fc863b01024704541407d889a0132018c63b01e9007604c801d009a00c406680310b8202dc073807d002607e487682cb05722b9a03ec01d009a01f484f88e480fb071c0458ab48007160c0014031803a013404c803101160aea018c08b156e071c474401d8062007404580a10062023c091807d098a071c2e4808b218a07e400987e11565023e04589dd038e00c203ec031011601f40e389dc80fb00c4047836f01fe17242628b8924861c6c376807d14e903fe018801d01160282047c031003a022c04780a1838e2ada047c4c500620d742e4801d218a07e41d285308063007444588e9098a00c4073909511b100c604c801d11d217242628f750e361a644458fe50c96284408c80311fce227200ec01d11ca0d5404c401d81320074278861701fe028404740ff81323f9400ec135016e048c04c8617003a254c25d8b6b04ea162c2c488ff12960004413401d826a02dc09180990c2e0e940458077003a12ec06dc1c715590076628829d0e1e020c4198693003a030c63040b7811627740e3888a814302dc59240998116028416780988143071c473409981160bac558408d8c7604ba045c0810116001406d80a1023e1c6c4da80ff0131022e046800501b6028408f871d0fa200240458bc113e1022e00280db011a002400981f90b92022a046c08d161d03fe00280db0b92022c0fc80ff002502360408515000a036c089804d097e076c04680a10022072443b4113800a036c05081b50b16162405081130022464a089c005011a036a073c123024e236206dc0e7150a036c4748a070fa2048c83f86a12372002457940e791d2072458840db92be26dc2c587d10c423dc450391ef150902860028b150102172400287d10142036c2bb894b057a2f02050c0e70142002404640e78142172431d80db0e8e13dc1c38e590f5e124206dc01303f230e42c489f11ae628f2068c5911076355c12088b4814318ec050858b000a1f4477440a1814225bc87689a8814318ec05085c9128225ea066c4f101ce0e04131838301b50286097808081331d2c5804093960a049c04040618776013202dc4b700c10136571804d06aa0492026c099024a03340268f8115310136066804d024a026404980a1210e15f429986d71016016c42692231006) (q (ReplayFast.packedGroup 6 0x1eac5db845d1a460e9c303811901521bf41d1910501b2401405d82cd010202dc43040bb81723ea404040b783fa094a032c00901660ba4164857d08e6004400282a91cca1764236838b06f614fc2a591f3107a20540158f8d00ca19ec1438605005102ce00485d9002211b42f581cf0c0217e430186050fce488c5928c2300523ecc10840a381463ada055ccf5078231ea051cebb0996384a026c62d009a1932050c4f308a901361d8804c813f0ebc026409d875a013204ac3b30099023e1db804c811b0efc026408b87960132044c3c3009901de03b804c810f0ef40264085878a013203dc4bb009901be228804c80bf0ea4026405b8792013202ac3cd0099014e259804c80a315e40264041898e144a01fc4c71f250076273801c806b142400e403189d20072016c4750039006e1388b30802b3a1470584cb1d11003657b81d11545002601f800d001200d40048053005a006c0e68054801b005402d80150012014c018806f00a201047b886ef0102003470282cb06de07e40b4805e802b002402885c3003617dc0298055010208bc00a401b810200240298015063a006a037c31d0029010600480530d824184020400d801a1b3202fc00d1631016e006910a80ab00344794053801a2b0a028c00d161500b60068b16802b00345474009801a00540048b0a802b00fc02880148013003401f802d162e0024547805511e6170c3108f71017500b60068055039223ca00ac00d151e020415b85c5007e00b44798015162e00243108f7100a61b3416340098012016a029c00d151e014c00e8167007e0274008866714ae02cc33c4015801a00b454780530a2a0052016c00d010217140268053007e017c03d8b17202211443968edb005a2c2a02dc00d247d0156006808100a6007401f805f162e00b4585808500b6113c57e4053801a00fc189806f11e6014c2c387db00a9014e006805300de02043668fa9151d01be006805300f62c2c54783ff0101014e01f802d001a23cc029805583922c5a029c03f09d617d40b5403f801a02044df803f151d01060068968807f034c4b44031801a01ea00dc00d151e171403d8c29016e17dc4df903d0d420c5c14c86070b1900560068b17003a0134479878314ae02041538b0b002226fc04a896880270a5414d8990801b006c00680150a6606840fc80130022175c08f871b0d321d5c07d801d111e07fc02640158026003400a808703f2176c0188a1b025100c608f871b0d321c742e0810f0c410056009811f0e361a64006863b04c607e489d803f0a32027a009c00d002a01442e4800d002a286c0b6400d801a004c0188591008207e431d85c90102177c38d8699038635cc1658a47128a04ac00b88a2808307140444031801a004c00d888f011202040fc863b0156070a009c4d116110036009801b023e1c6c34c8081008200c426284b5009a011c006924711d5010608f871b0026020434c8a7b027e41fa018c013010204fc84a40138062047c38d86990b82005c0888012807f004c0fc810e807300e40264031811606d200dc03f003618ec817871b0d3200c489d8115010247bc0378925214d00fe01f8009002607e431d902f0e361a64087913a807f18ec2e48c39003618ec81787250d8a1c6c35686990102028401f804100de060c55640418d02399453d403f8c7640bc39286c50036028404082930b221c6c34c85c9014604ac923804d013e08f43408a65213e07e4159800102fe176c14981170081006e018801b00a600fc026805f002607e431d808100aa470425c802d14f5015600981f90c7602048e08a65205e1c8434285c90536023c862403f80a6017c149801b0026176c01f845b0b220c5c02f89110bb20ca40b991690a96038c2a0917509b2083a01fc05300be0a4c00d80130bb601542c8831700be24441038205011a05cc2a58541007e083c8ba84770ee901562c8857f0bae093c8a64053846a006e31d902f0e4218d40188053009a006c14a858b0952168200dc181002e006c732801d0b92020431b89ae80a7060400b801b0b1e1e5c1bf83f708ae3d6c0b283e8803717d431d902f0e361a64018858f00360a4c204887b010247bc459401b8036115c2848526803713a42ed801b07ce0c6c1c480530a7e3e8c36e40538b1e13a42a890270b7216b4919835f0c91006e2c784e90bea176c0cd805308120c145ad81f90b1e17d431d902f0e361a6423a85d916723d1436f801b0a82212c15982c50101014e23a85db00aa05bc2c78b5b03f217d431d902f0e361a6401885d916723d1436f820900a63cdc224848b1f660acc16289c710dd015605f8055143600542ec875704c5015650d8054817f13ac0998055017e004c7d0875110fe43cc27585f50266205400a40bf802643cc3a885f5017e00545ad8fa1102902fe00990f308de13ac1c08b1d092d02ee9238080810f021c00987e10ea203ba02ac011002900c6040803100aa02ec00a811f0e361a6405f81f905960464037871d0b82124c5e08926817f098c05d406f8cfe07e41314055810200c403780bf00a901be0378081143618ec00981f9127641c2037c08100aa12fc026806f04c618ec0fc81c314360144514406f81820152018c055006201bc060c4b512b101be03780170c761b4c896406f802607e402a80310102227c25a89290ab62522018c85f00de) (ReplayFast.packedGroup 6 0xfe033803f00b6027c66440019c0e163c0b28143008601ec0b28e0724f601446448ca319620944000814480a3025474982311c8d010e03d80eb19d5006e2a580ed0032007c03f91410b1e014409780430c9a006c033cccb1d92023c766404381da006400f807f2282163c1b78067007e006400f807f005600bc3aa81650286001c0898283020e07dc00b82b3008622e4070406781da016c04f862d1992006e0b2800702260a0c083801b0f710146068802301da44e40b2803f999a025476540398032007c03f80a88063007c015802f0eaa04b43008555009607e404080b9220a1e1a00cc019003e1c3a012c047010221a443c8c03023d008e02d809f1975006601980c7004604fc8fc80250072030c017802b003e004409280e70ec207940f58f45041e00b4083803f003204e40334023804a01cc06380511e9a008c00f803300561acc094802f0eaa04fc8fc85bf002200c41d180c3114e00b4171849d007e037409d813700d61804301860501fa03dc0cb827900f20f7c43d40518046007c019802b00e61acc094802f004a1d54063813f23f216fc062801100620e8c17b81f7093a00b40288141015202141b7850100af024c0524051818a092408680a700c5008e00f8033005601cc3598129005e00943aa80c7027e47e42df80110746030c0fc81e50a96083c17b80a9020e129409b80f7005a00fc06e809d0326021c011885d0da60ab2018c01f006600ac03986b30252031c012802f027e47e401880511e963d148944031818600bc018803f003e004409b812d018e00cc01283a3018a00ac05d85290f1202846b285270c0e13d48a0840301ee015c4b3808780ee021c058884518a102c603d805f02ce02c205dc49d003e00bc0088035826e02f2018c12d006200d429440a5808e02043c08b0480e701cc01280c7005e00cc06183a3024a0292039c011025a031c01980250746030406180c50222031c0198025074603f422c8063228202ec0b28143028a053c0398295016103063bf9141015102fe0b281530286014c34e40b381e603c2012c0db004902c66558e8d011e3a3a012c02501e60302052c149114d00662de81310c0a180c2fc8197033203dc052852b0152126c1b480190059013e02780b1008900160378005010203fc3ff891c816305c40298142813308840798098810b02cc0428ce3013e33c2042c05b012a3bd2003c00701921a7201ec0b111b9001e20c803d011e0ee2001c007000605e2003c0bf019e001c4188011010a259a05fc12d019e001c0bc80d110621934008816d106202fc054812d026a42d427a91f10a4902fe09681310a7e02fa042c07701a633aa001c0d1025604bc00380cf10621934008800300f633ac77f80851dc6473c08287f3239500160029150801b0014006417b800a2402009c0050025037e002838c8013002400280de80930014024406d80da00220bcd15b001105d600282e082e700142614171835a0022031c063001105be002843682db00140ec416b800a21f20b4cf550011059e002888c82cb00140fd416387ba00220aec005061505663b1800882af0bb40044155800a1c620a9c0051445053e0028a16829b1b6c004414b89920022021c005008505160028974828700145044141800a2c8a09fc00523d504f60028930827719ec00441338be60022098c5eb001104be2f48008825b185c004412b8bce0022094c5d3001104962e880088247173c004411f800a22fa08ec005157104660028aac822f00145514115800a0caa089c005055d0446002832c821f001455d4109800a24e2083c005055103fe002893481f7001449b40f58be20022078c5ef001103be00288f881c700144c840af8b060022028cf8b015d001e00480070022372403d8003800a002400180ef160a2ab4028858b01e223f4635800700ee038a078c01710c5014605888de800703bc5828003001213d47694003800a00240778b0501022ab42e280d101e203cc001805081e7001417d405180a23a62078c0b110cd03be00281d1155903b6002832681d739241188e9681c7002400280e30c9a32bc36d82a881cf49d400440e3801213d430b883281c3001484b91ae80030004002817f00b1036e2be800881a701ec04b8b0481a3034c0688cbe81a73ae40a981591bd236bc082801116b903460ae8eb8819f001c00440b780a2162405b40cd80ee3142064c09f007902c606d8005800a0022055ce4b0011027633e866d013a30ba045c03f08f240ca043cce319ba132c63a4069826a01dc0288c54809b449c22e4027809a0fca00cc02700d2021c0458085003231da045cedf0996385a043c08b010e02c2034c0690116021c66c406999da02147724027815601a4046802681833cec00440bfa396473a05dc0bb017e33240448eca817f017c04e8ccc81773b1c663808f1d8502de03e8e9881231714037809081673bc477e808f19d9028e6608ea9013a3ac2035c0a301d202547598e0f09963ab2014ce3f00b6320a013ce1f1e02132c77c40118022002200ccce7099633b2008c01905d21744008846d0052009c1688fd90e4e0dec06b8359245900a6002801105f60a1a00cc5d10022456c2be853300d618042fc8605039e38442a7855100520062032c693185e016c0c2401180120ba4059857d002200141548e65059201943259113164a)))) (q (q (ReplayFast.packedGroup 5 0x157a00fc0ab027618040b486030202034403e8163015604ec30081690c06040414e804b0102171488286910d0601c42b989a500ea259a00dd23902d202ac002854b1c4a006c09d860100420344215855f003e4814482401f802202ac069401b889212142cd801a800b02ac0a5815d01a204ec00f816b02c6001200fc16b003d009e04f805f011e034473d8f9f194d00965eb8bd0803b3c8c00e402182161174068401f81f2198414e816e803b10fc5f0804c802b0054030805b19710056754808d1981002639a80d0800f001c65d80891d49001e02f808f197100160028cc1011a025475487271d610016030805b013e32e43938cba800300cc000800523e2149c0008033000a47c400f800903e607a42de80070746036406b8111044204945f0817302d6006403f802f017e008400e8ecf160a170c00a401d92ba018a00ac047010200dc2fb87870d6a046c42a815f003a0054128817a804301fc09c8177004201947678277004900260038125016600240038005000200cc1d180d9044205ac5f08019003e01fc017802b004e083c03180170131009e09780d10c06180429b801f049207dc2a58431016a00c2004c007000200cc00283a301b2035c088822102d6006400f807f0072013c4b34005800e006400f807f0a6e036c0bc800920a2180408385a50aa207e4076804f02ca00147688ccb00aa3b32003c019003e01fc29b8033005e00ac09486b3006a04c413486010bf216942df80070ada02f2003c035025204c430085a5003e00cc01586b3000214dc5f08027000d00d600f803300561acc0948001003201fc29b802f01b62f84013803b0b7e127c01a4027800200cc02483a2800f04a417b803b093e16fa000c019003e01fc0549141000204b43bf4001803e010c0288001003201fc05491410b1e0114083803f004e152c003402781b2035400f803300561acc0948537004e07d407a85bf005a0a3c020856e80a3048c06d9012807f01140838019003e01fc054836f0a6e00cc01581290d66014401385bf005a00fc18840518086011400f803300561acc00c807f015214dc2a5824903ed01160218019003e01fc29b8033005e00ac828820f01b6000435981f7048a044c003c00712cd010e00f801900fe02a48a0858f0b4a036c00f8001005e006403f81e503da08540898029026e0b8c05e403f812e015a014c12902b2034407889670052229454e81511612006c128805302f500e607981328037034402d8ca68003006400f807f01da00fc0a1807b0072006400f807f01da00fc0b291410b1e000482885a5020e0112000c019003e00e403f80ed007e45042a580010035) (ReplayFast.packedGroup 4 0x2c000816300b10006002800b24f604ec301860102d202ac00881070296003c00a8053000e0004004807902f6009c73e40018ac2087c00e800080130a7400f80230011001e22981030a96001a00ac005020e002c93d80151a8e3f7c8f44015820e3a0400a817501dd00560838e810016003c2e18595053623d402e88f6801f0044055810702d2046400782d518d63a02007c01101562c140a5810702d215cc037858b027a0092005c14b02c6002c00d80050156004410e801900023cc401080d31d7d002e00580c50296020a005c00b02c204ec302800505ce085414680d90196006c30185f9024a004400785bf0a3e45ac20f802d1d7e022c06e876901d204d40ad8db2801f0014144828504320364062816901560044057854108ca00a2005c005027617e40b481250ac2002c01582e7093e088c072800f0b7e034406c855902960052015c169000a1584005801b027617e4010815701b22c84057802a80430a3408a401b800a04ec300816901aa035c00d8021005e15847a98b2102421552017c0210036049482386ba8043035400281630441006e002813b0bf204940a3816324f100160a5813b0c061804055801b000a005401080d0805702ac00a80d10276180c300802182c6007400fc00701450016002813b0c020a7400d801f0d8e)) (q (ReplayFast.packedGroup 3 0x23ac4dc801715e9000600480db0ae60204006806f03a2001c093800301220df422e80df0002038a008c0111609000600087d2803700445754019802200f200ac0110269004e00889ac801f004453c400b801636a2000c0010011003600480db12cd0026073801100120204093811903a2024a004c08101ce004400780090232003425b80ad0b0e16240848117019e005c4018068801f00440048119001a12dc0aa80ac801b0024087400b906201dc65840098022039c004801101ce074458280ad038e00dc2c488ed002e0032004c0cf01a500060978000800f004408c40058026240c14b80fa800304ec3008605000a) (q (ReplayFast.packedGroup 2 0x36c005800700020014001400b8102003403b800901b615cc14d80030016004c04d82b7001d002e00480db0032020400685c5002e02dc00d400381020034093807b0002041c005400180f602040938001001200342c8806d0c9e03340a680148003002406d8081001a1714000811d0022049c0e381b9016e) (ReplayFast.packedGroup 0 0xcf0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31253 : (runProg 6 (evenMask 217) (s31253,get4 s31253 0) p31253).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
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
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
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
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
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
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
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
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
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
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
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
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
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
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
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
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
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
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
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
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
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
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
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
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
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
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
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
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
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
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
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
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h16 h28 h30 h46 h55 h56 h63 h64 h76 h84 h90 h93 h107 h108 h114 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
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
  have u80 := (R u16 Z758 16)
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
  have good : Claims4 f s31253 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4407 u53 53) u93 93) u117 117),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z885,(R Z5380 u90 90),Z885,Z885⟩,⟨Z1902,Z6581,Z1902,Z1902⟩,⟨(R u126 Z3201 126),(R Z7288 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4938 u90 90) u93 93),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1128,(R (R Z5561 u51 51) u93 93),Z1128,Z1128⟩,⟨Z2151,Z6795,Z2151,Z2151⟩,⟨Z3506,(R (R Z7693 u28 28) u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u1 Z392 1),(R Z5066 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5764 u53 53) u117 117),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u63 Z2404 63),Z6890,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3754,Z7846,Z3754,Z3754⟩⟩,⟨⟨Z652,(R Z5222 u93 93),Z652,Z652⟩,⟨(R u114 Z1752 114),Z6212,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨Z2700,Z7083,Z2700,Z2700⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4486,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z968 u84 84),(R (R (R Z5427 u53 53) u93 93) u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1951,Z6668,Z1951,Z1951⟩,⟨Z3319,(R Z7393 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z270,(R Z4961 u51 51),Z270,Z270⟩,⟨(R Z1203 u23 23),Z5601,(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R u107 Z2232 107),Z6822,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3570,(R Z7736 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z450,(R (R (R Z5098 u53 53) u84 84) u117 117),Z450,Z450⟩,⟨(R u63 Z1566 63),Z5942,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2482,Z6920,Z2482,Z2482⟩,Z3862⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z5260,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨(R u107 Z1808 107),Z6356,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z7114 u108 108),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩,Z4216⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4624,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1047 u23 23) u53 53),(R (R Z5460 u53 53) u117 117),(R (R Z1047 u23 23) u53 53),(R (R Z1047 u23 23) u53 53)⟩,⟨(R u71 Z2012 71),Z6735,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3355,(R Z7535 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z319 71),(R Z4986 u51 51),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1277 121),(R Z5645 u51 51),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u12 Z2260 12),(R (R Z6844 u28 28) u108 108),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3616,(R (R Z7764 u28 28) u108 108),Z3616,Z3616⟩⟩,⟨⟨(R Z519 u43 43),(R Z5130 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1650,Z6020,Z1650,Z1650⟩,⟨(R u114 Z2590 114),(R Z6988 u108 108),(R u114 Z2590 114),(R u114 Z2590 114)⟩,Z3885⟩,⟨⟨(R u16 (R u12 Z759 12) 16),(R Z5314 u90 90),(R u16 (R u12 Z759 12) 16),(R u16 (R u12 Z759 12) 16)⟩,⟨Z1832,(R Z6436 u108 108),Z1832,Z1832⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7154 u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4274 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4908 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1102 u30 30),(R Z5514 u93 93),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2079 u120 120),(R Z6754 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3443,(R Z7601 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z5019,(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1374,Z5691,Z1374,Z1374⟩,⟨Z2344,(R Z6865 u108 108),Z2344,Z2344⟩,⟨Z3671,Z7806,Z3671,Z3671⟩⟩,⟨⟨Z602,(R (R Z5173 u51 51) u84 84),Z602,Z602⟩,⟨(R u65 Z1695 65),Z6108,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2649,(R Z7043 u28 28),Z2649,Z2649⟩,Z4089⟩,⟨⟨(R u1 Z828 1),(R (R Z5347 u51 51) u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1857,Z6512,Z1857,Z1857⟩,⟨(R (R Z3094 u28 28) u64 64),Z7240,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,Z4344⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4422,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5398 u51 51) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1922 u117 117),Z6592,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 Z3208 126),(R Z7339 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4942 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z5568 u53 53) u93 93) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2162 u46 46),(R Z6802 u108 108),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3521,Z7702,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5073 u84 84) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1464,(R (R (R Z5779 u51 51) u53 53) u117 117),Z1464,Z1464⟩,⟨(R u107 Z2428 107),Z6894,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3762⟩,⟨⟨(R u16 Z663 16),Z5235,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u114 Z1757 114),Z6228,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7092,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,(R (R (R Z4174 u53 53) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4508,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z974,Z5433,Z974,Z974⟩,⟨Z1962,Z6704,Z1962,Z1962⟩,⟨Z3324,(R Z7497 u108 108),Z3324,Z3324⟩⟩,⟨⟨Z290,(R Z4967 u93 93),Z290,Z290⟩,⟨(R (R Z1230 u84 84) u120 120),Z5610,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R u107 Z2237 107) u108 108),Z6830,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3579,(R (R Z7744 u28 28) u108 108),Z3579,Z3579⟩⟩,⟨⟨Z458,(R (R Z5105 u84 84) u93 93),Z458,Z458⟩,⟨(R (R Z1602 u93 93) u127 127),Z5968,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R Z2503 u80 80) u108 108),Z6925,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,Z3868⟩,⟨⟨(R u7 Z716 7),Z5269,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1820,Z6376,Z1820,Z1820⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7124 u108 108),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,Z4228⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4659 u53 53) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5471,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2030,Z6740,Z2030,Z2030⟩,⟨Z3376,(R Z7557 u108 108),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z324 71),Z4992,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1312 u28 28),(R Z5658 u51 51),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2308,Z6849,Z2308,Z2308⟩,⟨Z3633,Z7777,Z3633,Z3633⟩⟩,⟨⟨(R Z540 u76 76),(R Z5138 u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1657 u80 80),Z6040,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u114 Z2599 114),(R Z6999 u28 28),(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z4054⟩,⟨⟨(R u16 (R u12 Z771 12) 16),(R Z5325 u90 90),(R u16 (R u12 Z771 12) 16),(R u16 (R u12 Z771 12) 16)⟩,⟨Z1836,Z6460,Z1836,Z1836⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7163 u108 108),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R (R Z4294 u51 51) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4914 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1110,(R Z5521 u93 93),Z1110,Z1110⟩,⟨Z2083,Z6759,Z2083,Z2083⟩,⟨Z3456,(R Z7623 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z340 7),Z5034,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1384,Z5710,Z1384,Z1384⟩,⟨(R u126 Z2377 126),Z6872,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3690,(R Z7812 u108 108),Z3690,Z3690⟩⟩,⟨⟨Z615,(R (R (R Z5188 u53 53) u84 84) u117 117),Z615,Z615⟩,⟨(R u65 Z1703 65),Z6136,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2661 u119 119),Z7051,(R Z2661 u119 119),(R Z2661 u119 119)⟩,(R (R Z4105 u53 53) u117 117)⟩,⟨⟨(R u65 Z845 65),(R Z5353 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1866 u108 108),(R Z6536 u28 28),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z3115,(R Z7252 u28 28),Z3115,Z3115⟩,(R (R Z4355 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4441,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z942 u23 23) u51 51),(R (R (R Z5413 u53 53) u90 90) u117 117),(R (R Z942 u23 23) u51 51),(R (R Z942 u23 23) u51 51)⟩,⟨Z1927,Z6620,Z1927,Z1927⟩,⟨(R u63 (R u55 Z3229 55) 63),(R Z7356 u28 28),(R u63 (R u55 Z3229 55) 63),(R u63 (R u55 Z3229 55) 63)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4948 u53 53) u90 90) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1182,Z5587,Z1182,Z1182⟩,⟨(R (R Z2183 u108 108) u122 122),Z6809,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3545,Z7713,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5083 u51 51) u84 84) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5821,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u107 Z2440 107),Z6898,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3830⟩,⟨⟨Z695,(R Z5242 u51 51),Z695,Z695⟩,⟨(R (R Z1787 u39 39) u43 43),Z6252,(R (R Z1787 u39 39) u43 43),(R (R Z1787 u39 39) u43 43)⟩,⟨(R u126 (R u114 Z2816 114) 126),Z7099,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4540 u53 53) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z982,Z5441,Z982,Z982⟩,⟨Z1971,Z6717,Z1971,Z1971⟩,⟨Z3331,(R Z7508 u108 108),Z3331,Z3331⟩⟩,⟨⟨Z294,(R Z4972 u93 93),Z294,Z294⟩,⟨(R (R Z1234 u84 84) u120 120),Z5625,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u107 Z2241 107),(R Z6835 u108 108),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3594,(R (R Z7750 u28 28) u108 108),Z3594,Z3594⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5117 u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1606,Z5988,Z1606,Z1606⟩,⟨Z2507,(R Z6949 u28 28),Z2507,Z2507⟩,Z3876⟩,⟨⟨(R u7 Z723 7),Z5275,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1824,Z6404,Z1824,Z1824⟩,⟨(R u121 Z2957 121),(R (R Z7133 u28 28) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4247⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4695 u51 51) u53 53) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1077,Z5486,Z1077,Z1077⟩,⟨(R u56 Z2047 56),(R Z6744 u108 108),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3385,Z7579,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4998 u53 53) u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1363 u28 28),(R Z5667 u51 51),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6856,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3649,Z7789,Z3649,Z3649⟩⟩,⟨⟨(R u16 (R u12 Z551 12) 16),(R (R (R Z5144 u53 53) u84 84) u117 117),(R u16 (R u12 Z551 12) 16),(R u16 (R u12 Z551 12) 16)⟩,⟨(R u1 Z1666 1),Z6060,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R u114 Z2608 114) u122 122),(R Z7012 u108 108),(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,Z4064⟩,⟨⟨(R u16 (R u12 Z777 12) 16),(R (R Z5333 u90 90) u93 93),(R u16 (R u12 Z777 12) 16),(R u16 (R u12 Z777 12) 16)⟩,⟨Z1844,Z6476,Z1844,Z1844⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7184 u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R (R (R Z4300 u53 53) u90 90) u117 117)⟩⟩,⟨⟨⟨Z141,Z4924,Z141,Z141⟩,⟨Z1118,(R Z5535 u93 93),Z1118,Z1118⟩,⟨(R u121 Z2117 121),(R Z6769 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3473,Z7641,Z3473,Z3473⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5047 u51 51) u53 53) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1390,(R (R Z5728 u53 53) u117 117),Z1390,Z1390⟩,⟨(R u126 Z2386 126),(R Z6878 u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3712,Z7824,Z3712,Z3712⟩⟩,⟨⟨Z625,(R Z5201 u90 90),Z625,Z625⟩,⟨Z1723,Z6180,Z1723,Z1723⟩,⟨(R Z2665 u119 119),(R Z7058 u28 28),(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z4116⟩,⟨⟨(R u65 Z853 65),(R Z5365 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1871,(R Z6552 u28 28),Z1871,Z1871⟩,⟨(R (R Z3121 u108 108) u122 122),Z7265,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩,(R Z4375 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4454 u53 53) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z961,(R Z5421 u93 93),Z961,Z961⟩,⟨Z1937,Z6644,Z1937,Z1937⟩,⟨(R u126 Z3303 126),Z7375,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z247,Z4955,Z247,Z247⟩,⟨(R u56 Z1198 56),(R Z5593 u51 51),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R (R Z2188 u108 108) u122 122),Z6815,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3564,(R Z7727 u108 108),Z3564,Z3564⟩⟩,⟨⟨Z440,(R Z5091 u84 84),Z440,Z440⟩,⟨Z1553,(R (R (R Z5864 u51 51) u53 53) u117 117),Z1553,Z1553⟩,⟨(R u16 Z2461 16),Z6906,(R u16 Z2461 16),(R u16 Z2461 16)⟩,Z3858⟩,⟨⟨(R Z702 u80 80),Z5248,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u107 Z1793 107),Z6276,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u56 (R u55 Z2885 55) 56),(R Z7103 u108 108),(R u56 (R u55 Z2885 55) 56),(R u56 (R u55 Z2885 55) 56)⟩,Z4203⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4575 u53 53) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z996 u28 28),(R (R Z5450 u53 53) u117 117),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1975,(R Z6727 u108 108),Z1975,Z1975⟩,⟨Z3339,Z7517,Z3339,Z3339⟩⟩,⟨⟨Z298,Z4980,Z298,Z298⟩,⟨(R u57 Z1244 57),(R Z5633 u51 51),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2256,(R Z6840 u28 28),Z2256,Z2256⟩,⟨Z3610,(R (R Z7759 u28 28) u108 108),Z3610,Z3610⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z5123 u53 53) u84 84) u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1634,Z6004,Z1634,Z1634⟩,⟨(R u121 Z2547 121),(R Z6972 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3880⟩,⟨⟨(R u71 Z746 71),(R Z5293 u51 51),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1828,Z6420,Z1828,Z1828⟩,⟨(R u121 Z2961 121),Z7143,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4260 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4715 u53 53) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1086,(R Z5509 u93 93),Z1086,Z1086⟩,⟨Z2071,Z6750,Z2071,Z2071⟩,⟨Z3424,Z7586,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z332 71),Z5013,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1369,(R Z5682 u51 51),Z1369,Z1369⟩,⟨Z2334,Z6860,Z2334,Z2334⟩,⟨Z3658,(R Z7799 u108 108),Z3658,Z3658⟩⟩,⟨⟨(R u16 (R u12 Z559 12) 16),(R (R (R Z5153 u53 53) u84 84) u117 117),(R u16 (R u12 Z559 12) 16),(R u16 (R u12 Z559 12) 16)⟩,⟨(R u1 Z1678 1),Z6080,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2642,Z7039,Z2642,Z2642⟩,Z4072⟩,⟨⟨(R u1 Z814 1),(R Z5341 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1850,(R Z6496 u28 28),Z1850,Z1850⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7217 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,Z4322⟩⟩,⟨⟨⟨Z164,Z4930,Z164,Z164⟩,⟨Z1124,(R (R Z5546 u51 51) u93 93),Z1124,Z1124⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6775 u108 108),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3500,(R Z7683 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z366 71),(R Z5060 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1427,Z5736,Z1427,Z1427⟩,⟨(R u126 Z2393 126),Z6885,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3735,Z7835,Z3735,Z3735⟩⟩,⟨⟨Z647,Z5210,Z647,Z647⟩,⟨(R u114 Z1744 114),(R Z6196 u28 28),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u56 Z2685 56),Z7063,(R u56 Z2685 56),(R u56 Z2685 56)⟩,(R Z4138 u84 84)⟩,⟨⟨Z864,(R Z5374 u90 90),Z864,Z864⟩,⟨(R (R Z1895 u39 39) u53 53),Z6572,(R (R Z1895 u39 39) u53 53),(R (R Z1895 u39 39) u53 53)⟩,⟨(R u126 Z3195 126),Z7275,(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R Z4392 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4408 u53 53) u93 93) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z887 u50 50),(R (R Z5392 u51 51) u90 90),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1919,Z6584,Z1919,Z1919⟩,⟨(R u126 Z3202 126),(R Z7316 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4939 u90 90),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u71 Z1158 71),(R (R (R Z5562 u53 53) u93 93) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2157 u46 46),(R Z6796 u28 28),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3509,(R Z7695 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5068 u51 51) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5769 u51 51),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2405,(R Z6891 u28 28),Z2405,Z2405⟩,⟨Z3756,(R Z7849 u108 108),Z3756,Z3756⟩⟩,⟨⟨(R u16 Z653 16),(R Z5223 u93 93),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1753,Z6216,Z1753,Z1753⟩,⟨(R u114 Z2706 114),Z7084,(R u114 Z2706 114),(R u114 Z2706 114)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4488,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z969,(R Z5429 u93 93),Z969,Z969⟩,⟨Z1954,Z6680,Z1954,Z1954⟩,⟨Z3320,Z7490,Z3320,Z3320⟩⟩,⟨⟨Z287,(R (R Z4962 u53 53) u117 117),Z287,Z287⟩,⟨Z1210,(R (R Z5604 u53 53) u117 117),Z1210,Z1210⟩,⟨(R u107 Z2233 107),(R Z6825 u108 108),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3572,(R (R Z7737 u28 28) u108 108),Z3572,Z3572⟩⟩,⟨⟨(R u12 Z452 12),(R (R Z5102 u84 84) u93 93),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R Z1574 u23 23),Z5956,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2488,(R Z6922 u28 28),Z2488,Z2488⟩,Z3863⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z5261,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1814,Z6360,Z1814,Z1814⟩,⟨(R u57 Z2940 57),Z7116,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4221⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4635 u53 53) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1049 u23 23) u53 53),Z5466,(R (R Z1049 u23 23) u53 53),(R (R Z1049 u23 23) u53 53)⟩,⟨(R u71 Z2016 71),Z6737,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3372,Z7537,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4987 u53 53) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5648 u53 53) u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u12 Z2261 12),(R Z6845 u28 28),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3617,Z7769,Z3617,Z3617⟩⟩,⟨⟨(R u107 Z532 107),(R Z5131 u84 84),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R Z1653 u80 80),Z6024,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u114 Z2592 114),Z6990,(R u114 Z2592 114),(R u114 Z2592 114)⟩,Z3886⟩,⟨⟨(R u16 (R u12 Z764 12) 16),(R Z5319 u90 90),(R u16 (R u12 Z764 12) 16),(R u16 (R u12 Z764 12) 16)⟩,⟨Z1833,Z6440,Z1833,Z1833⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7158,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4276 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4909 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1103,(R (R Z5516 u51 51) u93 93),Z1103,Z1103⟩,⟨(R Z2080 u120 120),Z6755,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3445,Z7603,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z337 7),Z5029,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1375,(R (R (R Z5698 u51 51) u53 53) u117 117),Z1375,Z1375⟩,⟨Z2345,Z6866,Z2345,Z2345⟩,⟨Z3672,(R Z7808 u108 108),Z3672,Z3672⟩⟩,⟨⟨Z605,(R (R (R Z5174 u53 53) u84 84) u117 117),Z605,Z605⟩,⟨(R u65 Z1698 65),Z6116,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2655,Z7044,Z2655,Z2655⟩,Z4091⟩,⟨⟨(R u1 Z830 1),(R (R (R Z5348 u53 53) u90 90) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1860,Z6516,Z1860,Z1860⟩,⟨(R (R Z3097 u28 28) u64 64),Z7241,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,(R Z4352 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4424,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,(R (R (R Z5399 u53 53) u90 90) u117 117),Z917,Z917⟩,⟨(R Z1923 u117 117),Z6596,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 Z3209 126),Z7344,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4944 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5570 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2167,Z6804,Z2167,Z2167⟩,⟨Z3522,Z7703,Z3522,Z3522⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5784 u53 53) u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u107 Z2432 107),Z6895,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3763⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5237,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u114 Z1758 114),Z6240,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7096,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,(R (R (R Z4176 u53 53) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4514,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z976,Z5435,Z976,Z976⟩,⟨Z1963,Z6713,Z1963,Z1963⟩,⟨Z3325,Z7499,Z3325,Z3325⟩⟩,⟨⟨Z291,(R Z4968 u93 93),Z291,Z291⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5612 u51 51),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R u107 Z2238 107) u108 108),Z6831,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3589,(R Z7746 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z459,(R (R Z5107 u84 84) u93 93),Z459,Z459⟩,⟨(R (R Z1603 u93 93) u127 127),Z5976,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2504 u80 80),Z6926,(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3873⟩,⟨⟨(R u7 Z719 7),Z5270,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1821,Z6380,Z1821,Z1821⟩,⟨(R u121 Z2954 121),Z7126,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4234 u51 51)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4660 u53 53) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5481,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2041,Z6741,Z2041,Z2041⟩,⟨Z3378,(R Z7561 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z325 71),Z4994,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5659 u53 53) u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2310,Z6851,Z2310,Z2310⟩,⟨Z3644,(R Z7778 u108 108),Z3644,Z3644⟩⟩,⟨⟨(R u16 (R u12 Z547 12) 16),(R Z5140 u84 84),(R u16 (R u12 Z547 12) 16),(R u16 (R u12 Z547 12) 16)⟩,⟨(R Z1658 u80 80),Z6048,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u114 Z2602 114),(R Z7005 u108 108),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z4056⟩,⟨⟨(R u16 Z773 16),(R (R Z5327 u90 90) u93 93),(R u16 Z773 16),(R u16 Z773 16)⟩,⟨Z1837,Z6464,Z1837,Z1837⟩,⟨(R u57 Z3022 57),(R Z7167 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4296 u51 51) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4916 u51 51) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1113,(R Z5522 u93 93),Z1113,Z1113⟩,⟨(R u57 Z2089 57),(R Z6760 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3469,(R Z7628 u108 108),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z341 7),(R Z5037 u51 51),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1387,(R Z5712 u51 51),Z1387,Z1387⟩,⟨(R u126 Z2380 126),(R Z6874 u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3691,(R Z7813 u108 108),Z3691,Z3691⟩⟩,⟨⟨Z620,(R Z5196 u90 90),Z620,Z620⟩,⟨(R u65 Z1704 65),(R Z6156 u108 108),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2662 u119 119),Z7054,(R Z2662 u119 119),(R Z2662 u119 119)⟩,(R (R Z4107 u53 53) u117 117)⟩,⟨⟨(R u65 Z847 65),(R Z5356 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1868 u108 108),(R Z6544 u28 28),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z3118 u108 108) u122 122),(R (R Z7253 u28 28) u108 108),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩,(R (R Z4356 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4443,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z943 u23 23) u51 51),(R Z5418 u93 93),(R (R Z943 u23 23) u51 51),(R (R Z943 u23 23) u51 51)⟩,⟨Z1928,Z6632,Z1928,Z1928⟩,⟨(R u63 (R u55 Z3231 55) 63),(R Z7357 u28 28),(R u63 (R u55 Z3231 55) 63),(R u63 (R u55 Z3231 55) 63)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4950 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1193,Z5588,Z1193,Z1193⟩,⟨(R (R Z2185 u108 108) u122 122),Z6811,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3546,(R Z7714 u108 108),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R (R Z5084 u53 53) u84 84) u90 90) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1541 126),(R (R (R Z5828 u51 51) u53 53) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2451 u127 127),Z6899,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3833⟩,⟨⟨(R Z699 u80 80),(R (R Z5243 u53 53) u117 117),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R (R Z1788 u39 39) u51 51),(R Z6256 u28 28),(R (R Z1788 u39 39) u51 51),(R (R Z1788 u39 39) u51 51)⟩,⟨(R u126 Z2818 126),Z7100,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4190 u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4546,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z983,Z5443,Z983,Z983⟩,⟨Z1972,Z6718,Z1972,Z1972⟩,⟨Z3333,Z7510,Z3333,Z3333⟩⟩,⟨⟨Z295,(R (R (R Z4975 u53 53) u93 93) u117 117),Z295,Z295⟩,⟨Z1235,(R Z5627 u51 51),Z1235,Z1235⟩,⟨Z2253,Z6836,Z2253,Z2253⟩,⟨Z3595,(R Z7751 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R Z488 u76 76),(R Z5119 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u16 Z1614 16),(R Z5992 u28 28),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6954,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3877⟩,⟨⟨(R u7 Z725 7),Z5285,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1825,Z6408,Z1825,Z1825⟩,⟨(R u121 Z2958 121),(R Z7134 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4696 u51 51) u53 53) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1079,(R (R Z5490 u53 53) u117 117),Z1079,Z1079⟩,⟨(R Z2052 u39 39),Z6745,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z3386,Z7581,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z329 71),Z5000,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1364 u28 28),(R (R Z5668 u53 53) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6857,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3651,(R Z7791 u108 108),Z3651,Z3651⟩⟩,⟨⟨(R u16 (R u12 Z553 12) 16),(R Z5149 u84 84),(R u16 (R u12 Z553 12) 16),(R u16 (R u12 Z553 12) 16)⟩,⟨(R u1 Z1669 1),Z6068,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R u114 Z2610 114) u122 122),(R Z7031 u108 108),(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,(R Z4065 u93 93)⟩,⟨⟨(R u16 Z778 16),(R (R (R (R Z5336 u53 53) u90 90) u93 93) u117 117),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1845,(R Z6480 u108 108),Z1845,Z1845⟩,⟨(R u121 Z3048 121),Z7203,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4306 u90 90)⟩⟩,⟨⟨⟨Z157,Z4925,Z157,Z157⟩,⟨Z1119,(R (R (R Z5538 u53 53) u93 93) u117 117),Z1119,Z1119⟩,⟨(R u121 Z2119 121),Z6771,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3488,(R (R Z7648 u28 28) u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5052 u53 53) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1391,Z5730,Z1391,Z1391⟩,⟨(R u126 Z2388 126),(R Z6879 u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3713,Z7825,Z3713,Z3713⟩⟩,⟨⟨Z629,(R (R (R Z5204 u53 53) u90 90) u117 117),Z629,Z629⟩,⟨Z1734,Z6184,Z1734,Z1734⟩,⟨Z2666,Z7059,Z2666,Z2666⟩,(R Z4122 u84 84)⟩,⟨⟨(R u65 Z854 65),(R Z5366 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1876,(R (R Z6556 u28 28) u108 108),Z1876,Z1876⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z7268 u108 108),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩,(R Z4382 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4455 u53 53) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z964 u84 84),(R Z5423 u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1945 u46 46),Z6656,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u126 Z3306 126),(R Z7379 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z267,Z4956,Z267,Z267⟩,⟨(R u56 Z1200 56),(R (R Z5594 u53 53) u117 117),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u107 Z2226 107),Z6816,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3566,(R Z7728 u108 108),Z3566,Z3566⟩⟩,⟨⟨(R u12 Z441 12),(R Z5092 u84 84),(R u12 Z441 12),(R u12 Z441 12)⟩,⟨Z1554,Z5878,Z1554,Z1554⟩,⟨(R u16 Z2463 16),(R Z6913 u108 108),(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3859⟩,⟨⟨Z703,Z5251,Z703,Z703⟩,⟨(R u107 Z1796 107),(R Z6280 u108 108),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u56 (R u55 Z2888 55) 56),Z7104,(R u56 (R u55 Z2888 55) 56),(R u56 (R u55 Z2888 55) 56)⟩,Z4208⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4576 u53 53) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,Z5454,Z1023,Z1023⟩,⟨Z1976,Z6731,Z1976,Z1976⟩,⟨Z3341,(R Z7518 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z308 7),Z4981,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 Z1245 57),(R (R Z5634 u53 53) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u12 Z2257 12),(R Z6841 u28 28),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3613,(R Z7760 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5125 u84 84),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1637,Z6008,Z1637,Z1637⟩,⟨(R u121 Z2548 121),(R Z6978 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3881⟩,⟨⟨(R u71 Z748 71),(R (R Z5294 u53 53) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1829,Z6424,Z1829,Z1829⟩,⟨(R u121 Z2962 121),Z7146,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4716 u53 53) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1088,(R Z5510 u93 93),Z1088,Z1088⟩,⟨Z2074,Z6751,Z2074,Z2074⟩,⟨Z3425,(R Z7592 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z333 71),Z5014,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1370,(R (R Z5683 u53 53) u117 117),Z1370,Z1370⟩,⟨Z2336,Z6861,Z2336,Z2336⟩,⟨Z3663,Z7800,Z3663,Z3663⟩⟩,⟨⟨(R u12 Z561 12),(R Z5165 u84 84),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u65 Z1689 65),Z6084,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2643,Z7040,Z2643,Z2643⟩,Z4081⟩,⟨⟨(R u1 Z817 1),(R Z5342 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1851,Z6500,Z1851,Z1851⟩,⟨Z3071,(R Z7223 u108 108),Z3071,Z3071⟩,Z4332⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4933 u53 53) u117 117),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1125,(R (R (R Z5547 u53 53) u93 93) u117 117),Z1125,Z1125⟩,⟨(R u121 Z2126 121),Z6777,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3501,(R Z7689 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z367 71),(R Z5062 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z5743 u51 51) u53 53) u117 117),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2394 126),Z6887,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3737,(R Z7838 u108 108),Z3737,Z3737⟩⟩,⟨⟨(R Z649 u93 93),Z5214,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u114 Z1746 114),Z6200,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2686,(R Z7064 u108 108),Z2686,Z2686⟩,(R Z4139 u84 84)⟩,⟨⟨Z866,(R Z5375 u90 90),Z866,Z866⟩,⟨(R (R Z1897 u39 39) u53 53),Z6573,(R (R Z1897 u39 39) u53 53),(R (R Z1897 u39 39) u53 53)⟩,⟨(R u126 Z3197 126),Z7276,(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4396 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4414 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u114 Z897 114),(R (R (R Z5393 u53 53) u90 90) u117 117),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R Z1920 u117 117),(R Z6585 u108 108),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z3203 126),(R Z7322 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4940 u90 90),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u71 Z1161 71),(R Z5564 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2159 u46 46),Z6799,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3512,Z7699,Z3512,Z3512⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5069 u53 53) u84 84) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5770 u53 53) u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u63 Z2417 63),Z6892,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3759⟩,⟨⟨(R u16 Z654 16),(R Z5228 u93 93),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R u114 Z1754 114),(R Z6220 u108 108),(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7086,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R Z4163 u84 84)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4494 u51 51),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z971,Z5431,Z971,Z971⟩,⟨Z1957,Z6684,Z1957,Z1957⟩,⟨Z3321,(R Z7491 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z288,Z4964,Z288,Z288⟩,⟨Z1222,Z5606,Z1222,Z1222⟩,⟨(R u107 Z2234 107),Z6827,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3574,(R Z7741 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z5103 u84 84) u93 93),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1585,Z5960,Z1585,Z1585⟩,⟨(R Z2501 u108 108),Z6923,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3864⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R (R Z5264 u53 53) u117 117),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1818,(R Z6364 u28 28),Z1818,Z1818⟩,⟨(R u57 Z2941 57),(R Z7118 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4224⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4636 u53 53) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1050,(R Z5468 u51 51),Z1050,Z1050⟩,⟨(R u71 Z2018 71),(R Z6738 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3373,Z7547,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z321 71),Z4989,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5653,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u12 Z2262 12),(R Z6846 u28 28),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3619,Z7771,Z3619,Z3619⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z5133 u51 51) u84 84),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1655 u80 80),Z6032,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u114 Z2596 114),(R Z6992 u28 28),(R u114 Z2596 114),(R u114 Z2596 114)⟩,Z3907⟩,⟨⟨(R u16 Z768 16),(R Z5320 u90 90),(R u16 Z768 16),(R u16 Z768 16)⟩,⟨Z1834,Z6452,Z1834,Z1834⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7159 u108 108),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4284 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4910 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1105,(R (R (R Z5517 u53 53) u93 93) u117 117),Z1105,Z1105⟩,⟨(R Z2081 u120 120),Z6756,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3446,Z7613,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z338 7),(R Z5031 u51 51),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1376,(R (R Z5703 u53 53) u117 117),Z1376,Z1376⟩,⟨Z2346,Z6867,Z2346,Z2346⟩,⟨Z3675,Z7809,Z3675,Z3675⟩⟩,⟨⟨Z606,(R Z5176 u84 84),Z606,Z606⟩,⟨(R u65 Z1700 65),Z6120,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2659,Z7046,Z2659,Z2659⟩,Z4093⟩,⟨⟨(R u65 Z840 65),(R Z5350 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1863,Z6524,Z1863,Z1863⟩,⟨Z3102,Z7243,Z3102,Z3102⟩,(R (R Z4353 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4427,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z938 u23 23),(R Z5401 u90 90),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1924,Z6604,Z1924,Z1924⟩,⟨(R u126 (R Z3210 u122 122) 126),(R Z7349 u108 108),(R u126 (R Z3210 u122 122) 126),(R u126 (R Z3210 u122 122) 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4945 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1172 71),(R (R (R (R Z5577 u51 51) u53 53) u93 93) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2171,Z6807,Z2171,Z2171⟩,⟨Z3524,Z7705,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5077 u84 84) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5818 u51 51),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u107 Z2434 107),Z6896,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3823⟩,⟨⟨Z683,Z5239,Z683,Z683⟩,⟨Z1760,Z6244,Z1760,Z1760⟩,⟨(R u62 Z2792 62),(R Z7097 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4527,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z977,Z5436,Z977,Z977⟩,⟨Z1966,Z6714,Z1966,Z1966⟩,⟨Z3326,(R Z7502 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z292,(R Z4969 u93 93),Z292,Z292⟩,⟨(R Z1232 u120 120),(R (R Z5613 u53 53) u117 117),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R u107 Z2239 107) u108 108),Z6832,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3591,(R Z7748 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z473,(R (R Z5108 u84 84) u93 93),Z473,Z473⟩,⟨(R Z1604 u127 127),Z5980,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2505 u80 80) u108 108),Z6927,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,Z3874⟩,⟨⟨(R u7 Z720 7),(R Z5272 u51 51),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1822,Z6384,Z1822,Z1822⟩,⟨(R u121 Z2955 121),(R Z7128 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4238 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4666,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5483 u51 51),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u56 Z2042 56),Z6742,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3382,(R Z7562 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z326 71),Z4995,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1341,Z5661,Z1341,Z1341⟩,⟨Z2313,(R Z6852 u108 108),Z2313,Z2313⟩,⟨Z3645,(R Z7787 u108 108),Z3645,Z3645⟩⟩,⟨⟨(R u12 Z548 12),(R Z5141 u84 84),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1659,Z6052,Z1659,Z1659⟩,⟨(R u114 Z2605 114),Z7007,(R u114 Z2605 114),(R u114 Z2605 114)⟩,(R Z4058 u90 90)⟩,⟨⟨(R u16 Z774 16),(R (R Z5328 u90 90) u93 93),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1838,Z6468,Z1838,Z1838⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7168 u108 108),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R (R (R Z4298 u53 53) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4917 u53 53) u84 84) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1114,(R Z5525 u93 93),Z1114,Z1114⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6762,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3470,(R Z7633 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R (R Z5038 u53 53) u117 117),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1388,(R (R Z5713 u53 53) u117 117),Z1388,Z1388⟩,⟨(R u126 Z2382 126),Z6875,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3708,Z7815,Z3708,Z3708⟩⟩,⟨⟨Z621,(R Z5198 u90 90),Z621,Z621⟩,⟨Z1706,Z6160,Z1706,Z1706⟩,⟨Z2663,Z7055,Z2663,Z2663⟩,(R (R Z4108 u53 53) u117 117)⟩,⟨⟨(R u65 Z849 65),(R (R Z5358 u51 51) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1869 u108 108),(R Z6548 u28 28),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z3119 u122 122),(R Z7261 u108 108),(R Z3119 u122 122),(R Z3119 u122 122)⟩,(R Z4371 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4450 u51 51),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z954,(R Z5419 u93 93),Z954,Z954⟩,⟨Z1931,Z6636,Z1931,Z1931⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7358 u28 28) u108 108),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4952 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u56 Z1195 56),Z5590,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R (R Z2186 u108 108) u122 122),Z6813,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3550,Z7715,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5088 u84 84) u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1542 126),(R (R Z5833 u53 53) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2454,Z6903,Z2454,Z2454⟩,Z3835⟩,⟨⟨(R Z700 u80 80),Z5245,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R (R (R Z1790 u39 39) u43 43) u51 51),Z6260,(R (R (R Z1790 u39 39) u43 43) u51 51),(R (R (R Z1790 u39 39) u43 43) u51 51)⟩,⟨(R u56 (R u55 Z2882 55) 56),Z7101,(R u56 (R u55 Z2882 55) 56),(R u56 (R u55 Z2882 55) 56)⟩,(R Z4192 u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4547,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z986,Z5447,Z986,Z986⟩,⟨Z1973,Z6719,Z1973,Z1973⟩,⟨Z3335,(R Z7512 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z296,(R Z4977 u93 93),Z296,Z296⟩,⟨(R u57 Z1239 57),(R (R Z5628 u53 53) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2254,Z6837,Z2254,Z2254⟩,⟨Z3596,(R Z7752 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5120 u84 84),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5996,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u114 Z2541 114) 121),(R Z6955 u108 108),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3878⟩,⟨⟨(R u71 Z742 71),(R (R Z5288 u53 53) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1826,(R Z6412 u28 28),Z1826,Z1826⟩,⟨(R u121 Z2959 121),(R Z7135 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4256 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4702 u51 51),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1082,(R (R (R Z5499 u51 51) u53 53) u117 117),Z1082,Z1082⟩,⟨Z2058,Z6746,Z2058,Z2058⟩,⟨Z3388,(R Z7584 u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z5008 u53 53) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1365 u28 28),Z5670,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6858,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3653,(R Z7792 u108 108),Z3653,Z3653⟩⟩,⟨⟨(R u12 Z555 12),(R Z5150 u84 84),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u1 Z1672 1),Z6072,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R u114 Z2611 114) u122 122),(R Z7032 u108 108),(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,(R Z4066 u93 93)⟩,⟨⟨(R u16 Z782 16),(R (R Z5338 u90 90) u93 93),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1847,Z6484,Z1847,Z1847⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7204,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R Z4307 u90 90)⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4927,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1121,(R Z5543 u93 93),Z1121,Z1121⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6772,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3489,(R Z7650 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5057 u84 84) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1392,(R Z5733 u51 51),Z1392,Z1392⟩,⟨(R u126 Z2390 126),Z6881,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3715,(R Z7827 u108 108),Z3715,Z3715⟩⟩,⟨⟨Z632,(R Z5208 u93 93),Z632,Z632⟩,⟨(R u114 Z1741 114),Z6188,(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R u56 Z2683 56),Z7060,(R u56 Z2683 56),(R u56 Z2683 56)⟩,(R Z4124 u84 84)⟩,⟨⟨(R u65 Z856 65),(R (R Z5368 u51 51) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1893 u39 39),(R Z6560 u28 28),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7273,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4383 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4470,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z966 u84 84),(R Z5424 u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1948 u46 46),(R Z6660 u108 108),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7384 u108 108),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z268,Z4958,Z268,Z268⟩,⟨(R u56 Z1201 56),Z5596,(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u107 Z2228 107),Z6818,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3568,(R Z7733 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z446,(R Z5095 u84 84),Z446,Z446⟩,⟨(R u63 Z1557 63),Z5898,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u16 Z2472 16),Z6918,(R u16 Z2472 16),(R u16 Z2472 16)⟩,Z3860⟩,⟨⟨(R Z704 u80 80),(R Z5253 u51 51),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u107 Z1799 107),Z6284,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u56 Z2891 56),Z7105,(R u56 Z2891 56),(R u56 Z2891 56)⟩,Z4212⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4582,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1044 u23 23),Z5456,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u71 Z2007 71),Z6732,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3351,Z7520,Z3351,Z3351⟩⟩,⟨⟨(R (R (R u7 Z317 7) u23 23) u39 39),Z4983,(R (R (R u7 Z317 7) u23 23) u39 39),(R (R (R u7 Z317 7) u23 23) u39 39)⟩,⟨(R u57 Z1248 57),Z5636,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u12 Z2258 12),(R Z6842 u28 28),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3614,(R Z7761 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z493,(R Z5127 u84 84),Z493,Z493⟩,⟨Z1641,Z6012,Z1641,Z1641⟩,⟨(R u114 Z2587 114),Z6980,(R u114 Z2587 114),(R u114 Z2587 114)⟩,Z3882⟩,⟨⟨(R u71 Z749 71),Z5296,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1830,Z6428,Z1830,Z1830⟩,⟨(R u121 Z2963 121),Z7147,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4266 u90 90)⟩⟩,⟨⟨⟨Z87,(R (R Z4905 u84 84) u90 90),Z87,Z87⟩,⟨Z1095,(R Z5511 u93 93),Z1095,Z1095⟩,⟨(R Z2077 u120 120),Z6752,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3427,(R (R Z7593 u28 28) u108 108),Z3427,Z3427⟩⟩,⟨⟨Z334,(R Z5016 u51 51),Z334,Z334⟩,⟨Z1372,(R Z5688 u51 51),Z1372,Z1372⟩,⟨Z2339,Z6863,Z2339,Z2339⟩,⟨Z3665,Z7801,Z3665,Z3665⟩⟩,⟨⟨(R u16 (R u12 Z564 12) 16),(R (R (R Z5168 u53 53) u84 84) u117 117),(R u16 (R u12 Z564 12) 16),(R u16 (R u12 Z564 12) 16)⟩,⟨(R u65 Z1692 65),Z6092,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2647,Z7041,Z2647,Z2647⟩,Z4082⟩,⟨⟨(R u1 Z821 1),(R Z5344 u90 90),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1854,Z6504,Z1854,Z1854⟩,⟨(R Z3092 u64 64),Z7227,(R Z3092 u64 64),(R Z3092 u64 64)⟩,Z4340⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4935,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1126,(R Z5549 u93 93),Z1126,Z1126⟩,⟨(R u121 Z2128 121),Z6793,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3503,(R Z7690 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z370 71),(R Z5063 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5748 u53 53) u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2396,Z6888,Z2396,Z2396⟩,⟨Z3739,(R Z7843 u108 108),Z3739,Z3739⟩⟩,⟨⟨(R Z650 u93 93),Z5215,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1749,Z6204,Z1749,Z1749⟩,⟨(R u114 Z2694 114),Z7066,(R u114 Z2694 114),(R u114 Z2694 114)⟩,(R Z4140 u84 84)⟩,⟨⟨Z875,(R (R Z5377 u51 51) u90 90),Z875,Z875⟩,⟨Z1898,Z6576,Z1898,Z1898⟩,⟨(R u126 Z3198 126),(R Z7283 u108 108),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R (R (R Z4405 u53 53) u93 93) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4415 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u114 Z909 114),(R Z5395 u90 90),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R Z1921 u117 117),(R Z6588 u108 108),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 Z3207 126),(R Z7333 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z194,(R Z4941 u90 90),Z194,Z194⟩,⟨(R u71 Z1163 71),(R (R Z5567 u51 51) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2161 u46 46),Z6801,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3519,(R Z7701 u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z418 65),(R Z5071 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1461,Z5772,Z1461,Z1461⟩,⟨(R (R Z2423 u39 39) u43 43),Z6893,(R (R Z2423 u39 39) u43 43),(R (R Z2423 u39 39) u43 43)⟩,Z3760⟩,⟨⟨Z657,(R (R (R Z5231 u53 53) u93 93) u117 117),Z657,Z657⟩,⟨(R u114 Z1755 114),Z6224,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2772,(R Z7091 u108 108),Z2772,Z2772⟩,(R (R Z4172 u51 51) u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4506,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z973,Z5432,Z973,Z973⟩,⟨Z1961,(R Z6696 u108 108),Z1961,Z1961⟩,⟨Z3322,Z7494,Z3322,Z3322⟩⟩,⟨⟨Z289,(R Z4966 u93 93),Z289,Z289⟩,⟨(R Z1229 u84 84),Z5609,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z6829 u28 28),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3575,(R Z7743 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u12 Z456 12),(R (R Z5104 u84 84) u93 93),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5964,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R Z2502 u80 80) u108 108),Z6924,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,Z3866⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z5266,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1819,Z6368,Z1819,Z1819⟩,⟨(R u57 Z2947 57),Z7119,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4227⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4654 u51 51),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1072 u117 117),(R (R Z5469 u53 53) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2021 71),Z6739,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3375,(R Z7548 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z322 71),Z4991,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5656,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2295,Z6848,Z2295,Z2295⟩,⟨Z3620,(R Z7772 u108 108),Z3620,Z3620⟩⟩,⟨⟨(R u107 Z538 107),(R (R (R Z5134 u53 53) u84 84) u117 117),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1656 u80 80),Z6036,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u114 Z2598 114),(R (R Z6997 u28 28) u108 108),(R u114 Z2598 114),(R u114 Z2598 114)⟩,(R Z4052 u84 84)⟩,⟨⟨(R u16 (R u12 Z770 12) 16),(R (R (R Z5323 u53 53) u90 90) u117 117),(R u16 (R u12 Z770 12) 16),(R u16 (R u12 Z770 12) 16)⟩,⟨Z1835,(R Z6456 u28 28),Z1835,Z1835⟩,⟨Z3018,Z7161,Z3018,Z3018⟩,(R Z4286 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4911 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1108,(R Z5519 u93 93),Z1108,Z1108⟩,⟨(R Z2082 u120 120),Z6757,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3451,(R Z7614 u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R (R Z5032 u53 53) u117 117),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1381,Z5709,Z1381,Z1381⟩,⟨Z2347,Z6869,Z2347,Z2347⟩,⟨Z3689,Z7810,Z3689,Z3689⟩⟩,⟨⟨Z609,(R (R (R (R Z5183 u51 51) u53 53) u84 84) u117 117),Z609,Z609⟩,⟨(R u65 Z1701 65),(R Z6132 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2660 u119 119),(R Z7049 u108 108),(R Z2660 u119 119),(R Z2660 u119 119)⟩,Z4096⟩,⟨⟨(R u65 Z843 65),(R Z5352 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1865 u108 108),Z6528,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z3104,(R Z7244 u108 108),Z3104,Z3104⟩,(R (R Z4354 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4431,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z940 u23 23) u51 51),(R (R (R (R Z5408 u51 51) u53 53) u90 90) u117 117),(R (R Z940 u23 23) u51 51),(R (R Z940 u23 23) u51 51)⟩,⟨Z1925,(R Z6616 u108 108),Z1925,Z1925⟩,⟨(R u63 (R u55 Z3228 55) 63),(R Z7355 u28 28),(R u63 (R u55 Z3228 55) 63),(R u63 (R u55 Z3228 55) 63)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4947 u51 51) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1177 u119 119),(R (R (R Z5582 u53 53) u93 93) u117 117),(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨Z2180,(R Z6808 u28 28),Z2180,Z2180⟩,⟨Z3531,(R Z7708 u108 108),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5078 u84 84) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5819 u53 53) u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u107 Z2438 107),(R Z6897 u108 108),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3829⟩,⟨⟨Z684,Z5240,Z684,Z684⟩,⟨Z1765,Z6248,Z1765,Z1765⟩,⟨(R u126 (R u114 Z2815 114) 126),Z7098,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩,(R Z4183 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4539 u53 53) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z980,(R (R Z5439 u53 53) u117 117),Z980,Z980⟩,⟨Z1968,Z6715,Z1968,Z1968⟩,⟨Z3328,Z7507,Z3328,Z3328⟩⟩,⟨⟨Z293,(R Z4971 u93 93),Z293,Z293⟩,⟨(R (R Z1233 u84 84) u120 120),Z5615,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R u107 Z2240 107) u108 108),Z6834,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3593,(R Z7749 u28 28),Z3593,Z3593⟩⟩,⟨⟨Z484,(R (R (R (R Z5111 u53 53) u84 84) u93 93) u117 117),Z484,Z484⟩,⟨(R (R Z1605 u93 93) u127 127),Z5984,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R Z2506 u80 80) u108 108),(R Z6928 u108 108),(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,Z3875⟩,⟨⟨(R u7 Z722 7),(R (R Z5273 u53 53) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1823,Z6392,Z1823,Z1823⟩,⟨(R u121 Z2956 121),(R Z7132 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4240 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4668,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1076,(R (R Z5484 u53 53) u117 117),Z1076,Z1076⟩,⟨(R u56 Z2044 56),Z6743,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3384,(R Z7578 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z327 71),(R Z4997 u51 51),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1358,Z5665,Z1358,Z1358⟩,⟨(R (R Z2316 u46 46) u61 61),Z6854,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3647,Z7788,Z3647,Z3647⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z5143 u51 51) u84 84),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u1 Z1663 1),Z6056,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u114 Z2607 114) u122 122),Z7011,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,(R Z4060 u90 90)⟩,⟨⟨(R u16 (R u12 Z775 12) 16),(R (R Z5330 u90 90) u93 93),(R u16 (R u12 Z775 12) 16),(R u16 (R u12 Z775 12) 16)⟩,⟨Z1839,Z6472,Z1839,Z1839⟩,⟨(R u121 Z3046 121),(R Z7178 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R (R Z4299 u53 53) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4921 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1116,(R Z5532 u93 93),Z1116,Z1116⟩,⟨(R u121 Z2115 121),Z6768,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3472,(R Z7639 u108 108),Z3472,Z3472⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z5040,(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨Z1389,Z5725,Z1389,Z1389⟩,⟨(R u126 Z2384 126),Z6876,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3710,(R Z7823 u108 108),Z3710,Z3710⟩⟩,⟨⟨Z623,(R Z5200 u90 90),Z623,Z623⟩,⟨Z1712,Z6172,Z1712,Z1712⟩,⟨(R Z2664 u119 119),Z7056,(R Z2664 u119 119),(R Z2664 u119 119)⟩,Z4114⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5359 u53 53) u90 90) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1870 u108 108),(R Z6549 u28 28),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z3120 u108 108) u122 122),Z7263,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩,(R Z4374 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4452 u51 51),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z958,(R Z5420 u93 93),Z958,Z958⟩,⟨Z1934,(R Z6640 u108 108),Z1934,Z1934⟩,⟨(R u126 Z3302 126),Z7372,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4953,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u56 Z1197 56),Z5591,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2187 u122 122),(R Z6814 u108 108),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3563,(R Z7723 u108 108),Z3563,Z3563⟩⟩,⟨⟨Z436,(R Z5090 u84 84),Z436,Z436⟩,⟨(R u126 Z1546 126),(R (R Z5848 u53 53) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2459,Z6905,Z2459,Z2459⟩,Z3854⟩,⟨⟨(R Z701 u80 80),Z5247,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R (R (R Z1791 u39 39) u43 43) u51 51),Z6272,(R (R (R Z1791 u39 39) u43 43) u51 51),(R (R (R Z1791 u39 39) u43 43) u51 51)⟩,⟨(R u56 (R u55 Z2884 55) 56),Z7102,(R u56 (R u55 Z2884 55) 56),(R u56 (R u55 Z2884 55) 56)⟩,Z4196⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4562,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z989,(R Z5449 u51 51),Z989,Z989⟩,⟨Z1974,Z6720,Z1974,Z1974⟩,⟨Z3337,Z7515,Z3337,Z3337⟩⟩,⟨⟨Z297,Z4979,Z297,Z297⟩,⟨(R u57 Z1242 57),Z5630,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u12 Z2255 12),(R Z6839 u28 28),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3609,(R Z7754 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z5122 u51 51) u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1633,Z6000,Z1633,Z1633⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6957,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3879⟩,⟨⟨(R u71 Z745 71),Z5290,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1827,Z6416,Z1827,Z1827⟩,⟨(R u121 Z2960 121),(R Z7141 u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4258 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4704 u51 51),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1083,(R (R Z5504 u53 53) u117 117),Z1083,Z1083⟩,⟨Z2067,Z6748,Z2067,Z2067⟩,⟨Z3390,Z7585,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z331 71),Z5010,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1368,Z5680,Z1368,Z1368⟩,⟨Z2323,(R Z6859 u108 108),Z2323,Z2323⟩,⟨Z3656,Z7798,Z3656,Z3656⟩⟩,⟨⟨(R u16 (R u12 Z557 12) 16),(R (R Z5152 u51 51) u84 84),(R u16 (R u12 Z557 12) 16),(R u16 (R u12 Z557 12) 16)⟩,⟨(R u1 Z1677 1),Z6076,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R u114 Z2612 114) u122 122),Z7037,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,(R Z4068 u93 93)⟩,⟨⟨Z811,(R Z5340 u90 90),Z811,Z811⟩,⟨Z1848,(R Z6493 u28 28),Z1848,Z1848⟩,⟨(R u121 Z3059 121),(R Z7211 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4316 u93 93)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4929,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1123,(R Z5544 u93 93),Z1123,Z1123⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6774,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3498,(R Z7663 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z364 71),(R Z5058 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1393,(R (R Z5734 u53 53) u117 117),Z1393,Z1393⟩,⟨(R u126 Z2391 126),Z6884,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3733,(R Z7828 u108 108),Z3733,Z3733⟩⟩,⟨⟨(R Z646 u93 93),Z5209,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1743,Z6192,Z1743,Z1743⟩,⟨(R u56 Z2684 56),Z7061,(R u56 Z2684 56),(R u56 Z2684 56)⟩,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨Z859,(R (R (R Z5369 u53 53) u90 90) u117 117),Z859,Z859⟩,⟨(R (R Z1894 u39 39) u53 53),(R Z6564 u28 28),(R (R Z1894 u39 39) u53 53),(R (R Z1894 u39 39) u53 53)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R Z7274 u108 108),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩,(R Z4391 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4474,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z967 u84 84),(R (R Z5426 u51 51) u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1950 u46 46),Z6664,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z3318,Z7390,Z3318,Z3318⟩⟩,⟨⟨Z269,Z4959,Z269,Z269⟩,⟨(R u56 Z1202 56),Z5598,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u107 Z2230 107),(R Z6819 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3569,(R Z7734 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z447,(R (R Z5097 u51 51) u84 84),Z447,Z447⟩,⟨(R u63 Z1560 63),Z5918,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6919,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3861⟩,⟨⟨Z705,(R (R Z5254 u53 53) u117 117),Z705,Z705⟩,⟨(R u107 Z1805 107),Z6352,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u56 Z2897 56),Z7107,(R u56 Z2897 56),(R u56 Z2897 56)⟩,Z4215⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4621,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1046 u23 23) u53 53),Z5457,(R (R Z1046 u23 23) u53 53),(R (R Z1046 u23 23) u53 53)⟩,⟨(R u71 Z2010 71),Z6734,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3353,(R (R Z7527 u28 28) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z318 71),Z4984,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1276 121),(R (R (R Z5643 u51 51) u53 53) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2259,(R Z6843 u28 28),Z2259,Z2259⟩,⟨Z3615,(R (R Z7763 u28 28) u108 108),Z3615,Z3615⟩⟩,⟨⟨(R u12 Z499 12),(R Z5128 u84 84),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1643,(R Z6016 u108 108),Z1643,Z1643⟩,⟨(R u114 Z2589 114),(R Z6982 u28 28),(R u114 Z2589 114),(R u114 Z2589 114)⟩,Z3883⟩,⟨⟨(R u71 Z751 71),(R (R Z5308 u53 53) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1831,Z6432,Z1831,Z1831⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7148 u108 108),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R Z4270 u90 90)⟩⟩,⟨⟨⟨Z88,(R Z4906 u84 84),Z88,Z88⟩,⟨(R Z1100 u30 30),(R Z5513 u93 93),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2078,Z6753,Z2078,Z2078⟩,⟨Z3428,(R Z7595 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5017 u53 53) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1373,(R (R Z5689 u53 53) u117 117),Z1373,Z1373⟩,⟨Z2342,Z6864,Z2342,Z2342⟩,⟨Z3666,Z7803,Z3666,Z3666⟩⟩,⟨⟨Z599,(R Z5170 u84 84),Z599,Z599⟩,⟨(R u65 Z1694 65),Z6104,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2648,Z7042,Z2648,Z2648⟩,Z4084⟩,⟨⟨(R u1 Z823 1),(R Z5345 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1856,Z6508,Z1856,Z1856⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7234 u108 108),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,Z4342⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4937 u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1127,(R Z5559 u93 93),Z1127,Z1127⟩,⟨Z2136,Z6794,Z2136,Z2136⟩,⟨Z3505,(R Z7692 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z387,(R Z5065 u84 84),Z387,Z387⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5763 u51 51),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2401,Z6889,Z2401,Z2401⟩,⟨Z3741,(R Z7844 u108 108),Z3741,Z3741⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z5218 u53 53) u117 117),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u114 Z1750 114),Z6208,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u114 Z2695 114),Z7082,(R u114 Z2695 114),(R u114 Z2695 114)⟩,(R Z4142 u84 84)⟩,⟨⟨Z878,(R (R (R Z5378 u53 53) u90 90) u117 117),Z878,Z878⟩,⟨Z1899,Z6580,Z1899,Z1899⟩,⟨(R u126 Z3199 126),(R Z7287 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R (R (R Z4406 u53 53) u93 93) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31253 ok31253)
