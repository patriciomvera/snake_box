import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s40966 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342703) (lf 7305703377987562766374) (lf 57349)) (node (lf 22542605918217) (lf 85769021243420) (lf 22542605918217) (lf 22542605918217)) (node (lf 51132727140427) (lf 9150485886046581620800) (lf 51132727140427) (lf 51132727140427)) (node (lf 61030076604459) (lf 1130522266879852612) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 109960827576452) (lf 819749699241558060) (lf 8191264192615101841456) (lf 109960827576452)) (node (lf 26941189365801) (lf 112157300195368) (lf 26941189365801) (lf 26941189365801)) (node (lf 14564368595) (lf 8265096220299510841420) (lf 14564368595) (lf 14564368595)) (node (lf 8121147495) (lf 7231889363602151653384) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812127763) (lf 963880277192015879) (lf 8781650089261079969866) (lf 1812127763)) (node (lf 4362575901) (lf 9150548925446248644652) (lf 4362575901) (lf 4362575901)) (node (lf 123709622493385) (lf 137998105485324) (lf 123709622493385) (lf 123709622493385)) (node (lf 3178761) (lf 7231889365801174908940) (lf 3178761) (lf 3178761))) (node (node (lf 4228112407) (lf 8412490002516081475612) (lf 4228112407) (lf 4228112407)) (node (lf 8412670170696942895236) (lf 1026920777712959542) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123709958095064) (lf 1130514567479771162) (lf 123709958095064) (lf 123709958095064)) (node (lf 3309887) (lf 7453376400973216923670) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597573) (lf 3416479) (lf 7305793449980110340134) (lf 1597573)) (node (lf 95668988559498) (lf 963864884028997672) (lf 95668988559498) (lf 95668988559498)) (node (lf 8707854107422429315212) (lf 8486466149786613104704) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676941) (lf 1130534363252768862) (lf 15906676941) (lf 15906676941))) (node (node (lf 81000834017453136398098436) (lf 864791188308672523) (lf 972886383511928902) (lf 81000834017453136398098436)) (node (lf 11879686289) (lf 136347495776296) (lf 11879686289) (lf 11879686289)) (node (lf 103367511432038939215151126) (lf 8486529206778466173004) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1693419988264583256) (lf 999900281473581064) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1237015) (lf 112157300195339) (lf 1237015) (lf 1237015)) (node (lf 4362592305) (lf 117659958689846) (lf 4362592305) (lf 4362592305)) (node (lf 12765570287955624935450) (lf 1130500272620437512) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3293463) (lf 1071957875780075532) (lf 3293463) (lf 3293463))) (node (node (lf 532497) (lf 116558702215196) (lf 532497) (lf 532497)) (node (lf 127008023109831) (lf 123158724870216) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876069) (lf 1130496976098770982) (lf 1876069) (lf 1876069)) (node (lf 3162443) (lf 7453277323980437848090) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630618117) (lf 10469212171) (lf 7969786166841337839658) (lf 4630618117)) (node (lf 97318390292621) (lf 13422362664) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972615) (lf 7896125307828606435400) (lf 14966972615) (lf 14966972615)) (node (lf 16040960177) (lf 7305586267904576503816) (lf 16040960177) (lf 16040960177))) (node (node (lf 647215) (lf 737291) (lf 7969885257028256448574) (lf 647215)) (node (lf 1499191) (lf 11543593004) (lf 1499191) (lf 1499191)) (node (lf 8191327264458147414166) (lf 8486511196778003169364) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056429) (lf 7969885227341442498568) (lf 2056429) (lf 2056429))) (node (node (lf 5972877321) (lf 1117010364392734806) (lf 5972877321) (lf 5972877321)) (node (lf 13624713411) (lf 7527172402059630149686) (lf 13624713411) (lf 13624713411)) (node (lf 15101304989) (lf 1130496974353940492) (lf 15101304989) (lf 15101304989)) (node (lf 3162407) (lf 7453178242589612261398) (lf 3162407) (lf 3162407))) (node (node (lf 15235080355) (lf 864776897476165660) (lf 15235080355) (lf 15235080355)) (node (lf 48933703852041) (lf 126458065109076) (lf 48933703852041) (lf 48933703852041)) (node (lf 65428391780423) (lf 1130514568553513002) (lf 65428391780423) (lf 65428391780423)) (node (lf 3359063) (lf 7453250307880231714852) (lf 3359063) (lf 3359063)))) (node (node (node (lf 581639) (lf 105562176487464) (lf 882806693846089776) (lf 581639)) (node (lf 4228243499) (lf 1026926274868150312) (lf 4228243499) (lf 4228243499)) (node (lf 5704933395) (lf 963880278534307912) (lf 5704933395) (lf 5704933395)) (node (lf 2056439) (lf 7453223270889304653832) (lf 2056439) (lf 2056439))) (node (node (lf 7600842271574581133446) (lf 16644137080) (lf 8781623064364780814404) (lf 7600842271574581133446)) (node (lf 135802102669463) (lf 9150485875051465343020) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287332425) (lf 9150593984532266614870) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105537) (lf 7010438364923710062604) (lf 2105537) (lf 2105537))) (node (node (lf 1946378253) (lf 918820090991149084) (lf 1946378253) (lf 1946378253)) (node (lf 97926681079912863791333380) (lf 8265096208204882935862) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123160269340830) (lf 1130507970141470742) (lf 123160269340830) (lf 123160269340830)) (node (lf 3391789) (lf 882806692101259286) (lf 3391789) (lf 3391789))) (node (node (lf 15369281669) (lf 9150503880653881835548) (lf 15369281669) (lf 15369281669)) (node (lf 58829979623499) (lf 15033253984) (lf 58829979623499) (lf 58829979623499)) (node (lf 127008828350631) (lf 138001998348358) (lf 127008828350631) (lf 127008828350631)) (node (lf 3457381) (lf 7453340379872779288612) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 548869) (lf 3252619) (lf 882806693175001126) (lf 548869)) (node (lf 1333088032240467976) (lf 1008892085552283676) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 59928551710733) (lf 8412634137495366893632) (lf 59928551710733) (lf 59928551710733)) (node (lf 13355929156955920744490) (lf 138001997496390) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 614411) (lf 900814488306286603) (lf 882809992917844030) (lf 614411)) (node (lf 26941055115281) (lf 1026937269984591912) (lf 26941055115281) (lf 26941055115281)) (node (lf 14832836821) (lf 9150539935839179931724) (lf 14832836821) (lf 14832836821)) (node (lf 974935) (lf 828759097586614280) (lf 974935) (lf 974935))) (node (node (lf 1269907) (lf 1008916276754251848) (lf 1269907) (lf 1269907)) (node (lf 11732417495893667069982) (lf 94565114265644) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1008925627905638600) (lf 138000521404464) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3195149) (lf 7010555458514021908492) (lf 3195149) (lf 3195149))) (node (node (lf 12819095707) (lf 7084369465202851627036) (lf 12819095707) (lf 12819095707)) (node (lf 56629748359235) (lf 116561118134336) (lf 56629748359235) (lf 56629748359235)) (node (lf 140752589652184) (lf 1130534358689366042) (lf 140752589652184) (lf 140752589652184)) (node (lf 3522881) (lf 909809593470238742) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1204363) (lf 3539325) (lf 7453376409769309945894) (lf 1204363)) (node (lf 26941055131661) (lf 1116987273641295912) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 1026926274868363328) (lf 5436465223) (lf 5436465223)) (node (lf 7449960551) (lf 6493884492663606050824) (lf 7449960551) (lf 7449960551))) (node (node (lf 95118293049477) (lf 963870384875814966) (lf 999910180299456586) (lf 95118293049477)) (node (lf 3691405347) (lf 8412535047308448284716) (lf 3691405347) (lf 3691405347)) (node (lf 122610110881991) (lf 9150621000632472748108) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712130777) (lf 7453340364479616499720) (lf 16712130777) (lf 16712130777))) (node (node (lf 5838921751) (lf 116557561413716) (lf 5838921751) (lf 5838921751)) (node (lf 106115624272048) (lf 126456051843126) (lf 106115624272048) (lf 106115624272048)) (node (lf 6510321755) (lf 1130512367248523272) (lf 6510321755) (lf 6510321755)) (node (lf 3195163) (lf 855760900383555596) (lf 3195163) (lf 3195163))) (node (node (lf 1335331) (lf 125354795368476) (lf 1335331) (lf 1335331)) (node (lf 8486466157489772093574) (lf 136352864600136) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 13134568224772871192612) (lf 1130511269750145062) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3457357) (lf 8191210137324945391642) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11074084997) (lf 918820094950866972) (lf 1071957877793341482) (lf 11074084997)) (node (lf 130304007577765) (lf 737320) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750412361) (lf 8486421118188385828936) (lf 53331750412361) (lf 53331750412361)) (node (lf 1941681) (lf 8191029983444245594120) (lf 1941681) (lf 1941681))) (node (node (lf 1302673) (lf 15033524320) (lf 972881979022901310) (lf 1302673)) (node (lf 65425170161703) (lf 7822284272944942678060) (lf 65425170161703) (lf 65425170161703)) (node (lf 9076798001593970114710) (lf 1026937270387376212) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1941725) (lf 7969903241739952013320) (lf 1941725) (lf 1941725))) (node (node (lf 50029859676187) (lf 1035951068658057312) (lf 50029859676187) (lf 50029859676187)) (node (lf 14161600707) (lf 8265042165009354391606) (lf 14161600707) (lf 14161600707)) (node (lf 1008927826794610844) (lf 1130511268005314572) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3309863) (lf 828752501456273430) (lf 3309863) (lf 3309863))) (node (node (lf 1351717) (lf 7896107269240841109532) (lf 1351717) (lf 1351717)) (node (lf 13490512069) (lf 123159664394326) (lf 13490512069) (lf 13490512069)) (node (lf 13208400242012121219142) (lf 1130534359763107882) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3391835) (lf 7305703376888051138596) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1630343) (lf 112155286634507) (lf 1071957878195994672) (lf 1630343)) (node (lf 7449600047) (lf 918844280247222312) (lf 7449600047) (lf 7449600047)) (node (lf 14295916691) (lf 109958277054536) (lf 14295916691) (lf 14295916691)) (node (lf 2056419) (lf 6272640657369000624136) (lf 2056419) (lf 2056419))) (node (node (lf 3288473613) (lf 963875882433953856) (lf 8191264204709729747014) (lf 3288473613)) (node (lf 7010591510958326464662) (lf 8265060173910305767468) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973385289) (lf 1035951066443415642) (lf 5973385289) (lf 5973385289)) (node (lf 3195139) (lf 7453178237092054122508) (lf 3195139) (lf 3195139))) (node (node (lf 10537361549) (lf 1026906483658653724) (lf 10537361549) (lf 10537361549)) (node (lf 125908377182403) (lf 963870381855916086) (lf 125908377182403) (lf 125908377182403)) (node (lf 1843297) (lf 137998776270870) (lf 1843297) (lf 1843297)) (node (lf 3211569) (lf 972878684648833046) (lf 3211569) (lf 3211569))) (node (node (lf 56628540153895) (lf 8412670146501176623132) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291179273090748661770) (lf 136354743648356) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1892581) (lf 138003608961118) (lf 1892581) (lf 1892581)) (node (lf 3408231) (lf 882795692287361060) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 286739) (lf 3449251) (lf 972878685722574886) (lf 286739)) (node (lf 10994466657705893576714) (lf 1035913683316555804) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 100344827939107644646129676) (lf 954868680159297600) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315742797) (lf 138002265931850) (lf 7315742797) (lf 7315742797))) (node (node (lf 1663115) (lf 94564040146951) (lf 972881985465417790) (lf 1663115)) (node (lf 11215908654132681342992) (lf 1117010363385823272) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1761367) (lf 1026932871938129996) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 792708306576998408) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 1117002667811340360) (lf 12013723795) (lf 12013723795)) (node (lf 105565935550638) (lf 1026915280154820652) (lf 105565935550638) (lf 105565935550638)) (node (lf 1117015867454554312) (lf 16845283408) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3211535) (lf 7969786150348663422988) (lf 3211535) (lf 3211535))) (node (node (lf 14966841503) (lf 7896026204447548293148) (lf 14966841503) (lf 14966841503)) (node (lf 98531217785703672605851654) (lf 125357211287616) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6778806339) (lf 138001058660388) (lf 6778806339) (lf 6778806339)) (node (lf 3227973) (lf 972859988790345750) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597587) (lf 3441023) (lf 7969903258232626429990) (lf 1597587)) (node (lf 59926403964941) (lf 918834384642424872) (lf 59926403964941) (lf 59926403964941)) (node (lf 6375989323) (lf 8412724209487914467392) (lf 6375989323) (lf 6375989323)) (node (lf 7449960495) (lf 7453115184498247565320) (lf 7449960495) (lf 7449960495))) (node (node (lf 7526974222789667537028) (lf 1035927978913873974) (lf 1071975470918910040) (lf 7526974222789667537028)) (node (lf 1466515) (lf 109962706092076) (lf 1466515) (lf 1466515)) (node (lf 119311441649815) (lf 8412679184486756958292) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303956054201) (lf 7305793433487435923464) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 118209782210711) (lf 116555346771979) (lf 118209782210711) (lf 118209782210711)) (node (lf 140750441873584) (lf 7527136373262611120182) (lf 140750441873584) (lf 140750441873584)) (node (lf 6510321749) (lf 137997836746760) (lf 6510321749) (lf 6510321749)) (node (lf 3178785) (lf 8781532961585907662860) (lf 3178785) (lf 3178785))) (node (node (lf 3422904355) (lf 7379562406379015110684) (lf 3422904355) (lf 3422904355)) (node (lf 48933166964805) (lf 125358016593996) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676963) (lf 1130522264866586662) (lf 15906676963) (lf 15906676963)) (node (lf 3244369) (lf 8191264180520473935898) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221601413) (lf 1035913685262712860) (lf 7453367404769078444074) (lf 13221601413)) (node (lf 1062944631225090188) (lf 868392) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 101553310987325458780586000) (lf 954873078205808712) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 958547) (lf 8191047997842755108872) (lf 958547) (lf 958547))) (node (node (lf 1433739) (lf 15435874315) (lf 891820483728162884) (lf 1433739)) (node (lf 11437512784544503578646) (lf 8412580083304722071596) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426882133) (lf 1008923970718351446) (lf 66526426882133) (lf 66526426882133)) (node (lf 7449862207) (lf 999873890375827464) (lf 7449862207) (lf 7449862207))) (node (node (lf 85232590831888008332066826) (lf 125351439925259) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8338874188302428700867) (lf 7822338321638029361206) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510338135) (lf 1130525561656688652) (lf 6510338135) (lf 6510338135)) (node (lf 3457321) (lf 7453232285785140805654) (lf 3457321) (lf 3457321))) (node (node (lf 10773096719422698307588) (lf 900805694495195164) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13490512009) (lf 136353804124246) (lf 13490512009) (lf 13490512009)) (node (lf 15504007367) (lf 1130512369932877872) (lf 15504007367) (lf 15504007367)) (node (lf 3318163) (lf 882806693040783396) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2751602697) (lf 6040125447) (lf 855780691592855600) (lf 2751602697)) (node (lf 16040468655) (lf 1008916274136809512) (lf 16040468655) (lf 16040468655)) (node (lf 1744981) (lf 1008916274808094792) (lf 1744981) (lf 1744981)) (node (lf 1859763) (lf 7305658325498614562824) (lf 1859763) (lf 1859763))) (node (node (lf 5435957257) (lf 1008911876090232843) (lf 1071965570347958342) (lf 5435957257)) (node (lf 9076653869361651826838) (lf 954857685043019820) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120967257) (lf 126450951569498) (lf 8120967257) (lf 8120967257)) (node (lf 3260675) (lf 7969732107153134878732) (lf 3260675) (lf 3260675))) (node (node (lf 1302559) (lf 94568469331996) (lf 1302559) (lf 1302559)) (node (lf 125908377215173) (lf 9150548930943806783542) (lf 125908377215173) (lf 125908377215173)) (node (lf 6510338137) (lf 1130493676758532122) (lf 6510338137) (lf 6510338137)) (node (lf 3359031) (lf 7453340372176197894166) (lf 3359031) (lf 3359031))) (node (node (lf 88859811120685952352403462) (lf 963856088204754972) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 113263389532354) (lf 7527172407557188288576) (lf 113263389532354) (lf 113263389532354)) (node (lf 16711999689) (lf 1130514569895690302) (lf 16711999689) (lf 16711999689)) (node (lf 3359083) (lf 7969903257133114802212) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 7305766428382346068006) (lf 1106053)) (node (lf 96218878664867) (lf 864785690750451752) (lf 96218878664867) (lf 96218878664867)) (node (lf 1062970472097464516) (lf 9150539929242110165056) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7315497005) (lf 138003205521488) (lf 7315497005) (lf 7315497005))) (node (node (lf 80999653353768227677749252) (lf 94567060553772) (lf 972885284000301124) (lf 80999653353768227677749252)) (node (lf 11879702701) (lf 123152416636968) (lf 11879702701) (lf 11879702701)) (node (lf 52232641470535) (lf 8412724216084984234060) (lf 52232641470535) (lf 52232641470535)) (node (lf 16577781943) (lf 891813890416492552) (lf 16577781943) (lf 16577781943))) (node (node (lf 1286277) (lf 1008918475777507404) (lf 1286277) (lf 1286277)) (node (lf 105015575691422) (lf 105565330604086) (lf 105015575691422) (lf 105015575691422)) (node (lf 52232909905947) (lf 1130488177992351752) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326223) (lf 909828289194442764) (lf 3326223) (lf 3326223))) (node (node (lf 532509) (lf 819740901202378780) (lf 532509) (lf 532509)) (node (lf 118210990497987) (lf 112163608428616) (lf 118210990497987) (lf 118210990497987)) (node (lf 15369789603) (lf 137999715794980) (lf 15369789603) (lf 15369789603)) (node (lf 3293511) (lf 828753601236353050) (lf 3293511) (lf 3293511)))) (node (node (node (lf 872488965) (lf 123154362793995) (lf 8781623047872106397734) (lf 872488965)) (node (lf 90673421238059478307651596) (lf 1026920777309929512) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7449862223) (lf 1026926275271098432) (lf 7449862223) (lf 7449862223)) (node (lf 16040911055) (lf 6493929528659879837704) (lf 16040911055) (lf 16040911055))) (node (node (lf 253969) (lf 13691347020) (lf 882809985938522174) (lf 253969)) (node (lf 1515699) (lf 11543461932) (lf 1515699) (lf 1515699)) (node (lf 135804653068487) (lf 1026937269984641108) (lf 135804653068487) (lf 135804653068487)) (node (lf 892989) (lf 8191237149027105013768) (lf 892989) (lf 892989))) (node (node (lf 963870386419851398) (lf 1026938369496236039) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 5033746499) (lf 8265006136212335362102) (lf 5033746499) (lf 5033746499)) (node (lf 6241820701) (lf 1130485979237498892) (lf 6241820701) (lf 6241820701)) (node (lf 3326241) (lf 7969903243938975268876) (lf 3326241) (lf 3326241))) (node (node (lf 12013838499) (lf 864776896402423836) (lf 12013838499) (lf 12013838499)) (node (lf 48933166964745) (lf 117661971955796) (lf 48933166964745) (lf 48933166964745)) (node (lf 15369543845) (lf 138001058709546) (lf 15369543845) (lf 15369543845)) (node (lf 3391829) (lf 7453232293481722200100) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1105927) (lf 94560953106443) (lf 7969903260431649685546) (lf 1105927)) (node (lf 3288719399) (lf 954868679756480552) (lf 3288719399) (lf 3288719399)) (node (lf 12396644407632368042000) (lf 954873079279550536) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 811091) (lf 6493992579054663139336) (lf 811091) (lf 811091))) (node (node (lf 1695879) (lf 868363) (lf 7969903274725300846660) (lf 1695879)) (node (lf 105015777091735) (lf 7822320301741961707564) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510288983) (lf 1117010363385856086) (lf 6510288983) (lf 6510288983)) (node (lf 2105593) (lf 8781650052977196253192) (lf 2105593) (lf 2105593))) (node (node (lf 86871888846986) (lf 819740897712603164) (lf 86871888846986) (lf 86871888846986)) (node (lf 55530505183301) (lf 8486421108292781178934) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025162959) (lf 1130494776001740822) (lf 123710025162959) (lf 123710025162959)) (node (lf 3244331) (lf 7453250300183650320406) (lf 3244331) (lf 3244331))) (node (node (lf 15369281699) (lf 918820091930968092) (lf 15369281699) (lf 15369281699)) (node (lf 14564270217) (lf 868442) (lf 14564270217) (lf 14564270217)) (node (lf 16040911015) (lf 1130522265537675312) (lf 16040911015) (lf 16040911015)) (node (lf 3514795) (lf 999900283352629284) (lf 3514795) (lf 3514795)))) (node (node (node (lf 900799099506311300) (lf 126452897726504) (lf 7969876242132420296752) (lf 900799099506311300)) (node (lf 12819226791) (lf 112156226453544) (lf 12819226791) (lf 12819226791)) (node (lf 12544308438262711230546) (lf 9150620998433449492552) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 958565) (lf 8191102041038283653128) (lf 958565) (lf 958565))) (node (node (lf 9731940489) (lf 918844284206678088) (lf 999910174259544138) (lf 9731940489)) (node (lf 136902151184567) (lf 954857686116761644) (lf 136902151184567) (lf 136902151184567)) (node (lf 136903762043093) (lf 9150621011627589025888) (lf 136903762043093) (lf 136903762043093)) (node (lf 3449251) (lf 747674509326467084) (lf 3449251) (lf 3449251))) (node (node (lf 778271) (lf 7822194192156302082076) (lf 778271) (lf 778271)) (node (lf 125908377182341) (lf 1116992771199811638) (lf 125908377182341) (lf 125908377182341)) (node (lf 12986944728738600517712) (lf 138001058578458) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522871) (lf 7453367393773962166294) (lf 3522871) (lf 3522871))) (node (node (lf 1035927981061849222) (lf 9150548916650155622428) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 112163810721930) (lf 8265042170506912530496) (lf 112163810721930) (lf 112163810721930)) (node (lf 2040009) (lf 1130525565012131902) (lf 2040009) (lf 2040009)) (node (lf 3506539) (lf 828755801064947750) (lf 3506539) (lf 3506539)))))) (node (node (node (node (node (lf 90117) (lf 3482023) (lf 7453277330577507614758) (lf 90117)) (node (lf 26940786663433) (lf 1116978477548650524) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928820162635) (lf 7896125303430559924288) (lf 59928820162635) (lf 59928820162635)) (node (lf 58830516477995) (lf 1130525565414785092) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 106507) (lf 11543863340) (lf 972874282441506864) (lf 106507)) (node (lf 35737416622125) (lf 1117004865827602472) (lf 35737416622125) (lf 35737416622125)) (node (lf 14832804051) (lf 8412670172889455689804) (lf 14832804051) (lf 14832804051)) (node (lf 8121147479) (lf 7453250292487068925960) (lf 8121147479) (lf 8121147479))) (node (node (lf 3422773267) (lf 963880280480464968) (lf 999917870841004112) (lf 3422773267)) (node (lf 4094009373) (lf 1008900880974168108) (lf 4094009373) (lf 4094009373)) (node (lf 136904298930389) (lf 137999045009434) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227913) (lf 7453250294686092181516) (lf 3227913) (lf 3227913))) (node (node (lf 6375596055) (lf 774704904928591900) (lf 6375596055) (lf 6375596055)) (node (lf 8412670172895966150788) (lf 1035927976967716918) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1153045214564942040) (lf 137999044706330) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3350935) (lf 891795194960723990) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204359) (lf 3441021) (lf 7453367402570055188518) (lf 1204359)) (node (lf 1417261) (lf 94564040146984) (lf 1417261) (lf 1417261)) (node (lf 1062970472097415308) (lf 963875880487796800) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 15906676909) (lf 5534653800828964536328) (lf 15906676909) (lf 15906676909))) (node (node (lf 95118293082253) (lf 864791193341919286) (lf 999907981276201030) (lf 95118293082253)) (node (lf 12953460881) (lf 100067101294636) (lf 12953460881) (lf 12953460881)) (node (lf 122610110882003) (lf 1026932872340865100) (lf 122610110882003) (lf 122610110882003)) (node (lf 206716307161204) (lf 1071957875511640072) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 3691175955) (lf 1117004865827602439) (lf 3691175955) (lf 3691175955)) (node (lf 1441187619047702576) (lf 12214550582) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 12765561280206010400794) (lf 138001058430984) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3326231) (lf 7231979437793722482700) (lf 3326231) (lf 3326231))) (node (node (lf 794641) (lf 117658213859356) (lf 794641) (lf 794641)) (node (lf 7896134315035445444742) (lf 125357748158536) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 59930162274341) (lf 1130500274633703462) (lf 59930162274341) (lf 59930162274341)) (node (lf 3195211) (lf 909828290133966874) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630814725) (lf 10470121500) (lf 909828291207708714) (lf 4630814725)) (node (lf 95119232770189) (lf 13690830888) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714439) (lf 918844281186779208) (lf 16040714439) (lf 16040714439)) (node (lf 2105583) (lf 7453160220494521352200) (lf 2105583) (lf 2105583))) (node (node (lf 81605370723245044590002182) (lf 1138778) (lf 909831583702794302) (lf 81605370723245044590002182)) (node (lf 34638307680295) (lf 136350985551916) (lf 34638307680295) (lf 34638307680295)) (node (lf 9076798002144061571222) (lf 1008922871877861460) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056413) (lf 8191246156226359771144) (lf 2056413) (lf 2056413))) (node (node (lf 729097) (lf 126452897726554) (lf 729097) (lf 729097)) (node (lf 14161584323) (lf 7822320307239519846454) (lf 14161584323) (lf 14161584323)) (node (lf 14832804045) (lf 792710508083281932) (lf 14832804045) (lf 14832804045)) (node (lf 3211559) (lf 8191048005539336503318) (lf 3211559) (lf 3211559))) (node (node (lf 12013887651) (lf 9150449837458353291292) (lf 12013887651) (lf 12013887651)) (node (lf 12101460473106039095304) (lf 14227947604) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 65428391780391) (lf 138000118448170) (lf 65428391780391) (lf 65428391780391)) (node (lf 3408215) (lf 7969759141945038684196) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1122439) (lf 105557411561483) (lf 891813893100847152) (lf 1122439)) (node (lf 7449468971) (lf 1035933474257109032) (lf 7449468971) (lf 7449468971)) (node (lf 6107619411) (lf 9150548940839411433544) (lf 6107619411) (lf 6107619411)) (node (lf 2023651) (lf 738665111048454152) (lf 2023651) (lf 2023651))) (node (node (lf 1187857) (lf 900825487650652224) (lf 8781650085962545086532) (lf 1187857)) (node (lf 105015642841239) (lf 7822338316140471222316) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769429) (lf 9150611998930776129622) (lf 66526963769429) (lf 66526963769429)) (node (lf 17248821441) (lf 7453160222693544607756) (lf 17248821441) (lf 17248821441))) (node (node (lf 4093878299) (lf 954848888546983964) (lf 4093878299) (lf 4093878299)) (node (lf 117111478853827) (lf 8412670160794827784246) (lf 117111478853827) (lf 117111478853827)) (node (lf 123160269275294) (lf 1130511268676403222) (lf 123160269275294) (lf 123160269275294)) (node (lf 3457325) (lf 891813891356016662) (lf 3457325) (lf 3457325))) (node (node (lf 1026915284114751620) (lf 7896161312436369653788) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979639883) (lf 136354475212896) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407143297191) (lf 138002266783818) (lf 131407143297191) (lf 131407143297191)) (node (lf 3506533) (lf 855774094523088932) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 548871) (lf 3375481) (lf 891813892429758502) (lf 548871)) (node (lf 1333091880732508168) (lf 9150593952646429409308) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 44535388872717) (lf 918839884214009920) (lf 44535388872717) (lf 44535388872717)) (node (lf 13355938164155175485482) (lf 1130522267014070342) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1155211) (lf 918828891043889196) (lf 891817192172601406) (lf 1155211)) (node (lf 35737416572945) (lf 116555346772008) (lf 35737416572945) (lf 35737416572945)) (node (lf 14564368581) (lf 963882477557563468) (lf 14564368581) (lf 14564368581)) (node (lf 974903) (lf 7231916385199915925512) (lf 974903) (lf 974903))) (node (node (lf 1466515) (lf 1026930675263766600) (lf 1466515) (lf 1466515)) (node (lf 106115691372719) (lf 1116987273641672748) (lf 106115691372719) (lf 106115691372719)) (node (lf 1117015867454570708) (lf 138001863581764) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3293453) (lf 7231916387398939181068) (lf 3293453) (lf 3293453))) (node (node (lf 14966579355) (lf 7379517370382741323804) (lf 14966579355) (lf 14966579355)) (node (lf 56630687899719) (lf 117660629778496) (lf 56630687899719) (lf 56630687899719)) (node (lf 1859683) (lf 1130494776941264932) (lf 1859683) (lf 1859683)) (node (lf 3547567) (lf 7969903249436533407766) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335435) (lf 3359103) (lf 891803991053746214) (lf 1335435)) (node (lf 59926672416811) (lf 12214255656) (lf 59926672416811) (lf 59926672416811)) (node (lf 6376005711) (lf 1035933474257322048) (lf 6376005711) (lf 6376005711)) (node (lf 61030076833871) (lf 828739306377019400) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 112711552835717) (lf 100064618561590) (lf 118759604551760) (lf 112711552835717)) (node (lf 3691405331) (lf 819749697295401004) (lf 3691405331) (lf 3691405331)) (node (lf 135804653084887) (lf 1117004865827848268) (lf 135804653084887) (lf 135804653084887)) (node (lf 16712130745) (lf 855758701360300040) (lf 16712130745) (lf 16712130745))) (node (node (lf 84023517546408279781031942) (lf 1008922873824018516) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1153027620231119024) (lf 12214681654) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6241869909) (lf 909801899371872264) (lf 6241869909) (lf 6241869909)) (node (lf 3244315) (lf 7969849200743446724620) (lf 3244315) (lf 3244315))) (node (node (lf 2617548835) (lf 126454307012636) (lf 2617548835) (lf 2617548835)) (node (lf 8486466157489704943750) (lf 116561923440716) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13134604253569890156580) (lf 1130512369261789222) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3490125) (lf 7453376403172240179226) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13221568645) (lf 954848891969896476) (lf 7453340383171314171946) (lf 13221568645)) (node (lf 792728653582860428) (lf 15033172008) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53331750395977) (lf 918844282260521032) (lf 53331750395977) (lf 53331750395977)) (node (lf 2105521) (lf 7453178234893030866952) (lf 2105521) (lf 2105521))) (node (node (lf 1433745) (lf 15301640203) (lf 999903577189777470) (lf 1433745)) (node (lf 65424633159703) (lf 7896071249239915102252) (lf 65424633159703) (lf 65424633159703)) (node (lf 1777753) (lf 9150611997831264501844) (lf 1777753) (lf 1777753)) (node (lf 140754267504860) (lf 8191264170624869285896) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 50029725442067) (lf 123152416636939) (lf 50029725442067) (lf 50029725442067)) (node (lf 15235342531) (lf 8412616117599299239990) (lf 15235342531) (lf 15235342531)) (node (lf 1826911) (lf 1130512367516958732) (lf 1826911) (lf 1826911)) (node (lf 3326247) (lf 7453223278585886048278) (lf 3326247) (lf 3326247))) (node (node (lf 55528088969251) (lf 900805693421453340) (lf 55528088969251) (lf 55528088969251)) (node (lf 110514274869385) (lf 125358687682646) (lf 110514274869385) (lf 110514274869385)) (node (lf 13208400242012121219110) (lf 138001058758704) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3473755) (lf 7453277329477995986980) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1122313) (lf 116557292929064) (lf 7231979457584931782704) (lf 1122313)) (node (lf 11879702699) (lf 954873077803057192) (lf 11879702699) (lf 11879702699)) (node (lf 14430134467) (lf 1117002666804461640) (lf 14430134467) (lf 14430134467)) (node (lf 2056403) (lf 828753600028393480) (lf 2056403) (lf 2056403))) (node (node (lf 5435957261) (lf 963875879145439243) (lf 8781560015069509140550) (lf 5435957261)) (node (lf 9076653869361651925158) (lf 8412634126500250615852) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901717) (lf 123152416637018) (lf 8120901717) (lf 8120901717)) (node (lf 3219847) (lf 7010501415318493364236) (lf 3219847) (lf 3219847))) (node (node (lf 14832345243) (lf 1035913683047612444) (lf 14832345243) (lf 14832345243)) (node (lf 117111747322053) (lf 8265105215404137693238) (lf 117111747322053) (lf 117111747322053)) (node (lf 53332690051161) (lf 1130522263792844822) (lf 53332690051161) (lf 53332690051161)) (node (lf 3244337) (lf 999900282413105174) (lf 3244337) (lf 3244337))) (node (node (lf 88858040197222780681601030) (lf 8486457122796149047324) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99740291233317385855918090) (lf 15435907174) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15504023753) (lf 138004682702958) (lf 15504023753) (lf 15504023753)) (node (lf 3424615) (lf 7969876235535350530084) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 548883) (lf 3473785) (lf 999900283486847014) (lf 548883)) (node (lf 90068884478223274941366282) (lf 1116978477548781596) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713566560397) (lf 8265096213702441074752) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315742765) (lf 1130522267282505802) (lf 7315742765) (lf 7315742765))) (node (node (lf 1155085) (lf 1008900883591462956) (lf 891820490707484740) (lf 1155085)) (node (lf 11215908654132681310224) (lf 123151745499176) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 52232775721031) (lf 1035940071327088716) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712130775) (lf 7969786148149640167432) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161207443) (lf 954875280248963148) (lf 14161207443) (lf 14161207443)) (node (lf 105565935550622) (lf 9150611975841031946284) (lf 105565935550622) (lf 105565935550622)) (node (lf 52233044189259) (lf 138003608412254) (lf 52233044189259) (lf 52233044189259)) (node (lf 3244303) (lf 855785093665898508) (lf 3244303) (lf 3244303))) (node (node (lf 999903581552459926) (lf 819740900128636956) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 98531217821732469624815622) (lf 126456722931776) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7181492323) (lf 1130507971080994852) (lf 7181492323) (lf 7181492323)) (node (lf 3162439) (lf 999881586957221910) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597603) (lf 3473791) (lf 8191264187117543702566) (lf 1597603)) (node (lf 33538393350181) (lf 954863182198259752) (lf 33538393350181) (lf 33538393350181)) (node (lf 7449731147) (lf 8486511185782886891584) (lf 7449731147) (lf 7449731147)) (node (lf 7449927759) (lf 630578719991365640) (lf 7449927759) (lf 7449927759))) (node (node (lf 7527046280383705464964) (lf 12886007872) (lf 1071978769453793374) (lf 7527046280383705464964)) (node (lf 12282388643) (lf 112161729380396) (lf 12282388643) (lf 12282388643)) (node (lf 135804250415255) (lf 963886875604074580) (lf 135804250415255) (lf 135804250415255)) (node (lf 16711884985) (lf 7453367386077380771848) (lf 16711884985) (lf 16711884985))) (node (node (lf 819742003734659206) (lf 117656804606038) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1597507) (lf 7822284278442500816950) (lf 1597507) (lf 1597507)) (node (lf 6510321741) (lf 1130522262853320712) (lf 6510321741) (lf 6510321741)) (node (lf 3211553) (lf 7453376395475658784780) (lf 3211553) (lf 3211553))) (node (node (lf 6644129827) (lf 7527136358968959959068) (lf 6644129827) (lf 6644129827)) (node (lf 40136939708425) (lf 126457528238156) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369789637) (lf 1130525563401519142) (lf 15369789637) (lf 15369789637)) (node (lf 3260753) (lf 8781623041275036631066) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1351813) (lf 85769020735499) (lf 7969876238833885413418) (lf 1351813)) (node (lf 1062946280693858444) (lf 16643981352) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12396576851988690042896) (lf 8265096218100487585864) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 974947) (lf 8781343808202534502408) (lf 974947) (lf 974947))) (node (node (lf 1695883) (lf 15436177510) (lf 7969885260326791331908) (lf 1695883)) (node (lf 11437512784544503480342) (lf 864785693569187884) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 5973401685) (lf 1026938369496268886) (lf 5973401685) (lf 5973401685)) (node (lf 210014640652382) (lf 1071931485487497224) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10404368998033204142090) (lf 1117019160485757030) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1613893) (lf 918834385582129206) (lf 1613893) (lf 1613893)) (node (lf 6376087639) (lf 1130534357749841932) (lf 6376087639) (lf 6376087639)) (node (lf 3522857) (lf 7969741119849947774998) (lf 3522857) (lf 3522857))) (node (node (lf 88255274378863047984037892) (lf 9150485866255372320796) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14564270277) (lf 15033172058) (lf 14564270277) (lf 14564270277)) (node (lf 15504007335) (lf 909823889604427824) (lf 15504007335) (lf 15504007335)) (node (lf 3342687) (lf 909828290805055524) (lf 3342687) (lf 3342687)))) (node (node (node (lf 4899282953) (lf 9060433960) (lf 7969849220534656024624) (lf 4899282953)) (node (lf 11745452199) (lf 1026930672914726952) (lf 11745452199) (lf 11745452199)) (node (lf 51132995625029) (lf 9150593976835685220424) (lf 51132995625029) (lf 51132995625029)) (node (lf 1728691) (lf 7453232278088559411208) (lf 1728691) (lf 1728691))) (node (node (lf 401425) (lf 1026926274868150283) (lf 8191327255104513048646) (lf 401425)) (node (lf 9076653868811560468630) (lf 8265096202707324796972) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901705) (lf 1117019159478976602) (lf 8120901705) (lf 8120901705)) (node (lf 3285391) (lf 828753600296828940) (lf 3285391) (lf 3285391))) (node (node (lf 253979) (lf 7084324429206577840156) (lf 253979) (lf 253979)) (node (lf 117111478853765) (lf 1026920777310224438) (lf 117111478853765) (lf 117111478853765)) (node (lf 6510338129) (lf 1130494776270176282) (lf 6510338129) (lf 6510338129)) (node (lf 3408183) (lf 855766397941694486) (lf 3408183) (lf 3408183))) (node (node (lf 127005875298467) (lf 8265105201110486532124) (lf 127005875298467) (lf 127005875298467)) (node (lf 927853687049044106) (lf 7822320312737077985344) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2040037) (lf 138001460625470) (lf 2040037) (lf 2040037)) (node (lf 3391851) (lf 972867685371740196) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 7453340380972290916390) (lf 1138821)) (node (lf 783720904639398026) (lf 900814488306286632) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 990904631520952460) (lf 963875879414054976) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1941733) (lf 138003608223824) (lf 1941733) (lf 1941733))) (node (node (lf 81000833945388945089052676) (lf 1116987274648551468) (lf 999906881764573252) (lf 81000833945388945089052676)) (node (lf 12953460911) (lf 1117015860944044072) (lf 12953460911) (lf 12953460911)) (node (lf 47834326425623) (lf 8486511192379956658252) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577650871) (lf 909828288926007304) (lf 16577650871) (lf 16577650871))) (node (node (lf 1745053) (lf 1026932874287022156) (lf 1745053) (lf 1745053)) (node (lf 1581121) (lf 109963377180726) (lf 1581121) (lf 1581121)) (node (lf 52232909840411) (lf 1130493675550572552) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211543) (lf 101164465651724) (lf 3211543) (lf 3211543))) (node (node (lf 794653) (lf 105563585773596) (lf 794653) (lf 794653)) (node (lf 127008023060679) (lf 116561655005256) (lf 127008023060679) (lf 127008023060679)) (node (lf 15504007363) (lf 1130522264732368932) (lf 15504007363) (lf 15504007363)) (node (lf 3342663) (lf 7453232287984164061210) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483101701) (lf 126452897726475) (lf 828759099868315690) (lf 2483101701)) (node (lf 90673421238057828838834188) (lf 100062672109608) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13893198023) (lf 1035933474525855808) (lf 13893198023) (lf 13893198023)) (node (lf 16040911023) (lf 828744803935240200) (lf 16040911023) (lf 16040911023))) (node (node (lf 647185) (lf 14228185172) (lf 7969876249829001691198) (lf 647185)) (node (lf 1466533) (lf 123156845821996) (lf 1466533) (lf 1466533)) (node (lf 122609976533143) (lf 116555346821204) (lf 122609976533143) (lf 122609976533143)) (node (lf 761917) (lf 8781532959386884407304) (lf 761917) (lf 761917))) (node (node (lf 7896026205551422750854) (lf 1035945571099918422) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 5570617411) (lf 8412580088802280210486) (lf 5570617411) (lf 5570617411)) (node (lf 6241755165) (lf 1130488178260787212) (lf 6241755165) (lf 6241755165)) (node (lf 3178789) (lf 8191264172823892541452) (lf 3178789) (lf 3178789))) (node (node (lf 15235063971) (lf 8265006121918684200988) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852101) (lf 14227816532) (lf 48933703852101) (lf 48933703852101)) (node (lf 1062975421309026468) (lf 1130507971483648042) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3424597) (lf 7969741127546529169444) (lf 3424597) (lf 3424597)))) (node (node (node (lf 73735) (lf 94567328481320) (lf 8191264189316566958122) (lf 73735)) (node (lf 4228259887) (lf 963875879145439272) (lf 4228259887) (lf 4228259887)) (node (lf 1728595) (lf 9150539933640156676168) (lf 1728595) (lf 1728595)) (node (lf 811059) (lf 828752500516749320) (lf 811059) (lf 811059))) (node (node (lf 1433759) (lf 1138794) (lf 972885277557784644) (lf 1433759)) (node (lf 135802505339063) (lf 8265042159511796252716) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526426882121) (lf 8412724221582542372950) (lf 66526426882121) (lf 66526426882121)) (node (lf 17249018081) (lf 6051207673089068548108) (lf 17249018081) (lf 17249018081))) (node (node (lf 85772310036618) (lf 10469310492) (lf 85772310036618) (lf 85772310036618)) (node (lf 55531042054213) (lf 918834386655871030) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025162911) (lf 1130496975025029142) (lf 123710025162911) (lf 123710025162911)) (node (lf 3260715) (lf 7453277321781414592534) (lf 3260715) (lf 3260715))) (node (node (lf 11611185285) (lf 8412634117704157593628) (lf 11611185285) (lf 11611185285)) (node (lf 972888033719779464) (lf 16643981402) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16577781959) (lf 1130525564072607792) (lf 16577781959) (lf 16577781959)) (node (lf 3375461) (lf 1071957877390688292) (lf 3375461) (lf 3375461)))) (node (node (node (lf 900799099506311300) (lf 126450682626059) (lf 7453376415266868084784) (lf 900799099506311300)) (node (lf 16040452263) (lf 1008918473160097832) (lf 16040452263) (lf 16040452263)) (node (lf 12544308436063486623812) (lf 1117002666804592712) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 958549) (lf 8781397851398063046664) (lf 958549) (lf 958549))) (node (node (lf 11879456909) (lf 918844280247222283) (lf 1071967769371213898) (lf 11879456909)) (node (lf 16711688377) (lf 9150539918246993887276) (lf 16711688377) (lf 16711688377)) (node (lf 123709622509769) (lf 1117015860944126048) (lf 123709622509769) (lf 123709622509769)) (node (lf 3514795) (lf 7969741114352389636108) (lf 3514795) (lf 3514795))) (node (node (lf 2080595991) (lf 7895981168451274506268) (lf 2080595991) (lf 2080595991)) (node (lf 8412670172896167502018) (lf 8412724203990356328502) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 123710025212121) (lf 1130507970409906202) (lf 123710025212121) (lf 123710025212121)) (node (lf 3211583) (lf 882787995705966614) (lf 3211583) (lf 3211583))) (node (node (lf 1035927981531652230) (lf 1008892084881145884) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 113263322349706) (lf 8412616123096857378880) (lf 113263322349706) (lf 113263322349706)) (node (lf 136354878750920) (lf 1130534361105285182) (lf 136354878750920) (lf 136354878750920)) (node (lf 3211631) (lf 7453250308979743342630) (lf 3211631) (lf 3211631)))))) (node (node (node (node (node (lf 155653) (lf 3359091) (lf 7969786164642314584102) (lf 155653)) (node (lf 26940786647049) (lf 8412724189696705167388) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388921869) (lf 918839883140268096) (lf 44535388921869) (lf 44535388921869)) (node (lf 13355938164705535475786) (lf 1130534361507938372) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 221195) (lf 864785690750451723) (lf 8191327243009885143088) (lf 221195)) (node (lf 35737416622121) (lf 116554273030184) (lf 35737416622121) (lf 35737416622121)) (node (lf 14295916741) (lf 8486457149184428113996) (lf 14295916741) (lf 14295916741)) (node (lf 8121147447) (lf 7969759126551875895304) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570256915) (lf 109960223211592) (lf 1071975465952673872) (lf 5570256915)) (node (lf 1564735) (lf 1026915279752085548) (lf 1564735) (lf 1564735)) (node (lf 136903762026697) (lf 137999716098084) (lf 136903762026697) (lf 136903762026697)) (node (lf 3326217) (lf 765688907835981836) (lf 3326217) (lf 3326217))) (node (node (lf 6375858207) (lf 9150359765465805717532) (lf 6375858207) (lf 6375858207)) (node (lf 8412670172896167501956) (lf 109964048269376) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 140752589668572) (lf 1130522264061280282) (lf 140752589668572) (lf 140752589668572)) (node (lf 3408193) (lf 7969885235038023893014) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335431) (lf 3473789) (lf 882796791798988838) (lf 1335431)) (node (lf 26941055131685) (lf 1026915279751708712) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 9150548936441364922432) (lf 1695823) (lf 1695823)) (node (lf 15906480301) (lf 6051162634893771505672) (lf 15906480301) (lf 15906480301))) (node (node (lf 112710479126669) (lf 900819990092513334) (lf 111063023091786) (lf 112710479126669)) (node (lf 864788446912544912) (lf 7084369473998944649260) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 119311441748167) (lf 9150611993433217990732) (lf 119311441748167) (lf 119311441748167)) (node (lf 1693419988264583256) (lf 7231979435594699227144) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5838659603) (lf 1117004867103031372) (lf 5838659603) (lf 5838659603)) (node (lf 106115691389105) (lf 123157516910646) (lf 106115691389105) (lf 106115691389105)) (node (lf 12765570287405265141786) (lf 1130507969201946632) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3490073) (lf 7305766414088694906892) (lf 3490073) (lf 3490073))) (node (node (lf 794689) (lf 10469720092) (lf 794689) (lf 794689)) (node (lf 8486430125394151096454) (lf 126457259802696) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13134604257418382426180) (lf 138001058676774) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3244363) (lf 972878684917268506) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9463472261) (lf 900805696441352220) (lf 972878685991010346) (lf 9463472261)) (node (lf 130303739125901) (lf 14227767336) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040845519) (lf 8265060189303468556360) (lf 16040845519) (lf 16040845519)) (node (lf 1958065) (lf 675614716265152520) (lf 1958065) (lf 1958065))) (node (node (lf 1187979) (lf 15033171975) (lf 7969903271426765963326) (lf 1187979)) (node (lf 30239992635415) (lf 7379562415175108132908) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076770979996205891734) (lf 9150593983432754987092) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2105581) (lf 8781541966586139164680) (lf 2105581) (lf 2105581))) (node (node (lf 153937533648904) (lf 7114276875) (lf 153937533648904) (lf 153937533648904)) (node (lf 15235326147) (lf 7896107283534492270646) (lf 15235326147) (lf 15235326147)) (node (lf 14832803997) (lf 1130500272888872972) (lf 14832803997) (lf 14832803997)) (node (lf 3227943) (lf 6272631657866327261206) (lf 3227943) (lf 3227943))) (node (node (lf 15235113123) (lf 7527172387765978988572) (lf 15235113123) (lf 15235113123)) (node (lf 12101460473106039078920) (lf 136353669906516) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 61029808136231) (lf 1130522265135022122) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490135) (lf 828759099465662500) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1237127) (lf 109960223064104) (lf 909828291610361904) (lf 1237127)) (node (lf 4228243495) (lf 105560230330408) (lf 4228243495) (lf 4228243495)) (node (lf 14430150867) (lf 1008916274136957000) (lf 14430150867) (lf 14430150867)) (node (lf 2023635) (lf 7969732104954111623176) (lf 2023635) (lf 2023635))) (node (node (lf 1140957193) (lf 900825483422728203) (lf 909835981749305414) (lf 1140957193)) (node (lf 105015642742935) (lf 7896125292435443646508) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288981) (lf 1117010363385987158) (lf 6510288981) (lf 6510288981)) (node (lf 3162371) (lf 7969669056758351577100) (lf 3162371) (lf 3162371))) (node (node (lf 33537051025421) (lf 85767947091996) (lf 33537051025421) (lf 33537051025421)) (node (lf 117111747289283) (lf 954863183674900534) (lf 117111747289283) (lf 117111747289283)) (node (lf 1008928926440472734) (lf 1130512368188047382) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3522861) (lf 909828289865531414) (lf 3522861) (lf 3522861))) (node (node (lf 1368103) (lf 954848888949997596) (lf 1368103) (lf 1368103)) (node (lf 58829979607107) (lf 126459138850916) (lf 58829979607107) (lf 58829979607107)) (node (lf 135805189808295) (lf 16845832272) (lf 135805189808295) (lf 135805189808295)) (node (lf 3539301) (lf 7969849213937586257956) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 286731) (lf 3408249) (lf 909828290939273254) (lf 286731)) (node (lf 1333091880732491784) (lf 8486529180390187106332) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 51132458639373) (lf 9150503900445091135552) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941613) (lf 1130525565549002822) (lf 1941613) (lf 1941613))) (node (node (lf 1269899) (lf 954857688062918700) (lf 909831590682116158) (lf 1269899)) (node (lf 91880723694654925561987088) (lf 1117009263874179112) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14832804037) (lf 9150548943038434689100) (lf 14832804037) (lf 14832804037)) (node (lf 7986798679) (lf 7305703361494888349704) (lf 7986798679) (lf 7986798679))) (node (node (lf 1728659) (lf 1035937874518523976) (lf 1728659) (lf 1728659)) (node (lf 106115691372703) (lf 1008900881645305900) (lf 106115691372703) (lf 106115691372703)) (node (lf 1117012018962530504) (lf 138001997799494) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3326221) (lf 7305703363693911605260) (lf 3326221) (lf 3326221))) (node (node (lf 12819095703) (lf 7527091322972686172188) (lf 12819095703) (lf 12819095703)) (node (lf 56630687883331) (lf 12885639232) (lf 56630687883331) (lf 56630687883331)) (node (lf 6913040483) (lf 1130496975964553252) (lf 6913040483) (lf 6913040483)) (node (lf 3178821) (lf 8191264178321450680342) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597579) (lf 3383707) (lf 7969885243834116915238) (lf 1597579)) (node (lf 33538124898341) (lf 864791188308672552) (lf 33538124898341) (lf 33538124898341)) (node (lf 7449747535) (lf 105560230543424) (lf 7449747535) (lf 7449747535)) (node (lf 61030076833839) (lf 7231754255613330292744) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 112711552966797) (lf 1008906381149601846) (lf 130854232637520) (lf 112711552966797)) (node (lf 1499315) (lf 9150404810258172526636) (lf 1499315) (lf 1499315)) (node (lf 122610110881943) (lf 963886874530332756) (lf 122610110881943) (lf 122610110881943)) (node (lf 17249018073) (lf 7969849198544423469064) (lf 17249018073) (lf 17249018073))) (node (node (lf 100615985488019) (lf 1026937272333533268) (lf 100615985488019) (lf 100615985488019)) (node (lf 140750441922744) (lf 136351656640566) (lf 140750441922744) (lf 140750441922744)) (node (lf 6241869901) (lf 1130514566271811592) (lf 6241869901) (lf 6241869901)) (node (lf 3277083) (lf 7453367388276404027404) (lf 3277083) (lf 3277083))) (node (node (lf 2885984291) (lf 10469851164) (lf 2885984291) (lf 2885984291)) (node (lf 1646665) (lf 13690945612) (lf 1646665) (lf 1646665)) (node (lf 107598678076771388835266596) (lf 1130514568285077542) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178833) (lf 909811792493494298) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1155205) (lf 1008892087498440732) (lf 7969849217236121141290) (lf 1155205)) (node (lf 1062946280693907620) (lf 15301640232) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 53331750363153) (lf 9150503904843137646664) (lf 53331750363153) (lf 53331750363153)) (node (lf 140753462198448) (lf 693629114774667272) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 1695889) (lf 15301959780) (lf 8191327250706466537534) (lf 1695889)) (node (lf 11437260579116744491030) (lf 864785692495446060) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 53332287348821) (lf 9150621005030519259220) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986864191) (lf 8781559980984648679432) (lf 7986864191) (lf 7986864191))) (node (node (lf 50029859659795) (lf 1117015861950873696) (lf 50029859659795) (lf 50029859659795)) (node (lf 14161633475) (lf 900819988146356278) (lf 14161633475) (lf 14161633475)) (node (lf 53332690034775) (lf 1130514566540247052) (lf 53332690034775) (lf 53332690034775)) (node (lf 3408169) (lf 7969732112650693017622) (lf 3408169) (lf 3408169))) (node (node (lf 55528357437477) (lf 8265042150715703230492) (lf 55528357437477) (lf 55528357437477)) (node (lf 14564270279) (lf 126458199326806) (lf 14564270279) (lf 14564270279)) (node (lf 13208400238163494748198) (lf 1130507971886301232) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3490139) (lf 7969786163542802956324) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2751537157) (lf 116553870016523) (lf 7305766433879904206896) (lf 2751537157)) (node (lf 11879702695) (lf 963880277192015912) (lf 11879702695) (lf 11879702695)) (node (lf 14430134419) (lf 8412724213885960978504) (lf 14430134419) (lf 14430134419)) (node (lf 2056371) (lf 7010510420318724866056) (lf 2056371) (lf 2056371))) (node (node (lf 139273) (lf 105559156588555) (lf 972886377069412422) (lf 139273)) (node (lf 9076653869361651925142) (lf 918828889097732140) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769417) (lf 1117015860944044122) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227907) (lf 7453223273088327909388) (lf 3227907) (lf 3227907))) (node (node (lf 14832345229) (lf 1116978477548240924) (lf 14832345229) (lf 14832345229)) (node (lf 125907840344261) (lf 8412679167994082541622) (lf 125907840344261) (lf 125907840344261)) (node (lf 6510338141) (lf 1130525562327777302) (lf 6510338141) (lf 6510338141)) (node (lf 3309873) (lf 7231979443291280621590) (lf 3309873) (lf 3309873))) (node (node (lf 88859811084653856798556166) (lf 954848890023739420) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291233317385788735498) (lf 136354877866086) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2040039) (lf 1130511271360757822) (lf 2040039) (lf 2040039)) (node (lf 3457383) (lf 891802891542118436) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 548899) (lf 3506553) (lf 1071957877524906022) (lf 548899)) (node (lf 10994736874783114616842) (lf 819749693805658152) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 130305886871693) (lf 8486457142587358347328) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315693645) (lf 1130525565817438282) (lf 7315693645) (lf 7315693645))) (node (node (lf 24740152582149) (lf 1026915282100977708) (lf 909834889216999492) (lf 24740152582149)) (node (lf 11215908654132547092496) (lf 7114276904) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 52232775720983) (lf 112157300310092) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712130743) (lf 855785093397463048) (lf 16712130743) (lf 16712130743))) (node (node (lf 1286291) (lf 954875280517398604) (lf 1286291) (lf 1286291)) (node (lf 105565935485086) (lf 1035922479409578028) (lf 105565935485086) (lf 105565935485086)) (node (lf 52233044189211) (lf 1130480481410842632) (lf 52233044189211) (lf 52233044189211)) (node (lf 3260687) (lf 882806691430170636) (lf 3260687) (lf 3260687))) (node (node (lf 4362330141) (lf 8264961085922410414108) (lf 4362330141) (lf 4362330141)) (node (lf 98531217821735768226848774) (lf 12885770304) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15504023779) (lf 1130512369127571492) (lf 15504023779) (lf 15504023779)) (node (lf 3211591) (lf 8191327228716233981974) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7158066364012550996100) (lf 3539327) (lf 972868784883367974) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 100061598367784) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 1008911876761583680) (lf 6375989319) (lf 6375989319)) (node (lf 7449927727) (lf 7969624018563054534664) (lf 7449927727) (lf 7449927727))) (node (node (lf 7527046286980976582794) (lf 12885426187) (lf 7305793463174249873470) (lf 7527046286980976582794)) (node (lf 12282388627) (lf 116559775957036) (lf 12282388627) (lf 12282388627)) (node (lf 122609976631495) (lf 9150548947436481200212) (lf 122609976631495) (lf 122609976631495)) (node (lf 1153058410315055288) (lf 882780299124572168) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 963857191810515078) (lf 1008923973335646294) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4765294659) (lf 7896071254737473241142) (lf 4765294659) (lf 4765294659)) (node (lf 6510321693) (lf 1130525561388253192) (lf 6510321693) (lf 6510321693)) (node (lf 3277089) (lf 891789697402585100) (lf 3277089) (lf 3277089))) (node (node (lf 11208532131) (lf 7822284264148849655836) (lf 11208532131) (lf 11208532131)) (node (lf 48933703852103) (lf 13691076684) (lf 48933703852103) (lf 48933703852103)) (node (lf 15369789605) (lf 1130534359494672422) (lf 15369789605) (lf 15369789605)) (node (lf 3342673) (lf 828753601907441700) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1613957) (lf 1116978478555529244) (lf 7453376411968333201450) (lf 1613957)) (node (lf 1433647) (lf 900825483422728232) (lf 1433647) (lf 1433647)) (node (lf 12396644407632502292496) (lf 8412670170690432434248) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 974931) (lf 6125057697579801018376) (lf 974931) (lf 974931))) (node (node (lf 1302663) (lf 868359) (lf 8191246189211708604484) (lf 1302663)) (node (lf 101717107957911) (lf 9150449846254446313516) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287348809) (lf 1035945568885227606) (lf 53332287348809) (lf 53332287348809)) (node (lf 210014640652350) (lf 8191327221019652587528) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 10404368998033136959498) (lf 136348770959466) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 55530505150531) (lf 8265060179407863906358) (lf 55530505150531) (lf 55530505150531)) (node (lf 6376087631) (lf 1130488178931875862) (lf 6376087631) (lf 6376087631)) (node (lf 3162411) (lf 8191102048734865047574) (lf 3162411) (lf 3162411))) (node (node (lf 10773348921001831055364) (lf 7822338307344378200092) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 119310502109321) (lf 15301640282) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577847527) (lf 1130514568956166192) (lf 16577847527) (lf 16577847527)) (node (lf 3408225) (lf 101166076264484) (lf 3408225) (lf 3408225)))) (node (node (node (lf 79791760605864921497911300) (lf 123154362794024) (lf 7305793455477668479024) (lf 79791760605864921497911300)) (node (lf 12819226795) (lf 1117002666804314152) (lf 12819226795) (lf 12819226795)) (node (lf 51133264076869) (lf 8486529204579442917448) (lf 51133264076869) (lf 51133264076869)) (node (lf 1126035161941164210) (lf 747672310303211528) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 663569) (lf 105560230330379) (lf 8781623065464292442182) (lf 663569)) (node (lf 12953526455) (lf 8412670155297269645356) (lf 12953526455) (lf 12953526455)) (node (lf 123709622509781) (lf 1026943867457142880) (lf 123709622509781) (lf 123709622509781)) (node (lf 3318163) (lf 7010510422517748121612) (lf 3318163) (lf 3318163))) (node (node (lf 253975) (lf 7379472334386467536924) (lf 253975) (lf 253975)) (node (lf 125908377247941) (lf 1035927976699183158) (lf 125908377247941) (lf 125908377247941)) (node (lf 6510321753) (lf 1130496975293464602) (lf 6510321753) (lf 6510321753)) (node (lf 3424567) (lf 8191210135125922136086) (lf 3424567) (lf 3424567))) (node (node (lf 819750800901554310) (lf 8486466129995403804700) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 927853687049044106) (lf 7896107289032050409536) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1876169) (lf 1130522266477199422) (lf 1876169) (lf 1876169)) (node (lf 3441003) (lf 8191327236412815376420) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 855775194034716710) (lf 1204357)) (node (lf 95669055742090) (lf 918828887084204072) (lf 95669055742090) (lf 95669055742090)) (node (lf 1062962225558880396) (lf 8265105220901695832128) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1941709) (lf 138004682096720) (lf 1941709) (lf 1941709))) (node (node (lf 81000834017446539126980612) (lf 12214255623) (lf 909835988728627270) (lf 81000834017446539126980612)) (node (lf 106114751766673) (lf 125351439925288) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232641372183) (lf 1008918473831350348) (lf 52232641372183) (lf 52232641372183)) (node (lf 1117028512710705334) (lf 101164197216264) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1745029) (lf 1026932871938015243) (lf 1745029) (lf 1745029)) (node (lf 35738356260913) (lf 112162400469046) (lf 35738356260913) (lf 35738356260913)) (node (lf 50033349713947) (lf 1130494775062216712) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227927) (lf 972878683977744396) (lf 3227927) (lf 3227927))) (node (node (lf 6509797393) (lf 109961632350236) (lf 6509797393) (lf 6509797393)) (node (lf 118211393151171) (lf 117661166649416) (lf 118211393151171) (lf 118211393151171)) (node (lf 15504007331) (lf 1130525563267301412) (lf 15504007331) (lf 15504007331)) (node (lf 3457353) (lf 828755800259641370) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630585349) (lf 85770966990876) (lf 7010555475006696325162) (lf 4630585349)) (node (lf 90673421238059478307602444) (lf 1116992771199516712) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14966972619) (lf 9150620994035402981440) (lf 14966972619) (lf 14966972619)) (node (lf 131407076245678) (lf 7010438362724686807048) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 385055) (lf 14228217940) (lf 7453376422963449479230) (lf 385055)) (node (lf 1515685) (lf 125355869110316) (lf 1515685) (lf 1515685)) (node (lf 135804116066455) (lf 1117009263874228308) (lf 135804116066455) (lf 135804116066455)) (node (lf 1711431637323710524) (lf 7453376393276635529224) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 188425) (lf 117656804737110) (lf 188425) (lf 188425)) (node (lf 6644359235) (lf 8486367065097252634678) (lf 6644359235) (lf 6644359235)) (node (lf 15101305045) (lf 1130493675819008012) (lf 15101305045) (lf 15101305045)) (node (lf 3195173) (lf 8191327223218675843084) (lf 3195173) (lf 3195173))) (node (node (lf 11476983971) (lf 8412580074508629049372) (lf 11476983971) (lf 11476983971)) (node (lf 44535120437257) (lf 123159530176596) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 1130511270018580522) (lf 1892455) (lf 1892455)) (node (lf 3473749) (lf 828755800930730020) (lf 3473749) (lf 3473749)))) (node (node (node (lf 188423) (lf 100064618266664) (lf 8191327239711350259754) (lf 188423)) (node (lf 7449485359) (lf 105559156588584) (lf 7449485359) (lf 7449485359)) (node (lf 5839167571) (lf 963880277460566088) (lf 5839167571) (lf 5839167571)) (node (lf 679987) (lf 7231862342004387381256) (lf 679987) (lf 679987))) (node (node (lf 1695903) (lf 16644104312) (lf 999906875724660804) (lf 1695903)) (node (lf 101717107859607) (lf 8412616112101741101100) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401673) (lf 8486511197877514797142) (lf 5973401673) (lf 5973401673)) (node (lf 17249018049) (lf 6272568601973985820684) (lf 17249018049) (lf 17249018049))) (node (node (lf 86871821664394) (lf 864776894657396764) (lf 86871821664394) (lf 86871821664394)) (node (lf 55531042086981) (lf 9150503894947532996662) (lf 55531042086981) (lf 55531042086981)) (node (lf 123160269340878) (lf 1130500273559961622) (lf 123160269340878) (lf 123160269340878)) (node (lf 3309867) (lf 7969786155846221561878) (lf 3309867) (lf 3309867))) (node (node (lf 15369347237) (lf 8486421093999130017820) (lf 15369347237) (lf 15369347237)) (node (lf 1663051) (lf 125359358771296) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 1130534360165761072) (lf 16577781927) (lf 16577781927)) (node (lf 3391845) (lf 7231979450987862016036) (lf 3391845) (lf 3391845)))) (node (node (node (lf 109960357789828) (lf 136348502523944) (lf 891809488611885104) (lf 109960357789828)) (node (lf 16040583343) (lf 1026932871938015272) (lf 16040583343) (lf 16040583343)) (node (lf 12544308438262509879364) (lf 7896161338824648720460) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2023543) (lf 6494019600652427411464) (lf 2023543) (lf 2023543))) (node (node (lf 11879456905) (lf 954873081225707592) (lf 8191327257303536304202) (lf 11879456905)) (node (lf 136352328261814) (lf 963864884297777196) (lf 136352328261814) (lf 136352328261814)) (node (lf 136904298930391) (lf 1117018059967381604) (lf 136904298930391) (lf 136904298930391)) (node (lf 3547567) (lf 828755799320117260) (lf 3547567) (lf 3547567))) (node (node (lf 4228112411) (lf 774704903854850076) (lf 4228112411) (lf 4228112411)) (node (lf 7822338331541218279556) (lf 8486511180285328752694) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 141302345490649) (lf 1130511268944838682) (lf 141302345490649) (lf 141302345490649)) (node (lf 3244351) (lf 7969876227838769135638) (lf 3244351) (lf 3244351))) (node (node (lf 8486322024707295297670) (lf 1026906483659063324) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1679437) (lf 8486403099391829803072) (lf 1679437) (lf 1679437)) (node (lf 61030211084331) (lf 1130512371275055172) (lf 61030211084331) (lf 61030211084331)) (node (lf 3285391) (lf 7969759143044550311974) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 286725) (lf 3391859) (lf 855785095410728998) (lf 286725)) (node (lf 1333091880732508196) (lf 8486511165991677591580) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 42336231399437) (lf 8265060184905422045248) (lf 42336231399437) (lf 42336231399437)) (node (lf 13355938164705535475754) (lf 1130514570432561222) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 352267) (lf 900814492534374444) (lf 8781623053369664536624) (lf 352267)) (node (lf 35737416605737) (lf 1008922871206674472) (lf 35737416605737) (lf 35737416605737)) (node (lf 121510599237829) (lf 954875278302806092) (lf 121510599237829) (lf 121510599237829)) (node (lf 974951) (lf 8781415865796572561416) (lf 974951) (lf 974951))) (node (node (lf 1237139) (lf 1008916274136809479) (lf 8781650096957661364312) (lf 1237139)) (node (lf 4362592311) (lf 1035922479141044268) (lf 4362592311) (lf 4362592311)) (node (lf 136904298930377) (lf 137999850315814) (lf 136904298930377) (lf 136904298930377)) (node (lf 3178765) (lf 7969759128750899150860) (lf 3178765) (lf 3178765))) (node (node (lf 10671579287) (lf 100066027552796) (lf 10671579287) (lf 10671579287)) (node (lf 1630279) (lf 112163071557696) (lf 1630279) (lf 1630279)) (node (lf 140752589668568) (lf 1130525562596212762) (lf 140752589668568) (lf 140752589668568)) (node (lf 3440961) (lf 8191246163922941165590) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597575) (lf 3506557) (lf 7969876236634862157862) (lf 1597575)) (node (lf 33538393350187) (lf 94565113888808) (lf 33538393350187) (lf 33538393350187)) (node (lf 5436465227) (lf 1008911876090445888) (lf 5436465227) (lf 5436465227)) (node (lf 1957999) (lf 6272523563778688778248) (lf 1957999) (lf 1957999))) (node (node (lf 112711552868493) (lf 954863185621057590) (lf 972888582535184458) (lf 112711552868493)) (node (lf 1466419) (lf 7379517379178834346028) (lf 1466419) (lf 1466419)) (node (lf 119311441748119) (lf 1035940071595622476) (lf 119311441748119) (lf 119311441748119)) (node (lf 206716307144792) (lf 7305766411889671651336) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 3691241495) (lf 963886877550231636) (lf 3691241495) (lf 3691241495)) (node (lf 141300197695665) (lf 125356540198966) (lf 141300197695665) (lf 141300197695665)) (node (lf 1810525) (lf 1130511267736879112) (lf 1810525) (lf 1810525)) (node (lf 3162395) (lf 7453340366678639755276) (lf 3162395) (lf 3162395))) (node (node (lf 10625756967207314882576) (lf 123155772080156) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 8486466154191170060422) (lf 13422641224) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13134604257418382426148) (lf 1130507971215212582) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3260747) (lf 7453340374375221149722) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1122437) (lf 918820090991050759) (lf 999900283755282474) (lf 1122437)) (node (lf 97318390243469) (lf 14362001448) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071978770998051014) (lf 8412634141893413404744) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 17248936113) (lf 7969669054559328321544) (lf 17248936113) (lf 17248936113))) (node (node (lf 1187975) (lf 15033491552) (lf 8191264200311683235902) (lf 1187975)) (node (lf 34638307581975) (lf 7527136367765052981292) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061472918) (lf 8486529211176512684116) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2105565) (lf 909801896888844296) (lf 2105565) (lf 2105565))) (node (node (lf 1269787) (lf 1026943869403299936) (lf 1269787) (lf 1269787)) (node (lf 13624729795) (lf 900819987072614454) (lf 13624729795) (lf 13624729795)) (node (lf 14832738461) (lf 1130507969470382092) (lf 14832738461) (lf 14832738461)) (node (lf 3260711) (lf 6493992586751244533782) (lf 3260711) (lf 3260711))) (node (node (lf 8338730055520019054755) (lf 7822320292945868685340) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119310502125765) (lf 14362034262) (lf 119310502125765) (lf 119310502125765)) (node (lf 65427854647335) (lf 1130525563669954602) (lf 65427854647335) (lf 65427854647335)) (node (lf 3359067) (lf 7010555471708161441828) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1368199) (lf 112159246352424) (lf 972878686393663536) (lf 1368199)) (node (lf 7449468967) (lf 1116998268757737512) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 1026930672914874440) (lf 14295916739) (lf 14295916739)) (node (lf 2023603) (lf 8781388844198808289288) (lf 2023603) (lf 2023603))) (node (node (lf 139277) (lf 954868679756480523) (lf 7969903275824812474438) (lf 139277)) (node (lf 135802505322647) (lf 918828888023990316) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426865737) (lf 1026943867054456922) (lf 66526426865737) (lf 66526426865737)) (node (lf 3187075) (lf 6272586616372495335436) (lf 3187075) (lf 3187075))) (node (node (lf 6241361933) (lf 1008892084880736284) (lf 6241361933) (lf 6241361933)) (node (lf 125907840311491) (lf 9150539923744552026166) (lf 125907840311491) (lf 125907840311491)) (node (lf 122609909481630) (lf 1130514567211335702) (lf 122609909481630) (lf 122609909481630)) (node (lf 3178801) (lf 101165136740374) (lf 3178801) (lf 3178801))) (node (node (lf 30239724216359) (lf 8265096193911231774748) (lf 30239724216359) (lf 30239724216359)) (node (lf 99739700883462732043010058) (lf 15301689444) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9076870067985174806694) (lf 138003206307928) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359079) (lf 7305793448880598712356) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 548875) (lf 3424633) (lf 101166210482214) (lf 548875)) (node (lf 1400875) (lf 1026906484061798428) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947084) (lf 7896161332227578953792) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315742821) (lf 1130534361642156102) (lf 7315742821) (lf 7315742821))) (node (node (lf 1400971) (lf 963864887317676076) (lf 104465953325118) (lf 1400971)) (node (lf 11215841098488869093392) (lf 1008923970718318632) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 990910679573217476) (lf 1008918473160212556) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 7986798647) (lf 7453277314084833198088) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403111059) (lf 109960223342664) (lf 10403111059) (lf 10403111059)) (node (lf 864796144030826654) (lf 9150593961442522431532) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1117015867454570696) (lf 138002266234954) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3162383) (lf 7453277316283856453644) (lf 3162383) (lf 3162383))) (node (node (lf 14966579351) (lf 7822239228152575868956) (lf 14966579351) (lf 14966579351)) (node (lf 98530627489893313900199942) (lf 123158187999296) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7181475939) (lf 1130500274499485732) (lf 7181475939) (lf 7181475939)) (node (lf 3195205) (lf 8781559988681230073878) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335443) (lf 3408255) (lf 909818389563260966) (lf 1335443)) (node (lf 24741897609229) (lf 900819985864507432) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 1116998268757950528) (lf 5302214727) (lf 5302214727)) (node (lf 7449960527) (lf 7305541231908302716936) (lf 7449960527) (lf 7449960527))) (node (node (lf 6346382602072256233604) (lf 1026920779659116598) (lf 999917876880851032) (lf 6346382602072256233604)) (node (lf 1466531) (lf 105564659515436) (lf 1466531) (lf 1466531)) (node (lf 135804250415303) (lf 8265105231896812109908) (lf 135804250415303) (lf 135804250415303)) (node (lf 17249018041) (lf 8191210127429340741640) (lf 17249018041) (lf 17249018041))) (node (node (lf 118209782145171) (lf 1035944471588290644) (lf 118209782145171) (lf 118209782145171)) (node (lf 140750441922736) (lf 7379562420672666271798) (lf 140750441922736) (lf 140750441922736)) (node (lf 6241869853) (lf 74774643081224) (lf 6241869853) (lf 6241869853)) (node (lf 3293467) (lf 7969876222341210996748) (lf 3293467) (lf 3293467))) (node (node (lf 2886000675) (lf 136349911810076) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453701) (lf 123158993305676) (lf 44535120453701) (lf 44535120453701)) (node (lf 13134604257418382180388) (lf 137999850012710) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3211601) (lf 7969903251635556663322) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11074117765) (lf 1026906486007955484) (lf 8781505956480817807402) (lf 11074117765)) (node (lf 1062946280693907596) (lf 15435874344) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12396644407632502292552) (lf 7896161336625625464904) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 958563) (lf 7969687068957837836296) (lf 958563) (lf 958563))) (node (node (lf 1302667) (lf 15436144742) (lf 8781623061066245931070) (lf 1302667)) (node (lf 11437512784544503578662) (lf 8265006130714777223212) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 48934106603593) (lf 1117009263874359380) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986733119) (lf 972852292208951304) (lf 7986733119) (lf 7986733119))) (node (node (lf 10404098780955983101962) (lf 1035953267681312868) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 15235375299) (lf 9150485880549023481910) (lf 15235375299) (lf 15235375299)) (node (lf 6510338139) (lf 137998105182220) (lf 6510338139) (lf 6510338139)) (node (lf 3424553) (lf 828753600967917590) (lf 3424553) (lf 3424553))) (node (node (lf 55528088969221) (lf 8486403079600620503068) (lf 55528088969221) (lf 55528088969221)) (node (lf 119310502125705) (lf 14362165334) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040911075) (lf 1130511270421233712) (lf 16040911075) (lf 16040911075)) (node (lf 3277151) (lf 855785095276511268) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4899020805) (lf 117656804573224) (lf 7453340386469849055280) (lf 4899020805)) (node (lf 12819243183) (lf 109957203165224) (lf 12819243183) (lf 12819243183)) (node (lf 963886882651390098) (lf 8486511190180933402696) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1859795) (lf 7231871349203642138632) (lf 1859795) (lf 1859795))) (node (node (lf 3288473609) (lf 1008911878707740736) (lf 999907975236288582) (lf 3288473609)) (node (lf 9076626847213796245654) (lf 9150503889449974857772) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288969) (lf 125351439925338) (lf 6510288969) (lf 6510288969)) (node (lf 3252619) (lf 738667310071709708) (lf 3252619) (lf 3252619))) (node (node (lf 120956816408716) (lf 6715389547731715719196) (lf 120956816408716) (lf 120956816408716)) (node (lf 112713432342661) (lf 8486466144289054965814) (lf 112713432342661) (lf 112713432342661)) (node (lf 53332690018385) (lf 1130534358420930582) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326257) (lf 7305766419586253045782) (lf 3326257) (lf 3326257))) (node (node (lf 88859811120685952419553286) (lf 9150539909450900865052) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 113813212455107) (lf 16643981418) (lf 113813212455107) (lf 113813212455107)) (node (lf 1892553) (lf 1130512370872401982) (lf 1892553) (lf 1892553)) (node (lf 3539303) (lf 7969885242734605287460) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539321) (lf 7231979452087373643814) (lf 77978150488493595035746308)) (node (lf 10994736874783047434250) (lf 11543085096) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 121509793800333) (lf 954868681233039424) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315693613) (lf 1130534361910591562) (lf 7315693613) (lf 7315693613))) (node (node (lf 42334217805837) (lf 1035922481355735084) (lf 107764488208452) (lf 42334217805837)) (node (lf 106114751783085) (lf 136347495645224) (lf 106114751783085) (lf 106114751783085)) (node (lf 48934106488855) (lf 1117004865827717196) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781975) (lf 882806691161735176) (lf 16577781975) (lf 16577781975))) (node (node (lf 1745043) (lf 112159514902604) (lf 1745043) (lf 1745043)) (node (lf 864796144030826654) (lf 1116987273641803820) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 51133398212635) (lf 1130485978969063432) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293455) (lf 891813890684928012) (lf 3293455) (lf 3293455))) (node (node (lf 532511) (lf 8412535038512355262492) (lf 532511) (lf 532511)) (node (lf 98531217821735768159698950) (lf 136352327729216) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15369789635) (lf 1130514568150859812) (lf 15369789635) (lf 15369789635)) (node (lf 3227975) (lf 7453223280784909303834) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1089541) (lf 117656804573195) (lf 8191327237512327004198) (lf 1089541)) (node (lf 59926672416805) (lf 1008906378532012072) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449731143) (lf 9150593972437638709312) (lf 7449731143) (lf 7449731143)) (node (lf 13503516619794991923246) (lf 6051207670890045292552) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7527046286980775231620) (lf 13422911560) (lf 7453367415764194721854) (lf 7527046286980775231620)) (node (lf 12416606373) (lf 117659287601196) (lf 12416606373) (lf 12416606373)) (node (lf 118211661586583) (lf 1008922871206723668) (lf 118211661586583) (lf 118211661586583)) (node (lf 893021) (lf 7969876220142187741192) (lf 893021) (lf 893021))) (node (node (lf 963870385950048390) (lf 1008923970718318603) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 5033730115) (lf 864791190053584950) (lf 5033730115) (lf 5033730115)) (node (lf 6241820749) (lf 1130534357481406472) (lf 6241820749) (lf 6241820749)) (node (lf 3293473) (lf 909804095912099852) (lf 3293473) (lf 3293473))) (node (node (lf 11476967587) (lf 7896071240443822080028) (lf 11476967587) (lf 11476967587)) (node (lf 44535120453641) (lf 136353133035596) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676933) (lf 1130500274902138922) (lf 15906676933) (lf 15906676933)) (node (lf 3375445) (lf 7305658340891777351716) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221798021) (lf 1116978477548142603) (lf 909820588586516522) (lf 13221798021)) (node (lf 3288719403) (lf 918839882200645672) (lf 3288719403) (lf 3288719403)) (node (lf 12396644407632502259728) (lf 8486457146985404858440) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 974899) (lf 6272631650169745866760) (lf 974899) (lf 974899))) (node (node (lf 1433735) (lf 1106026) (lf 8781541999571487998020) (lf 1433735)) (node (lf 105015777091751) (lf 7527172396562072010796) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769431) (lf 117654858448982) (lf 66526963769431) (lf 66526963769431)) (node (lf 210014640521278) (lf 8781623031379431981064) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 711654513434574986) (lf 774704900767809564) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 46734412161093) (lf 8412634131997808754742) (lf 46734412161093) (lf 46734412161093)) (node (lf 105784551419033653416149022) (lf 1130493676490096662) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195179) (lf 6494019608349008805910) (lf 3195179) (lf 3195179))) (node (node (lf 11611185315) (lf 7896125283639350624284) (lf 11611185315) (lf 11611185315)) (node (lf 13490495625) (lf 15435874394) (lf 13490495625) (lf 13490495625)) (node (lf 16040911047) (lf 138000521101360) (lf 16040911047) (lf 16040911047)) (node (lf 3490145) (lf 972878685588357156) (lf 3490145) (lf 3490145)))) (node (node (node (lf 79174032212100) (lf 125353386082344) (lf 882802289357127728) (lf 79174032212100)) (node (lf 16040452267) (lf 954875276826345512) (lf 16040452267) (lf 16040452267)) (node (lf 102762974726248130400632900) (lf 1026930673317609544) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 991349) (lf 7969741112153366380552) (lf 991349) (lf 991349))) (node (node (lf 5436219409) (lf 1116998268757737483) (lf 972888576092667978) (lf 5436219409)) (node (lf 16711622839) (lf 8486457131592242069548) (lf 16711622839) (lf 16711622839)) (node (lf 119311441764553) (lf 1035951066711900256) (lf 119311441764553) (lf 119311441764553)) (node (lf 3350935) (lf 7453232280287582666764) (lf 3350935) (lf 3350935))) (node (node (lf 516127) (lf 7527046286976412385308) (lf 516127) (lf 516127)) (node (lf 125907840311429) (lf 100062672404534) (lf 125907840311429) (lf 125907840311429)) (node (lf 6510288977) (lf 1130500273828397082) (lf 6510288977) (lf 6510288977)) (node (lf 3473719) (lf 7305793441184017317910) (lf 3473719) (lf 3473719))) (node (node (lf 1035923583015338118) (lf 963856089278496796) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 113263389532298) (lf 900825484630753344) (lf 113263389532298) (lf 113263389532298)) (node (lf 16711983305) (lf 999903578733396030) (lf 16711983305) (lf 16711983305)) (node (lf 3457387) (lf 8781623046772594769956) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 7969849215037097885734) (lf 1335429)) (node (lf 94569476931722) (lf 954857684640038952) (lf 94569476931722) (lf 94569476931722)) (node (lf 1062970472097464460) (lf 8412679173491640680512) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1941677) (lf 1130534362850115672) (lf 1941677) (lf 1941677))) (node (node (lf 81000834017453136398098442) (lf 12214951990) (lf 108863999836230) (lf 81000834017453136398098442)) (node (lf 12953460909) (lf 1117018059967332392) (lf 12953460909) (lf 12953460909)) (node (lf 103367511432038939215151174) (lf 9150593979034708475980) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2039929) (lf 972878683709308936) (lf 2039929) (lf 2039929))) (node (node (lf 116558702723204) (lf 1035940071326973959) (lf 116558702723204) (lf 116558702723204)) (node (lf 4362592317) (lf 116560447045686) (lf 4362592317) (lf 4362592317)) (node (lf 12765570287955625001034) (lf 1130496974085505032) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3277079) (lf 999900281742016524) (lf 3277079) (lf 3277079))) (node (node (lf 6510092317) (lf 112160655638556) (lf 6510092317) (lf 6510092317)) (node (lf 127008023044291) (lf 13422510152) (lf 127008023044291) (lf 127008023044291)) (node (lf 1035953273856082082) (lf 1130534359360454692) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3490121) (lf 7453250302382673575962) (lf 3490121) (lf 3490121)))) (node (node (node (lf 2483134469) (lf 819740903148535836) (lf 7453277332776530870314) (lf 2483134469)) (node (lf 97318390292645) (lf 12885426216) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714443) (lf 1116998268758081600) (lf 16040714443) (lf 16040714443)) (node (lf 1958125) (lf 7231799291609604079624) (lf 1958125) (lf 1958125))) (node (node (lf 647199) (lf 1106010) (lf 891817185193279550) (lf 647199)) (node (lf 12349489316) (lf 126455380754476) (lf 12349489316) (lf 12349489316)) (node (lf 9076798002144061571270) (lf 8412724220483030745172) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105595) (lf 891787498379329544) (lf 2105595) (lf 2105595))) (node (node (lf 729111) (lf 117654858416139) (lf 729111) (lf 729111)) (node (lf 13356277955) (lf 864791191127326774) (lf 13356277955) (lf 13356277955)) (node (lf 15101305037) (lf 1130494775330652172) (lf 15101305037) (lf 15101305037)) (node (lf 3227941) (lf 7010456384819777716246) (lf 3227941) (lf 3227941))) (node (node (lf 12013854883) (lf 8486367050803601473564) (lf 12013854883) (lf 12013854883)) (node (lf 48933166948361) (lf 125358553464916) (lf 48933166948361) (lf 48933166948361)) (node (lf 61029808365607) (lf 1130512369530224682) (lf 61029808365607) (lf 61029808365607)) (node (lf 3490133) (lf 7010528450110397169700) (lf 3490133) (lf 3490133)))) (node (node (node (lf 319495) (lf 1138728) (lf 855785096081817648) (lf 319495)) (node (lf 3154468903) (lf 1008911876090232872) (lf 3154468903) (lf 3154468903)) (node (lf 6107603027) (lf 8265105225299742343240) (lf 6107603027) (lf 6107603027)) (node (lf 13651122103079349665842) (lf 7305649318299359805448) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1695919) (lf 16643981323) (lf 1071964470836330564) (lf 1695919)) (node (lf 135802102669479) (lf 900814490588217388) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901719) (lf 1008923971389489238) (lf 8120901719) (lf 8120901719)) (node (lf 2105569) (lf 6493929530858903093260) (lf 2105569) (lf 2105569))) (node (node (lf 1286173) (lf 900805692213231644) (lf 1286173) (lf 1286173)) (node (lf 97926090784102505085681668) (lf 954863182601158710) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1008928926440472734) (lf 138001058545686) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3326251) (lf 855785094336987158) (lf 3326251) (lf 3326251))) (node (node (lf 125905692565637) (lf 918820093004709916) (lf 125905692565637) (lf 125905692565637)) (node (lf 50032947060803) (lf 126458870415456) (lf 50032947060803) (lf 50032947060803)) (node (lf 15503777959) (lf 138001461477438) (lf 15503777959) (lf 15503777959)) (node (lf 3424613) (lf 7305766427282834440228) (lf 3424613) (lf 3424613)))) (node (node (node (lf 109960827576454) (lf 136348770959400) (lf 7969903263730184568880) (lf 109960827576454)) (node (lf 1450033) (lf 1035940071326973992) (lf 1450033) (lf 1450033)) (node (lf 12544308438262711230532) (lf 954875277229064268) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 991351) (lf 828755799051681800) (lf 991351) (lf 991351))) (node (node (lf 1204243) (lf 954873077803057163) (lf 8781623067663315697738) (lf 1204243)) (node (lf 4362575917) (lf 8265105209906579554348) (lf 4362575917) (lf 4362575917)) (node (lf 136903762043081) (lf 137997837049864) (lf 136903762043081) (lf 136903762043081)) (node (lf 3383707) (lf 7010528436916257636364) (lf 3383707) (lf 3383707))) (node (node (lf 6375596059) (lf 8264916049926136627228) (lf 6375596059) (lf 6375596059)) (node (lf 8412634141899923931268) (lf 9150593966940080570422) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1153045214564942040) (lf 1130512368456482842) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3277119) (lf 8781532967083465801750) (lf 3277119) (lf 3277119))) (node (node (lf 26940786663461) (lf 1035913683048022044) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388921925) (lf 900825485704495168) (lf 44535388921925) (lf 44535388921925)) (node (lf 59930564976683) (lf 138001863278660) (lf 59930564976683) (lf 59930564976683)) (node (lf 3309935) (lf 828759099599880230) (lf 3309935) (lf 3309935)))))))
set_option maxRecDepth 524288 in
private def p40966 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x97c90d91ef06320c54160832503d61d1440491fd0e26038421280c2a3df473490682411b92097c043805f032238848e280c30e261bbc3a291d7058247ba90dd20d239e03b490ccd37242f01148a351efa3de0c428fcc3131b3e36d40d5920d0116473411186c104fe093413a8221005e47d46c4808523f203cc8d45215897e04d28fcc275241a022c1108025239e10948e280e1032238828d4c25900be030c8e9871306361bbc1888745058207aa189d20d239e47341118243048e013c6e48ddd010e095c18980d502e206440c68e211ade471402e80f301861c4c3778745235236d48fc91d323ae0c6c1608310a3f3080c03b8d36a353019c13c81b5235207d28f9c27905dd0c4e8fc80d70626485469b4313a3f2035c8f9813d06254856906804f239e01da908c28d22ce07aa8fcd20d239a091c02791cf0d7e0c5419891f9228e34da906d20d019e4842906d1cd24161b049068251242206346b7813d242948468e6920b04de484290acd372427014c8b95211a3de0c52907c81b0e5148366a991cd2416039c8ec826f0106088c11f82211b3e00bc019803f23ea36240b080990e0e1b9c393920d062a03740c8818d07f638846b78e170202146c0a8520da39a47bc905c6c1049e094c0478275240d473e8e686c1018a03240658315053a473c127920984a6481e0db8220a39f473406480cb062a0a746ee831b237e033406282230d7e029c07c83f71c3a0cc469b8e1723b20b5c02d80891b6a096410191cea2730ff48b684131c1e381470e806108520cd41d792031c4210f42b185670ad2124489c520590321e4a901c42900c205fc061870f0e261b9c37787ad0f2e11442a6838e8f4f1ca4379c81b0e21002e0a887290e5a1bac37987110f4e030c00583e6a39b47346f552018e5a1ff43d351eda3da1c5a8dac6bf236905660468158a39347240b0808b1aa547fe35f8311063209bc19851fd8cda1984032806705de47028fdc0c9054947e68fc818d23ed47e618c82d923ef04f46b751f5831246b28f9c13d1ade47a608381328e8f1c7c3fe8746a39b47d48f982f5239a47746e4831501920a948f451f5a39a47746e4826f23d147ce8e691dd1b920c4419291e99bba089415e8d9ea39b47348f48deb05ea470418c8a17019647ca8f4d1cd23ea0c528e6d1e9239947d650b80cb01ae47ce13c826f1b6a377410181ff1a6e367c0248076a39b19ac3308191031a06247108d6f239a385c8b68e0f0992127457e51f1905a20128f7c3251bd5477604791dca2ab02448aa51ed83d647ae37a8748a3d31b0c35f866b0cc206440c681891c4236242a9854f0a36385c8b684c90b0a2bfa8f3c04500ed479641791e390421fca8f0c2d90265477e3a480c30dea1c5a8eec2750439476e1ea91b8a3b305c40b981751b1235bc8eac08d23a9475e0d781ea86270c4c6b751d5821e05728e9c28d23a3030c3b388190e1d473e07b828d0ece1b9c38780c3084e10a48e151cd9b12146c55c51cb81ea38728e4c15f02c2354c8e3c04d015d471621a84312387383c8b68e16a383035406b8318a37f03240658318a37b019c13c91bb836a07d28dcc06300f946de0338279036a07da8dac0cb01fa46ce1988314a36319fc36a9115221146be034833f235546b6046815ca22f19fc88b51ab8cd619841d283a70882130a8d4c2d71bd50c4e16c8dea86230c4c06d8310a34f09f431e91a581ba0c528d1c36b0ef3150c24746fd8dfa1de28d0c4f90d6906fe0df81c10ce902962a380a4a33f11e43df86a50df71bec40a46ff90161bfc415919d8cfe1b5a37cc80f0df21e1c191468d8d1a0e2c24f519b8d2a0bdc35a51998d2a1b7417c86b4a32f06e401a51958dfe20ac8c85193836e013c0f151918d161b5a3b8c82d0ee11f562bc87b910421f528c7c39f06a144b633b912ca31b187436547bb90221eea392c6fb0e491f1e41687c6a3171f1c416880aa313127c8c3c7b70f8320b43e0518585460a6c07051838c7e1b2a052c0a502dd460634884d9094304a4250517f84e6086a8bec5430c420dd420c517b86be005c3c688190dc945e63458307059d45de33d84cf08ba11da8bac01d00620df28b9c06301fa01da8b8c06322df0f6403e43f3868e0fca8b6c09108760d1c1fd516b8ba219d28b4c28f22cf1d0440c8766a2cb03240668562a2c70e948b0c5d10bb619d28afc0d301b200d28aec6790b5e456e35e87df1022208a0dcc1b9037619d28acc06908760e8a8abc0911a6a455621e83faa2a71a4c2ae5151888a03828a7c10d08dd453629f841ea297198c33784c2a293109c22a514780c601da8a2c107023d450e29f8422a2831894365513f80c603f403d513d80c644ee1eb807aa2730e3c22891378f26131e40c87ac87e7024421d83f28983131c33284c0a26b1afc36185888ac334b428d8d348abb158406e855ca26711ac2368673225e0afa898c6bd0646207c4108784a25f07840ec8034a25b1a1427886a49dc33b8409f8f2aa257151c36551298a3e1af43e39127905a2072892c2770439448e33b86a30b4e448640687dd90421f7288fc6bd0ec6200c412511d8c4a446e29f86caa23319dc33f85e70c4e445e35186d5222b202c889c82d1055444633b868309be1a92887c6770d0a1a92234c46708d200d2886c5290a9a118c28f510b83d2081a884c6770d41) (ReplayFast.packedGroup 6 0x2caa962d1d7060e0a4a961c6890aa21b5a95fc08d257d4b060c48318a57f087c10e802f01b646b28eac18723a949e6046810902d2056a91fcd750c023602142c285255946d606491b4a41b1b0432651b3809248322b0c5611a310a16142827d23521afc13f91b2850b09f48d491dd04fe198435f866b01ba05c40c4818d032218f490e8331247e178c18884c9058249e46f08de9050a288c2a98a20850b10d4142828b1abe35e424e92bd820248d293ccacd1596154c6f4520184ae09646d046eb80ba371c6df86eb030648028d4c27f23524a0c13e8a1724f20b5c92f8d1d2573081493dc2bd1b1549e68d4827f25064ae413e92bb2562477490e831106320c6c06e81910c7a17646ac8da124f236cc02e8257245610d4218927aa577063416c8318a57309fc941827d03124a9a95bc10923e94ace06480cf238d46a68d492ad04fa497e023920d80c601dc03e80cd0bde18f28d4d2b3255a4774079920d003a47d490e91e124be46a4029928ea41b483495b91e180ca06348f052b7a3ba48348fa921d255a03cc959925f23524ad615e928ea44b489431e525f8dde347a8d4c27d04b2017c0d791a9084a18f42de916924814836956827d01e64acc12c81e500be47740148031256a032406e81910c7a0fec2de8115031202bc90e82bd251e48345118a2723a20f8c92f52b5a55a09f495352b3a55a09f40b892a7a54e0c62958c17502e63552957c17102e605d46ba91d51ab54ab613f92a2a557084c954c0c30de61d5a953c2f506294a960249170a5471b0435f864ca54304f46aa529f827a359a94ed16d253704f46b2527f9b8245b46df46ef827a356a373c05f04ba030c38986ef0e8a1c3c373876724fd4a660478275043a088411181a9235149fe93f91d6a52f06bc2e281f0a52b030c949d23323ad4a464048744a51f07fc1018d1aa51b08d41148d8ca517202438152899a5a45b46945283a5064a1e0329285831a0b648f4527981c603bc68e806324f14a0e0058d59027a04fc68e8db122df018c023916ea50303e403b527f85820c4418d8292a4fb10cc21b927b9b5a45b46d5523580ba030c91a812aa4f303bc0748d1d23ce34fa93bc0dd063149d68b68e08a4331d5c90c828ea4e736b42e28e068e13206c38451d1a3a20a3a938c2c123ad49be6b98d810b8a45b46bf51278cbe1af489388048eab1d5410b526d8dae49ae35e9127105549a688987daa4cf38249308e1aa3e3169c32f91f10fb5499602780aea4c7206c3ab5233a4661d12930c4412471497e6d68d2d248203bc8b4525d82e60584061809b24b71c3c40c8706a4b30144059525781160114057525580ca011c03c525380721bd403a81ed0e02005437387930721494621984371c0d488e3cd86f781861bdc38c46f58e821d2437386f50e021e64911524f8dde493638980c2a497030c38787130dce1bbc38087972447488c03a524990121e5a923c2430439491602f80611b55490e0d48220a48306bc0f6523f8d7e19b433082ef06620c4291ec02f044148ee02f81eb23ae06a46db8275044148e625d8566a46f37548b68dd0a463180419c851b07d948be8b68e0c8dd703fc08091f51ae9002e189800b0dd609e403386bf06620c4418a82e50192357c448922ea45b35fc8b68d80a44b1094915521f81320a34384921990361da2448c04700ed1bae90591dd04f2019c36182d7062246fc18c81f50636033c06e81710322062400f8033035206d40b783fb11221bac6bb8d451b1e36dc6ed8dd502c2146c117897c8dd7017490692190dd608941148d3ca43301746cb922524314836361816f1a8236346ba8dc11b8e08d40b0851b12f922460c680cf23ba487c6ad400b84f2019c00581b51122002c13c920d245a0634918804f00ce01da91ac71d2467202438952319abe48be09e8d22a45b09e435f91b2a457030c38b82910edb1bd43b6522982f605fc6b6522380120e42910c6011acd487604280871ae9002e005827900ce19b490e81f4a403127409551cd84f2019c448c2d703e9002e36082790116486c1268313003e00bc01991f51122488c06480dd02e2064405980af07f60ff40af800b031a4732005c02f23ea06a400f8067010e098c910805d001648946bb8ddb1baa040421c851b0c020fac9008150a44f1ff43965225840a089437580771a591bae13180870866180410987570dd61c4407980c28017363c6b88d9d1b2e0404079800aa44709e4033831905ae483403b8d911b96081469152218d8209e490d824d243e0c6416b82e51abd487e01791f5006603740c8818d07f635746ab8d551ace35b411286010a362c228e6d1cd1ab52246189866d1122487616b82bea41b1afc06491b2912300bc8fa8033003e1b0413c808b2436093418891bf06320c6c05980af01ba05c40c8818d07fa057c1fd920d1aba356c6b68d571aaa359c12e808701e610e428d82251122474a906c05d239a483490cc263010e37546cb8e15044a03cc21c91d2a41b180452851cd9b6e35d46e38dc101e609740428101001710e428d800a86271b048e6920d01160c4c8e782792432093490dc1bd044148668e78deb23df0c948ecc2d70621473e1898d9f241a473c6da91d9040248628ecd1d923dd47e6160831b242147be1898d9f1b6a06ac02f920d0116473c8e691f91bba09bc1208dc9010e)) (q (ReplayFast.packedGroup 6 0x3bc992535d84b2037406d863d0b7a07b48b3d16705254d6e14f91dca6b30e941d68074a6af20849aac8070cbd4d4e0d79351844608429a7c56908ad4d361838b20a6970c1c59153498da2369a9a3c22325654d16945876aa59f036c06781a9035e4b3a9a1c4910ad2157299fc039267d4d062de863ca67f058404c533d9b9208fc6cf49378d86198435f866b010e02246e0927f22da127426485851b8615cc49b533b84c2095c6e65339857a0cb2450c13d11414cde06e80db085e10cc7068e210bc7178c31e53358c023852999c2691b914cc61908292a65f0ecc1c853278b7a07da976c57308ad22868ea818b1ada06246b088a11ab24bb498bc0dd01b64a162ec863c9143062c0c491d502e2037406d805b262e04f46b08d6d01da09946e588a1250a030c38988090e8a490c1008d57047e356c0d781f10b7a18f4976524381b6033c8eb81eb2486356a450d1d5031204f46b0826501da4c5c336866103ca0bcc02d86bf065e3574101832111424c9a996c439238948ce91981eea6571b446e453298ffa1dfa98bc13d0312475402d86bf1ac203b41329317065e36441018321116a4c9e8ea81891ac20c840c58d6d1b9605c4992c0c326431c3c40c876705254c5e8ea818b1ada372c0c48d6104ca03b40b880dd01b6033c02d928501861c3c40c870724f234e401c810902b6057c04d83fd07ee359c2028d68a5b30c6c960c22305494a1604380831ab64c8c69c4dcb886210d46b3916d1ac9366e21880c29b2337341638d5c850309bc960407180e601c414082030402366c6c88dcb047e36e412f80871bd51bce00b80c30de61ba2903c7d10eb937ae02d866d0cc204f40a18d5f25b2379c083806502e646a46f48deb026a04dc0c682ea9bd712442588de1086a030c38988090f2e0e542e286451bd5366e14082010406366c12a826504be363c98b823f250a36ea6c7cd8f1b6e023c9034d9b850208041018d9b057a363a6cdc2810402366c15e93179b264a16942931585b24b926cdc2bd1b3508fe0db823e9b370a04100807100e6016c09e81431aae366c08391a91b3a47546b88d99010a05dc984c573262d4ae640c87ad08ad46a6032818f095a04d23c8c8090f210a0614081431b610a066d291a91b4e0a04134825b1b6a49ee3228da2a3534a1c93d4281850234fc98a8d731b4a01b4038807300b649ec8d493212572368a8d4c161020e019404191a901864974387871307fa206440487070f2e02641119325026a033c06d821d1b4208bc1149308a64b12442588dab071e0ccc19a8da900aa122c1e9837ca63f1e0c3cd5315a3aa49ee09e8d58a35346a46d3817d03024c528d4d2b702e635ca140cda524f235cc140817324f50a0698f8da3040a096c14092011b16369c12191a8a63f09549918da104c64c7a991c08b0482087293dcda50d3e49ec93c8d73010a0134038807300b608146d1932101861c3c389881910121eb43cb932309160f4c288850d0ad21244992837d07fa11446d7532586660cfc1c78daaa6474c840458da91b5e115c22983fd07fe36b41fb843d0ae636ca990d27d263f19146da531da4b6030a98dc81b26331c4406147a781861e9c0a753178856131e0618457098e1c3a98acd7323aa3562989c17102b24ac2988c08f25e108fe047823f043d47360da91cc9ad74b546b5530f80ce46ea986c189261709bc18a5309a5c6081c3a88812a5c719dc971530784da0a940649300a60b1b04129825125b709ac110521b91ae486c17a92daa6071ff43ad5301821246b296dd25f23aa235c3368661256e0bb290dd25f23aa235c336866124360bb41778189254309e418a521ba4be235c52891d5011a19b433086c1254204f496d8d5d24f20424179815d04da032490d82a5057a0942950c205250b04f415e8d56a4bf235c52892851aee497c68c82031af235cc16e92a0a4bf4a1435f86c100c6011c03b80cb24be1932942d28525f7018c96952859a324a1496492faa5ff1e5c1c852fba50a235c336866125f60bd417652fba50a235c336866125fe0bd4175528591ae294497d92a125fe19b43309284a5ff235c16e8d78a5fb1ed43c1870ca5f709bc18a818d25414a161758d7304024a1297cc09925ef1d743e8870aa5eb03ec12382a4a5e7022c07d824724c91bde37b87b4a5e306f41398220a5df35b4976c6d11add4bae13681f4a5d31a8c973c6bd101a208440f475190061d4296ac13f0286345a6b5cd6b027a34ca942c2bd1ae12f3e06480d51121235e5ec88d7179e4a146aa81070266063c6c3854f17c21b0c35f8584a50b47545e78bd90d861afc08491ad031635b42a7858517c12f3e9428b2b0d16236c5ec92c7172a0c1435f8129179e0cb417d8bef233e2f0c08d8117135a056c09f819b1b0a13d45f0519f8cee117c275852b233d1bee37d87bea37709b48dd5285a50a4b52972c32506214a1646b88db25094b8e33f86a28f9320843e45285a5c635ec8df9285027a224468c52e382124adc0ad91ad25ba04640648077027a349296ad2d51bbd4b86084815c901f204440752df8e2e030a96ecd7b23aa3582942d28525b74adc6aa52d99abe4b5e8ea8d788d4b19dc33f86a508be14ac40684790f7320843dc52d5a56e35e2969c0fd11214b461fd8df0a59f08846dd52cd9b124b2e3688d86a5930c946bc52c7860e) (q (ReplayFast.packedGroup 6 0x20243cb871110361d5c1d98335072216f40fb81fb03520b0410892d906114e4e00f81f6a72306cc0d88619224d4e3e24e8d66a71b18ac98888a12717486c9c4d23f1b110fb630083eca70f18ac988818f0ddd4cce1309332a70b1c4c4048797066600cc02d83b3264e0e429c1d1c5086e10d4710818f23ed131e2b984c6a70347bc6f4537fa3de357a9bec303224d4dee1308013002a05541f28216a6f30fec01981f4a497016c92553778da2371a9bad16d1c294dce24e9234a5a318ac9888dbb1142487406e80cf00b600ec0d6801704260ccc30092d0a6e31afc36091c50c994cfe09e9316a4a34944707842f1c2d4c5e6fc818f1ac14b3e38780c2a4f70c8455751c5a62e18aa6e5d33b04b636ea37bc0c323a21c3c40c8767266236ec1128d928c571b0c35f862b1b96063437b8da71b6647141978da3064216146d78573171d471632291c48def036c8e2862b019e016c96786f701da4cfc3228ddb06424d740d481af24f54cfe37b91c50c56080c3228ddaa4f708846e346f7a4f6037406d91c50c7a16f44508171019e016c99f86f701da48b49908221006606a41fd936301123602990d21d1aea06bc9b1522d886210d491646f781da021499f92cf24f647140b8805b0c8a4dc437b80c306424c829b8c0dd01b618f40678431086a4d9c190935d035206bc110927ea6cf175c6e8533fa38a080c32280ed0dee10ac6eb46f7914247149af808524f605c402d86f7267d4d7e3228d76a67f037406d91c50c7a19142eb8dd11bae15cc96ec3b708ad4b3e93d80dd01b6471431e85bd1b960634315813d02e2016c96e92cf1bf20214076935f26c6080c99f535f886210d46f8916d1bdd49ee8e28dcb031a49ec1328259267f19146e6527ba38a372c0c68da704b649ea8e2cdcb031a4714997d32f04ce09a46d3532f9b6a09946fd51c581da18ac450817101b6033c02d932f1b6a362471091c5010a030c38788190e764cfc6e48221043a06a40db82231b3e08049a4c03b03a14cfe4508d89010a05c402d91c501861c4440d87570e52037406480cf035e084411191c9029e054c009851b1c2e45b41fb83fb1c1e0ff41a08e050766480c70e532f81da18ac99f8db3265e10cc21b922fa45e3852997d3491b8e06bc4508d87010a05c406e80cf00b6030c3888713103620243ab8797042e180470a916d07f6383419983410b8a4cbc70153499142361c042817101ba036c06a80cf00b6088401981a9036e0fec6ce8e15040200ec2199363018616f42e2870f1c1a20649ac533f81da372c0c6933f26be4d9c9a480db26e2080c1008d8ea6e310e40b8805b010a030c38788190ece063436880db019e36ec6e6821d26df088c14753679b96063445086d11af54d7e6e5818d267e10e44508171010e4d9c6b98d7b1aee080c190935ea67f10e407688a102e20374067805b267e486c6b9936f243a35d491f80c30c0245b41fd871324de35fc1998341101235f43cb932ea6df22840b880dd01b60354067805b04424c8c11f8033035234ec6b880830072080406193630e1e16f42e288191afe4d663809358a67f10e4076817100b6021406193670e1e20643838dcb031a1b4404280db019e36ec10e932304464cfc6a3536d8da236ea9b3c0ed26cd4dae2e2932ea6cf372c06780dd031a10e40b8805b010a030c9b383f707fa45b438788190f5a1b446f98def0ae60edc22853678da24d9c6f8536985920b0c8934dcb827a22846aa862b1ada033c06e80db1b96356c110803307f6359c28d8d59036e355c10086c30d7e35a42c2857315254d8e8ef81ec9b9704f43158d6d1b9635646c888a11aaa02140b880dd01b6016c12f93631ade18f42de936903da1d243e88717018603c46b45369840619146ae5363827a356412f862b1ada372c4508d5526c6359c9b3c51b26cb18045ec536391423554042817101ba033c02d916d07f6359419983410b8a358c1d983910f2e2024389924381da030a315c13d0cda19840c8818f05e6356431582031aba19146b7924303d24bfe3148b2aa48704f40c78d590c56080c6ae8645114235540c88d610402355c11f8d5b1b22021413280ed02e2016c921929d9ade19a4330821717d61d5c2f3881b22da1c446b384330185490e0c7813d1ab218ac1018d5d0c8a35bc4508d55032235841008d57047e356c042826501da05c406e80cf00b618043178d67018645b41fd87131ad235941998809076e4bfa315c13d031e35640c88d610cda1984179862b06424b1c9a58d5d26c636444508d55010a0994076817100b6490c3a487d10e2e030c1f18437253a359a921c2650efb0c1c0f5462b827a063c6ac8d911142355404281911ac20994076817101ba036c02d877d03da16f4315863d1aba35bc2e28d6522da359c21980c30e1e1c4440c881b0e0e1d5c9218d5b0c02085a315cd911142355404280ed02e2016c35f827f065e2e549ae8d6f0c564d7a6c8c0db019e06a40d782211ab51df602d813d031e06446b08d5901da1df4132874110321d9c9b282931b214d960c7813d01da22846aa80851ab206446b0826502e2016c3a487d10e2e030c3a288090eb21c2c9218d5b035e085c31793638c8a35ba921c8a1031e355404280ed01b6033c10e932304464cfc69c477d84ca05c4921874510121df41845361a2ce07ba9afc26700b6) (ReplayFast.packedGroup 6 0xedc6d681b704ca365c918c0c3040200ec8e4c713251601d26b1c5e31c112286710849d1add18ae9c18e16825b03b431588a101ba036c0968d631afe45b42f1938ca38b35bc08081549ac7358c09688a10c564c4490e817101ba036c02d92d10322063c98b91c5239248c48b681530e52206c3889347018547268e292d1031e04b494f91c8a56710b493a51c9a70a471406d80dd0c5604b49688191262e063c6b1937111424c4490e81710192016c061871110361ca43ab87a323924acc8b6813d1ac2359c9bd83eca70b4e1c968c62b26224b448e280db01ba04b498b831304c64dc499ad1ef1b714b468e2862b26e204b49688d6311424c4490e817100b6030c99a91ef031a357a99ac71110361e8c3ab8729243a05c40a981710192033c0af937923924cd46f7916d02c237c46a38601009a0fac1fe80b0a66b4acc5ec916d0da24cd28e4d1c9044605540088210a6f34de46dd47198e32030a9c1c6d11c294dfe29786010a3614749bd8215042e0fa468986cd06064e429a8cd6d0a36359a910ce0f0da238326b1c12d0c56037406d8d630322063c98b9221246245b42f19347827a4cfe6b784331acd48c60c79230a62f4c5c13082631bde178c6fd5317a62236ec6df85e32665488698b8d63031e04b4450862b262248740b880dd01b6016c061871110361ca43ab933f22da178c9c3814f0022040410b92211add4cfe6b28101029d4c5e6b1818f262e4714096929fa67e10b42199275253d4cfe8e184271c394c5e6b181910c564c448e29317266f4ccc99f53179ac622843159311243a05c402d80c30e22206c3ab815f031e4dc4450862b262248740b0813d1a724bcc9ce52b382be05846a592f325664d446ca4d639ac64c5c09e8d6ca62f358c28d923122da4a7a918c12d2535358e315812d25a24c440c988a1243a05c402d818d0c62098406192310e22206c3948757238a053c00882171ac63834710916d2669358e0968d62a5a3037406d92d1265a383499b9374a5a3178c706842b1c1148c60af862b262204b40c9818d0c620984450921d02e2016c061871110361d5c8e292311c1a38848b681611c2a354430092b304460852918c6311ac7146c36891c28c6337bc6fc916d0a3637c20c9d27f0a36371a096c8a10c564c4490e817100b647149c1812d1b1235d49a38263018504b609691c50c564c446b18bd9032606446dd8dfb273618046f841939ac62f649189383238a22843159311243a05c402d81930c620c4c0618629262e2f5c96885ef02022e7c1db8d688c630e1c330866b0992064c3188312a62f48c40969371114218ac988921d02e21c4440d872902a204049bf8d609ac748c40969383238a22843159311243a05c402d8d6301864c5c0c8933f9b76098c6fd53178c564c4445081930626098c3774d63825a358c2a58191267d358e09e9231270618ac06e80db01aa033c6b6851b1ace0fec9c283411ac548c60969383238a22843159311243a05c402d8121031a4c5c6dd8dfb04c6030c388881b0f464e6c9188df0a73722843159311243a4e0c0b8805b025a47146fd8dbb04c6030c06e80db01aa033c9ccc3fb270a0d046f6463184c6356c6e3849d0c62335a968d2d1031a4dc431591ef1abf04f46af52d182be04b49c191c526e222843159311243a05c402d8dbb1bf6098c0b080c31a8e1c4497992b31036364c11186e90eae4b42096d383238a22843159311243a05c402d9333018604b49a352efa43a055408092eea6f34ddc6e45347a706471431588a101ba036c06a80cf271a0fec9c283411af904b63159311238a04b49cd8dc8825b04b4450862b262248749c1817100b6471499980c30e2a1ff43bf871110361d5c39493710192036c06a86c30d7e4b640a7801300220404108822327320eb41dc83b71c3235a46ff9395031e17b42c28d4989161442096c12d02be22843159311243a4e0c0b8805b238a4ccc061871110361d5c39480c9019e4d1c0aa8161002600446a48211044602bc9cc83b71a9d4d1e0af88a10c564c4490e938302e2016c8e2933301861c3c40c87ad0192033c6e183b702c2350402680b11b1b0ff40cd8450825b057c450862b262248749c1817100b6471499980c30e2620243cb871110361d5c096816126f2001c01d8d8d1a7a4d1c10853798c564c44450921d238a4ccc9c1817100b6030c388881b0eae1c4c4048797025a05840af9379031e22843159311243a04f49cecd5b1a72355c9599351835a4d429bcd1c5270622843159311243a05c402d933301861c4c4048797025a052c0af871110361d5c374830501ba035406786c30d8219ac0c98161020e35249bc939d228a123c1b283fb006a107c0d492b3002e088c19c82111b814de631580dd01b6035406786c30cda1b040838d49023e0afc245939d05ba4de420c539d81ba032406783f70162353428d8d509a9318ac98891c526664e0c9b888a1243a05c406480db01aa01540268d4125b23522096c62b060a036c06a80cf00b61b0c33686610d7e06d40fb81f50b7a014c2f785ed057a0bb40c78131025a1614287803506660e441dc83b71c314e6e9c39376a73322843159311243a4e0c0b8805b238a4ccc06187150ffa1dfc38988090f2e4dc406480db01aa0e449cbc5bd272b07ec15282c106360c2296cc05b01861c543fe877f0e26)))) (q (q (ReplayFast.packedGroup 6 0x52428d9358844f052428d8e17044e3704131932d02fe021402d92430292146c70b82271b82098c096871310121d1428a8df106320c541608e03252a36b2113c1490a36385c996817f010a4ea411392d0a75303bc0728dd5264635329b4cdad1baa1b9e10186e6a6b3385c13a86d11be14b4602d808f25e208846d68025006606a40db82671b2e030c100803b0e1e4d8c40c85bd26b249ca701c05b23ae080c6f183251ba914563688e16844f036406981490a36385c996817f010a04b402d92f1044236b401781a9036e099c6cb80c304021c4c404874503d60b04099831926a20b1c6f841498a2a0524048916d087e0fdc1fd8e0d07fa0ccc1a08e03007a0ecc70d808500b603c4214814d04aa09c413d827d1bb636cc6fc820302fa47220a6c42901e218f42de8453226e4a6a0a4c5151c2a145c28e8d13010a016c70d80f1084e052412a827104f609f413b8ddb1b6637e46e38203035e05f406187110e26206c40487570e8a474410b91d70456089c30193688293145470a8e1b084e05340a48dc702e64b429c3c203273d4b4631e85bd0a2a385409693a91bf20c64968938724b3109c02d833924b14ea631e85bd084e03c4042805b04c2030c38887131036202439487570f2e4dec94d93878bae383294dc05b24b30edc1c841498a2a386c0788085025a016c360808f25e208741108db3044600940db80e11b3a0a841008ddb04a609648e880a30292256a0a6c5151c2a386c06980cd0886383419c83b7253637e40a68dc724b24e1c914539fa2ce475a92cc12d062a0edc28a8e1501e2021402d925904ae376c9c6c3251bd149662139258a5a3385421380f1010a016c3cb88090e26030c12f8db3252b0b949c6414d825a0c641608e1b01e2021402d92f1044236cc0d481b71b3a080401d80750e0220643728017029a052c94a529b8a2a110c70683b7019a034c21380f1010a016c0be8dcf1b8e098492cc0c30e1e1c4440c881b0f5a1d5c22983fd07c20ffc20282151c063544918c22324b1373e02d92f1044236cc0db82652462367237bc05b086a493c02d87970e8a0e441d98da91b9e06bc10181ec8a33089c89345158dee09f412a80df01a2146c28a86311be237cc1fb83fb07fa0ccc90145158dee09ec138825501be034428a85190a3605fc042805b25364b448b683f707f60ff41998341273e36bc6eb8e091bfe080c0778435007a0ecc8e4d1c901854e7e0bf808500b603c42159203018637f438783bd273720643d68452a70b0ecc925531784064d8a968c05b1a1e38446ea8dad01e210ac0d7820301864d8c38787110e26206440d88090ece1d5c3a2828f042e07ac30982270b264da294dc6f704ee035c28d817f25a11bde37b812d0d861afc360929b262e18f49c2809122da0fdc1fd8033004e00841a080e10846029c07d85850bd217bc0f1939b273e0edc9d0c3b31bfd4e7e2a78ba0a70b1bdc28d938527194c5e37b851b0d86198435f866b088610fc703938509924d4424e854f0b0a2f2294dc51b02fe0214096929b0c7a4c5c04883f726e20fec1fe8dc31b7649fc0138333062a46149018db70bb2480298bc12d1be238446e0831501e210ac04792f1043a36b414f8dd504064a6294dc085028e1b0c0698425087e37c47088dc101e24bc41108dad036e365c10092991baa4c8c6a6816f02c2256a37bc6f7060a04b436186c1262e083c130939f012245b421f83f707f618f41fe8033004e0084199834101c2108c07180a701f617642f481e327564a6a9cfd31704c21bdc28d817f010a016c9a88e11020203c421580c30e1e1c443898819103620243d687290eae1e5c3a2814f273e18f42de93a91c0e178c6d682c7035e07c29cfce11085603c406980d9019a110c70383b7264e4e8410853178a3605fc0429317273e024421f802707f54e9e6a6824f24f708a493d46f780ca0c140bf8085025a016c36186c1273e083c13093a7012245b421f83f707f6038431e83fd00660084199834101c6108c05380fb0bb217a40f193ab1c1236ac6e8842b04061bda9d5c17f010a016c21a92031b3236bc6eb82010ded4e9e28d817f010a016c70880f10856030c3878713103220243d68797274e18f42de93a90bae381a9d4c42b01e2016c1db84570a9a0e529d3c0850a363844078817f00b610ac061871310121e5c388881b0eae1ca438788190f5a019409680d3019a110c70383b7264e08449d0814f01fe004c9d2c38f2747124409a532780b606a400a81af07224c9c6d653a182be1b0c3608223274202bc05a805108314e86708842b1a9a025c2a78450a38f057c06680d302c2471c6a6539f8a3605fc042931726e24b46968927ea62f38446e0842b011e4bc4110929f035206dc98b539da63a02629cdc6311b2a37449c8c22505094e3609e9350a70f4aec6f452959c36021421393871b8e097c94a53879c36109c1ee8085028e1b0c36092991bb64c8c6a8841f02de10144b053859be209f49c251eda3da030a9c2d2bb1bc54dc60478277044200cc21f83faa62f016c7038e111b5a365c22180f108560994100863d0b7a4d8a968c4350a36021409686c30d824a7c048843f07ee0fec1fe803306660d0421192d12406370c13b8220a407021407883b724054b4612a825b01c2088407d8db6a53f016c6e08e1101da023c97882770442) (q (ReplayFast.packedGroup 6 0x4b46e08da123ee36fc9308441267a356a8fbc5c524b2370a6eec149046e04b470b8ddd24a249848fb4ddd9b92023c9788db5060a4cbc0be8085025a016c061870f0e26206440487010f2e4b446ee8203248e383c93084411ade4cf62b38101058e124491a52478672491c991c3b71c39491e047812d00b60e3c03a8491007200ec2b38d531b3e037c92352d18e2620243a28dc9011e4bc46da8305265e04b402d933d04d608040d5822103d6009401782c1058e04cc6b74237888a08dc942c27b250908de09684450ace191468982372496498425485c3253f37140a08d5aa49744e47039243884e382289cc42f08523842689c25b04ca368a11bc12d0c8a11140be808500b6030c38988090f2e1d1411b8d131b7e0f7c13b93409a2711142b3849102fa021493085c31b42064c6ad45c384ee175c31e43df80b636ac6df8dd1011e09dc1108203035207b211bc12d088a159c248805b253e0ce41cb838f0b7a0edc31e82771b85064e08082c7246905260a48193046e45b470683df1a2604e46fc81731c42170c1318437010a016c0d785150b8a4c8c9b141399a2602140be92a322da44e47108e0d086e098c02d80c30e1e206438988090f2e1d1409c80670e22206c3ab87ad04da386c921929b0b7a07dc0d48629042d490e048833307f20ff422941399c42098c7068437025a016c33486611b66179c0d785c503e2233c1ca82c1058e124409c8d6c87bf05240c98e21046e45b47068437012202146e392f11b66099c2e2924b07be37e40be9242a497064c6e380ef25a209ac6ed524381224bc46d9913922da3834921924b2647080c6ed5139a2da44e47065243a2da3834048826b1b9e44e61db8e1a846f064c11b8d1381e2386a38bcdb31c4219a43308e0d0bce1b9e2e28bea8b7f09ac99142378292064c7108e15086608dc6fc83df1b8e18042df85c39b664e0400545bf832614546ed820314a11456096826f271a0c521efc085025a016c04792f104ea36cc110831904ce06a40db82c11b3a08040f587490fa21c5c18ec173018508de0a481931c4210cc042805b02fa09a4061871110361ca43ab87a3046e4c446e3860126fe085c008814e846f05240c98e21086602140be805b04d2030c388881b0eae36cc11b8dc70c0206bc10b4237832636cc0a48e21086602140be805b04d2030c28b851d07be376c101808f04d2030c38988090e8a1c3c40c87671a260a4c8e8831d0446087c0d481b726c607ac6ce85c30b7e0b0c11b912687bf023c388881b0dd21c3c40c87070326021402d826b264608741108d51044606a401c8227a48602641ef814b8296005a0c9c0ed0326052411386e7227237ec131932d02fe021402d80c30e1e1c4c40c88090f5a1e5c9b5800b0c6214546f9536b82924cb4042817f0326089c37391391bf6098c02d80c30e2620243cb870f10321eb413693ab26d337cc995d1ef1bc91bde01d80748dcf089c0a4932b26d21b9c07780f11be609bc6eb46e78292089c0c9932b26d237ec04880df07f60d04199825522da4cb40bf808500b6030c38988090f2e4dac13786e70dee1714941536b829237ec02d86311b4e4dac6f653698122037c1fd8341066609548b6932d02fe021402d9369018603c49c2c6d11c394da6368871310121e5c996805b1c1e38141d98553071d4cae076819302924cac6fd8263044e45b4996817f010a016c061870f0e26206440487ad270a4da43735283a50636929b4c7450f2e14549b446e79bf637bc6d586e71ba14e160a4932d010a05fc0c9932b1bf6098c02d80c30e2620243a287970e1e20643d6822722da4e149d5d16d025a14549d4cdef062a0c946f05385a6d23822901cda724060c529b4c263025a016c6d78df3035e171418c82c103e14cae0a48227032644e60bf80850da244e2927c34101f6108a89cd13901e2387289cc261265a016c061870f0e26206440487ad0f2e45b4707932d1c3a145602d83b70122154c2a7838f08a20ccc1fe83f8832704b428a8193262236ec13c831905ca1bba0c9c1490a2a37ec1138091265a05fc04281932272037c12a827504d60fec3188da71b9a0d042e280ef04064e146f651398326052428a8dfb044e04b49689139265e097413383151b46480e1928da4a2730244110803307f20ff40db821d044645b4996817f010a016c35f86c101861c3c40c8707248644e4991864c9bf70c4c6fd41938a2a089c8b68149265a05fc042805b1b9236846dd826703264b44927932a832705246e48da104ce064c113809101be0fdc1fd83fd0666480a995c71d025a0c6416086eb1ab64aec6dc4515844e024428a80df04aa0fdc1fd83fd06664cac98881932407480c6e1532b8a2a037c12a932b04d64da407780f11bad4da60a4822722da02441fd8341265a05fc042805b01861c3c40c87010da24d6602d8db51c1e37747028203007a0ecc03a532b82924caa28ac14925a21454988932aa5a303bc07280f11b86375c9918d4e8a2b0524182932f044e4cb40bf808500b6030c38788190e0e1b4428a52438072027289ccd4f1a7e352c69e83b70b8a08049254515812202140968dc9043a08841118033036e0fe46cf83fd227200ec04e8d52844f146c0a4932d02fe021470b82272486370428a8df104f209bc07693688a2b146c0a48514a52b124409c5243844e) (ReplayFast.packedGroup 6 0x2441fd834106660fdc1fe916d03de09840be808500b6030c3878713103220243d687970d9a37f493a9129877a11426eec09107f60d0401383f70d8209b407080fb22851b3602d8da927420e3a0d9c149025a06cc212856722721b347039261095237746b345e384f6178a366c149036644e42128433084e0f8c3668e1d1a0f09ec68346cd825a0c1433686612252191492886cd1b6a498416382f3165544a6182812d0cda198435f912724c20bcc963832f1729449e18286bf1ba20cbc709c3211729341e31e85d71c1106ce0f7826102fa0524042812d00b6030c388881b0e521d5c3d181b31a0e06c470392610882359c2b384a91bbb05047094d07836607bc1308149025a145c2b384911a1e4a1439d8d070326381c9308d669a1f04b428b85671c1e1b3425481411c3d341e0a4812d0a2e158c2b48567092207bc130808502fa016c061871110361d5c38788190f5a152c39d81af042e0f840c991491a03499c6b448cf80b616f49b1820326cd1b3670792611add064e0be80850325145e22084451c1d06ce0f78261010a05f402d80c30e2620243cb871110361e8c3ab87290292152c0968ddd0362343c0d985670922147428b838e8a3b0edc70845178eae1ca40428013002a0cec0a78217042214bc18185fd225106ce0f78261010a05f402d80c30e22206c39487570f4637740d888cf00ce189c38988090f2e037c70883b7264e084411192a3019a037c033808502fa016c06187150ffa1dfc38988090f2e1c4440d872903664e5c94d41b3810a46aa0d8c26102fa021428e851726f618041f4821711b608541fe8619002206b40d981b104461b340a7815f0606025c8938d011a0a013c05b48cf9bba189c1c381ef04c202140be805b01861c4c40487450f2e1c4440d87a30eae1ca409686690cc2179c6838dad24e606bc9b181f1119e234c1088203060e088c6ea8b93230a384494d91aba38e004c0a74d078c4e19841c386690bce09840be80850a3a145c9bd860107d2085c5f582150c3200440d781b3036217040a78d0726f937760a48ddd2356385c923c445250946ae0f78261010a05f402d80c30e2620243cb871110361d5c3948149025a4dec92380df04f6159c2489323071d37768d581ef04c202140be805b01861c4c40487450e22206c3ab81490a9637746d68dd5035e080c10b82112482184c2c986050b8e1fce3f9882124ff20bc3694ddd83de0984042817d00b6030c38988090f2e1c4440d87570e521c3c40c87ad0ece05249bd8ddd1b5e375c1019330a35707bc130808502fa016c061870f10321eb40a4812d235609b49238e17088a158c708856925b9491e03381ef04c202140be805b01861c4c40487970e22206c3ab87290e1e20643d68149025a4dec6ec83b724b236a41c785bd07fa0f8420284912726236c10a85670446033422280b31aa546ae8d586451c2d46ae0f78261010a05f402d80c30e2620243cb871110361d5c394870f10321eb40a4937b1bba37641388e1c9bbb04b402d83b71b520e3c1f08491042e159c0d784451b693766096805b1b8a159c24883970b7a18f470e4dc5888a38726d4c05b076e0e3c9a1845083df05f40a4808503de0f746d48dc526e2376495991c29bb310dc2148e1c9b8b0f7493f84291b8536a6096843d0ace124404883fb06820ccc013803322da0c1402d8dc525e24dc4110932f04d6030c387871310322024380879726b236a494a8daa9b53016c1c78397076617146d44dc5825a10f42b1856901220fec1a0833307ee0ff41ee927f1b7a37641d9879310321eb42288dc283df0524096823703de4944930934683df3774134817d02920214096805b01861c3c389881910121eb43cb81ef262237046d88dbf24c211046ad8567095205046e24dd9825a016c2b38491071e0edc6e14db186724c4402d8dc3076e1bde1c78491269e15720f7cddd04d205f40a49247029607bc0a4817d010a1bdc39dc12d1b5649842208d590ace12a40a08db08def023c134805b01861c3c40c8767025a1cec06b80df0ace4a5493084a91bb2080c37b936f043d1bde38988090e8a1c3c40c870100b600cc0d481b703da07ac2de82c72356355c1d686f69bb337640a08d5ca52b023c38988090e8a1c3c40c876704d204b402d8dd104064a54111821f005e06a40f582c1058e04cc6b2529584d20a3a39dc08f025a1b0c35f821d0442088c0d481b726fe1c3c40c873b1ba23654101934883df023c134808502fa016c061871310121d143cb812d070e4c5c6d692731baa080c0f681ef0352005416082c704420e5c6b380d725294c5e042805b01861c4c4048797025a0ce41138da3262e037c2b38491071e0edc6d75317811e1c3c40c873b043a088411181a9036e362c01d820503a1089e19c808f00b6030c38988090f2e04b42e29259072e12442b380df0442375c0d493168297023c042805b01860524096826b047e16fc10e8221044606a40a59381044e381a9c0c6c30d7e4dfe220936b8ace158c69ec4a90b11089e388881b0dd21c3c40c8707010a016c6ca8d4b0076089a0a5c08500b6030c388881b0dd21c3c40c87071a7a00ec99e8dad1a7e0ce40a5533d80b6171410093629a7b1c4440d86e90e1e2064383808500b6365c69e83390072052e0a58098a48f09a4042817d00b6030c38988090f2e))) (q (ReplayFast.packedGroup 6 0x1c4440d87a30e5205f421280cd01a6052404291c307ce0ff41ff840502a638146a9815f00a202c2901c149010a004c0a8819b08ad47de0be842501be034c042843f0886381c6d5826501861c3c388881910361c1c39487570f4636541f3800926f637f66df85bf043a352c111809c9b2b099406680d3010a0ff41ff84051bfa352c2df80511b7e4d4c059438d82fa021402d800926f601d46df8201047e365218ec08500b610a41db831d0c8a4cbc1c68df902fe030c3878713103220243d6879708ae1544450438d863a19149978429010a016c0be838d018537fe1f684051b9f36842df8d3e871b016c21483b7070e191438988090f2e2284388881b0e521c3c40c87ad02fa198433485e71b1a1afc3618585076e10a41c6929b0b8a4bb46d94d8d8d7e1b0c2c281491c42355e2b98bd2871b05240428013071a05440cd8ce891430e1c1c7839506660ce48d592731c2d0c761db8429010a016c18e8df91b4e05fc3228dfb265e1714061870f0e26206440487ad0f2e115c2a88394863b0edc2148387010a016c0be8645265e111c0618d8d0922228406c812d06392286042817d00b6030c388881b0e52037c0698149028e4bbc4508dcf047e088424e8d5703524cf46ac4d8d8e2620243cb871110361ca438788190f5a05f406983b708520524042805b071e0ccc00983f91b1a05423cdc05b0e221c4c40d88090e521e5c0d9838e87e3036418ec107026906ce0be8149010a052e0098154829303b40d9831d029204b40a585630ace1b0c35f8d3d1c1106ce0a5879b250a06cc00583f0836706cc0a58149025a159c2b1831d0f364a146fd842d2622124404286c30d7e09b41f8831905820b940b98589095236fc6b2826325791e6e0a4812d02961afc360879b07e219346f1c5630ace1b0c33686610d7e09bc18a83190b120c9425682ee8f370c740a586450f36095431e85d726ce09646d5479b8296191418e83f10edf04b402d827d062a0c6431e831b058216f42eb93671b56080c9b043f1863a0524096814b0ace06cc1c9cdef24c212a46b081411be90c760a581b307e2378c18e9285001637ca18ecde307e2052c0d98149010a016c1c98dfb086e20ac89c831c8727378c1f8814b24061e6c21783930766147404883fb068237fa1c9c14b07e2378c0a4812d0ace12440d9839304fa37ca1c9d203025a016c31e85bd1be636bc6eb91f7062a080c1c9831b0edd480e6d782591bad1e6e6f183f1029204b40a58567092206cc02d8df304fa0c5431e831b0b7a47dc6d78dd7072e080c3b7c79b05261e0c3b751f786660ce48d58e109bc70fc40a4812d0296158c2b48567092206cc9518755876e10a402d8de304fa1a841c78333067246ac6f843f183660fc43aa9368a38f0b9418c4de5a622370a3aac3f104da04b40a4814b0ac6377498885690ace12440d9808500b610a41db8de31bf61d546f88dc10632098c16082e502e64af46b3475580b6052c0a4812d0ace12442b18569076e10a43aa4de3885218f42de8de287e3052c0d98149010a016c3228dfb086e0fc46f2882b063b1e5c4048713063920ae21b8387025a159c248805b10560ccc19c91ab24e614741ca51ab81220fea6f2c2671b5d20ae21b812d0ace124402d83970b8a36ba1f8c1b3029619146fd8437029204b42b185690ace1244042805b076e20ac1f88de52356098c18e4de580b6052c0a4812d0ace12442b18569036619146fd83b71bc946ae1c392730b8a02441fd8da100664b6a6f2c4371bc71a841ca43f1886e0e1c3878713103220243d6879708a20e3c1ca83fd06660fc4939482b876e06cc0a586451bf610dc0a4812d0ac615a42b3849100b61d5619c838f0d434ae43c9414b82921afc36084450c9a04b406f81b3029211049d48149088a1afc360864d025a037c0d9814b1be6170618a83251bc9052e0a484450d7e1b0432681b3029210f48d5814b1be247bc6f1414ba35606cc0a484451bf6052c13183b7084a037c06c854b010a016c19c8601174e471c5f585c10bea17e45f381f717de19e40d4919d042e1d544158759103220b440487ad10161e5c22b86a109ae0e3a8e3c3b70bde2e9a8d5c1b30292052c21e80df025a46ac6f88315064a378a8d5c149088a198422086690bce06cc6fd80df025a18045f585c52405052e0a484450d7e1b040a5864ca27309741338da2829706cc0a59311266a36ea0a5c1b3029211146fd843d0882109406f80d3010a04b402d86690cc2179c89c9149029616fc6d0826723ee4abc911414b82e6052a8a4c6c30d82024c202841f224d44e66e08df1043a0a7c18a5127976a18a45d9414b836605242228dfb087a10946a08d3f04ce052a0d9c0ed0365341e16386e58c022caa366c4411c1107be033826d01c106c639487570f4606c20d9c149025a06cc1ee916d087a158c36681ef0dca37743a08d07224e18bc8e14741885a4a148e146e58122052421e83fb068245b46fe812d0ac615a41fb83fd1b561b943228dd124ea080c01e805b077a01d438188090f621162372d16d07ba470c2168e0883df1b340a481b3087a07bc21b84291c3a4a14048843d07f60d041998031004e19141308085025a016c6d78dd71bfe06bc101803d076601d438088190dca1d0400b91d702020b040998d688d9b052409681b3087a158c2b485670922) (q (ReplayFast.packedGroup 6 0xc74096826d1abd03fe07f831d1bfa36349428d0fa62205240968de30ace158c6878ddd1bfe2f6430093811c0d37fe6df84bb09524a7a6f1ce0d1b8e38848b693651c29363618e8dfd262205243228d8d1bc537f607f831d26220524042812d00b60edc6fe8645266e030c388881b0f46052c6dd8dfb1bf20fb42b18ddd1be1052e38988090f2e1c4440d87a30e520c749888149010a04b402d81390ace12440a5838e827305240428e211b8e04e41f68e149bfb03fc18e826d2622019c0a4808500b6191499b80c30e22206c3d18d8d1b7637ec1f68df101224e626c6c54b0da23632450c54b114103fe18e826d025a03fc6afc31923de0b946af4de1888637821f6c33907d937ae1c78013067204ac6b347a58aa22f1a07fc0ff0f4a05f468084411bdd1e9607f831d262219140a487a51bc736ec6f78dfb22da4d946f847a5863a4c443229337010a016c06180ff029249d4368813b17b218043148bd70bbe383421e8e068277371c2208dbe81ff191418e8149010a04b402d83b701fe05f40bd8d011bf6358421e8df106724ae43d288090f2e04ea07fc31d2622191499b8149010a016c06180ff0e22206c3d18de31bf237ec21e8df106724ae26f1c31d2622191499b808500b6030c38a87fd0efe1c4c40487970e22206c3ab872901fe03341368067029236c40aa801300224a6c10885bd04464e526d8d3111b8e10f466bc71310121e5c38788190f5a4c446d88dc081ff0edc322831d02920214096805b01861c4c404879701fe37ec66b813b8276377a66bc54b070e198433584c91ac2127466b8629072903fe042805b01861c4440d8729070e152c22383b7019a034c18e826d00ce05246f192d9173e054c0aa86d11c0a057c07f834107f201541b5811e9bc71b44968413b84da019c16e92eb03f600bc2de813b09220e526dcc3e70a760044082810326fa0842680c17d02fe37e2450c6c30d7e20ae2b9858517a514562a8879a83671c4c40487970e22206c3949259253606cc6f8431d825a19b4330831d04de0c5418c832505de1454415864506264cb421b9266905710942148de323891a863008db88b8319dc88b45158a2a0c74096826f0b8114560b986a1063a1914189826f025a0c541928da504de04b418a83250a2a4e046f04515825a09bc18c82c10d861afc2c28515010a016c13380c30e1e20643d681490ae633ac31483eb00e64bb2350c645076e0c74189826f025a0c5419286a11b491cee36186bf0b0a36cc2b98ceb0c5233a2350c12d063a09bc18a8325010a099c6f543eba466030a1c9c25f23ad0c7618e8df3063a0524096866d0cc20e4c1f586450d4238248b6926105e64cfc687927d058e18bc5bb46a1886e38721f5c645265a388421b843326ea48821c9c17d063a021402d839307d6191499780c30e2620243cb8e1d10561cec1c9831d07d605f4042805b025a191499780c30e2620243cb8e1d1056159c248854b032634021f5c1490cd2198422084451b8a1b346d785e70b8a2f5a1c9c31d0c8a0e369c28e1a863b0fac1c68da7063a04b46fe85670ac61914248856907260edc35088a09bfb05240428441088a10f46f78dfb1be2171419c925925721e546d4c81b0f450e361c683eb885210b4213864523850e3618e812d0d861afc1f585670ac619149978d3d025a159c2488645010a05f402d80c30e2620243cb88a10e22206c3d187570e521c3c40c87ad0e02158c2b48dab1c1e064c6b284ad1c160f0422883fd071a381c6cac09107ed0e360a48085071a10141f68d4b0b7e36fa450c05b076e22821f5c17d063a0524042805b0882111421e932f01861c3c38887131032206c40487ad0f461e5c1f58dab1b5a36d419c8dff1b510fae042817d00b6030c388881b0f461d5c38788190e0e10f422080df01a6052470f83b70a2e381c6ca83eb07ce18040048dfc9c3f02140be805b01861c4440d87a30eae1ca438788190e02198422286690882179c21e80d90292387c7038d95071a0f9a70fc08502fa016c061871310121e5c388881b0e520524096815517ae03fc00981010b8a0e3c9d18d6e863b0524042805b063a47dc8e28e1f1bf2369c6f7817f00d245b46f88645265e37ec061870f0e22206440d87010e521e8c95c8333002a4a541d683a50b7a01cc9b151c58856109c9174e1f863a1914997922122da02140be805b01861c4440d87a30292480c1e09323255e4acc0be808502921c4440d872902aa03fc034812d238a387c2588134a64702140be805b01861c4440d87290292052a901d16d0e22206c3d18149010a480c99192b31b194c8e8b692af8e22206c3d18149010a4abc96852038e22206c394870f10321eb40be9202a62f1eb42a88456a5df016c061870f10321c0403a800726c54af615080e0a3ef0c740a4808500b610948fb8df91bde05fc8b684431be24cbc6fd80c30e22206c39487a302964ae61f683e71b7610142df8d46a52b45b46f88149010a016c36186c106660024009833700ea05446f6820102be364c1e485b900ae4bcc20f837ea3ef109418e8149010a016c0be91f7265e030c388881b0f4648848b69275252a4abc959c3ed27054abe3688e151b8e0f9c2df84051aa14a5618e805b029247dc212808502fa4cbc061871110361ca40a552758e22206c3ab872902fa02148e192d126f6) (ReplayFast.packedGroup 6 0x353c6cc928500a60334057423781fe4a8a115c1a9043e088c8e841b380b6030c38988090e8a1c3c40c876704064b1209cc0c100e20524082c31d1b5d030603880ff1bad01c607f8149025a19b43308071084a0304214842d084e47148e187410ede48dc09c916d24c237c40828dac827310a40a4831d1b5504161798d67058e2c8a038c0ff0d7e1b04038864c8207080c9414071827204b4038827d0632040c94282d71bc1040e07f8103020a1dbc90082590b8636aa082c12d04fa0c64160808500b611142218dab1c1a080c12c817f2532030c9498dbe8207374422185c30bc61dbc3d28db680e304e407f8149010a016c0d9807126224a146e58445087e110c6808d0d1c0e38346f78dbf01861c445ec881b0bfe180c36787290eae1e8c9bd815507ce00440828103080214641084071827206cc096823700e205f40bd8d011bde48e46b04071827206cc11b80ff0292021402d80711bde369c2e1820304b236ec06181af0e22233c40d863d0e52034406591d1044608a41128d471b26013c057815f02a501c609c81b30c4e03fc0a4808500b6096c061870f0e22206440d87010e521d5c1ef8bd900e205541de8011020a040c108822b044a0fc45eb85930d0e17243f387e9105a20843ed88070b52197c5ea8d050b72342a1f8c5d7119e36aa1efc0ff010a016c09c81b304b6030c38988090e8a08dc1ef8dbf07e201a42eb83ad077a0e9419f8dbc87bf09dc2e1863d0b7a0f7a11bc149010a016c06980df088a110c6808dab1bde099410180c30e1e1c4c40c88090ece1d148e8829304464d2c10e82c123ae36fa0d9c62701fe0524042805b1b9a3744684817d22da110c2e18dd50bc636dc6d18d13035e2f6446780c30c062f5c38886871036172439487e902aa2084082810326a904e607f86bf0d82193409c83b70292189c0d9830504fa18f42f785e90bda319c6358679222d06ce09c9285025a06cc0be8d010ace158c24885690ea906ce1db80ff010a016c0d9933b01861c3c388881910361c0439480718292021402d8b9f02aa001403a85f900e22f6a0d9c0ff046e06cc68982591b4d06ce11b8139076e021402d80c307e24dc413b934103650fc6042805b01861c4440d87290e1e206438081491b42080c03a800502a908de07f8dcd1b6e4dc411b86cd1bb504e607f86bf0d82193409c80df025a11141f88d01238e48a21f8c43f088a04e498880df076e0e1c07f8149025a016c330866b07e20c6416082d705ca132428a870304ae1bac5e34703876e021402d80c30e2620243cb871d1bd637a4381938e8dd7376c24e8d5c8a2b0e1c6e38dc11ab60ce4375849d0e464c7c1c743f1887e111409c80cd01be036406983b701fe0524042805b07e24cec061870f0e2206cc40c881b0b7a1eb4394939308ae114c1fe85151c2a10146a8815302be02c228ac71310121e5c1db805b0a2a37c419c8551071d0fc6222813926220edc07f808500b636ec6e38db704b60fc209cc0ff0d7e1b0409c864c8f374cbc89c91ce8273037c07f812d00b6111409c80bd02fe34046d98ddb062a0c64101831b05820a549cf8dc6852b037c0698221043a06a411192108273111406f80ff010a04b402d813906320b0414a8db31bb6080c12c80c32526335a14ac0ff052a083c3cd8d0fa4021e9612f8da28f370a5409680df02720c641608315087e021402d80c30e2620243a287031c0636b2381c08500b6030c38988090f2e1c3c40c87ad076e052419c838f09221e9422b429581be04b409c8315063610fc06983b701fe021402d879b0442087401781b70446335c68782591b1600ec10280750e0620243b582949a1f037c06c80ff025a016c6d18dd51b1e0ce401d820100ea1c0440c8793071e124424e81351ab9335e06f80d3025a0c5418d879b043a088c21f805b01861c4c40487970e8a335c91291d30b7a080c92c8dac99af04b406f83190582034c6d18d8f040248ea3cdc05b1b6e368412c8203264904e622280ff029204e46d98ddb063b080c524413981be034c1db80ff010a016c18e8139044206dc3668da71b9a364c12c820300764722366c3b701fe021402d8d1307e3030c387879b10324c5a18ec43f019a034c1db80ff010a016c99d80c30e1e20643d6845708a614541fe8da71be2373420283ff040647446a392311bd904e607f8085025a016c6db8dbb04b6030c3cd8491093a0fc46ad40ff825a0c74988826d01fe109409c86cd1ac64cb40a4812d1bc64e0470446cd8272109421784351c3638446ee856282731094214842d084e47148e185630bc6377470340ff82e603fc18e826d025a04e418c82e5027a35a209cc13901fe0c741369311029214746b18df3270a343a28ec6cd07da14746f986d11bc5147670e83ed8886382209cc0ff063a4cac09c414b818636a4388413981fe0c74136931102920214096805b1a22191499b80c30e221c4c40d88090f461e5c6f98d8d029604e42b18ddd19ae147419c83ed1bb1363607f86452709344607f831d2622021402d8d111abe4cdc0618df30e22206c3d180ff1abe0c749888149010a36c409c843d1b8a0fb47084d5f888a386a688c0ff063a4c440a4805b1a2237cc07f93849a23021421f8e111be634446e1833904c2030c5ec87110bfe180c367881b0e521d5c3d181551b72054a07fc17301fe))))) (q (q (q (ReplayFast.packedGroup 6 0x2fc06180f51b8502fe6e484331b42017c0058d1f01fa1c4c404879726da04ec19c83f11b860e441d683af1b7a02060258080817b011494040b98172098412f8da6817305546dd400d8a3637a2005c12d001a04e4005827906320b9498092b0801704b40a68091044e05340488105027202e405e800d001604b46b98d77017e35d413a83150632088418d82c100660a541fd40bf820a002c6bb8d73040605348b68d7f07ba04e405f80b9017a003402d822b062649bc92086f5076e360a115c139017202f4006812d063905361f68105027202e405e800d001604b402d8d731aee080c0a6808f23ba09d41108223062a0c640d491f8829b002c09c80b9017a0034096838d063a35d209cc3ed025a0034076822b07da04e4082916d001a002c02d86690cc235cc6bf8d77040609640a683130bce10dc2e2932110f64a6209cc00d256e003409c812d045709e418c82d7001635e209cc0ed027105769868281064a0bba09cc00d025a19b4330813904aa0c5418c822b011a47540ae82ef005e0c941108d0f0ddd08ae006812d04aa0c540058d7304b24b246bb413987da04140058d771b0235cc09c81b3884e360a09cc20300163604044800d025a016c06192990e260e346ba880904fa1d149388318820b0034005812d0cda1984137831506320c9496b82ee801b002c00683ed1af5003609c8105001a019c98882c3045605dc8b6809107ba002c09681b3238635fc0ae803107f610f42ff41b3812204b411b92e1001604b402d8d771aaa48746c480ef086e030c38988090f2e06cc8d58333068235f41d9838f092212742b38d86846f002c096805b23aa35dc90e8d8901de10dc061871310121e5c0d991ab00620ccc1a08d7d07664e92115c43f250900360bb810522da0244005812d001a4b846bf400d82720414048812d001a089e0ae80310a2a0fea006cd13029a0f74005805b1b1235dc6b9926f086e03bc10181b323560d046be83b325de1bd400681ec836710f411b414da2da002c096805b087e4dc48d58031068246b46be8d771afe35cc90e803d076603bc10180750e02206438780c30852360a082c14d044e04e40a681b3265e0fb4005812d1b120e346bb8d811afe35cc04484330456060408292611aa908ae10180ef011e002c02d80c30e2620243a283f71aaa0b1c11581ea87ef002c0969261259506ce0a681b3044f4c441f6838c83df10046b741b38272053499783ed070e49440058d89071a36046b981770112002c6bb80ef044e4b2a0a6c1ef250a04e40f7814d07da344c005812d1b0235fc6b981b30ace12ec2548d55028236120d9c00b1afe170c6ba80891aee03bc0828d87245a06ca0a6c14d07db04b4980414d83de002c6c092850272002c6bb812d0cda198435f8d73029a159c2b181431b0a12b427d8d5505e6360c19782c7076e0c84597414d801635cc101814d04ee35d40d7842f0112096c077805b020a030c3878713103220243b387450efa0a4a0a6c3390016486c31e85ef1b060edc0a683e114dd07be09c812d01a64b840f742c98bb207da161d33b1b9636da0f7c00b088a04140768443084a016c6bb8d811b06361c6bf825b01120edc2634139801604b409c93011af504e6322812d0d861b0409c82c326224c041c6809107ee0fec92781ee85870b0c322812d2602002c0968d7f1b124e0496542c38c8a4cbc09c800b025a016c1f68567092214641ee809107ee0fec1fe803300620ccc1a091ad1afa36246b9926f007a0ecc21b83970f261e543cc881910361f443c686e90e920d841af92db0016486c307858f1a06016c90e8d75035e490494b801704020b24161846123e1146609c812d07da159c2488645265e4c041c392510016016c6c48d731b020e342e28339047e0e5c6b88799035608043e8874903d90fb6322812d260208da1c6c00b271504e609c838d01be034c005921b025a371421e8d831c220574300802f0442370a1c6c645071a04e60698645001604b41f68139020a16a498893330a3117fe368922e8b53002c1f68139020a191499785a88273037c069800b243604b428b9381087a04e43008e068b53034c0968519a5c203c421280df01a6002c90d805b1afe36248b6923f1b0208fc2df821d011235c469d8223018600ec202925b01390fb60698645025a4b841f6451581a604b497044018c02356a1f8cdc90b8a36821f6c00b243636241f6931107e10fb60058d8904d20edc0788425243635cc2e283ed07e348fc21e92ca87db002c02d823f0b7e35c469d820124a508de00592cc82ab09946d04149a40a1c0209cc00b025a35fc6df923d02b904160c081851ada47546c340ff81864e6c387407180b602249119258801703b411b80ff00e2002c21281491bae4a14082410386422e32060c42526e2170c925400b81fe0524060813902aa002c0818a4887bf45b42f3429580b6080c14a415582720304038812d04fa0c640aa825707be0b040428daf05ca4a146b483ed1abe04040bd937287bf03040aa8257025a04e418ec27d06320b0418a831b00b64e1a0aac13904fa0304038812d06320b0418a831b00b6370c04792f123ba08846d782230352080c12c9210827308dc0388173010a016c06080ff02724c446e580c30e22206c3ab87291bca01c40a48085118605540a9801102be08441118229044a) (q (ReplayFast.packedGroup 6 0x162403184008b872e340058d2d00c61b0c35f8e150aa6153c5c58b8f0802160a2d4cdc11baa1b049d3451d849a02ca263c71501850fc635f8095065e0f9428c81038d861b04127816f07e2131c081851b24f63542263cd451bb6058428d89a487e336dc6a08dc702c20c8428d89b887cb002c6908561020502fe1f880951b4602fc03186c30d7e0cbc1f280f9008a0c845c6851b098e36ca03cc3ad00f11466022806325010fc604a80bf00c6344c36186bf065e0f9407c804507e2131e22285630ace1624200c4fb00f10fc607c805f02fa02141f681af07ee1c4440d87290eae0844111925707e2057c0a9814f02024d421fbc1551bae386c0798d9a82ab109c0aa43f1808a03e404580630d861984360866b0166495420c810707aa0f2c90a43ed8d7e1b0c2c28db71b8e370c190851b0ae6309a1f2c6bf012a0cbc361866d0cc21b0420f816f07ca11142b185670b1212b4113c2f3044d0f9636186bf0b0a0f9428d89a504572f4c0cf8b8c817f344c0be8085001634746988d2100be03dc21380c30e2a1ff43bf80be8277057c0a740bf82fa002c36186bf04560c8422285630ace0c242c482c7095a345a04ac095019e036c0b880bf1af636046b9808900be099409d82371b1208fc2df821d086635c469d8223007e0fb407380b887db10146c1413b84fe4d7a05fc095017e04ea1f1cdf31be21b0c3608d47083e05bc202816113bd0a560229172817f02fc04a80db019e002c33686610c8a4cbc1f18d2d1b5a0a541798d67058e0fb46e0851704410fb66d6805f1c2e02140b881af165618bc31481f10e921f4409c92de87c7191499780bf012a036c06786c30cda198414a82f307c608fc2df822102de145c042800b1a3a345c69b8d1b1a2a017c1638433007e0584073899924ba0f844c943e3812a19b4330829505e6191405f83e30192035411380450a290a5604a818f0c8a02fc14a838c8503146c3688280852b032406a83d100fd089e36186c1083e05bc11383ed058e36bc14a8d3e87db35a414a8d3887cb354470d829582c210144cf422b8d7e1b0c2c2800b0ac234d46ab8d30844f2cac59183e1163902fe04a80bf0277002c5e78d24817f198404a86450cd2179c33680bf1b5a385c939813b05e610046b3413b831e4e0a05fc0950c8a4cbc33086690bce4944922808502e219b405f82f30456024c2df829502760fdc6e78daf0c0203d41138bd882771b9409d43e380160fc468f42958cc219a42f39251010a002c36186c11a6e36d46b78e1d1c1e0b1c08080f516562c8c594923507c20e2c58e8b1b07ae1062115c6610cd2179c36186c1083e08ac14a8daf229234fa14ac6c10d86107c1f683e507c508ae6da8d6f1c3a354c1638405163902fe04a864501b6033c0c7838d052a08ac9bc4095812a002c2638d18812b025400584c71a4902560428645012a023c135821d044616fc11f817d098e02fa28bc0fd004a007c28ac3d100f502fe00580bf1a59131e04a808f04d608ae1158220817f002c69b84331a3a017c05f43ed858e35a48a48d3887c70f8c5ba43e58b8a38246a584050c522d6a1f1cb8307c22d62115c0fd04550e360058d37063b1b4469a422b804a053600f8076817f002c68e8d311a363454132803f080a03ac05cd31d013902563348661012a191411b817d02f634046f88da71b7637ec6b092610c02179c3738dee812b487436186bf017e191411b83ed045602546f88dfb0c0205349b580b8832734f42b340b9870e18c418e40958cda198417980b9012a36b46b38e1700be06bc08082c716561b443148e1503e211042b3874909221f44390812a812b0e1c336866105e602e41f880fd012a05340c98bd903de18041638db483270e1c1f880fd012a0e340c9414d888205320c9c51b26a20b1c6d94095913a227c5918b2b07c6146c0f7860107ca04046da8e210a2e06bc2b38491032604ac38f871d0ffa2024378875b0e56005c108814f006e0254111815f015e354a115c00b0456118697d8d248457198432286690bce19b405f82f3045636b46b38e1724e610061638b2884570fb432282370cda198405f82f30172487414a83f1045603f403186610cd6158c2b384c509f601fa1fdc987060e266a1fbc2c71aca35bc0f786e6845708ac5ec8b230c020fec6da422b87e2494492283f707f636d41158dae87f749140d782c71aca35a46b781ef0b8a03d494e43f7819a036436186c116560f8458e841f0832011489d43f18016347468b8d071a6d0fb6322866d0cc202fc1798dbb1b42356c6e482c702764e049bb438d8ace12a489a8562827719a43308dbf0bce0fc459440bf817e191409d431d9bf21b0c35f85851be615cc67542819c421b0c35f8280827704ec07e806511210a5614a86010da21c5a14ac6c30d7e388428d82818b0a355c70e4237a712497a0aac0f5018505362238387029a1afc3618585084a02e40aa8df91b66388470d8de300be08ae07a8227a63606c20aac51b1aae14720a6c62b1be104ee00586690cc234746968d370c022f642b092610bce1b9c694413981ea3842082c00b01ea34c205fcdc10c8a37242198da100be002c68f80fd00ca02e490e80bf020a030c096c0e723ce3502082cdc90866368402f871310121e5c9bc92610ace36fc248833907e20e5a05fcdc11b9210cc6d0805f0172) (ReplayFast.packedGroup 6 0x4c549588089028e01de11f85bf23ba4b6c111801f00ee002c68c85611a363454080803f02c2039c04c81510e0e2064393414780f209bc19283150192051c15280d523ce0536360921304a1051e005814c812b01e41378325062a064406e9315256202ec6ac8d551b2235b49a88431028e02545ec414780f24c541378325062a06446aa93510d8616fc0b78d3902c2269204ac0891ab607bc12f863d1ad216f407a91df03e101e603c8095028e04b209cc08301d208d401f8098812b01e400581b1012a04e498886bf065e01e40a3800b1a420c840058d1f1a421b0493c8d15049e08a4557413980f2002c09c81b1828e349209cc07923aa19b433082f30d7e02541978139028f04245e791ac827347540058d1d1a42345c1638321256a28b204ac0950272002c1408d2482730254988806700f247540a3866d0cc21afc3608139065a0bb498388d723764bac128862b036104e604a806700f2051c09c88d725d6007c01791ad019201dc0d8c0952622002c696814d9a3e19143008d3682730254140809500f2002c69686451a6e002c9888d1f0c0210cc13091d51a2e01740bb808904da34c408280c30e22206c3ab87a305ea4c1c1118213002a06b41f48d1b080a4bd468a412d8016348a04ac0950016118204ac07923aa19b433082f325f6025205ec063112102ee02e805f1ab102560a388d7011a002c69686451a6e180468f826b044200bc8d6818b063901e604a931100f208dc05d93111af605dc6ba82611aee03cc190827b001634648d98d7707e235fc030827b262235d490e8d71044a176491240bb80f202549888645046d02860da827b00ce0b2203cc0791be202549888dbb014237ec300800b1a4a019c05e83e281431afc3618df3250a11142c280a11bf101e635f80bb065e02549888067001601e46968dd50b520c8402280f9172a170c9238e170c5210045c94103836a078a05fc4270866387203cc0bb254602541f8827b01761afc19780bf02fa4c44161921d00ce1b0c360928501a60334222810307da178c02283f70e221c4c40d88090e521d5c3cb937b00f201ec0fb83d7036a106428e407987e2178c03385bd00f218c41c88e0d1c12146c45040bfa622002c69083e5248e089a05dc0bb1be202549888dbb0c8a37ec300800b1a4a03f403386c30d7e1b046f983e3008a01ec1ec83d71bea162420c8ded0aee0ffc64e40bb817e02ec0d8800b1a5a03f404a86451c2e4c446e0817d266e09b490e8e11027210b4061812d029906c602e80611ace06cc703414d81fa09b4388871510361ff43ab877f04221b9c960412da62237040058d2d00ce06a40d681f71b2e012420040bb8c8a0254988921d0d9e145c09680bb01fa4c4499b826d00ce472c3008bd90362206c3fd86370b7a0532096c0fd2622019c0964517812a4c4490e80bf0c8a1b3c07e817d266e019c28b86eb0dde110428a83d10bbe00841d246efa4a2030c03088d50c02383a375c0fd04da019c388871510361ff43ab877f0dce0a941118215042206a40d681f7080201243008d9e8dcf03f40be826d00ce0c6c14f8309272a0b04200801f25d51b961cd84c48a2f4c4499b826d00ce37246e184330dca36fc28b85df03ed1b9607e80610672030c3878713103220243d687970dee4c4403383ad075e01ec0258dbc8d9f05f49889337001634dc68f84330c022f6446a81b10d9b206c3888105018518c62179242817f02fc3188df0817f025405f800b1a5a0a0607e8067112102fe04a8645071a3404988921d242602fa0a6c14d03ed02fe14080f5084e02fa140c2811c3502fe35f86c30b0a4ccc05f82811c42371c30081ad11aa180e95482168bc71afc361858500c23834704857311890fc622185e2817f3674050c51b1aad02560508d81012a35ec6898d770d7e0cbc05f92a28367063c93040bf9af635cc0d9808901e605dc02f80c30e2a1ff43bf870f10321d9c19093312456088c05f8d75011e449205fc00b1a32018c11483091a7607a407c86031725028605f80951be24a8c6ef80a10c61055613b863c814311146e680f302e61afc1978da704b2017c0058d2500c602146f981550e1e206438386cd01b6032431e86030802351c01b804902c2101405083f125191b36361866d0cc21afc2b185670b1213f425682f305f918c66fc851b0d7e1b0c4158df28c57007c94043f1811e1b04904821c817f1afc04a80bf2419089e0058d371a3e180470940bf817e09dc0478221036e087411180951a2605f404282271b5a37546cb805f03fe0c8407980c123a5089e04a80bf011e09dc11081b70352009400f82270192037431e83f10802002c68e80f3251e017c190935c87e3009400f800b08023482113c6c1011e09dc10e8221036e094c012801f0446344c0be808500160304113844501c203e41f88d20844f344c0be8085044e4a041f8c00b1a3a03cc947805f0642474a113c6c30d7e376c28d85851aae375a05fc095017e089c0058d2d01ba036c31e80c901aa1afc19786030b51089e05f80dd01b618f406480d5012a19b433086bf065e0fc40c782f3044e180c0058d1d1a42345c19082c71631180e0228400844f19b433080bf07e2063c11344018bde01ea05fc095017e10022ffc0f70856030a200c00b1a5a375436186bf065e0c842d480f9008a170c22285630ace))) (q (ReplayFast.packedGroup 6 0x169a3c5c8110fd51dd640887748e9f20443a7478990221f7a38ac8210e291d864108760802f202400b473f90121cfa3c1c819259d1e0640c87a08eff1e2c3c447658f161d923a9c78b0ea51df63ec87d68edf1f643e647678fb21f123b1c7d90f7d1d763ec87aa8eaf1f643cf475590061fda3a4c8030fd91d1640187a88e83200c3ce473d90061f8232fc82d0cbd1cee41687f08e6b20b43f3472f8f062002396c7830fa51ca63c187b48e4f1f443ff47238ffa1f3a390c7fd0e691ba640d86e88e3f206c3c7471d90361cf235ec8290d791c5e41386bc8e2b207c35e4713903a1af2388c8250d791bb641186bc8cbf201432f40178dda005a374c6e9002d1c3e0be826106110e4e02f83928e07019c97546f7a58e2e52378c69323411bbe047917e816f022c05b40b3811602ca0fac06703e90fd604883f487f302441fc41fd80ce07f20fcc06703f107de03381f683f7019c0fd4221811e088210dc08f04350876047821c843f023c10f43a580d20e92099c065026501fe031807e8163022c05840af811602ba05ac08b016904de0328136826b019409a407b80c601ea0abc08d02ad056e046815a874f01a41d343a980d20ea21d1c069074500361ee800c8dd7002c94446e7868e4562367c049227d1b360058d368d43002c69a4631801634ca315c00b1a6117fe0058d2c8bc7002c69445c38016349a2dfc00b1a4116a60058d1e8a3b002c68e45178016346a28ac00b1a2d0fc60058d14842b002c68c40c38016349203ec00b19fd01de03b807d203641bc7d381732096021408380650266063c86380c3027708947f082bd2119030e0d7825900be084c3ab881b0e2217fc861407d80ee0fc409d807d1f423a3c801903f1e1e09940d780e520ca0584164822f044d01f612d807d1f36392c7748f9f0406020c11481af042a084a03ec25b010a01f40618e831e0603bc10180390642058490f82351f820af482140c380be05f4042825b00ca06bc0838217026604dc3ab818f10361c443b483e301de030c10180ef0a2a08a414745159e76050c21a8f3909623cca1f1c25b07c638c203ec08504b63fec7398ef701de058401c822900f9100603291e882770fc403b813b1f423a3c801903f010a05f402d8265035e085c3ab881b0e2203b4061810700ca04cc09b818f210210d483d84b1028641fa09dc3f100ee04ec7cf8ffb1d0602140be805f0406041c12d8065026e050c8219059080200ec230c2bd1f81100607784b1095a415482d843501861c3c40c870100ea0edc82b423790061d8a09dc3f100ee019409d805f035e08dc7258107026604dc7d1818f1f6205dc077808704b6100440d87570426089415e8f9688031c44061843502863eac2588fae846f06bc02f808704b6019410b875710361c443b48107026608dc07782030642096c1494237831e05f412d8ecb0bfe3b1a09dc08704b601947398f9b01de05f40838133026e03240c790330802206c3948757042e08dc008813a8803016c38880c3086a40a4258814320610fde371911a87e30c7403b43ed8c4a09321f2c3d11f5a10a47d543e381d208a40b082c8863b041c0328bcf026508563ab881b0ed20852164c087042e1d743e8870b028e001404c421584b603cc190828c828f021c0be8147029d01f697c821480ef01dc164901b20de3e9c8258f7100be0964042817b035e03cc28c8f270452058410987570eba206c3e887110e16030c04c8037008242dc031807d0796430c21490bc85930b247d09003207e3d6c189c08502fa040413281af058e085c3ab875d10361f443bd872f061206640a742c984b61464164805f06263e7c7ac8f03058e03a418e8fc1009204fc82c83ab810a018c03e83d5079e415c828905508160104214925c863b03a402f81ab03fe08d48b481ea8627096c04381af06263d04771817d01d208a410b875d0fa21c2c3978161013200140a74313858e06040d7808704b6085c3ab881b0ef60c8418442c984b63fec7cd8f511dee021c0be8101045208543ae87d10e5e05840a742c38c4a106203bc0771d520a0609e8f7083df1eb422a407780ee07ba11bc0870116085c10a81ad044649947dc407784ca01dc1638f411eb6390c7ac8085040603bc0d782170eae206c3b4933080ef01dc725814d827a3d0203bc26500be02140be814d035e085c3ac87571012206c3a2877b23ae0c2403b83211d1e0804113c2bd1f9507be73981b1827a3d420aec069075505367ac813d1d05051e10b93030e5902ee3e8878080ef41941018e9a801b01e43368661001a47540ae400d80f201dc188935b00ee02ec0a3800d00f24b94137831916ee04b40228191238246fc54a86450626053467881e90e7636ba0a6c6690cc214542f3400d8176497c03c826f00ee00320a3c0bb00f209bc03b831903222f3c0058561036102ee03c807725ca19143508312812b154457e400d86320644972800c80ef025403c807723fa4b4a04ac12d00ef0b0403c826f01120c9498a83152562033c06a80c90322025403b807904de0c9418a80c901aa02ec8f3807904de0c9418a80c9029a0a9205dc2c1028e01e41378325062a06440649315256202ec044800b1a3a34d468f843104be06bc152822304261b343ab41b18016497c361816f1a2a05845004147812a01e41378325062a064406480d5019e) (q (ReplayFast.packedGroup 6 0x17c411842b08523b2c75e83130366390a413c547016500460028f9b104a39cc02d80ed028604f480690311ea2041c94391a9203640cc008842b205d200e1a583490ce900460b98823002206b43d38fb902be4bcc40147a7810e09843d34825a5f60012411c08704c2180a410c53f0831207e232848e903b039c07a8f3690370c9c3654819855a0afa408c6e1065920261e483a4900f10ac3c1480580ca0634070480390060af40b08f18900705847764801831e04ca3ffc64b0d951fee3fd93188fef1fdc15247fd8036451a187c25f035e021c02f924d25220c3a3fdc2a524c61fde111821284e309c415247eb8a861b2a0e9c61f04a103960c880e480ef06b4109807703a51f9e08f810b057d1f8627b846523450f962bb8450829b0cd41c74005829a001483243e38c6e1cbc3a543ab826a00c41d14005829a00148214393828e0e020d8c2e705c619d2072c27d22a100160a68fa3036206bc12c80050452084c90380e9010e017c0a6817302c21f9c96f80e5006e010474d9095214a10a484e83cb237100160a68fa3029a3c640b980f3010e06c412c805f029a001428c8e9b0406050c09e90a71eca06340838133026a46a416084b121520e4c1f1909c844f11041d1414d829a0eac81f8f0f2006097c7d0816101ce08c411342c98322159a118c22f0591039601c80e504610eae0a680050362017c12c80f307563e7c7748087035e08a41099263250e3d040ba931907ca04f472543e5808e0f948dc43ab87561f8412c81af0fd600e43f347eba50e04f477143ab81e6096402f87eb1e063a0c1d592871eb10eae09f9059008e0eaa3f8c40b01351fae3f880370ff61fac3fb804123724a1c1eb8f788ff71fc407982590ff638c4114816105921eaa3fdc13f006e03cc12c87fb04520584164804123721ff495283d721b11ff61ec8ff08ff745c479c47f1835e09643f38e310fe21fde9438ee28fe309640d787e7027e45bc79c47ed87ae46e23f5d2871c851f9e0798161045208c20d8cf9b03623fea0a6c0050a320534747813d250e3d6a0a6c519000a053474187e1a50e04f47ac47df8196032418a414d800a053406580c9254d1f5e17a83188fa700cc1bf47318b6a078a0a6c7d7035e017c12b80870a3217fc0458005029a07fc1018e611c963b1c027817301ee0f3c3c192df0e62481c1098223050e02bc059815f07fa069c07f85690aee15cc1d68ec91d961acc288850f22fa1194255873f8372078a0a6c519000a1cfc725928702991cfe3eb80050fa603cc0d79287027a1cfc15e8f4a8fb31acc28647d783623e6a3e9c1b1000a1f5c06580c901f206bc12b831905820e4c3a192630fa51f5e0d8921701e61eac0d7873e8fa7084c11287aa879f10942158429085a3b2c75e8ecd032201a41e747d18e62069a3e7c33f02b91f361609234861f07ac160830e8f8b12dc3ce43e3a3d60f8a39fc2250e7d1efe22187b5867e0e923d5c2bd1cc11ea6024914683df1e0c0f747a5866a0e423d1c18d08011dee13e83148ed30cfc1e483808e7f095c90c82128e17456c2d643e3886a4b7a1e7c27d01c106c600283cf03610f562dc8380879f4034079817304ae146477b822902c20b247dc8049237240bc9438f5100ba04fc81883d5079e408c8148041081610a405c41b19ce6403494381b0859300fc0d6823181324bdc1094147868a0d0c33a413b82fe1e0a03bc73f0eb1001603b82c10f4a017c09d83e320de3e8481f8dd31e1e09840be8085035e085c3ac875b24c6481c948922726521c2c0f883090d0e0584073831f02a6051c16493190aaa001411886330da6026c417852d0e290f8e09d87a507c6412c8218f0306423e7c0b0846104b207fc074803f046a1e8a1f1c7a504b204ec0d7821724c61da41f18fa71dd20c84073822905210f8e3d28077058206bc12c813b042e1d6494881eb040607fc903870b0eb64ca43bd83e31d511dee3bd80e904521ea47f08161009202648dc804107ae42da3bdc7a91e4d0bc6178813482771e9403b82c10a3204ec837903f1d1e09840d782170eb24a440f58201044e419209dc5190f4a01dc09d8f9f20963a0c042817d058204f47ac810701de080c12c805f0286416482191a920b61dec0f581ab08c11dee8f592df0856415a09dc7a504b2146403b82c1035e1dec754820307261d0c931813b04251dee0d7825905821eac1018e4b06421c3c10b92630ef51eae0d7825905820e4c3a19263042d0bc634d82ea85d30ba433382f08f530c8438747a59f36406c0be8ffb04c2400c03b82c106420c243bd9263042e06b47dc82bd20190b2613082c88f47020c90f40b9810602e23d0c05f26c50fae02f83ea8f3f039c92e479d80d2458a038c42f00e11bd603086f4828f09840a34211810e08423cbc0f122511e4e21592ec8f1f152c49b45618016158203ac05b00e916ae33c85aa8b5b19e42d6414f810a053a0f5c05f03d50276041809c8427021c1094151810a05421c8c06107210266041809887d302241f4438f80c20e3a1cbc061072d0e56030839482a702140a941f180be07c20f6c05f03d904ae02e812a87cf02241f3409b8106026a04fc083013d11ee33d847a88ff19ec23f447d8cf611f223cc67b08f1085e04382168d4719dc35146a78cee1a9a23bc67b08ed16be33c85ae8b4b19e42d245a78cf2) (ReplayFast.packedGroup 6 0x6c047802b1ff23bcc8068229045e3ffc7da864903c616e420e900f20120ffc45c4dc98a72365a6e2c1cd1fa1370e20290969b7f07342d74dbd8cf620aa6ddc4ff1af136e619c86f29b6f17e42844db589fa35e23adc6830eb536ce88986d49b63151c20f4d858116023c3118d849b3b140424748439086220c461c08b011e0a7c6c548bd8d92093a421c2fb11c2367c44f88430236230c45e48db811602346ce48c38d0a467c461484391b619dc42183031b62232429a92e70d0a1a8a372c6970dc9236e30988da9b63210c6d88d928eb713443ad4db18dc614f446186cb10be088c048808b003600ac30d861d11b623340f188b9039a025c1f08eec8e4f1c9c96f47fd818a1ff26d7c27f0c9936b611782251e1136ae77582291f8d369e048808b083d368e2c785a69b430c641974d9f81a2033c048831900f136762a0816e9b371bb440786a69b33117c23c4d9788ba134c23c4d938052006c08f4d9188be139423c4d8f811a05ba6c6c5cf0ce9362e30f824e9b0f1c4439e85a49b0b07741284d83a4d61b526bec68505a2442437e88169af71bec23c4d798d261ad26bbc029019e04ca415c82b0dd92e0e5c184769ae319dc3ad4d6f84e606f40fb4d6d84da35826b4c0510165359e5448a7706b229aa6b2c4410f39358e35f81c58386071433a4d61836a07da404c33f1011357e21983390b8a0e5a2b8c5710aee3b426aec201035607426acc6870da9355e84c83bd2155355622183a89aa709ac10d4d51806234cc234811e9a9f448435144b988d612e41a586749a970e6401a42d380ca0b4a2d6c58f0b59351e02b83929237351447c835b123535161ae8357121534fe33b910f05fe4b9a32bc7bb0fe90b4e03484c0859b0b3432b82d29a7b146c1f34d3b87820ef47be414f82f604040a74d3984de0a9269bc27903e934d602b80349a67166c698c6990ce934b62dd86210c4602da694c4410751340e21d8d029a4f03ec05945558aaa18bc3694d25a22a1b5a691c26f0631348688986d29a3f1aec6828d129a3b07a48034d1b93420c045c44d198b1a169a68bc45d099a11e268ac7350fb5344e22e84cd258611e43dd88309a231b743654d0f8a7a1b2a686c53d091d342e33f919e9a130a7c1984d078cc21b2a682c3050659340e1a383a49a03187c3654cff8f121fd21c2cb8308fd0dee1bd80210709335e36c86ca98cf0144209834106f92f1e33885ba97071d8c38b4b778db61b2a5bac45f08f92d6640692e28e1f183c3874afd8f721f742d2865908ed2a562a9852494df186c36549998d36132249bc69b05d9235e371857e91ab1b7c2c448cf8e221d5430448c5901a1a9a450c3750b75227636f86ca91231b8c196487b8a9e1482416c815221120ae3dd8478905309d418a48258e3e1eba411c80d2211207637086ca8ff716642cb80348fb3138c23c47ab85324af22c3c52b0b0d1d6e97391088eb306dc10d470f8112021c3204701901e1fd2320c58f0c11180e37186ca8b0f117c2914581867e0f1c1d1446180a202c2184cd9523560d048a14181830205ec184418183023cfc0c18fa8830306040be81851e850c260bf817d1ee905261c8814900e902ee12d832125be02ec18443cf830e043c0ab43138c4a1082187c05703c600cc08d8382852b161c3638580850303f4025913c844f061c0994217867e12ec113401181d60104205809c800b00140088ffb25f63a0c0a1813d208641647ac8217250e412c13280ed1f3e05cc042805f052a3c0c01c9057020e46a482d842b0502472214ad287209609947cf8173010a017c82b804d01f6041c8d4905b01da10ac2b987190f061ca4380828100ea114401d83fd1f82091c0594281875a0edc1de905520a212c424587d8842f080423041b38c821b2a0a9c08500be09940be91ec802300440768011000a207414a80f51d8d004600881b302a63eb47d1813d1e824a1c7d3817702863ebc08391a91f62097c0d7805f010e0f3a0a9c005002206cc12f81af00be021c0a9826f042e03240b8818d032204f47b2831325be0c943d5421782a6097c02f8087042e0c3c0839287026a42a4852828102f210ac2588783213a1eb41db8792861f09bc12f805f010e05cc09e8f891eca0c4c7c683250f060c3c3d680730f25085e0a98217020e4a1c8d482818286429a10bc15304de04f47b283250629054e12f81af00be021c0b982170502041c0c781532186431c1e7c42b0c05054e0d7805f1046054c1608143026e0f3c258870f085610d4872470fa1f210a487443cfa1ee10ac87e428182e606bc02f8281104604f432283ce842f05cc12f81af00be021c3ac8107026604d416087fb02a6430c8638143085615cc862878309621eb496e90bc82a7097c0d782170eb64ca438781990c8a054a3fdc173235212ec3fd8823028643123fdc14321ee10a4873475982e606bc02f828110461d6409e83128eb306bc140817300be208c2128143027a3e2c7c484291f0212a42b3415384be06bc02f817d1046085c3ac875b2522489c0f881530aaa18cc88047f78b3e19d23d5d2070fed0f3e7c4842d1f1d0c4e7c4842b1f1906ce0088005104a06cc72542318a8a1b2a0d9ce9b1d8e06cc754825f062603ec118431384be05cc18982319c62058411887aa86270c94137825f035e017c043808b079e1fea0d9c173035e)))) (q (q (ReplayFast.packedGroup 6 0x253403480631ec2246449584e708923d6e7b38ec092333d6c7b884891ec20524474806900c63ac4477884d928e0d6448c861d109923be244861b109b20744778199023621327b8c06900c63dc41658ec09ee33d8403482cb1ecf434c1de90ec9ec3052403480631ece122c79c82cb1ec13d9e17c894d00d2018c49584e71ece3d8479c4f67875a35227b2c2bd1ec73af443a42cb82920be41654f619d8242841cbc2bd072e3d8279cc06900ce40b479c902a9ec33fbc1e08fec9eb705247acc07310e922b616388ac872f080443a433d81b203542b342cb89e62532162c5c504ce4934924839700260cf419d923505960b14884865f101505262b481489eab158c2604f4b8b1e183c2d34f4180ce018c73b8d491cdd39e633786630989052673c81489e7f008c00c912b023d052603181491d93387c768412384b2016496f91eb024607aa73cc149075a0be40328e791a923b241d98ed9827a3dea3cfc0850f3d3b2606c80d500d2158c8774e79829239e41dc8ec89d9716342d24ec980ca04f47c84ebd9fe6080481a4e7989de052403490ec9ca31a5c7644e49827a3d826dfc3b3212d0f56013801907a92426353858f0c1e37a20a4c909077a0f040a483ad05f201a40328f3f1a9236de09e8f769abf19fc36949098292018c0348e1f1d85113631280ad084511261d68db68293113422483b5076e052432183ad05f2036406a806700ca018c02c80270ac63b5473c8e491db2099c4848e51010a05ec38c931f23563b2c6af84910a1d242601180d5235905261d783b701b2035403181490ac63ae2457c0d9004e22ba0a4c3ad029224246dbc2f90a2124261da8f4082930ed447481491e8123a606c80d500c6158c3504149875a0524458c027003218742db837e915f18741fa4149890e1b2a00acf531d31001e00a800702911bce30b8dbe8d1b117434642f99c3a23a435982f90de622bc45883b7077a01a42459092916323a43798505023624240cd8844915f23a4359806700c639ac47486f30a0a13e445888a5115e240a458c8e90de613e4359806900c63af445785ed11620e2c74c48af825223a4359806500c638ea379cf4b0de623a42fc802700320be42f983810d6622bc432806310d636dc43b48af8be617b40138019070201a40318e83115e3d540f48e971d320ebc4864f5580c622946dbc35b1d2d1bce47486f31b6d3a0e741886a8de70be47a585f311d21acc013801909fe0e047aa88a510ca07a42f6890c8247049c09186f29eab01a47a9c3b7077a424a7a5c8e90d663d2c03380651ea304f47a74f4b80ce018c7354f49804e00642db83809e87188c3654f3384023cca474ce1f1e8623a4032813d1f293d0e47480631c3e3b527a0ce1f00d2018c76a83b721e53cfe0348065076e3aa609e8f849d1f117423b48e980d2019447488751c3e130443784d50bf22192474c8e905f6390a474c14311d1387634a82f71c0923a647482f900d201940318e8f05ee04fc72083b50aee238c2f88e1c9d1f018c70f8ea091d33a3c47485f91d513a3e033806500c63a3a79dcfb7040a400279cc06900ce018c1da83c11ce1253e4a784cd09c2240a4a7c909099e24d2457c8af03d2253a79bc1ff04023a4a147d345051d3aa67718ec91d510be670f82f89e6701940318f279e9a04f47324eed80ce01940318e771dd304f47a94ee39dc624d427789029dc7136426e89089d9301a4032846509893aa675484e909ca2422754c92b09de23f2741c92f03d2229a70ec8ad03d22522474c0d901aa1a4c2b242f99c3a3a0c0328f9505f204f44744e839c3a0be40a188e980d201940318ed51c92125c76142f99c3a3a0c754806500d2130447482f91d7b21bc45481e90bda24ea474c0651c3a01a426088e9034a24d2754c06500ce018c81b8e8f9cf205047aa4e8380c6387c7508e1d1c3e019403484c1215e428c7b583b9092e17e44814e61927622a40f4886e9c87390c0a18e4300ca392e09e8f689c8701940318e219d3e04fc71d4e1f81b203542b14e1d8d66380a70dc06700ca018c70bce79027a3d5270ac3072322384e191877f1069238e48481a511c53846034806500c6383e7b1813d1d313836437812910b9382610182011f89381e31181dd178f2f1c15f4e0580ce019415682ee90c321d40d288609c0701940318f67027a3a723d0c2590f411bd637a81ec9bff19bc33981c69bfb061c6fcc4b1026937d619a83b1071d0a260d5826703d9011602282889be7012c8ed4df188860e926f7c279238d1d7e06680cb0c791cbe1a083f48e4f06fc0fa412b82f60404095463780ba060c96f43e3869e19d2144c0f900f5084e03085c5011218040d7821307c607b2109c28904261d7c397863685130a2439386369bdb4c040b74deb8e221d5430247cb8eaa1f2a6f4c80d0fba16926f2c4651bc71a6c33a4dd78c2a375a6f0c047237137761ad8ddb8b1e16926ecc5410b09375e1ac85a48fe71fcc3024dd586b62bf2689c5311a25374e3648dd182de0134059475d8eba1f8a6e7c69b097d3736294854f0a3d372e30b82ff039a0a1c11e4d7780a202da469ce6b20120ecc80548cd8c52172a45ccff9201a180480a489f9186217e4218883113e35dc068801b005607d442f88b903d2234c2f488cd03c607347a4889f01a2033c16383191f9d22e644180910116) (q (ReplayFast.packedGroup 6 0x1bee04180891ded127e237867487ab036406a806900ca3d521c4d0b32152180482342cb8d06127c3b3882c858b1c2404c41a384023f220a4c1a3249901be16583d500d2018c037884d1d3101be1ea82cb071201bc0a4854b075a01a4033806500c6016435985110a1e05e424084c90cc21a5c41b82c51d8a3ac47388ebf0872099c07a8573107223bc4a3835903dd0b161ea82cb00de1acc1d681490a9601a403283890a1e144424084c90d2e20dc24881790996019c03184350df60b141d785731cde3aec2e28948858b019c03180591cea34bc76985c51292254c41d81a3058920de06c80d70c790e260a483890c6d1e862a0811e8df701940318e3f0d630ebc72246af8a96036406a806900ca018c01380230cd6198428a91ab235a132424e856112650b2e44982ca8d5b08d404e42cb87aa0b2a31bc54b0b8f1b7c2c243d580de0eb4013801907aa1126245837c87ab0f5403781490a960eb4034806509161acc28684490cd619842644449875a0f54224806e890f06ac0f5444988921b7c24345718df61a9a24ac06900ca19bc33184c8890f3524358844887ab01bc2458149075a121c037854b00d201941ea84950b0a1ab42868397057d1256031812d1e921b2c3568510890f0eb40378063025a121c36385c6872f19cc33384c8867b1a0c884406f80de05242a582d300d223a41c48571067a3ce424a90ed0ae60e5a24ac3ad00d201944a783bf078243447c1848d092a249a2b8c54b07120b4c1d680630ae2253c1dc83b509260ec4493848d1d6915c62a582d300ce01942b883b7206a3e4415e849d1fe6080443743898046048e00c85410a7a047a037c1490a960b4c033806500c621d4474806f071210d40918e931d9e391c73b80f704b2127441b82bd0c6e39948f581ab03fe07ac16082c71d5a15c4690857e82470e242a582d3075a124c77182d302450e2603480630a960b4c0328ebf1d8239042b78495126a048e2bf86af09e62502037c54b05a601a4032806f1e72048c1e08f8320fa12544a6412380d20194754406f91d2152c169806700ca10d41dc83b7206a3e4484182bd0306127407782031fe620dc03781ab0f420e240914d2181ae03543718316929b080c43748e980d2253447483b9125b0edc85548e9a14222c61e0909e90eb192c496857c8ae3152c169806500c63b3c7238573093a24d219ec54b05a601a403280631d8215c47208495126905261d68149067a21d447483b707660ee44588d2121b522c643a88e902920cf436f83b907660edc00583ad1162436a474c149067a21d436f806900ca23a41e081411f0523a6034800b075a43b41de8e5121a521d619e8149075a01a4031887511d23b647608ebf07763b247584ed980c621d447483ad1db23b3c1d78ec91d6d3b66031887511d20eb41da83b11d6a3b2636f8e509d8f1bfc9714e519a4222c645886ca8b8f009c00c85c69a43009c00c848d0a7e0df24a6c06900c63a6474f83b51d39244e0ff87a091d3036406a806900ca19ac33084c50acd22be031892d0b7d21d603480631daa3b0c1da8ed08afb192436544498916244a19ec44902920eb40318027003223a419e86a11da20ebc75c848b06fa253436f8f3e867b052422488e9075a15ec2be833d075e018c01380191a4222bc09688751d2d34860338063004e006428e88751cdd244e4a68f3e915f036406b8063004e006401288af1a42122c1be8f3f057a46ac4968517044201e412689131b6f4e442d44d2180c6170c36548af88520194031894d1c7e05d46908e8104be18fc45786491d763acc1098e8a9a43035c012861f043525362458f48925b03640338063004e46ac48dc00d0bfd244e03185bf0d9516c676384071c650cf6224806302923a742d884f5067916c603186b30c5615f42bd83ad0a1a1b2c15c84ab09463d2433a8eb50b62187448d891306b224b2474c063089201a47618027004623a424084a308dd23a6224806300d2052476183ad11d124ae2958d9891d3018c0348e990afa15ec2f180d901aa159c27a84ab0d960af415c8e5f0cea16c403480631e923ac40338e710c923a3430e81ff1236359a224c44911270ecc1de806900ca04f47c144498892052243ac48b0b8f0e041be86211e7d112600583ad00d20194013802300320b2c245838106fa047c310912b0afa04f47c383b71f250b2e03480651db20edc6db414982923d640a485c70596132c2248875075e018c764487585f225344a486812212202c88983ad1e82171436945c785960be41d68d49029211247ac80630b8e213674b83af1d39171e0a482cb1eb2132c17c88e9075a144424485c71e82018c2f4894710ea0af472e81cd03fe224c745861f0ffd171e16582f9029223a41d68511091217a4426449b84023f52165c4490292036406a849b05960edc1dc85c7129239442b280671eca42ba2e3c0670b8e40d2165c49b0892052406c80d500ce018c1658ed51cee171c4a48e510ac9171e17c894d0b8e1714456d1091a42202a24dc44902920be44a680631256139c7b0849b1d6e0ebc767449b80ce052417c894d1256139c0318f611cee0194723844900d20d4c353880d10161ee4889847b08b6195424d8935098a1a6c45686d69ec3052417c894d1256139c22483ad076e3d841ea80671ec53d861d98919876e436a224c14905f2) (ReplayFast.packedGroup 6 0x33ec6708cf9071618a487a44cda37613347bc84d49eeb14c47ba51bba38647048dd51c3995e331426d8c52a38313442738c5ea37731cc2678ce0a3673da409e8e9e89ab32d426a8c5aa3431364580519589be13cc62f455f819a157a8c5c573210545fe864857321993ea68b68d951f521322854d0a90c22184c57750a9962e1864655509ba152426c2038f1ea2fb186c66b4e139c261b528b8c5531abd45a623284f9091d144e9718e511016444c28990a2a2c7154426b88ac9f5f118c7d750ef86820fe2467c465119d437602680ae9da3437487783b31da1456629a85291401334e2a78cd2919f13e446751578d32167433a5151809a03ec057514f8aa6153c6705149a29233b42978a0aa29314a429a8a02a27719bc332913aa27f14a44b2513d937214a44dd513b83e6179a89cc55319b544d61a98d4ea2534484884512580aa0dfa88bcf412095443633b8d9aa2031a5c33a50818c1e42023b3c76713c214cc50547678a7614d464f457581e61d9a2b6c575060e443c405856d232943b687685330a6a276a87cd0f9180e14ec4dd50f98a6614d44d950f78a76259a876cc990a762812874c7f50f16172a873c3072261439614391309ab318a482591e51ab13d9e7b3821a845b183c1168d9a9eb3187c7ac50d9a1b214a429789e6a1b332dc29a89e4a1a7184c8694daf8c4e36ba6a7c60f1a9e376a869d04b23ca428a863c6170e29431622e8cd8a16f14e485b4fb79f6e4422861c35d06b6312a85ed03f1b293d9e2cc8f66a16f14ac29889faa1671e243c350a38c521a1c3694b8388be2e0a849c35d15f908b62c786a7101a1f748f185a7045a1902846c1cd2245323e29585370a62323a840c61315a141fe29f857e9ff73fec3f1507b803e1c0a837c5370e21416e2c6868122453dc62c986291ee1416634c82ee970719ec5c1475d86a6024c211441188221d746ed50578d021a8a82ac6270c990f8e1a683e2a0a31c443aa904a98eb17b42fc8c74a087183c821503f81be033481f504b8b2618a430250478f123672651cca30c2e18545764ca39622186465150438c261844575503f854a3f42819d11f047540c62dd85f506f940be03788a4a053013c058502393de14ec644501b8c22183c64c5003a2421a9a800c6110c1e276a7fdc76308fd3fc657e88c49fc30d3c2cf4fd1887e19327e5c35d1f93185441c4fc78b1e183c7e0d15b0b4d3ee613e864c9bd7163c3078dea9f6f20343e4910c9f631a5c2f34faf8aa6147a7d6c6890aa649b27d5c19b1379334e2a88cd2922301bc488490f80de243a7d4c0dd02653e9e01780310442037c8d54f9b81b603747cd4fa186da11327cfc46b0069190630786409ec71a2c18386d48fb320343dc87d8919f1a4c25f465188fa193e3b187e28a47233c32786510c121f2c29148cf8e26233c3e38f629f37088401991aa9ec33d844184f418cfe3d043fa4f9783fe172a05cc0eb01713e562a7855119593de626b84ed189d373622f8dcd0cfe3de27c9d14f0ce93e3e23686749f1b444c9614cdd8aa633727c4c9c31f1226fa7c5c46d025e26627c4c62923613e1e2a78ec69f0b355c74f4f818c1e30c27bcd18b0d453dd6271847e8dff1bfc8844f7187161722305c5930c52182a7b3c1b70b753d961bb81df83be16ea7b0c80f25c53d6614f89469ca31c545ac4dfd8cfe448a6f7c06f108923f603788fc9b6b19e46da44cd89c2138c2668c629bbb18a45ef4db58c1e163c467421384ae084a6d6c5411bd91e9e0be87a69b5736b46d5429381ee0a4a038c0f100e136763078e508d5b00fc3564d918a5636426c4c60f1bb9357601d8d5c8fe303ac3f84a9588c62a5243dc52910f5084613082108f2703d43c9478f82421e3a6c0c53d1b390f9e21383e6889b151c2264d098dc234222d6c60f0b5935fe0c68dee9aeb043c6fe4d73860e464268bc5311a2d089e0878226915f002c8ab47cd810a02246c0916d1afe021c6ba93111ae64dc46c486690cc23d62357c15b0062056406e91ab031201e20bdc02501ae088401180d5235a487403280630a2a085408080690bc6009c06c91ab0bfe10bc45780670a3a096435786a10ace12440bd807901e61f3418c41eb8ba607aa20ac6db1b69091620a82451ec202cc00f80210436037c1fa4f638cb2148a7b0c0cb019a086c01983f49eb317142f388d09eab110425485809e9314042bf4f41901e1a8a79fc5030d693cee1a98d0c9e7313dc2474ee3839a185c68c4ed984da07ea3a6c7dd0e993b260da81f88deb19cc1774007800e1bd2760c4451d5306442b14e458a563912728c35d0b59391629c853713b137a634d8699074d34be1ae835b14d13486023914492a725dc4c0835d12f1253e0db81e2929b03ac21680b89293167401a48ad8cfe22b24a3c6e10c990f9e19b83ff07cd24d62eb8df08ddf06f437741a39e76080c0d149278c3e0a92477c5410dbe3402474c10705aa04ca0f5c6630cd219bc0df826d03ed07560d581eb03aa1c743a1489380a202ba412c3bb081601040758429066a20946fa879524921c7c3d8835f09ca1142412c3bb0816010407584d309b20d7c412845090eb134c26c84df1989213603f91b9019a00841d1483b8c2a169241cc6810b1a37a43514827818e006441380ae906f0ebc768482d8a56117c23b47678356244a37cc6f90d4d))) (q (ReplayFast.packedGroup 6 0xb8656a81a5161d084e81c88ac812b01446b4837d01960324066875f067e0c5432686df0ac6025417e851123da3eca04acd690196032418a80790ebe20640b4811b1a9247b494282df05c21a6c0c08213012a32dc5878d0b1605084e8839103085a084a692c67f0d4e0c1469251c18566470293dc64321561b2a87fd0392161433e06e83a4a0732afc3148ac09fef12cc25386749f674a3455741d58b7216cc1a180510c36087406582770166228432686df043a09d406f880904ee095406d821f038606a437785b9008a168415f81691a92158c17e82c123da001c0a986d11fca407c756907303fe00ec0ea41539fee421c76b90cf21fe40e48828fb301ee08142188152a3db49740be4e89a5363a228e0c2b500690d0e0ee8342a22f0c1c51f50fd80de2192879c27b03ed42ae8d380788427421482e90fd21e6084c81b46558caa11da1a1c3431f4b046c63344d58c22445a1a1c11b00a202b493d80450c360df4019816d09aa09341a18221113a09d403c44d58532192c0fb891b0d950d0e02880ad06fa00cc1268d6f0442036c06f82550a220144056837d06860cfc8ba8353008a3e942668565000e323c65b847f0ec62054971914f09aa3e562a88cd8996f3e5465b4fa58a22158c6e78133098105f68e091ed198901c685590a7202242448508e9f21623e9413385c502fa01c2954d2a909c22cfc93a52a9a53e4602953cc350c5230ca94ed2e3115a20543be91271bba14cc94e8578967f4a9c4564b3d967e18a459e52a7972a18a45c9529fa5c63b1c405830722262cac8518b289bbb37745f0529d8cfe3b1c18f8d71224e112c3088ba6a15b2fbc3148bec886742b4368908e800f441c7fa908521fa43cc81b8ed5220610cc2e281ff01de001a94dc20503fe39aa94cc06f11c549ee30d927b0c3609dc0aa822101ba10fc019882900f20df43218230a4c3294c2788a4a981f303c93052978d3611b415a86748da74a5c369489d8a82227293acc8f24ea30da94bcf63164a153c5914dc39b86425294ac0ad1b614a0633982ea9ef34a0423f8b888ae315c45b344e19ef2300460c84e1186d3de67bc84e709c62fe293ed27d0d4d49d69419274a5272e24353880d0f7220b45c6528da1220c848334cb7995e154c65b51f789ca47da744cfff1c123a22942c055250a0df2944c30716594a161568146a3032f145ed8bb717c646045d45283985e153c61b5281971a14b45c3527f8eea20c293ed26f101a1ee458f882d16452dde2a08b768217042c08686748627151c189517983d245e293dc645049949d66068c2f1832460460050db997a31ac86d8c96a4e7044426250db8896436a67cca9b03d233e26e6cb8f171a37345c44dad81c2028c6d650db86ae138486d527183ba16ea7b0cf611abd49be18391b0a4d715043015261a4c23062607c4eb181d498e2759262a4cf0064013806300d20e0c1ed52658cfe353a92cc4eb24b1303e26f8c0ea4c7137c6564f779eee13a42698c6286130c248a6526189a6309292fc41f06130c241f79154a4bb13ac2798ad8a4b713ac2798c58a4b3137c6594c61a4b2139c2688c60a4b3316426d8cb29ef70d6c8234f77996a137462d4e3f9ef638fc1db8f769003131440084be9baf163c6eb52578a820dac8d1846724aa1b1420c9155052949562a08588910f01bc4434fd3841e3f4a7edc3e121fd001e1db80069fa70f743044fbd9f7a3f6c3008fd2a4a70cfc1d346058b1e1812928c3e1191912862a984a09b4719fc6d1524f839248e2250c4630941492e1a98838a48f1504921c4fb11a9115697e8454a4831504901523f8a8213f42c1523d8a0e235291dc5ed1ac148e617e82bea46f0bec19652339b521eba918c0cd0acd48be917852b0a5a3222917ccbd0a6e325a916c45f08c632d266dc4df19b53ea68f38fa8a4571b848c28330a4531a5c33a89498b362522913c61d06d61062912d1570069488e2758af2a443467c543521f8d0a423290ec05706fe486e01981e28e731ca439c4da38c1e07346d1508d8b1e183c84646ff8cfe1bfa801d0030b4d475e17f91d6a433183c6d152178c3a108a90ac46b0b36440258bc6170c1e2c5a327c64f10591e063c08706a42335ec35347578cf21d5a890c6170c1e2be26d1d1092242368a906c7b908f136763278d9c8e470c1c19144c7898e1c8c2ab4faf87c23eba1e2c073078a1bca904c0530205481e2a39202812b153c04a52038c3a335a303c58f0c0d411e8ad8dda8ecb1d943f245cb83d2172a821c43f07c646aa3e5c7cb0c091d5e82386ec878b1f8c3ab83c49947410c6515201959a073452e4fc78cf23f1a8fec35d105a193c2d751f9898613142208562a3ef13bc26c8c4ea3e313a42698c5ea3db13bc62d51e988d644ba6d9cdb30f6d479e21e8d94a3cb11ac33a45138a26445a8efc0731dad476e1ee8353083146061ab844b09c21f54416454d88c615348c051d7850e38528e2c71524fd45de1ab9176991f323c8e251cf86ae2e0a8e5d1cb0c32184457c51cb990e184c57151c9803e00cc1be51c797ee0d5c60251c5a38a14cc2948c7ea38b32042968cb69a6316546984ae9a38a18443098ae8a38b327430c8b0ca38745b425f51c189ca13a4639457196fe13845a7447b8ae211ea7bccf79182546ee14383229ef313b45f94cfb96c2139c5a444d598e6) (q (ReplayFast.packedGroup 6 0x144430d854718ce17a4293857887df186c1f790309a731f7c69c42718ebe09c2399c0cd054912f6003861b0dc212f42a08732897b001c25e86e10c3615143994285a3ba0a1411485a88fe301043f8477d9b6e16fa399c6cb0cd21df46ee85ba897b001c25e87330dc2377281cc1b7043d37760b792b726711cce833873299b30af419847379f720c62399c5470a4e12f437081e123720af4196833119b214442dc87330e6e31cc54d80731d6d1cce39990da99b30c1428885e90c8a1a9c8d8880b222646746ee854f2071209e66c925119c912f637080070c3612f436586690b761df60bd816f011a407c08492b700aa01e43b6c341006912f62a385270c3617a43708c67104e2f1c15f8819065a0cc41a985b30ce6199c08c830505361444322903106320cfc0c8818d099212f43be876d0d4e231440587b9222611fc65b919c904f17a437082f5104e144430d854718ce149c2f4857920cf05f47edcfdb1742139c5de4fdb89c6440a2bcc5790efb2ebc5e98ddd1fb62f822bcc76d0d4e20543be880b222640e42a78f610af2449c2258ba721462e9281ccbad17b22e7c5eb844b0c524412633c3f90b2e0d042dd48278c8a0cbc219827d24ed1e6e00f803320611db63998bda82a30a7c12940078236001c022815103ba013c370861b0eda30f4365476d8dc2022c2a388270166032c06480cd01f648ac3eb832e82a3001c0b681508e6f331464f835718e51cce2a791808ac31b8414f824d065e09d613a8220852340e455c854f1ec1054630d85e90dc20c6c022808b02be1b2c334817b025a145c2dd8c6700f20c942df80f320ce085494381730a2a040483e8569034e1ccc39b920f0eda05442b08db70446028c126829101ca35bc3cd4db7a3ba36da83ec6610cd6352431884cd235e1312833cc6700f247d480f9175015a087c6db501f806600bc8d691f501ba3ece8d58078800f046c0034f7985de0bac0c681349a27190c689927a99f7192c9464c15961e0bfc7bc44ed99f613b460a4de39bc60bc27bccc8f193e31cc6628ced0c32473a6f1cf8f23d1373617f91ba81533a7c83382032021001e00380450c3602a444e86690b7630f615e812c8da70324918456f84f207da219c27d0c790b8622083a4815310cc0ec80a905c2001c30d8547009e10648d5811522bd02a6219804f05c202a404580b3018e11ea25ec4cb09821332219c2e1000e022c30d85bb07df166408c90ac8757037c18a434d877a0832173c2ad05cd0bc61568de285cf0bc417442e18c36001c2f482e709961334270846b05c2151c20c8d0307de0d3425f8dcf0cc244ac321831109c20bf40be929f0da610cc2b78ddc869b340c26684cb0a96158c0c784c50d364a7c0be42e185ce138405480210c36001c2cb85bb0bd202cc647875f057a0b840be82ff0cee496c3098e5085cf186c02280a9000e165c2dd85e90756151c7bc841907ba0d3417384bd1b9a2b549418c3f21a630f27bcc64b0d96144431842e786223ecc15685110cea0b6c17391b2897b0af4288928c875700cc0108031008a02cc06580c9019a1f7c3af81f7235a365403c82bd0576144403891b3100612f41d546d38cfe4b8c88a86d284ab3a4483b83b320f902a600385e90c3602b47bc80a90a821b7c44e86690b760fe4123825481533de4054808b203e1664856c115253200d280fc61b000e49c27e8d091215e1b448584fa5a45a431465e4f79800e186c2cb92709a273f446ca4a7194d6344c5384c1596862d242718b4e800f17a4003447b822a44ba16fc699238219d204ad289172d001e04a822300a2011430d800701f6192c05982a5082609b448d912a800f186c08d8c67000e150436f8255a4f61932003c11b012a001c12a8b9709c2319c2dc85b300a20d4c022808b0c364b8c40687b90a224a6408a816d1f4a18c493d82fd05723de401a81c705be06fc22d847b17e6296460b8c1500e618a476b4f7986a60d9c7bc4255800e025412a817d012a001c12a8c67008a186c288816d24f642b45d491df14a5095617f85b90b660144045867725c6204c3a882552532496c08a86131ca2323c1b38d69006a071c0f29261050e050c10542558b7216cc0288353008a022c2889299022a3e9431882fd0572095401a81c705be06fc22d847b068706945de4255a5c620343dc835306ce051c94e869b191e0d0a0a9c33f1ad1001e63385b9012a088c02880450c36083c6b7821f006606a4157837d057e151c0b48d4924f60bf416091dd043a036c06f82550ac60e9480f911709c2001c0a986d122fe4a9a80fc17d000e054c3688fe522fe407c83981ff1535445e17f804501264b8c40688170ec21dfc88b925b0c2608e41439260a22f19fc17f800702a61b448dd917f24422a4a744d11714552cfe94f8b3e9cb749f49494e099d12396c7048fb4a20f13c48ca510389da2e6a826d0731fca089482650ff85de3f5e08986749f671afc8d3864c9f4b419c7eb822520890d0e23f8cb680ef00ec1008076812b01141a18051012a03ec0598413054a09b448d861b0c9644aa7c7c69b1f1d0b8628891ed21fd075608a8034812b3e940ea85b90b660d0c028808b0c36221c08d80950a8e0d9c93d864d0d7e1b7c17092391ad30abc158803485c3221c028835301160ab440c91ed022a00d40e382df037e116c170847b1569) (ReplayFast.packedGroup 6 0x47a673183b91fd91f4e00f87d2a3cb013405b51df8e064c3c8e3c2af057d470e1de9078a377150c1ba848e8f371e6c01a51b38d8209346ee51af8ae6069a8d3c54f1abd46867d9834100f1467629e84f5231301542474e8f9d1e11748c441d18e861c740e84f3988ca3ce28cac66525013d760bb80f50e313d3613b82209c9719ec29c87149c4338840a18e4a9c7338e40a1813d1eb938e68ca8e389c6f38dc0a18f4ca32b04fc7494e379cca04fc71b518b8dc616228c0c02d06fd45fe29e86e3091616228bbc43d0e5d45d60c48158a2b71b8c1974ee78d5e085221dc087010a3b9a139c9cd0a9e272a0fac6db0b1106f60de827303e90b9e0659146821f043c173415d88760d1c0ae514f83d635b42dd43e5876a0f928a6c6c50499449e30f824ca22f041c09b511584f607ea147c0ef051e01d2882c53908fd440e22e84d1242143ee33986670985436e57d84e5161d43662789222a1a7150c21150c78e9220ca862c46d098942f617a8818a16f0a7c858c6e1065d366e33b853b0602366a856d1552385429e218842b087243ea84cc0f708a5055e0b4815690b7023c045824b10b5421621484971be941f62178339071d3d3609e8f4ca08b47ac0f850418a661c527b5cf6b027a3a8281fc06f120524ce46385510a9e24ca81ec551120522a62a888a8a063456c41d4fd180ce0194338866305dd13fe29c8d7085a713fc1694d7b88ba35ec8844fc38c1e1f748f18d190c0e0724107824c9f7f120433a4f958d3238127c7c2f505d10a4e12e8292862702b418946058c1e1812303c60f0c0d3dd62a192269ecb1b8c6ec4f3da16e43626edc6251ec922863078dda8d5b188445040e981d21ab26a8d16d00f110760198d50817705dc05d441b883a1b2420d4f1d8cf2431a14ec6790e290a5e14e829701c13c4629686ec9e0f01548ba811e9dff14dc8bb437d80aa0df26d8c54f2321108604580910841363e0978b83898a0b842614917825e0bba3cdd1c11f1d1cce2958537122d15c62958b8289db2ff43148bfe897b19c433182ec8173064418a407189da15c2003c61b000e12f403881dd0bd209441298d6f0542363c3cd837700f6077430d82530a8e0ff412885e904460a146d8802f0e66192c3228d0301ba109421e912b235a20a43508517265e49141f8862b042a05fc01f80b89b1f001c03881dd1dfe046c6c74eff800e01c40ee879b0c3615142d983ef0509396e8dc812c8c7718ec1104ceda29e3e546764daba00e080474a4d8f8f36186c128808f04a616cc32583ef260a1b2a235c46b06a11e6e30d825104a616ec14c8599044115fe34d91e4899b1d7c326428584a2094c14c822080e317a4038421382de0454266417d855a34ca038c11b0426132c03880070c360a142bf879b02f915fe36f925f0afd1e6e7ed8212850b084c25e80070c361e6c0be86df113a046485e91b900f20fc469c82850b7d1e6e03884bd0c36363c36f879a9b1f084c25e84e1191e19dc8f684eb05fe394430c8d5789e23202689d1a1161d084e2f4861b04261b7c25e80071a26450c8a68367207e46aa689c61b04261b7c03884bd0f3742f43cd4b3f8b7e0a141f8479b8c361b7c93d879b0c99084e08d82128fff18643098bb48f37192c69c80790d95084e03880070c361e6c2118212899b023401a4213897a084c266479b84262b0c3cd836700e212f4003861b0b72107c8d580df0af2144410e8ef08f37001c25e807104262b0c8ba85b90b660fbc10f879b0a223bc23cdc16b1e0d0fbe30d879a8427186c03880071a26084c2dc8421207212f42f4927b0a220af46f090a72132411478e90b11d3e101c3008d571895084e6898071000e186c20f85e90ffe12f4003861b07de19c415782ad0b76087c1888b3f06a6396c10986d11b5640f477f82351f7d0fbe30d84bd0bd201c468987ff000e046428882bf1bc20bf46ee8f110b76165c6c783ee9e230d4c942869b0d4e20343dc8c8f0426157423f8cb71e79344e6898071000e186c08a8423068246ac06e8f07a35a05ba689c071097a3c442f487ff0c3614446898d9501be037421e83151e0d3c4630d8c668edb02443b64f07857a3f42778cef120823c441178fcc9de33bc411282351e0d3bc677882291f853cf67fa8f3d046a4212579c3071545084e353880d0f72084c55c882d0a9e2bca6eec5bf00f236de6db8516982b290c29b8a448fff01c425e80070c3634e42bc873300f21ffa456c0c501a20a92399c61b235636541b3842284d709ac10e457981be1cca148c04b237101c603884bd0c3617a414885450a82419a148c5410a8e151414884cda4ea069460a42918d8e15042a385450d4e20343dc85110c9a189c45684cd05222f4c6858bbc8523462c2a78291050e2922266cb8f0a9e2eec8e38f7485cf061c09a4271850e0832038c5470a82151429384bd1a7201c40b584cd04e2045417385e91ad909c683385110bd234e4848827121621b4495444cd857a01c20b5c0db23f501c625e85450a8e34e42a0861b0bd2319c1388579178e0afc40c9175050201541be833f0ce6199c2888ed902d6200426680708af315042a284bd0a8e17a413886c31bba0a9406280c9019a15e26eec5410a8a12f42a385e904e21b0c06880db01be15e62b182b90232144417e8579099a1a6c1f7880308d612fa2bcc5410a8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b6c91f44a18d1212828cbc61523f93dde6278f7698bb31742a88c64a1a3014c8cb4f5b848e4bc23cbc43107fe15cc1f392330f2d0146028834108260dfa48cc2770eb11bd633286f487633d6c48c83b9076a0ec475a4f5b9eb643441df83bb1d7d434686883c11d61005600a909ea72b198c3388669267141fe36f907ea6bf1b749af539384f207ea9c8c19b034a27028f5c53306ba138c8f5538f89f2063c378538d8c3e08c29c5c775059d4e260db8f4ca70f151479c538583d2082a9c1c6271ec14e0600385faa6ff07cc0e3537d8a7a063a9bdc6e324a9424e29b9092905719ec415537987361a5c23284be9ca319dc72853778a82160a9bac77f0e454dce2c685caa6df0734712536d8c3e180a824c6df0a7e1612790d0491e4208a48344f5d9eba3a520e8c1ff035608d401f81d0a557183c30b8ad2919b164c466511f8606025c29d911f0479315633c867b18a947de2ce8220a3e318649164f458bea001a627c4f309be13ac6274cafa3ee47c462984dd195d3b7604392aa844b3d141128edca6d716548805369898a041c400536785da0bbc13c92daa6c74d8c56241fd84f207f29b2c2f710314d8e0cc8974a6c30dfc3558146a6bf0bec9aec2bf0cce1ad2474c66b09061b2a0c7c465091e01541bf8031068a0d0419f84bf098a063c8f0813311d201e46f24de3855a378a9adc78b0b954d6636e82fb1b754d562148452a6a713c43535351a30a42c2323c647269f4adc0b7534b827a04fc71a5237857a0bba323c5411d8106ce32381b29ef7183c7bd4dcf8dba48da6a5d2b11b9e04bc6a5499b92e20bfc4cd534986060c04567532186062b0a7abc43d2641054e0348152870b19ec1c24d2f9d6a10147594a739a5e29cc53e4f45812608947a282351ead4d1e01c803f008239729a2c8030745359e00f802f023d29ce6b38d2f06ae29ca9a1c119022a25229a0c055072534be6978d66a44b46ac20d4d3d886234f26dcc0891b713e7e0868f9e82fb0ab40be9224a67f1b64378533d8ff60774984533b809a02c299cc803074d2c1630c861516094cde2718d709ba7187c6e95335805e00740f15333809246e2998c34f07f14cbe2a19202a237187436f911a9af718543078c948d231a442688d7aa65b0d7441d532b8d8e108a994c05321794c9e15682bf126e076c09780348b4f073430b82870b4e400c3f2875302860832992d0bd0fbd4c8e15690bd05ea0cac97082eaa6430d048d5531b86022692415c53910554c5e29c89ca90eb21d498b84eb09e232ba660c4eb19814c5e43a8ce110ea139465a4cd599aa154467450e9a096164c874531581b607da986ced51dae1b4475652ed80ce4bb28ddc465237540ce1818619012e14ec81953098c4616ea983c55317a54c161838dcca6070d4c226530188ba0d7429b8476a4bf0bfc78e4cc5a4be14e429a8cc4a52b189494a52f98ce2198c17552f181f6013c05992f30a8e207497a52ef882643ba0abc10902ad4b6607992d8900f03d440352ed836a34d2975c33f074501d601e83bd00e94b962eb8d54a5c335b42f49208a5bf0edc03a52dd80d2038401683a4a5b706fc0fb52d984ba49323f6c04b0fd91e9621483af0f494b1619f92c48bcb17842f28674a5af05e49845157856644ec8ab52d3886e17141c852d1875e0532967c1c504414b362ef81f68e8f12741ca43e9884e0cdc1f441f183e21d1c0954fd782223f5a965c17704b61e0a964c08704c2493269ac1471a6903c60c7813480eb03c403a52c781ee115a83dd07b00f5363619991548bab17546c652c5879224d26e9c61d1ba5246696289191d6d4b161d783b31d9d4b0e15f92c180a6047a95ec9db033230226f8c4651be14ae627584f1197d4ad65c890db860e2c9a594cb93060e2ca27a3c4af094a19d2579caf3155d3b7e2c685cc844b3d1c11782251dbd3d1e76d82291e8d436686c90daa567470449b52b18d36130a957c54708310fbe7248e96838300cc0e083ef07054aa62f385faa54f3d3c09e8e6aa53f0c1c592529da53a06940cd895ca53b297c0cc8966a53707dc17949c9a536278c27489c8a537137426989c6a5270c1c58d528d860226720b3c1671b954a2617f830112e94a0e07e807ea503007c0198380a4fb153c482527b8a7214ec642527588ca440211cc2370471245631089149a1f1b7c68749298a02235248ac54306ea10823e5c3711e71074e045808f03a51cce39989290a5a245228fc3e10c221f2c28f51c58cf647126f5c6791bd549ce312912a9ebb04f47af4db9885e36e273dc0d1019e0c526c5c08b011e362a72ccd851159389e7138e591c4a08947144e59845208bc72c4e699cd2180473d4e7d88ca13d42624e57a63e3d72713ce271cae08d473e52718cce0afa66bc61f19ad4986308853b0e2944a689488a0a4bf27bc2988a0aa4a34944297852b134149464d28539177549169228bd30a6a2692922c52f0a52269a89ed13d0a6a14bc61352318a6614ec4d341df8c460de40ef515984a203ec0584ceba2b228242978ceaa45b0c0c29a8714a457484c19852058b9a0b3437e87ee8f1b48143c650478c1e411a660c4f11981489e34c82f29be3132426184f71be1172e34785caa447028c1295221a4e62002908c1cd1e9547ee25486e6a3eb09e439351ed85d60bbc0c690ff1bca04d28f5cafd1045) (ReplayFast.packedGroup 6 0x442b285731e3d215606b806500c60f4c7104849854a212485e48519fea3b54100903681af0a940bd86e1103a192415282f5054a035c06a8da0909317d4424484f854a05ec425c6e114dd212615286e102f600640128d0103c50c5e152817b0032009418b86ca908b019c0328063108a080495348459fb215cc7ea47a19d4215cc74e43178662092418b449583fe3a42091c1230046006408f43d580d201941cb433d854a05ec033806505ea1bd4178421b867a2112091c027118e048c10d850b09960f5446e9353101a1ee424a88a7115614c46cc4495a6a620343dc84950d224e0c3d08e1b1b223a0a3d0c06700ca018c4a181e91c2d1a462a788be87ab009c70f42258c3a207210dc0270436009c1ea421b918e036406a806310ea159472182bd108a3bb419e8f3311523b52091c027054a019403182f51c0a1a6c43c8e20804f0a940bd86e3004e340430f817b1a1e008c10d40278046048c013421b80321e82013c2a50dc605ec06b80c700d20194031802700320094365911b14de02cc10d81e30bde19242cf93bd044a499c1ed83530572121433a867d10c2226c44a8d4f113108960bd82a50dc61b2c88d8a6f0c92212427d8501003200940f180d70436031c059822511362204447888d111614dc3484849854a1b8c0bd8019004a0c5c85e482b88be20aa422c06500c60af471c892f1c6d0cf6152806500c60c9477682bd1e66391c1638eac862f29bc0f142a5862e211435982a5067a17bc488433d867a22cc18b88450d660a949da830509961a9c40b877f1b9a21242f7888690930a942f78866854b0c5c42286b3116605ec43b85fb054a06640d288c70a0223bc88d884b10aa21444278fcb10910a9645981a5118e0c5c42286b310ee17ec2808019004a078c06380d7054a132c0bd911b043602cc1128895111a222c9d0858d112d08960328063044a238e09e8e2690ef22cc0bd85f50c36066494c889d1bdd219e459817b03324a644778dee908b40bc42285f511aa24a429f9266908b01bc471886700de22cc0bd88ef03322112433c33d1166035c063806500c60a9444382871c7121867138ef10282089219ed0fd10ee40bc27d886f10ee43f4817850110d621dc2658d1d10c243f481784fb067a20343dc817b1b2e14dc88d8866867b442419e8681127540be81788b2a06310a41c748798236142a430c87d21fa21dc283886090ef21dc43c8d1d8bde43f243bc87710fa17e487e48779a3a43f42fa88769a3b3474034806307b643f268ec58d20ae20343ee87b906a620e441d86b721fa219c1b5886b09d611fa497c06700c608140ff8e76921b02b4312825290cb18548f546378c2a163481843179166035c06a806700ca018c9e08e21254e384426593c30c6e219418b88a690cb019c03282e91f2a0c14486892e8c6f018c03286372786388426588b30dfe019c032830505d2342c18388aa8c6f01940318e211a3a008c9e08019023e219428585410c6d4f16034806700ca1bd44cc4d1d80c622cc68e80651c4213ec81753c390ca23729e0cd1d116601940318e210a0240be0d288c6907f066c41f4d1d90ca22cc68e811b033237ba68ec8fd122201bc27586a7101a1ee44958904921b17148d843ef80ca018c1f74317862e0c1c7ae48659c3a22cc06b80d50bf20c5c81785ed060e01bc033890d1a3a2192817c5f9205d4efe0bd802300322ddc08f53bd80ce018c70453bb8dbe19329dcc5511ed53d2629e8f48a76f141c17c53b580ce019417e82ad244d4ece1028e76a70701a403393831f6124a629e8928a7632a8c181898699ff228467f8604a75f27ec2a989f2a0cb180483242e785ce4cca3c6c40b00820ebc19a87a50f1a0d8221bc6d305290e5621b83949cf31a6c2628e790cd619cc2bf42e7836a17bc173479b8cf219ec665409d884e101422892fd013915fe2bf879a93af18948a1475b93aa27844eb8e450eb543ae214842d084e43aa173c04905cd0b161628794a75b11142b342e785ce07da9d5c107179e04d287bc53321ed4ba633b92e8a75310fc1fa413b810a04ea642cc49190a0d6c65052f1a5e2452a811d0230a7214dc4f053a786062ad2408c18d102205aa9d2c08704ae49329d1c491220e136463953a18a6e0d747fd932c98c7441c63184ef19c14e7e0c5843d235a00c48d54893883e224c20c4cfd99fa329430c8b1299fb185c30a8aee962f2c5c589861319f94e6e9a285e6a7331a1c2a786d6a08f19e48235397939a14bc632539189c624aa8c0c01b23014dde045824a9f730c541378fb8a5e30b8473c51f381a247048f952b380ae16e43b451f38d3647cc95950e388ca343286fc5d110113e065d78535133d3c16871857321bd3be633893669aaf13ac6ab4eef9f0230d2204c1a50332269a130c26504c23fe2201d391186a066450440778cce19b433992ce800b186430a8611000a10242018f051e5238cc77c8eef04ca01da968c5432319424e30a9092919b1a1c4664747886a1d1a84cc42d2131495e280925687d30ffc1f4523f8dc64dda905c42925a1464e1219192a0f703f483d4b3fa4162cfa410c61d1041449e14f912682a3187c0a8443b810610ea8cec46523391076016841c8a2719dc28945618c3e15823adc67b0eb508b633b822ca1ff0ad487f52338c3e0a123abc6150ead02ee07980baa3fb)) (q (ReplayFast.packedGroup 6 0x1c8a47cc98b0a762d02462c3011c95221e41f91008437086c46289c69103221c44089ca90fb0bfc728487980222ea20f3c4f522fe438a008c01103ce2c6c44c887d10f213c45d0487991f200440f38b1b113221f434288789207152c45d487989962e8c48188790cee2d6438a860f174d240e29e830315622e9c30f86030cd63cec6a748f98022267245dc53d117521f64ce86a71016444c4068ba311f22e8443e88bf15622e7c6d888fd860a42da47cc6a710161f0440687dd173e2e9c307858f094216945ce88dd86a6231e27a90e2917713d42c14899913222ea462c21b0a6a314a45dc6a7101a1ee445d8b9a917f0c0c78e48bb92562e7a459c6df114d22ae30a8e5091532e144ce819f1741079e00881e6914f14fc2c441e7970a06644ce4071804a224469181911ec9004608d801120ce079c0088b1b0d0a2e8c453830517421a9c40591131b622e7a008c11b03ce01c43428ba300220c14453d0b7156229048468ba68023004437f854b1ec901c60f38b4b0cfe01c418290b7154e28bc8468b4c80e319fc5a18ec700e2152c10890491681229662e854f0aa6317a0f3c11b0622225458d8ba3114a079c5d086ff0a9e2e7a452c5410dbe1a145d3860f114a2ac48468a40914b2e9c30f86cb0cc219a403c80c307ba45b46ac8ba522324c44173907b0499226e29b8e50913313ac5cd489789d62d0a008c4cb00223f6a038c4cb00e200460088ec682f705ec4e385390a5e314244ad2931709223e33c8d868e77200c3ce46078fb61cec303488d88ca208a445c9d309e22732443c52f0a76310a440c52d138921f64ce8535174121e64ce852f173d21de9468b848bb317642e791ec90e721cc2d8c5b1080a0ffc78a45b1a12a102c78c4023804616c41ff840b1c6121ce78d90a5080e425a437c4df188121ae867840090cf2e1417f8ab090c3009c179485d8cde19cc9cd47e581f602d23a9c1cd1dc60a1c3f287532215000e0018e788aff000c2bf485580064342427c00323e52126001933c908b000c993483f80063e7a41ec0031291208e00192288ff7000c9a147ab8006352a0bec00302f91e9600193508edb000c69a42df80060b7a38fc0030ff50a5e00182968deb000c3b642138006084a23dc00308f51a460018de288d3000c6b4441d800647021f7c0031b590f56001841c86cb000c3d540e5800603921afc00323090cf6001912e862f000c89940e18006038201ac00300690be6001846885a71fa42e542a5a51226c41818ac4846318543078c4a843714e429889cc8423424c41140d989d603620f3cfdb1751075630b860f15bd05ee2959316829318940568250824f1a14974412387c233fa06cd093118903561ae8bf281334e8c631406f8c3a450a034c3650ef1019e01f822f035a026497b821080cb000c08c81d480b3041c09a40279fae04d2011cd2f1c59000e06a82a50006008c17d8e1d00b2348c448402380060be42a5802305a624ca011c06f00060a9417d8023057e0be42a583d5207a231a011c2a500060bec0018023004e019420a903e80cb01bc00182f9118e49f4013c0031c3a008c001802700ca141c9db82a500061b746dd893280cb0a9400186dd1b7617c40338e612021008e01188c70006154417c406387664092013c4cb1c86000c17d82a480470a9400186dd062e1b2429e93be80330cd41af40038032000c43e802310ba1a14013812310d5009e463811b033620f2011c019118e000c15280d901aa019403182f500d215949dc886e8033009c0018019125221aa00cc2a5000621f400c82f5024e217200cc2a500460064238811f0a82000c43e84eb0dc601940318891062e388418282bf217a13ec153885d1c1a35f2093c6850247467c43940d78c420fda063c6151e2101b637092d080d33f4419e4059804a0a92013c00321f9009637183308007000c488800300de0094452802711fa13ac887880d0f72016446388fd00de05ec88d88f90a6e0a94370817b0046006408f847f0a8229bc6a240598006009c47e84eb00de009445285690a220194031821b1c41009e0378003004a229433b82a502f60164463912d101a01a444380270dc220743f5854511f247c46f7406980b2187c1528003118e05ec3708231033637ba02cc2a502f61b8c29e86cb1a02009e0378003004a2294443806f0c36242c90f890e804b000c012806f1206137c152806700ca3e3c03783050dfe154c482402580060094034806508ca1a6c26289990996152c6928065054a019c7c74025854a019c03288fd004a3e3c27582a5060a1bfc2a582f52789009628682a500ca018c17a8e208023152c91f400391ba00440018027118e00949a9880d0f72231c27880590a8a122410d883e80b322fc9c888ba804b009c463869100061b1c01388c7054a13c468286fe8023009c46382a502f6019c03282f50dea0ba47e88f9505e20c14012894109e20042012c0d5004e036415282f51fa205ec03280670dea0bc42b288c700c64ee2008c93b236218a449e4003804e231c091811b109220fc013812301ae215408d83ef109e384419a88c71e72380c214806500ce018c9538471075a01640f481e70f4a1e5492487090e3e00441fe835f000601b471d81270291004646380d901aa031c00c80b10022159403188450f41004646380d901aa006401281e30446) (q (ReplayFast.packedGroup 6 0x15b634f8685170e48640e4923908d6443c40682a702361ee4405860f0ada11cc4958d3f157115b63079133024e15b45de4cfb842211cc91f812688d71a7c3428b872432072491c82b1055e19c4333866d0ce60bf489483530236443c40691e30c3e48b40e988ef24662eac7c7816d10f21b2c1888cfb0a160e647d4846a970f1a148848b87101a1f743dc8f4b02362e244959200970f1a7c17e86850236187c2c7860f221220343ee91e31e9622840e483532472052433682a7055e2274919851906221a14884880b0ee24aac84b8211170d4aae168813d1d294a666f9812ca51b14d4886528987b204b293ecde711dd49ee687866b025a36046f0526f82922cc2933c199141d28460cc8a10a47f0bfc5594e1f9c3e2f027cacc7f024d11a63338f95073211a2499c69708ca13d4499522d8c1e48642c79129245307241a98148a4430c0417f8978930f0c044c3520d86020bfc4b74c1b8c2648b245fcacb136e307c45f852f183546c635689151b0d3eae3ff8ac0931346c44c44c318622030a23dc117023a11ea502ca0503323eac6184d7d8b2a35f24a0c6631281004634f8010838306d40e051f3853e4b821f2c0f507c9212607a88488f3719dc3cd51f18d820a123ecc5310fb147ae349938e9b7301846dc50e98c5243a28e0c531266d46be15692c29fa703cc965480782f2201a0e0c01f0381147e296851e87cb10a41f2484982f246ba3abc5370ead11ee6c28848862711ec7c7414982923f4c1894eef8806183c50281991f563bba502c9bd034a28128d8c1a51329467602a87e6a30b4e9c4d0517f95820c0c4d64d259a4a2e2a89cc4eb09e62fca899cb8905fe2ad2897d349137544b60d28be096432c84884880d13321aec08d912f171244b45c5512f93322c8408d9109101a1aec17f8ab5156e44b622e920c95a72e544e0c2ff1581260e4c18ad3060627024c1c2ff0602260a890c4eb09be2ee288fc30109be268a590c6830d0a2c82880d101170d442e8858b9490bb199442e510b860226b2880c301133d43f630f8d0ea1ef06644ef50e3885215d21bec675028e12141be50d1a07e3602867c35b16a12eae1ad83591755429684a8322a12f2e240d2929e88e719dc2c78d4f08e6197a84ac19907f542068b68f5709912d7e5af85390a56264a5afcb5f0a5e263a83dc12716f5415e265858910e925264a48bbb0a522ef2828d051140214b44ef50518a5e14ec64a503f86c6244281ed029091d40be1cd86971fa940a62338910948f28ac524854d148d285e4ad8303142d3d7e4d48303157939864d483011721336e2788cda9c87137c63e4e1f8c5249ba693c2471a4d34be27b937898ff398429d8e4296c313c45b0475b9c8a1d6c29d8ad18a5e31fa4b0cad112c214b44b24ad18a7614bc53c4aaf95a249ec5574c87990e27b429b89de990f14e429d8c868eb71aec7228d2f0eb525a64b4853b14f92db626f8b6c99cf3d7c0a08e9499bb23bc17e8dde99a7334c6734b9397260bfc55f43c789860f1c2644b7396e62d8a641ce1f17212e065c08c8296df1a045b74b6189d62d8266accd50a9e33727edc6df0a024952641cc8313d12b4693d89ea9303260456889bc93572afc18189aa9fb300c4010811e9faf1a5c1cd84f71fab11949b44fd18a6e2cc27e5c0f503dd3e7e408832d032213227cac67324413e3e15f811908d13cee0c8818d09811e9606580c9019a0c643d245338a6614d429d8b5494f743dc53d853512c12e0629c853713b52aae8879375102d2aa65c08aa90c1e2aaa5c0c6130c2e2e02799d2ab210230e278dcf1b057d3c7e26f8bc89e374cd49604e11804202ba299c98d0a66265257ad12115ea184c6644e0d9c2214e47064f19981214ec4de4f1592d614ec53f4b6f8d061a145b74eed8a5a14cc6744daf9b5e09321c2c357070931de1bc836900692b7656e8ad70c222b7a56ec6130c32312a0eac1d515ba184c63b47eb8c4a1faa750c369055e2442741c55b117524ce499839f26d139e60d28b7a9cc327f429689da95a30c0c5684e438a5e324271dce890da9387e17f8abc96e714ac5b940f1820e03c270ec0fb267538166b78e048217042c08f4e1b88da363a67fc36919fd385e362893a9c2329dc29d89629c1b14dc4b04d878b2e361a702c1f704da0932701c87314d133fe2ca837919fd37be297853b1925378e68e80789b632ee426b8bbc9b1f1a6c6c7477b83121dea6d7d029049d36b619e85970d21361e2cc89109afb165c9784d69826a0bb2658c4df09d632c24c0c2ff06022602557c53713b9266e30883e120a126664cd899906062aba6afc0330042078a650c8731941320e29d8c8299cf44e46734d59855a0bd485e920905d5352e9048d4580b20bba69ac52b0a6e29e2697c52d13c9157e064855e9a4b0c044d14d1d92362cfa67fc2f905bd318e180926098bf32dc6af4c51803e314262ed33508dd31460ed8c47809a48ca1eac02107a931069048818938f166c488493d89be13cc5ce4911823a2442118c93d046231da4ccc30113352526295853117a5250e9308f1113c9250633785e1099124f61188611188d24ce8ce893292771b242c4493386fe438a485c2eb12160bba0adc10902b5000e9618d67025e000a497c619223d244608b8034921f14e429589fc92170c3409a4905820e0bba391cf631b5e) (ReplayFast.packedGroup 6 0x151489792e880230a8427987d90d0a19dc351880d0fba046c27f8313118e0d4c450801113021f846518c7f0e290c4e15084df179624f434f84ff0d0a0c4a27fc69f0542046c34284ff0d46203427884f309be1f644d189a70332222a4d3c7e11946269c4c090ed20f5269e34286a3101a353c1a98f390a4e497c093830112fd268e1508aff19b627cc92f88bf8a5e334227fc2a109e213cc26f87d90d0a19dc351880d0fba268c08d84ff117e231c1a988a113022fec93087e11761268e5fc8c1d0fc2046c603912f24c226ea4a9c2fd1c0d1f6615087d912a613ac451819913411f664a987d90541254e34f895303ba361423d8ea12471254e15084f30022269c0cc89528627183c2c7831322460a9c92749538d0a1a8c40687dd0542254c26f88a31382268c46387e106a640044508f9493831a14351880d0fba254c45189c1118e0d4c45089a89383269c15088a3223d269e15084f311461a1433b86a3101a269c0ee91b111ba2fc44d8887724c1269e34282a109be254c351880d0fba2e2c463835311422e4227fc9b709fe26f24a9c2a109e213ac45189531826262627584f10332279a4a9c2a109e213cc26f88a30d0a19dc4a986a3101a26240ee91b111ba311463189cc931326240cc89cc93131a144c48bc90fc2406c093852721da44d479c49898602269a4a9c2a109e22e3a46ec37108f523162a088d491471a7c7a2868511460a8427584f30d46202c889869f023621e47b186290bde2f02451c2a102361f662758b888e47184472846f7983a1f2c5fc44ff91ba353a189c6a3101a19dc2c78d4f26ae0d4c27f42a185422cac15083130dee0a845ca46f7833226b2189c2a10d3e0bf418986f7114644b237bc69f05fa0a843429109101a205c3bf83130fb2254c4e0880b2226187418887230dee22745558287034a2c3237bc6f71bbd1c8e30e88c50dbe1c8a4a9c11b17862f9c8498bb4918b069454c47d98d3e0bf415087d9225a0c4a3ecc8ef0dee0c446ef431385420c4c569869f1e8a1f62451c61b113a001c9448de68fb33ccc451431385421a7c1898f4518710c4e150831305421a14884880d0f72228c35b8615181602b408d8c17118a11dc3ec835300de30d2462c45f1859228e08d8c171ca214ac61643138d0a442440686b90d76046c60b909315fa4c0c60542a191461a9c40b877f05420c4c4c4869f05fa28b44628953212a37324a9c2a10626262451a88a2918b186c353880d241a28543098a1912a62312516caa9145a28d46d18a36946b06644b74a2da41a2b224c4c31305422624516869f146a3d145544a358d3e3d1408d8aa305fe368c5b9910c945b285417f8613221a046c519852b1469262618982a1145a2a9434f8da31e8a2cea189c69f05fa0c4c5c38988959344344ac852f1469262615083131146261c4c48b5f221a183c51bc199132d262630f88a306260a8434f82fd12a62622462ca33118a25624c4c1991311286651b928d12b1228e1508b1886271a7c7a2831288d73e84003431386260a8434f82fd0c3e11ac08d88a30c1e39e2451cb270d4e20348f187dd0b1e400c45081c906a6052458f909316390c4e150869f05fa228c3538a19101a2cec3dc811b1c0e0c4c599835306ce3f4423f4a198b1e183c3539003101a07243ee91e3023622845998353274249ba4dfc59524e91f467e987d089ff116c6c042a18d3e0bf41508cfb09fe0664342910912b6205c3bf9305170e25c227fc685221220343dc869f05fa0a8467d8b8710261d244df8a191592184c4cc868509fe2e22564cac912562b3250cc69f05fa0a8467d8c47170e286430d8952937f257452f85e9137d297e0f488cc94331a1488488130ea2203434f82fd1432297c28885e91866066c5fc80731bc23a7a619c685137625cc4d889b5137e184c03981e9270a4704119820894bf297c3429109101a286440987511836184c181928d17f201cc61990f9221930ce8d881c90bd208240f48c329837066c5674a5f8d3e17a41fd8f88943319dc4ae8a5f183628625c3cd8503ba381c15f8ea1170d33ee150869f000e311e2fa82a08ee33b6488a864c85430a843b88b91033226a25c3cd67188e1f9a4a9cd0f24f64a646f3477185421a14884811b101a1ee45df892b17a915b622686f5252911ae44e927d0cda04b4952923885431a14307846b054215b488791292432203440b835323c61dfc4cc81270ee23cf436f89530c3a20841ee86050c4e193413f90a492a738340e68953118a366c57147718d3e0bf4342912906a62e1c463892900221dc4235856d221e20343ee80111bae06644cf4b878c1e11ac1508999248a049a590c1cd156515b6150846b0ad91dc603788210a321b9c00a83af07663a722b6c685221220343ee8f4b0c1e26642b6910d0a5e48022b6c973039a2572150c46b0d0a1a7c17e856d2432072415f866d055e0a84919933b223610222b6c61f08d61a1434f82fd2212203440587dd0ee23d2c0e482bf0cda0a9c15792330a3201343f38d0f06222e3c955847383360fea150c61f01960a8403b824c88d7183c342869f05fa2e1c88792191016072408d92390ce619b415386670ce20ac4235856d223611cc7d48cfb0d0a44a41a9811b2432072430791331c3e049c399918f1f1d11ce887880b0d0a48643078b21024e11cc55a81cd1489)))) (q (q (ReplayFast.packedGroup 6 0x378450f4b4b8e0634dc1974a1f986a0bec2868f771696359c85e8a1f0c3617a40fc8bfb128e307434e8c21148232e665c8f371cca080c7e64cb9a00a4ecc7dd4c218c620ec42d98c1180aa042a5fdcc3505f614347bb86310dc2287c53782a3169642f46108d67043e186c2f4852717f616cc02a8c10993739947f983b71fdd2fee6b381f91eee14342dd93950762445c5fd8ab11e4e437464d82011c6a08bc7424c9b9f763bec1178ffc943f30d417d8b4b217a17ec43c8a1f18c61b8419782fb0a1a3ddc3188b4b217a0ec42ed8a2d05724d1250fca1f18c70154623cfd90701287e61a82fb064a19242868f770c62206c2938b4b1ace42f4381864510f2308410f85fb0a1a0ec42ed85d10dce3ddc5fa86310572042c9a2804d0882106c9868a2114e6287c7f59053045e3cba510cebd04020ef47f54a1f945228848818a1e944f01541c04957944a289c4ab8aa3143d30d65a590bd0dc20cc419682bf233a192432291df0cda199c33887e7178e1b2c010804d186a4d7c2fd85e7187728b41d14c358a1a14242f68b7d0a7e0fe4619c01510e62e62610cb4b1ace15825a5d333169530762f48d5498270ec443c4c118d3a042a603d1c321052d2e15e82bb1696342478d85f30a1a38825facbf51ced301602981b90cea21542cb81e297f729b4535910314e92fd681383bd20692e562dc8b689723097c1338e86970f3ed4779822f1ff12df651683a88def2df410186f696fb40ec832906894e329c473a83b51ce129c61dc83c1205502a60548a7096e739dc81683b720692cae12f826704ca413a031c06316552db65b78d7096d721cc5404b69a4360e025b0c4231b292d7e98791bd06552d562ed934496a73c0479686011e612d2e88b82ad14212d16156869905d60c3415686991a892cf62eb83b09673176c59bc80322be4d12599ce5f1cce389472a8e631cba17143c64b319cbe398c1d78e5c965739d473783af1ce1018e03183bd076e4082031c06320552c767168e33075e38ba538ca7114d92c6674583af1d192c367348e7295fb3a0475d86011d652bde1de83b31f052ba659f832a85273b3c74982931dad2b4626e8b00959f1374548484385ea210a51ac62b0b860ebc2f145b78a7a16dc301848b0c61005600a8a351b7e3a72564c4ef09ba3382458c8b11d3a0ed474c48b1877222c2555d0bd055a0c346a54aa985f642f4156869506160c346b08d44954b04a45484aa38a722a661ad8ffb1b1128de29c852b140528d67a983af1d2d28b606f9276943319e47bd4a11857e014c8a249ed8bc20bba4f4c45d1a3e36f24f3c8731895278e70381dd233927362e9856e8b4b0d742d249c18a7a141c232869322d20f249b449bb8b1a4e820bdc4f302f5144e2898a78936b20844d9d155209122fe7768c930a52326a2e4c6bb117e2b444ea44938b2618a485184930b9110463078410934f269c29d852d12f9269e4bb852f15cd268e4d1853b0a5a26924d1cbad0a5e267a451c8a3180a14bc4d94995957214ac55a499192ca14ac4b1498f936a14bc60846058fba478c45091db0c09243e4878cb90a5e27a24c5c30920fd2626503852f19d1259e4b3852f15250b7e699883d05bd261e34086831841260627884eb1825250e5a88b5309ce2d0249ec9871631139e273892a8b4b1f743dc85a50cb211f247cc08f01160942189c539062523162c78d4f24523d2a2e5c6290b9522fe308894281ab0d6406a48a38a7614b44dc489783a60d9491180e08eb71adc3ad488b8c222ec23ecc67105620abc2dd836706ee00d2391c61115651bde74d8ea30c0239fa299c0450502094a189c52b13710a86708841a824705741ed401180220a8427583130246049e60b819913d9048e1898123054213c42798011024e100c299819913a114ce46383530a7a1f847eb87cb21ee28447e49266824f00445ff8c350fc23f5c29e88c7181630ec3e58353024d0c4e00882a109d6046c27883131985049e7e48c3882470a8427584df0022308c659811b033227da008c011054213cc27586f702462ccc44b81270c1e17d45b14127931e0c045af8e5082471bdc15084f109e6137c00884cb0246049c3ec91bb0a6614f43e5898b11f22d0418087228a6746ec4ca8b490a662d54180861111151f6627984df0bea2d12093cb35165e2ce429e87ca82471bdc15084f109e6137c00884cb02461f6409388c706a6228c9328b4a9147231c1a986770fc219fc3518d4f101a265c6318b56824f2dec4ca8b49024e183c180852711174ba4340902f16f91f6626f89910fb214bc5b447d986022db43078e5082472cd45978b391676231c3f08fd706a62cc459e8123166d1bde08d801105422d84189c4cb1189049e5bd8b6b1692183c7eb8f3924962df2008c0110fb21a1415084f309d6228c09386a31016444c445898906261bdc3098b9b24421a1497485272485222e27584df0332278a37bd25d1ec618a42f58af686270a8434287d9002213ac55a8bbf211a2912093c2a109d62e24008c7d90d0a0a8426584df09e613c40088313024e14f437b91bb0f962b7408d82a511024ba237bc2a1127a17d4008412789962f248dd8ae917420dc43e593870a4e049c18082ff12fd13fe45f89f28627004415084f109e6137c3ec8685062614f427f87cb170913fe2fa8bf486272b3c37b86130a4e) (q (ReplayFast.packedGroup 6 0x192419580a904de17b48cd8b7c84df02a4370828903a2005c08d937b195e18c43658649065609bc680884b023228546af8c3a81531b8414481d1002e046c9bd8caf0c621b2c324832b060a3404425826f07620a4c2f6919b1d9202a2149c3b11a2221e2144c2bd04df1b840e880170636046c85e935f1eee001c31886cb0c9218fc30e887901df0ec42fd85bd0bbe32e45fa8a731fd63adc87090790512099c077916683a3005c2a285410a12074400b81ed8be6001a0e8c1ed03a2005c2a085470a8a1b0c370811502320cb41988d0904de0a8c3228d5f03c611bc01581b907f20a4c2ed83a6852715741d88447114a20147b541ed83a2005c2a286c305f60adc2fd81ed076217442ed85d70cea200c7ac8c5c83a34d7c85e80170a8a150465781d11f0a21e20e8d35f0bf6210c85e80170a8a1b0c08a87fb057221e41d885db1006127a00bcde10cca0af400b41c7a2fe48647af40178dc2199417d82f5143e045c09b8017038e026429e829325aa29ba0e3c1d1143e045c332884305f60b1c1bc83690b6e00d42878631038d0b1e00b82938cca07b617d82f510f1074600b866510860bec17a8a1f10f205961178b32802f287c370866505f60bd400b816501322b3c29e81d1053e449c68085bf037a4a3c28e41d18dc2026429e8acf099607b453781d083db07b41a090ef22aa41fa0f6cddd064a01e20e8d2d11aee13cc568807309ba32344fc8ce3012e4dba0b2c017143e122c00b86e10cca0bd450f863125a2071c0b2829f02a211848df832e838f1b8496887d3091a29ba0b2c017143e045c332884318ee287c332884320521b8431892d1002e35dc08b82fb063617ec2de81652312207401a86490c7e0ae419f81471936177465c8b73035607b43a192910e3a1dac1498d5d043e3bc20b2ca1f091a005e33282fb143e005c26580990a7a462a00bca1f0cca005c01986e105f60bd40e8850f091205940e381511a020fe499d91bf00f1071e33280170066074417d850f02ca08bc2fd81c7146a0fe42ef891b1bb9071e00b8a1f0cca074417d86e1055e08bc2fd859d14623efc32485dd1556071a0e8c01703a208be30d85990b75074600b8a1f0dc218c43328033055e0bd417d81d10906207432483b1074628b419741d18bf6167431886750bb60ec200bc66510860bec50f9029002e132c6868098802f158433282fb143e210c59985fb022e005c2878631023a0ae459c83b0802f199417d8a1f10862ccc2fd9029022e0bd408e82b9122220f40b280b7002e074468785170b860fc410f85a9045e2bbc1ac8b1283a317ec09b86c10c922ce433a83510d6217741ee806303a208b65a281a304060edc12a41d1954a08b20b2d11b10421b9c51a40178cfe0ccc09b8ca3016e074468786af0f9a085428b85c307e2145410f8101008601742d4822f035a269c00b8d710e5605940a741d1816e328c2fd867f221220343ee883d0b7a1b8436086490c7e2ce433a83510bba018c163878d168a074410085ae968b2cc40ff8cfa858f018c1ee81370d6214f411682c70dfe152c2c24b338c3616ec2cb891092bf29a450d8a7512be14ec57bc3031ca107b614481ed04b2421a3c6c0630f1a068c0e88203076e41da3c6c063163a2ccc0ff82551d161e347464aaba3ba0cba51dca9f194a28e603980229463199417d8a1f0a1e122430141d180c60ecc1de8f35034609547f690f103a20a22496cea7075e3aaa332cde10cc922c6458892c942b040c5a246a98c7e4aa2332c6a90dc60cc450f86a90cca0afc29e866d0c92180a4c5cc351cd5199650f86a90dc6199424589598a7a1622332c6a9143e14f48c586a91a12287c15d81170cca217c281895910f2186c93d49598dc612042818ac90a7a262c1958b3f14de30142fd85db00291ac671f8af70d6108b651c8959142a28ec51e8a310a7608b24c5c6e316be14f44c58d5f14de170c315800d075e1baa4c5c06f07f21b8c5af891b0c92343a332ca1f0d521b8c6848ac90cca122c48585b92439242e30e898a8ccb287c08b82ad0d5214f4371866514de17a43308c1d121519963548d090dc6287c68f8d0d0cca2aac9914d1f943e1aa42818d091a2348245a2cb450bf530768db8d6d06552b2697983308d53287c35482bf0cda2b24246881d0dc219241984ac98d5242f415f8ac926be19c43398a1f091e1b242dd887901323e12564ca1f057e19b428784891a2219245fd46b18d623902354c6a9159216e42f48a1f0a1e045c04c8c1d0752037409a8e20983b15741d88c1c9593287c37086a90a1e026431892d11a12357c564805706fd2b2635485fb1a12287c28780990c621b8408e810303c62d141988649103a120c0dc85db18251aa62f686e11a12287c35486b50be619846af932f074e04741bf80b7129e454c1fc83b1114a34fa354c5ed1a1217cc6af83a71a12287c24586a91592157445286a11a3e17cc6af86a1265e0fe40f1804f207234fe1c4864517f50e261c4909b1895347e24081b89593122c00a40999592026267dce8d04aa0ebc7454acf89e62b3a564d1071591050680881411e9d33466688e75077e4092668c3c1077639ba661c6e1266601fc85e80cb01920a8c6d0492da14224b474f4c35a0160edc80740a9995e02a241bceb9106e3b0a610d0cf16ad307645290ae97f70bec36e8330943f) (ReplayFast.packedGroup 6 0x1e419285bf237e001c43c837b043a3d942548a34843b1b0c35f858301ca4ab20c7c66b0cc2059403c83250cc21b043358007128e17ec13e8ec10bae127a077c00501de151c11240ef800a0bec0038005051203bc0028843002e063c0f5c0d71ec9063e15e82b9002e001408d82fb0a2203bc42182f5053e0a6c08c81150bf61fec411888710f20ec42ef821d1bfd03be00280ef05f6001a077c00505120bd400280ef05f6005c08d851122b61b8c2a08585094612ac8fa84a924d6210c2fd87fb0d5103be17d85fb000a046c9bd906705ea0c6c0c785d710f20af4077418f85f60bd4609400585f60bd400b822d064e0c94002866b0cc21b0c03c81650302063c0f58f5706ea161428841eb8cd21b0415e85ba831f01e48b680c310f228d48d08f57087e0e320c0d16d100200c485641659f5200c41fc410984da1c9a002c2bd0009035e2ad855906bd008e4ed89df12ee278490f898c800b063c1168325064e210c17d82f5002e0ae40b28d671696001431080d71036144483385e9053e07ac218835306ee105c608811f1aa619f408381090ac215f4011896d03362a6a011cf3d221220343dc847f150e066c4b14005845a0c9400b82fb10860c9c0c782b902ca16dc28884cb1e0e0bd46b38b4b04fe17a414f829b0c92191453782a31ece16ec293857b016a056c2c59331004600141378add17322e9c0c08c79169e31ac1a8c68f03d20da20c0c67f2212203440987b90e9206042e58b431b322d1a0c0c9ab221900162658073142e144c002910d14a5008e21d85bb2662165c33785110ad2132c0118b9906a20e1c3ce84b1084a060428983c319522d7465581e916190f0e33f9109101a204c3dc87510e82250c9c2820b0786247c5958fca8a27285c53f8a81143a2a0c309851286a320dc58e8179268e10ec0318837163a017c595835101ce1e7c0f78e4c8b6f063c00b82fb108608b419382b902ca3c1c17a81ea8ac3393c7568ecf1c6a3a1473280f502c2019a0f5c5e90c9210c42dd4165937e05920c7c22d05f619142fd80170d2e0c9c42182f5057207ac0c7911b25a214446b393411fb21584337883f0bce01341d092248afb3c9c1008ee884cb43241de90ba83d71c0c0f592751acd063e11682fb05460a7c05a82b90c9220742938645064a17ec00b884305ea12440c784cb091214442bd837b0ad215f443c8fd907f20bec1328ca300e6285c8868a3b151a25b45518aa08afb17447a34265906e018c2378b1d02f20d4402f82650106039c1fc86d1098e056c729851b1d99063e15c8697031e158433785e70a9212d414a45618d2e45ac9b4418f8572045c08e818e893f4aec264446f88de24b41d983bd217d120e0118afd150111be85c8ea5076e42d2208c1d90b2a221a1b4c3e121d108b615e822c86a310d42158ebe858f0ef41db907484df286c4af861914d108b600b826f045a0b1c06b8621236219ac33086691ace16ec1bb811f020e420403c827523650b1e116826f058e005c30d84f50dc63c1c2dd866f0cd2198c2cb8a6f128e15ec49a832f250e1322163c22d04de1b8c17a80170bd2186c21885bb1e0e186c2f48e831176343c1b4840105c2198473e422d84de0bec17a82c7045a446c95185fb10f2175c6318a34845b09bc1a882fb05ea005c1638d6710f20ae4265837b0dc6210c1978b4b250e28b42b082751fb20fd4116864d0d921614254855b00c61ac418c80cb2676104409e8b44845b377443c85fb06f6173c2eb888700c60134116837b10f21ac4208c8e312ad0d46163837b05f60bd400b85fb0d2e0d4433585c30a2e16fc9b48a7303fe177c28e435184de1b8c49d82fb04de0b1c6b382f522b634dc1a88cb904ea158443c84f300e610448f28e26882313a457d4351858e29cc13786030a4e0bec6b385611946285c728896d153e2a5c5148a831542025c1f08410858f09bc00b84f5116609bc00b82f505f624cc2fd426f84de0b1c8d88d670dc2188417d91b10a22210c17a80170bd210c42dd836706a20ddc01a864d020e1304760832e886319bc33185971afa21ac9b443518c3a4b1432642c78dc20d4402a82c7188d0de60188380858f09bc1a88055058d0d4617d83510a220bd4137861d0bf621e459e864c86a309bc08e82c7865e4a1c19782f525a21abc9898517237e16fc59f8a2d0f9a02bc07992ad07da158413e8ec10c7a06f49b881a90d4216f428e85ff0862244a137c6e104dd063e34b888d0d86063a137c2f5065e0d4417d82c70a22047408b801708ca0cbc15c884304dd0b1e19782f5058e359c5a582fb20ce3c1c943801706f235f4230c61b0b750de665c8a731efa04f475b42c7865e0bd41638351a37e4cea163c11d022e005c232832f0572210c17d826f967e208c0b2c5fb14de12340b241fda17a0c6200bcde1002d07467c88d3b1c8d02a69a58ee4802f074413785f30152005c0e8826f05f601542f6811b0a120dec1c080251122481c019834112362aa40fe41d18152005c16381d0865715142a3837a858f1b8417d86b50be61984149d2070513046c1bd41d1802e074408d8017000e02a43708f7706f618c48c641d18152005c2a28547000e0dea054c0a90dc2074400b826f05f617b408d8509004a224455485c7032247fc2be426f802e046c28640a98dc2074400b828902364dec65786310d96))) (q (ReplayFast.packedGroup 6 0x1d7c9dd4513a14618a47e1882e85432c1464841e783ce2b540f382a0897b063c4e144ab8c3a127e1b590d289070d74328932c8877416c45f4431828604fc71e4411935e06645cb43c38916318a054c0a91e4e08d471c439d873a2b0a04cc4cb103e02621cfc2670f3d054e2868152873b0bfc5cb4389999e18a466643698d161b549c58830864b4d345c5431386260ed41e08ec486273b4c1dc90f085430c044c241fda2b209320f6c1ed03fa332a14dca37197a14bc4f742978626263a132cb89060e2c7a10ec6170c2a2aca0fec35706b632920f6c35906b632220f5cce72121079e18182ff1385063e0cd8199186d054e7bb90908167099475640258cf23f0200bc4eb1c850016363816e8007330c00b8005000602cc0a988db0a820094448830d061637b407d80e10ab23d920a9c01701661a6c001800502360ab499490bd031e1afc0a98d7917f608fc2d48087053e19148f985f31abe2da4366851d05de246c315826700be12c44578105146a4b5a0c7c00303da00140598d09217a4ca40c786e1000602cc08a80170d360ab499490bd000a079c6bc8103180a129c17741e7802e02cc34d86e1000604541569329217a00140f18103180a17ec17784b722761914198418f8056078a059c003002e02cc00288db03d60092059c0030166046c0a985f3000a342400180b30cda001408d8153057e367c330866b1abe17b400b8bfb1b9e28b419241538a22063a059c0051a12000c0f680b30439039e34581e921d102ce059885f1abe000c00281e700ca06ec073811916d2253c14d80170dc207243228649065a44ac7ad83f9063206440fe88791af2132c0a9838910e6153c62141fd83fa35e48338f8483fb3d1c00a41e7857602ca0a9cc6518a631b48cb8c44821332fc1ab8c9881cf046c00140b390be000c002801702360afc7c781190ce6199c1578d530dc20a6c151810903fa054c1ce839f068e4b74196880502e20644219818921f6374c265912b0166039c5588e0313ce3ef40e68ba281cf323c07381e71e0a0a5c1508b110c523282150c2a116a62a646e18ae285432c5457c89bb15d90a5e14b8ca10c522f9a14bcdc506d1079e53981e7052e21cc575429786b20d6c57141e7975632840f381e9170d079e4398c2081cf079c0738b6b15322a1a0fec6e1086228b419641e7883621cc64c406d86b20d6c6404003800a3424001800503ce0a8400b4003800a342400281e70cda0afc330866b00061b8c00b8ac900da45b4574832d1f3e47fa0f3c0030dc6001419881e700061b8c0028017065a0c34193869b055a4ca485e91af0216284401482ef1ada16544a0849f0ab20a5a0f3c0030dc6001419880030dc60f0c0fe81e1002e001414f885f065a446c15d84111a4600140f0801700060a7c0f3811f00623c1c3f280dd07ea0e9461943c3853e000c0fe8017000a079c15d8f1a83fb005c0028003053e217c0f386e3065a446c14d84150ad20afc0fe9175145a19cc33381711022156c7cf810923ba0fcc0a987e700420c942f488790fca19141e180e7887601cc4398f6b214e39ac74e8e2b01ce017c5c881ee878729cc1b4ce4909050c9e27a8958800700140968002854319b415f86bf15922ba433682bf207216a435f8ac9054216e41f88ee702c21b0c36085c30082191431584230d9a102c42389df0c5e098c3cf42a18d7e19b415f8ac90d861984360866b1abe127c904891b07f242b4245842284df1b0c360807923422d82036c0790bfe2cfc987800c8007001400b80030dba1a4c378806d26520ab46b3810b142212f44e682ee80db000c13780051a12005c36e86f100da2fec00b86930be61b743788f1b0ce617b444f82a3064e10c4192916d054101b602a8b952339000e1378005002e01b485e93290786077437088c325a217ec34d836900050f0e00b806d265242f413780050d360ab4255849f14220f0c08544ab88ca045c0dc8c05122a078a24fc2ad1e3501b600286e100da0cc220bd321135d0c5e37b88b880db0c5c14f826f082e01b48a8849f00a6340c5ca841a893f0a7c18b841710be09bc30e8005057e19c40a985bb0bf50c5e002829f10be105c00b869700da09bc8a88317002e0e7c1d0829f10be0afc0a99224882f00143708417066112262dc85fa88630a7c3708f9f06bd105e002806d002e1b84288832d1e76348a18bc2bb1e360aec18b8c050cea041c1e1c5111af90e360e38d7080db01b41374369855a042c50889ec85130ecc7f6426f800a005c37082890d261bc42f6826f055a46bc508846d26cd0c9e5168dce864b0a7c370835f074a3e7a144c005002e087414f826f217a4ca4156869b051214445088f1b1afa042a001c2ad0a22000a144c69b055a11946f281b90e6109be10e826f0a920a22137c21d0dc2001419280dd04dd054e02a8152864b0874002829f05360a8c42f80e11022388424482898c922072137cd23065908b66688bf4843b1b84002833082cb03bc66882031d3a0eec74b40ef81de05941df83c120ed059674883bb1d1503be6038e92800b005c17a82fb108600140778165045a08720b9c17302ea08548ea8514845b001c45987a5209221e4254855b0ab228d41af91a101ca4a8a10ec0ef000a0bec0c7811b0a21063e08d90670c610596077800510860bec17a80170236063c335866102ca) (q (ReplayFast.packedGroup 6 0x3ac04e421f809a087a2e4c0df2349068e0d188e31cbd15d633786691df113662a08dd0887716fc28b85ff0a3a18ac0448173084e15d2159c2b326fd106e279886e871b2f4c4168bbc845f03f4129421b864a22541c58b2882f7099c4a640b78d3e3d1405b410d8d3619d426282d900f102de34f810d055a02dc6c2867126123a842fa80031085043605b88470bd21a7c11791b10bea31440088fd9023e043410d80b718a208bc8d888470022047c083810d1ace48cc31185e91c0a17d46f08fd90d3e05ec98486690cc6446c1798511060a09d46c783ed074e09fc1d888770df105ee971880d0f720434008869f06a6104c1c68d491e7a363c23f817a85633fd481b8ed504024a72117c0b7108e17a43118c51002207f46b7841b1ace166411785f5091a12142458de121de235421d91070d3637946b182b088773784245848d0c6234043258cb92539106e10f9232871b1b7c88d82b1a1560abe48d864c843f07f499d80cb0441086e2658d8f1eed02de05b869f1e8902de2f485f5016d05ee35388130e9219fc5e18bb917363dc45e040b7816e42f44cc82af0436496c92e861302f6394210dc69f043e11842cb86630cde0abc05b82b1043626d42888d8f023e0134856841a84371a7c10f82b108c2165c15780b7217a14341d38de111660ec44cc821b1ca20e343098411958a25d40cf8ada871b27445ff8377833e31c2158c0b7217a0abc4cc86a7101a1ee433f85c9071a2b748e5835712562b9c3098c94816b02d43af8766843f087c05b82af0d3e3c1c1b38377023e04346c782b10a210e363a091cb105a2b9c3088b08843f02dc85e89990d3e0a441a982af0a1a3ddc3188f071ace087c88d86a71016444c40687b90aba3cf4728847f196e317c82e85fd08050ac636f853f06ee186c33e8727083d0abe05b90bd133246c415789a31ca10abe8d88152838f14f42e34023804602dc00881c7055e0ac4971880d0fba0e348c28411156613ac849441186061bcc1ae899e871b1ae4971880d0fba000c2328fd713563b8c765897106a636040cd8aba856319fc65189a325d10abe33f8f5f18fe328c97441c7942e071c00186b70a4e38344b48f3906a63f5c41c8f14838f19fc97192e9101a0ac478e86151439054e7d587ff0e45008e0e381530046105c3cd8cfd20461c5c3b189af178a37245e84023838e008c1578673071a000c86889af03362f8a1c6c1c70821054e0e3838d108e0c4417e80950bea054a1c6c0230ce23a8423042b1944a186453e42799b563f3a0e3c0b70022071c1358ca304f20ac45578e0d20b6073427142b18cfe4ba426c918484f33d7c5c08cb12219071e0e3826b0021071e01180b70022000c33982af21a20ac409b81f9057209e40e393b11ebe285c4d5905b03d207347a78129156d071e33f81c684f3087441141c788764ba205bc8470021008e0e38023003a041c91c8847016e09e2011c38d2472211c3ad867f0045136650b89ab1072416c1ae8b20871b045c0e340238d46203465192e9230a3d7c50b85a500450dc69188f8084f32cb44d78be917a22b0c5db8a530252073404b8eda838f071c91c826b8bde000a0e3c26b0cca071c39a8be309b22f420e3cca30876071c33f879f2212202c3e0838d0f1909ae332869d04d6211c2ae8311002242a404a8ced1bee1caa135c11d24721c7c00183710b761b04362867504f20be46ff826b155519968f2869d126624ec6b3811f1fb207e4023866507f2378a49dd2391252000a499c847247124b60a387f690b7022c65c885a923f022c919485b9de2216a21dca7b21da10ec0e689a68df31be44c38bf7233e2fca48acbb707c22f6a489c02b005a167a3f3c7e71a25238e0d18e7103fe3a32303c6071e95236e6068c3f07c230ba3fbc1b90fed230e0278d26912f187c44b48bf9dc643623cfc79f2212202c3e08a47149521967ed80028d0b28ac5268685148a292c4328a429177467c67748b983d22f5a435c1ff059d212e4258a030a5a2782425c53b0a5e325a011c02306062aca2a6c1cd00490e361c681cd0a99211e2fa800290870bf44f1483f83f23b248e342d38b1e3f0c169482397ba066c4d4481d89e2207231bc35d0c6d207e15f81d71221207626f89f290372cec5bd819f132d071e5618be914a607340e347e789e2137c57f479f89e2137c547454d9576066c4be896f0a9a25ea3c6cf5f21da443213cced903f609e41974539932214bc29c8a848ecf1f943264741a3961864309882d19291cd62788f1e8e63137c66f41c7994610ec0e38be917c62fbc39887db1e951cc65ed87c1165a15345e841c799462dbc0e38b6c88771d9c21d90ec858f0474446425584aa0b1c58c46659fb2359c332472b8e561c0e3818b968e57331437687bb178a2f4468b8be28e4f45542c2469785ce1a5c03d471d996a33341c58c5a8e1719e43854703860226ba37bc2b906f91af601a883f020e130a340c5c90d022aba2e4c6771ae244246438e45101a203c2e4403b80764b7a34bc7df05d519f605780fb0a9119962cf8f928ca306447dc462f8c2e25da2eec117023a00d40a3903c8b9f1cd438945b7834a16da2e5c6530049138e2e585390a5e2bc2091c123083113466d884d109c62f222e5c9790a5625f22dbc19912fd158630a86bc897b4a7c5c7418f831e12f40d28a0a8a93) (ReplayFast.packedGroup 6 0x4a740e68a048153378488d91e5000602a40b585790ace0a5249dcab10db2000c99791e512b215744528de1015219240b58fb9112a10c486640a9927602a2125c1bd1db2092a4a6c6db22390de600e83789213242453049478a3208bc03f494387621aac99c4941800617cc17e493b828604fc71b8e39046a388a499c3b51d2121fe0cc89c8886b402c21a9012862f0244047887f062e25520dfd14705ce46d417540eb8d360ab42328de5023a06fc07541d980a607640758690922f300462688fd93a62b84471c287125d21be0ee88188cc70ab434a856f022e245c40c45758cc615d2422c505233120de41b8ed081d719bc334859701d51c9e2a7872681d71a6c20e80eb006920de41b83b7077a43523eac54f0faa24aa421c1b9038920e634d88e28efb05ac2bc85668383186c8a781c103ed147e2c9851e8e73461c49546d18da211ba187c77d0a2d0c2e0da8838858f045c16342e98d32211212fc6e10bde3072052c7391a120ba400182ad0d360bac18582ef025e1b8485e922b2652078c4a78d5f037646b4052830f07f2097c48d833084bf0ab41788ff7096e0f6a052c0030dc20eb41fe85470c3a029436580e10b521f3428e862b084a017c12f810502e603fa39cc2ad0d360bbc17586e1217a48ac0019329142213dc23287e10e72342439f91e5006621ba36ec6950dba1b6c79f46dd855a034c06786950dba1bc423285630d7e1b1c33a88cf21be45a236ec02b0dba1a54421456f855a23f42b781d710311b7615686950dba000c6dd85f10add1f6e7c687da921329641ad8a5491fb0ab448488fc922f3de48db8d6105da036c09a4909855a206408c811502063de247ecd670adf23f42b78905920a3de247ec2ed05d64c5402c430d899a01fa174c30d02620ba20d8c4a70361238e15a891687c70f8c1fc48d5961e066c4c248bf861a0cb2455cd9d08f918de33c85370c6d228e7f38fe9076e2cc237cc5a1190a0d7437c41c5838a07f2437d0ad1a3914a629a852909ae27c2422d059020e3de2127c08f0116093a421c2ad0052033c73d8d68907343cc6b6864c86df02ac1b789d68f831a6c15682bf03ae3f6450888450f5746dc17747a59cf6174c97c473989ee119415682bf00a6244481f87ab073245948a383da8adb04542b6472384ea4c4417544f181b6037431e4309811e4dda108c64b24e5069e008802380061a7c21e815f0dc213c42a08865248e19fc7b290572212203440587dd0f721f040d3802303923d2c10841a7800615a41d6831b07fa187488d83090a3218ac0828173034e1ce422c44f1887a046c275843d02361a7c2d0843d09e2008c0e486e1000619fc97192191016444c3d2829f0c3e1c8c30a8d7b0b963272391c5a10d3e10f427886e10006008c0e4867f24321e9414f861f25c6202c889880d0fba346439147a5a5c620343ee867f243216846518d190bde2faa278c0030a8e089444f87a50c3a0ff41d680bd023218c431584f10a160f4c2f184910b860cd42149031249204143d88452842320e41088b5b1916128464a483996ca32cc2508cba90470af4710476987a61132278d16d0ed24aba275c4f109d62ef22a6c6170a9910f621e80108f3f0bf440f475b8a7e14042c4443d887a1e7c3ad80028fff24a4271475ba5c6204c3a4875b22fe0c0c50b93b114be17bc55f479f8cfe26b44b8908d12b51d6e971880d0cfe1d6c2978f1d1ca21e363078ac08eb72ae45ec908d14911d064b38535227d1cc639885290a5e25fa398cb030a6a25f2393c55113e11c8e2f78cf10b9633da304c023016e182495e86bb8e4602dc304802318fe1aea391c7230c1202dc30892668e47182401180b71e3230e430886bb9cc23942304c0230e6244043988741023a182435d802313323494888880d23c6442c30f81fd041e19041f0931a8c131cc43a0811d0d761ae401189991a4a444440691e32216163c30f81fd041e18241f08b8c8d771cc401186bb0e821194180910b0cfe353c39384088d771aec3ad874100461c8c398811d08ca1a6c4cc8b8f221613c4353880d0fba22841a98f390d921b0c0fe8767838a087e10f82848eb71cc40118741118e0d4c932910a8e831cc401180d91a351aee39880230d7621dc5c7910b09e20d6448446bb8e461a6c40c80b70d7613d49be46bb8e621aec35c802301aa44e47f88d1a88fb0d7423e47318e821cc40118e51133e066445147418c1e1cc401190f7181508ee0e6823a8e63268c455472b812e372a393c35306b236044ce47238046004237cc35918ad119e0188e1a85671674159406988ce01a20c9d16d00f2110475486bf0d8606440c945d98d32176234ec0f525ad1a162ce89c68ccb1a1c87444638b26118c28f465589e21cc2011c43d0045172e82a91a689b317bc506443d9eb2189c47e85c086bf172c97442118a6e0d7432a8210804742f400185ef0045062e1ae85ae8047062c34f885f0236008a151ce57071d062e0c582a3016e1a12151d2e3101a1f740c580b70d3e0a8c95c88bf19810a8e971880d05460d7c3ee8bc11dc62ad21afd2e3101a424c3ee8bb31dc62aca151c0b725c6204c3a48be5164e297c5f3418b90be19942a085c70a963b1c182915b054613640c5835f087a01e4324926a8ccb217c34f8022821309740f7406d80da04222fec52d18f903ae0979366813b))))) (q (q (q (ReplayFast.packedGroup 6 0x90210bd2c520110276041900f202610ac0aa80cb042e124418c880700b6000473580fd1ffe0f44806809d044608d41148fb50eb23fe21e8c05b1cd60f44373431982aa403c07180cd0f5a11442058405201240342c086e720220f2c1404217a02605e4041900f08560554071821704831e0c3d6824108a1085e0aa805b1cd60f44480890709620a520aad00f019a36941d6815520220f041dd83b51cd6402480580fd01f20cfc9628fff1de60e8c80a857704ba085c809831902f21e7422484b700ba3d3a10bd00f02aa40441da900b077640241d68217065304fc7a74319a01e055480883bb20120f04735804b076a402c19f80c5083a15dc07e829506320ca425e90068893403c215808301c607bc120c3fd080a0fcc80641558c020eb480780cd08924b1497285d7096212a41208d031e9e404c07e80f90b621bec02e8fff1de611ac383880704ae05547fc44498c020eb406690150d1a404c22a90090b0212c47a7805d0306112495343198192032c062841d06311126807842d01c603f407c8fff1de60974041931d089111563469013201e10b407183bd1cd603f407c8fff1de6102c235857308a91a36807842d0c020eb407180cd01923d548fd84a9201240341d183bd01120ffc0188e6b01fa03e46fc8fff1de63d3c235825d00ba05d498e4601875a403c4c5900b075e0a448044449809611ac1fe8405201a0d04224446b81d24a947da4427a58a402a0acc15f02c205647cc43f180b23d3a1b3d2a7095a03c2140c1431cd5098e0a19010848339ac807898b077a2024804421188024a9a0bfd0b31dc505ee108890c82970c4442d80c2820b19b433082f726ca06fc09640e5899e1a3205fc0791a3a4734096408f8d86188c05f808f0b72090c211408f817e4c4423586af0f9a19b433486610cd60ff4311822312aa0db41b385331dce145c28e805f011e094c1f8891b007e4dc4457862b0d9a05fc0bd408fa622147402f808f07fa4bbc053824100f217fc31585bf084e03dc12c90550d9a24d407285e30d420ce469e817f029502fe3348ddb08d6188c11181dd04a234b41f692ef050201e448d85a90bfe145c0828173060a35fc32281ad017e37ec28a860104c6017476e446b8be611aa4accf9b2359255e2fb8002908b0bd468441b785ea42f40db823f04ea0ca22b7c2f70d2a000c4ab85f1108a15ba4abd359000525562dd86c10ce9165e1d685bb0762165c49a494f8cee17d49718add25cd25362dc837a8f0332f464b835718d5101e19b84071a7a1e0404d494194e22dca323c0e50116191a474c021127623a44a08021006200cc8b686f5146925064a1807891d31fb4010893b006623a443c85ed03f2250428e494380060c424a0cb1b148207a45d2493b808a01ec06691bf04dd23a62f98ba88fdb000c008476b80062cba167c68b059e49fc8c8474b83ba02da3a1c2f70151121e64d91e907820ed472f43d98c22412a147d089200e422c74a905f007a09641d98203051d0a4e00182fc851b31e43148c7a82731fb449d85191bc20f641e88139057a23a209ccde107a20f643f6894d12820b0428c829304b207fc24387430e964a44384931f0ed604e47958f251e523c8c77084291bea12449d5413981e608d409c819905190a4e1e883d90fda25344a0893b0a32253c4a1895512ae102c1494957a03a432416e813f1ee5255685d9017027e0b747b6429381e603a438682930e520f9485d494392863b824a7d01921820b7409f8f6e85274bf4149494d8fda4bec8b785191e1241ac8398de120e220941e8906c928f1b14995494385ba3bd24a0c93b10b60bf497d90b0927745bc28c8de107a21fb48488f13211e4224412908a91d33f8c7ef8eeb1fba20947f24897a2ca130242dc5f91bc1214625881368ecf0bfc87246398c86460a2edc6390bcd0f7e82183de8afb33cc5bc81e9152d15961d285db0f3a12d49a244d789ae3eda284c60f0cf2411c7e3871106a607243aa8148886314b44cd440d8cf641ba11ec6790c321f743b087150de6103411e42b1862201e2149c3af26a907d62fc80a980060bf42f6800301523784188807907ba030c10d86ea8153000c17e86b30152000c14982bd0236033c068801b237200ac0fc80d3011e225c456885b03ea32ba149c00305fa1acc00182fd0be6000c17e80a9003646e46c982b1116d02a615e8de100060bf43598003052602a417e894105630ae408e8943265e4d82149c9410562000c17e920706f6378405486b305250f0e69482948563000c17e86b300060bf4054894118c63784149c2b91285092e30f894681530a4c00182fd0db202a46808941222e37841589207065623bc0b68caf0a121574452824b10a2253a158c2930152359c0fc8de1222e000c17e89410d660f0c657855d114a0ac21e1cd6703f2318c6f08003129a253c44a8311086215f475642938152000c17e86d91a0215143f5861f023a07f447486ab0ecd02a6054894100060bf414980a90572250400182fd0786318c246932f0fa61aac2ee40a980060bf435980a90236378400182fd240e250488b8ab1129e24ec6578565000606f476c9393112a41322b2c003197205ac2bc8565114a21424a7ca6b145e29b4539812909a63df249dc0a903eb150400181f505f902a600182fd1562445c4a0893b015232bc2ae88a51fea) (q (ReplayFast.packedGroup 6 0xa01dc58d0a9900e629f85410c11004e2728264801f11142194009a2be158a000c001001202f4735400980d6050c9539011020e0d9c809800f001212c44288135021e0ba406e8f990f9e0574804900d0a361e5c8074009801e01ac0a1901106ce404c953900b086a00ec00980091422122c80488d3007a06348038f99010a05e408380ed00b60afc01c92f3102208fc779822304c205849ce4039866a02140bc80ed00b63ffc12d924d24920e3c2488137058202ea004c18d01b610d48098179020e03b402d815f057e046c01c8009026e142c34a82ea8073057c8038f99010a15a42a0889102de4bd47ff83210fa1002603590071f3210d402d8da50922129c25992cf0011004e01d806b028640441b38435001e404c0bc92a7020e03b402d8da5042204d434d8491094e3fdc01c8ef30116013438f808b2016369415f81b923261cfc123876d1ff23ffc80488d300264e9201ccda5020e04d47fb84a70d363e6480980ed0072058401f80931f320afc08c811b008205bc01680910a8e403420385b507064022020cda5037221543b6834f2012101c806403f80d62844809848b118e13dc4698272807701ac0a1901106ce10d400792a701da061c0ab8ef30076057c1e7403b821e129c113810700d600e4248869b011a402c6d282bf0372014c6d6876d0e7e40244698223058a0532007c2ad001d004e924814c801f003c779806b254e03b410887a3044e036c7cc8161200e0aec7da806700ee3fe2007c6710cce01ac0a1901106ce404c0bc92a7020e03b402d80011b4a0134007818d030e3e64156911710a2004c05882bb02161ab424584f7119e234c43c4013886a402c2488085200e01340458da502be05b400481c3006a0ccc4c5838f2492493412d82691ffe06cc80a4009a0163fe43d392c9002649244c5838e8003032400480011de603e4007c2ad0421000601d9013201e15cc215815501c6020c00784510f5e1eb43d987090e420104424809b000200fc01c88071f6a39ac9098fff0506027a020c0c902b100ee369804b0076402c25484bb0652404201dc03b201203e47798041201e102c248920b0f2a1c2409d404b807640248078e6b0096402c95384ad2022209403a8ef2809712a425d81408077403c01d842d0852109c80a403b807640446f98366807700ec14084cb0012199c33980c50096029c262833f083a46fa053c0090cce19cc17181110976200201dd007007639ac02580a71be64042053c03b1cd603f47ff825b00ea3bcc04184910012055480780c9018a04fc7a784bb0802402c20e806106660a8a03ac0f91cd600ee0748262801f003c80783fd014d00260048e6b0076098a004c0c901f23bcc0ac80f91de6403c0049009081600ec808857702aa038c3f8870d0e521162004c0092016003c0668da5067e0f2c2b2400981f23bcc01d9011001e403c03a90090452403c214803b2022055406483e50f621ebc9248709027600241c78491092e0fc209dc0f9042e3bca03ac0f91de6055480780e3081601041f287b10f5e49243c88709210a006404d8f4f08e2057c690403b801e00ec805813b1de601d40c19009201e102c07e8fff02aa08d480a90990f5e1c24235423580c2403c214840b046a401c0aa80e31d821b4c2b4849108a244dc905423581fa3ffc0418155201e038c12d817701fd060e6f98075827600ec8058075001d029e202900d081645dc80440759de639ac807842902aa038c03a80e90f62060c80480a708a208a61fe840522ee403210bc0e30192056404d41838852102c229413b801e03e41b340e9895a3d4201dc00f019a369401d40a78ad2157a01dc4a9079a2d54694400f8076003a04ec3cd095e129439d403ba01e15cc809400fa0260274805800f1de6020c030900f02aa1a7401d900f085605540538e6b01fa3ffc12b8ff904521ec43d792491b521c24074900d0672101483e8d3d093a3e648ea8f4e81d3403c09d80e927123ed209dc3fd08164ea41a09008814f403c215815501c6033403a87b108a20ff4202840b201a1cbc804407580d6055480780c9018a36949248143254e0844808810700b2124434d84a720620ccc42a8818807740540308155201e00ec3c987b10c6a05540649249072a1d1c24883f08077020c80781550d39003e04e900b2026003c809900d011203ec7ff8061201e055401d8ff904ae1a7201dc0fb01f2403c03a803b048640e201dce6b1c1200ec7da400f801e01d6382872900e9003e807842b02aa038c007845680eb0554807842b0305003e07c8061201e10ac0aa80e30f621eb49248075100e04ec00792a71f320e3c248810e80eb03ec7ff80cd04ba095c80a8ff900ea0fd40198f4c80eb03ec7ff82571ff2097480a80f91cd6403c0538413123240247048074813b404c04e821722da403210bd00f0856032411a87b10f5e4a2c3c88da90e12085c7ff80fd1cd6050c95390110962016210bd00f04b6097412b9007202a0904779821707ce1fc428d815f22ea3e62120c0f91cd640540aa900f258a402401e83ff00ea0cdc1f48361040a181a11ac155201e038c22884051de603ec9638ffe813b403c809842b013a3bcc07c82291cd6016c807842b01c61eb409d8143254e3e646ba901084530554807818381c6115a04ed00f202610ac0aa80e3010602747a7805d0306) (ReplayFast.packedGroup 6 0x2cb2053c6a10449024e2c7870a81030ff435d4067a2861464091404f809e17d405d8093016e02d40539051016607740338c6102a64432033c0b5012602dc05d8067108e0784008838701020392059c00303ba260a053c0a7016a013c04980b7017617a42fa800303ba266405986b70d0102ce2fa80bb012602dc05a8003002207840338387010202cc072cf8b023d02ce02780930bea000c05b81dd016a029c4cc894f016619dc033867f0d4e03944068d71071649843098ae4814f020405340e5812617a402792e90c222eca05ac5f31e8902ce04980bb0bd217cc0278f45016627544f580e513c902ce2f98f45009e024c2f485f5010202cc3b1881525c502ce05980b506ae272c4e780e587c2135205ac9d909ce2712059c0b31349024e05d85e90be617d4040804f17da3d140498a1313c2274c4f78a03016a0d5c1ec87f50f7602ca049c5f3009e17d42f480bb17da03940498bef0c22039c65e8a8d06a22d9a073c611245e03a43c0835707c229d40738b4e81d3184407480eb0afa2de433280e10006236a074c0eb152d024e07280bb009e17cc91785e917da17d40498a8d14ea2a5c550835701d5024e07285f30bd2019c05d80930bea013c00180e881d70f845ba865707b103a60748199187d03a65f680e911b630046178c1907b21fd43dd84e9125503a61808bed055a03a465e8c5b0e3a0f84218869b00fa0f8c0398d2a81d318442068755122a0f62072c5f30bea013c0018199181903863148a5f218e3d8a059c82d014f132c14a4067817617a42fa8081009e186c36f8067014e37646b38fd900060e942bc81dd043d029e053861b2775029e2fa80bb01021b7c97289350b0a0a546ec84af00420d2c361810a80cf020414a85f50be602ec049850d00ce029c34d82931c1d029e05d85f30bea14340338081099211b43378397009e024c2f1861b0dbe37641be811f03c216ea033c0bb0be617d4040804f0c361b7c03380e11bb23c1c15d8bc680cf02ec2f985f50a1a12cc26580930bc60204027861b0dbe3fdc1f185b30b3216d405b81071bb2047c001804d0e06087c52990a9014e02cc51c806681c30b5414940bb8102071a05aca1314060f844f040b3992e20ac64440a79096274c50189e1239e27ba049c5f50c361b7c2f492830619020602791e70dbe02d4040819100f2024c2bd8f42812702042f484f10c361b7c32685f301023d1405a8191216e17a427880a70bea34a407480e5009e152c36f810f17da162405d80930a7a3e94070838b10fe43d2040c0a70bd217d469485f301d203942a5804f0c361b7c36993ad0166043c5f6809301d614f42bd8fa501c20e2c87890f501f20eec04090d681d7029c9d680b51eb2159c06f86df009e479c18a80791e8503865f68c7b189a147c63540bb987e30bc6128463181902d642380a70c361b7c3be85e9016613c432640b3a75a1932053c847014e03a4070804f01ca17cc2f48f45021e212c36f8327009e17cc8548f4503ce2fb42a58bc50d0e4712053c61b0bd217d42a4807f0dbe186c326804f23ce17a42ac863d04f642ac2f985f5016602dc52980a7016a15ec31c40b58bea186c65c85970f7e068c2438a7107720ed424a40b38ab2013c07480e10bd21b7c30d864d0be63d1405a85f50ab616d42dc81c90c7a09ec8f390ab086603f400880950176294c2378935095212e405982b702c903862ac855b0c360d9407085e90a9103862f985590ab60d947a2804f0c361b7c0708daf04ee1932074cd850bea000c30d86df115a17a4074864c81cb0394313861b0dbe19342fa80031cb1039602786df01da0444072813701ea17a430d877104da03ac0e040f581da013c09b85590ab60d940878111108e17cc2fa800701ca186c2f48bed23ce15a407a84a909760b844048d7d09720aec2dd40f58c4e00042e2909f213a43ac46d808901ea1f9478b84051956248c4f0862d032a07ba09bc6df0bd217d469480e501da043c08885f317da013c2a5828d01260e2c537853d0af60e2426790a081cb03b40878111108e17cc36f861b0bd22fb42fa854b009e2274146884b026e1a1c04980e50af629ba072cbed051a0e2c2c4853d071203942678e8f0f861e0409dc7b9125504de36f83270ab2156c30d889d0dbe17a42fa804f026e4a0c17e82ad0d3604ec2568fb905e504ee34d92851fb20e941d8413784da0702088c5f5009e479c30d86df00f206440018fb8821f17d402791e7016e043c46186cf017d043e05b81dd016e000c2bc801102d616d407ec6910acd03b636f86270c361932049c0ed19c9013e2f98f45209214fc30d86df009e17a43658d070cd619a4336808f12aa3d5c049404f8a7e186c36f86cb011e013a07dc6871c2503e618990f481db164c3438c8d104e184431487f281d30344069863c817702ec53a40e38a76186437640bb989a2b844e98c01012e0a1c6a188fc814f02dc5d4409f86ea0dac2fd404f8c3a16e42f49217009e19f204dd0a3218e2332049c61d083e224c03bc0fb099901d6903917d06f501ae0f4800080cf0664600405ba5a6171482287988097200c25f40419032076c082869503ae21bc15686d90bda335c8cd86630082362c3e0816d0e4622f2020c81903ae21bc15686451ada0bac1778839036206348d484b11fc2244c2238364807f20fc000403d8bf2))) (q (ReplayFast.packedGroup 6 0x57404f82fd08f620fc40f8399030e0c4414780670129061e3d4831d112d057679c814d00961b1c66c414d853e003c79c86c70096027c17e921303ae1f849c38e1d09ee0f6c1f9839910e624440088924813f0af46dd404b8bf2003c79c86c9009623e417e807789ee04740a682be80970a7c79c86c9270e1f84363800f1fae094c03b933a801f119415681df001e027c3f084f700120d8c02583f900f2061c34d91b7246e015c34d815c830f015c34d86e502bb04bc13682d9037d012e00782ad03be027c004869b08ca06e427b892d0dca04bc3b680c500ae0d8c8af8d2f0a9604c46f281870ac614f415e87a90d3617542e982eb060a39ec30182491d8e0c5a004c4f70d3611944638f390d86014c0dc80090fee0e6402591650f520f6a004c4f708ca1b946978d33025e04c4004412b8dc24e3204fc1df013e061c2fd410182ba04b204fc10108ca0ab404f8d330d36003c08b861f10aa0af4067824f00064c2c1754101813e0ab42e98de4813f003c9998c3c801f046c00790bd09ee1f841568465013e123c8c48363103204ac6f2810104c6167448f412b8d361b0410f81fd21de086403c80b905b20f1a080c7e103be0ab434d84651bca187c133409f801e1f8434d84650d921b0c0e2400f8c3e0474156800f1bca027c47c81df030e24442ce85fa813f0ab40078de503be061c2cd85fa801f027c1178273118e0b0423284910d86145c2e18515091e010c02e800f00660ccc14292790f9a085409581010e361ba40d581ad0a3a4c442d4400f825a1afc232827704f6455403c82d7001e0aba13dc12d0d3611942648df122da01e495682d7123616fa13bc515025a1a6c16084910b7a09dc264916d00f20b5c95b851d123608540d585bf04b207c213bc6690d3612a48aa807905ae3b042f3427391f2077c156869b08ca122c26292b1067e1104170837f04c61afc7d988a71d51098e232801d05bd027e47c81df030e0ab434d8465025e098c2458055045e09b40a382df013e0dfa136c26d068242b20e2c1c5043d09b609691e100f1098e08d826284d3228c59883bd0511098e08e88c7025e23e40ef8187055a1a6c1178003103217ec16e91e1107a223428e80790a2e4a748b681ff0bce19142df41df855a077c6f2862303ba23e46c341df8cd21b0c0ef87cb1cb617a436187cb0cd2077c248826300f20b5c16c82c1237217fc28a851d1236022495b85bf042a05cc0798259020248d495684250865098e047862303ba319a03dc12d236a01ea0c3c263055a13e423291890d36041417b93650dba061a131c48d04c5099e2cf87f7038b007c0e2426389f245a4363919a845f0114117807a803b0074097869b04c60f24862426387a60072130ca6704bf25b40cf8a9a83271bfc0c7401d8062007408b8a26803b00748dc846d025e0ad4018869b0326213c41c812d26d64b6a0c9c01d08da04bc15a8031005200bc34d825f218a1af423381931a61097e17b804f1a91095e7fb89368497008c95c41bd837a3b641264165a65a19640b242478b72351a121c5190f52094a120cde10c61055e28e80471275019e21e92b4802f005c34f912102ae09040338cdb02361d2c40e87e70c262bda033c06722410906120912082af44840ab82418caa019e279892900cd055e39a912124ca132c49488b300ce0d6420d406789be2e7200bc24124c614b400b824302ae149c265869f19623ddc310836d0bd6019a121d259048611d493242438486137c2fe8cac8487055c26588b28483137c0ab84f312522e720abc24102ae14a427f84db272e3d8467586290485055e2b5824119d613fc33f84db0d462294409880b0e92444c0ab82438bde2622120c11b129108fe7bf813d1d75016e133805a846b126c74e422983ba0afa113c2f70bf213e405442178b6e306c4b942118d260ae40a39341265e44920b3c2ff0c2e1d840b3829c83df07343c287870fba1d3c1a686f283c314f481f903c83b3185429b85a4838f075c129417f82fe37320e1d1d91aa1010617b80408383046c4b041b385ee198a0cac2bf03b21654348418788ca06e42ee41838c421f620b6c68309ad059629b847c82c3451c3af85ef23710576024869682b3079451041578d0e124a0aac91b0875054e1eb8532829b0ab423441418cd6217209bc5370905026604c9066825313a4551411180ae2e52087c4e5265a0d7432740fd8622378406140f98be62e8a07ac60f1189023e35f808e81db33e45bf40eba666092a074cee31a2a297a072c36b0fc214043ad8947086e437206cc0450522108a05dc0bb171e03a45f180d917ba008c85e92e31016444c17a867f01ca2324370825f014a2f241968305260e1b5a071c30301c501ae41f806a817702ec5ee80d98bea039205dca4b01d22f8c971880d0f7202ec0e68abb0812046c5de894909d60364075847e817703a45f192e301762032075c353089a2eba074c5f901cb03a40728003171e001c20440e98be603965ee80eb01d20392075cba100062e3c5f184f30d4e203407584f30f722f745de835b071903a60018b8f01d203ae08d840881d30bdc5d08a4b17ba2ef41ad807301ce378474b40e785ee1a541568291025a4d02072c1a717c603942fc8ba081cb292c1d68b25034e2f8c0018b8f01ca17b45ef40e581c22f8205dc7dd1e962f82059cbd10252) (q (ReplayFast.packedGroup 6 0xaf401b80ef19720964079813d03520faa01bd067000639ec1828d39261200dc6b3844d027a3b3c75b8ed50ae601b201bc05f006a019401b804d253a063c0c981590102170421c8e35073e393a0cac04501a60b646f482ad032a068c6b284c28347068c0ca41a99d9e10b476b41a3896a0a5402282f708ca419c15e8de10cde034c16b80031cf611842fd930b105232e4159806525390656069800307560e8a069cde9055a034c37383a3074e01e406e85df0ba22182069cde9055a034c25884a505e6068c1d08fb30329068e68183a500f2037c96d40d3808a0bdc001818701a60e842fd8467000e013c19e80b7031d061e1d28fb3030d065615684b11e8e17849134187855a458425b85df244d05a6443859503c502162de838705821bac0e18fb3001a147416c85bf0a2a0964042821503e24ab40d481af0c7616a2042c77b255901166f48169008a01fc06683a50746061c0429333264902161568937010a0baa0c3c0cd236a09ba0b4cde9055a04b40b48187055a17ec1d383a501a606520c3cde9055a1b642f6919b074e12c4252936682d345842e885df21fe465482c818d096e04d20aecec9037905466bd8d1902a20d6464941518b5a34646784089819603341f7408785f617b401f4085896e1792041c4fb20fd01d617f803a80cf01d4033815111b101d603a808312a2013c4a5819f016a214a041c0671e82020c46885e91195020e04480870c1501d603a884700ce020c01188ca81070214041808705ea06dc77e92791f3901d603a804f11e6019c47a8151a5c61c04387407591e2019c042808925c620343e481aa80cf068c0d6807500ce066c478406782d201d40d1886300ce22140d6804f02ba17b447988d102a21d94771415d80ea068c033888502d2185c0dc4075833206b2033c1bb00ce06b40d1819911e1019e0b486db035a02140448087030e1fe43b781df009e23042978587152a14842a580670602148c6da861120922472033c1690db601d40ae81a311ce019c475418782d21b6c0e2818703bf021404489450a5e161c54a85211262240c49f41878112021c0c341c582d20224043876f009e07140c3c60b030d071603a815d034623d44a28951060214bc33c87170c2a446c49040678a7a019a0ddc19b035906e62f988f2836319e42b041ad80ea21020b4c1a311ee01d40cc885680eb237c0d1807502d106ae43d88ec830f17b446841698176069445a40758a8201d466b80890106021c3e681691a82061c6a641698f9a407c056816904ea088403c80df1b2905a63e691d50112021c6ad8dc10f1e4e7c6e340758db6022404380750f9a4afc6e0939f1bb101d60d181ab02d2046c2a0807482d3046c5bb860d0356378492081ad02d206c40e281bb0c9206e20e2c85910d221b443182ff0a6e13a41c241bb837601cc0418b1c83770224041808707e63c0c71886ef04063bda0dcc08901063c2c7878e2907660fcc78641b18106021c4728889148223fc47d82ff050e08e420641ad8a8205bc2a081ab16ee1b6c2c484fd0e86021404381ad048a3e720d6c08501123e8a0d5c6db0a0e49520d1c03d11bd061e7d3895882bb1abc3e641518106021c181823a805300a4018881f266905367dc830b05d504ce33186d923361a542fc8de1025a4cfc156881900a6054433785750e7e04cc508854719ad04ce34a86d9233617e46f0812d103205442c5933f099605340994151855a095c0d887aa829b1b648cd85f91bc24cfc073857509620052099c5f918ea315c9d08c488013053408d815d02a2008c971880d0fba053409986170446168433b86090392416c2d7835300060bd41569209030e00241744187935627748208a0682bb054401182c10cfe05340998617044616840ae90bd00060bd499482ad039248240f183ad0fc2416c89182e9000206a440e89f5140e19642c891630aa2016c165415182a2057608d814c82a3185c33f822313324914974414d829a008c11185a1217a0bd40e49209055a05444a486170cfe4b8c891905b101a19643dc84d108f20ba45e041519292185c11185a1034e1a6c0a690bd00064ca46ac81c92412078c18281bb20b613ac3539003101a19643dc847917820e6c88c414d829a0bfc4c0814d05fe28fc0a8814d0d4e20343ee82231dc617bc5c941519292185c34f815110fa13820a8c9490c2e1a9c406814d05fe05446d18b85101a252430b8dd5182d05465208dd514b1053633f89490c2e4ba2099c617026607341818e5102be1d02099c15f087a0c0c30b82230b420d7c0998535055a053400182f5241237f44a48527087a416c32986a3101a1f742d783531e720ba44c44133887a0c0c30b835f217a04ca0a6c3030c2e0d7c099d2e3101a1d040b3913c819f187432640c593c230340cf8c9e813f121c4a081ff040232e449981a280cf1fac0258f4323d5012e025837309ee003c23280670052031406791470266227c0a680cf005204cc17e8e2080ef33d40cd8a0e80cf019c0eb903f0095019e007807700960d8c033891080ef0314068830911f2227c4934067823613dc3f0800f08ca00ac03b806726760324200809f05fa053634989c123f1027e0078fd70ebe3d62033c02b00ee003c08b804b09ee11941e488010d26054417e404b89ee003c11188c71e724e1c7eb86c90d8e012c15d814d049e) (ReplayFast.packedGroup 6 0x15c156804100aa00bc82c869905d6063401380151482000c69c85c90fbe0c5403f827d025a38240a08d310dbe033c026405580aa015e02082ad05d24e0202ac015000622a2013c041055a000c437881900a617ec0eb869920b20bac0838e7b00f6063401a883d242a009a020c05500ae003c0204057855a1a5402b890480b3430c62c40578db2206402b80db2475015e34a82ad0006015c95082ec80af1a5435a805510320b9c09682ad05ca016412b85d30c3e0c2a02ac695055a015436c85ed057e000c324816b055a053202ac0151482000c02b8055050e2e1202ac0150be62e8c5208057039a1a541568fc500aa482417740558be600545d18a4100ae07347e28d5f266a000c02a87df00fe04b42e488b70d2a0ab4172818d100a0004414827d207641a40d7806300b61f149a2405ba0d20b04831915700b61db419a906080c70e9409985c520c5015e00a8ab080ab17cc34a82ad18820baa028c01514824b8c6fe880d0b1e2b7c0b389d0809b00545d1867903aa000c15281c9148201341af8916809b0054440404595ae226c56c403180122b6c0d28ac4805b13b4314837713a100a65d28015802a0af46f0804500a200c417b8029005a0ab4027911b0dbe17ec02a8d0f113a1b2c2868d670c120f546c9857b1f1607b401a8837009a015c129829904a219148fb8699055a3fdc2f3823f05ae1b4202bc03100a200b4014801505ee378415e8055113a446c304804f00ae09a202ac01505ee3784014802d00620af402785fb00a2446c134804509960ab4306863f0c3e19248ab825500aa182408d850d242a0194399910d0466220a02bcac317d207345294055805200b46f0801505ee0af432482550d9200c402785fb0d32014488d8269008a0ab400185c700aa12044638fbf023a045c07885d302fa489c06880b880ab019c2de850d03da128c25686750d62174c09e817500c63ac48718eb480a33784014802d146900c600a82f7000600c428785110236003c15e8036806300a400a82f700621b0c04c802d1c1638041d78e18806300c4022c029005a37841d84031802a0bdc15680030a1e144408d800f1bca00c401bc18f016e0112018c0030a22046c2da8044802b00a4016801526662062017c04f0bf500a601b85e9006e1a64148802f055a000c014812d00aa041c9a084850cea1e9416f4029805a00bc01b82ad0d320b6416e8031028e01440148a2680a318748924029805a00bc01b802902361a6416c82dd00620bdc028829100061b7c3258d49013e4a72028c48d0d9500c633485db234100a615e80570d320a44156812d028e091c2ec802922ae00c401a4037800600dc2dc85f300d900de2fd82f70db2039c3788662805f000c01782f7006e01442fd806d816e013c003818e80a300dc017802d055a1a64036808f244e07cc2f4861f11f202148f8805100f102160a38084811f1a6414882ad05ae000c73d85bd0bd2187c04785e70c861914129805102aa4d043f586f6811f19a42ce8345010b24449a0406d8d3200dc017802d055a000c02a806d023604540428579115a20f42f486450726179c16b91a0810b00b4017803700da0454156811b00aa1a6414880850bd24d02042c2ad0cd60c3c042922680db0a44001806d011e17a4631408f80aa1a641568117090a02141798e7b061e0b7a042c699055a07cc37785d30dea46cc33a406d80aa1a6415680030af222b42f4864518c6045c242883d05be179c8f791a0808b063c10b8009140900de15e802e8063015c015918103c6150c3128da6805f0ab4001802f0d3241641768e7b057e07cc34c8291025a0ab49768247055a33fc014402f855a00bc1768695091249c2017c291005e17ec0278d491c4100be156869505de46dc9b2402d806200bc016833f0006011401b8e7b00aa00d201bc02d067e000c1568de9005e00c401b806d030d00de022833f052200dc6f482ad00aa2cda022c33f1bd20ab4001804525d6037c2e492cd05e5011619f8de9055a000c022806d81be17241d0929a808b0cfc1488037252e0e942ca811706f100de6f482ad000604b40e182f30b920e941d18491010900c6016833f1bd20ab40018031006e04bc08992eb0dce19d42e48078806f0a4419f8de9006e12dc17884b104d900c601680310ba2494a018c02d005e04bc86f833f00aa457a017c02d067e37a4156801f005600bc01886690b3a1c7c1d38d03074a0e4c3e9811b019a003c2a1861d112500c60178291067e37a41568031006e12dc258826d0ce900de97580dd026900c6017802b003e0cfc15680030062122c8e48381067a206417b850d1e8e45b40e18079123616fc0478db68063007c19f8de9055a38846b582f70cea12146b38007070100b601b803106960084156802d00660d1c02280790afe0d2416f83a901ba04d4066807f10061a542fd804f08c2143c4114045806e0d2c1a48021006200b401982ad000646e4022807b0afe0b7c2e483a8808b0d1c01982ad05b60b5c401891b04ea0af48d940378006034c01b87df00fd00de01b800301a6172402282d7055a01b404e83a280db0e1c375800d0b7e24d4956403781a6000c01b87df00fe18ac2e183bb0c6100de0338045126a034c16c82d705ee0ab41608195019203740b88189032201fc1d283a30f3a0a548a5822d0b7a1194236906703a2)))) (q (q (ReplayFast.packedGroup 6 0x2484680e501dd016605786090392034c1b8804f18fe416c02c85ef01e9034e05780871ca102be04080c90bea02ba064c0d30192211406f860f1402066461640c981a6005406480871ca224a492840f59bde27fa077c0871402392c65d40e7802a18946d38699055a14040f0868523460dac0f9866b07be0b0a06fc74b13fa034c42280d5833230a2069c74b01a503263a580c901a710f45ea40c981920c6c11580d1834a27ea064c8451372066c61340b98ffe1cc2043c0d1263629245c680b917b615bc04385ed11722c8a05cc0d117aa4c6c5c680c9087a42f405c8bd881a34c6c068874b171a255c5ed40d19572032618189a481734b8c40687dd03923d2c5ea874b157102de33f86a3101a1f747a581c90c1e1ee405b860902362eb40b28bba816f069c33f86a3101a1f747a581c9217a163c8f180b701ea2ae490085a7149102de4d281a70cfe1a8c40687dd1e96072485e808102be182405b85271ca20c045c640b78c3a1f747a581c9217a181431485ef033230aa058c62f13b502be1508b050c2e2b9a04fc2c10021027607981790059026e1088742813302541888cdc80ff02b43b4890a808b00c400a8de100e602541888e94806301fc2f68045000600c45fe8199139d023e0e688e280eb19ac0c082b0808b00540018075008a01fc04e8b7680eb023c018800317fa0694637403b8cf2185c3b34031800601d4018803a80eb01d452087e9002a297c58d4075806221dc03f85f3174619e401880990e2a183c01dc9d103322ffa018c01500fe026c5a380310a96153c2a98b4923fa2e72018c07f008a00ec04d8b4700ea18a42de85f3174616340ae80310d721a1c3f9851307c200349038b40813701d4314807f0b7a00ec52085f3174601140ae81e905a603840ab809b053e2fdc5bb854f17f101d603f85bd007629042f98ba30b1a01140ae86d9169a31a40f4815716ee481c9c68c711896043c62c403180622d3431485930076026403f85f317462d1c6f583e10a122d02018c003008a16f401d815d148201fc0f4815716ee00c402285bd0076057452081e902ae026403f8629023617cc9038ba3046231542e79372807701fc2f98a4101322e8c01d8075002a2a9c0708ade8077000c04f8ba3158a026452088670075027e2f9807e8133149c03f8099013e000c00a8aa7112a028618886d91a02030c628893a813f0b04293804500fe1b6400186cb013b225407e40998132290403f85f3174602740bf80152525027600a876a8133290403f80f90ea6000c5c2408f8bda01fa022c04500fe1b043648cd6808b000c5c28ab1174e29040478ba3039a1b24360807f240619e400188671732238c3ab80451339023e36486c122fa01fa040c003002a004203fc0150fda01fa020c25b01ee010203fc08100fe2b82042c6df0c4e033a040cc6b000600545208c01169e21e48eb804f0a9e31ca03fc007002a21e203dc52f0e2901b602780b504bd019e39393ae80cb153c05d400783ba17d42f988470c46001c47c8183002a0bf411440078bea00542f9884705fa188c2f481bd00ca054c2fa85f3000e17d402780b70be617a400080ed00ce00045f681e9169e2d74225823480cf02dc02785f3108e0982032c5f3108e254a00fcdaf1e9a007c05881c680c723bc1888c510bf246e4061405b8bf2005202cc015034d015e2f7801480ab17d400a405380ce0422028c06725b1013603384c68083019c07f403980ce1c62017c067263100b603391d08053019c8e940278a72138c6e68296802b005401382f7005a2e740179111101a1f74014874b1746010436f803903923d2c5d3403980ce03ac30f874b17462e7488888150e4a005c52080390d96002c3188517028a143424581cb039e017409284710236170c3048081104241246c6917a808300bc014874b002a2e8c0168003002e2e74018860f008244348818877008b046c5cd4041802a000c4a4811b115100c65ff81a518e100a600a8027000600bc17b8041006200a45d14041804e0bdc0168003005e005c00a804f0dbe2e8c0ea8041008a4d8c0168003005e005c00a8a411b4607340288bfe808b187408d912b0a1a0902020c01503aa2e8c0018867005a2e740179111101a1f7400b8a410082046c0228da300b21bca020c02f004e0bdc0268608805f005401382f7175100b60178015005a2e8c01382f71482000c6008bff25c619fc307880d211a353c3ee91e3158a003c5f980d517e203d443b8e4b136100be00a802705ee06645d4899d02362262016c5e9002a009c17b80030bf600bc014c0071151009e15682bf00a6009c0da80a1002a010400180550bf635b40fb8d6f005e001c0ee80cb015e1044014802d1e41015634c82ad004e0b9c0968015036a22dc2e9867505f20154020801517522e7c5cd8c4f0d49015600a88b7004e0ab402a82bf036a000c34d8101022a0464020857f1b5a174c2fd40558d36009c020805510de003c40c85fb03b60b9c2e9812d021501560138015055a22dc02a881900a606d48db807b02d1015600a88b7004e0ab449b812f1bc204b415f80531b5a040a013c02700060ab402a869b05d639ec41c80411bc204b48d791ed058e047438f85fa804f000c15680550d360bac73d82ef026220e40138041057e04640808dad0bf61cfc3fd84b71f621aa43218fb880ab) (q (ReplayFast.packedGroup 6 0x20b45e1408b8012069c00e808a811b00dc8b6915507b63e2c2854023810200dc0048625034e00746b382850046450c045c40300f7211400440238012076c0e492e3101a1ee43ee8353003216ac2d780170cb21adc4228477024d007608c80ad003a02640bd401d815a151c0eb8212800b020401b80090c4a0234045809111f21ff405f8d93000a44aa00cc01d023d002600c80230b4201ec00480438dc2020485e82f5266a010c2a58d051d8d01ee560801900464b8c40687dd1e9601be0e490bc80870bd43718f651e9246ba00cc07b0032046c5ac80a70cee02c44ca87148033046c0d392e3102e1dfc409875116b21f7405380090a82020415683ad003202dc92f8c15242207346e68ee3050e081c182823d03ca171c9218ca701e2489a00cc0090c2e446c013801911421bcc0578a8a80330ff400485690c2e0d4c03788210a320f7431586eb08520cd422787b124921e441c88d19008602bc00c40b7a5c620343ee811b1712076452b8ac72422302a058c60f0c2e2b0203dc0a70102036401b80b1043a4b8c406867700f6009a058c08101b200dc2d080b70c2a02c205bc677014e4b8c40780d9010200dc05b899e81b3029c2d0802701b214bc06f8f331ca1037e29792e3101a029c33b925f0f1a01ea06cd2e3101a029c9288f1d12e10336313827f2775030601b8080816f3c4401340af8a563942053c0a700ce44ca053c11b1331028e4948080813f18540c5407d86ae00c2014c07d0d820a7c129851900fa1b0414f824d2622088c18d85bf0a3a017c12c928f02e603cc95680c10051026636186c1050a407c0b7407d987a484c36186bf065e14649a740478dc61504001807d0b12011c27d9173228e3d948ad80cd059101f62a0829f26da456c59f85bf01464ab43238f6480d70b040358bec80d302bc04c403b84f200ea031c3b107b600c201fc06300d2018c01f85ed179900fe52d81e90b7a0b0403181f5007d01a602d8b3480c7309434f92e3101a018c5c48c0f0276009a031c11b00c62e24033c67f233e009a031c081136e00dc3048c0325c620343ee880f039219dc0718acb0e96307c7a58c22806f17e42fa84ab0a321f84034855d006e01f40d3811b0a86018c03380a680fb01a408d85430fc21574676818f095601f4112406980d21b143ad40698a860dac2108d810ce619ac2808069023600dc1fb879f01c9019e0338cec80fb14643504067834e334a031c09f103500de01b8625093e14641b587e10a86018c09185010a0a23742ae854309960b0c1ee844d00ce1a84112818f0a86157435082250cfe01f45029219080501f62a1855d0d42089431286cb0c9607248a6820f140a4b8c40691e3004e01f43208a0902da27da033cced19aa334c03392e3101a1f7405b807d1a3102de4228eee80fb4b8c40691e3004e14bc0e490bd00fa1fac0ad85c3042a168c0b18e5080fb192c8a6820f0c82100a031c0370c4a127c05585190a860dac21082c3089a1f842f580e700fa1414031407da2da0f6a031c55d022e0ab4013848105be49e409685c3042a01f435082bd19da334c033851725c6168c0b1807b101900de01b84ab1eea46ac066811b21b900de05b80630bea357c40c811b05ea00da05bc5f70fc217c40d940a1855a0bd41744063a4ae0392016c0f300590136370829f0c3e172c013403b9d123d72013c03b004e2e3201dc03b0005009e05b85f317aa009c591805b016d00ee2fc80b6804f00ec01380b7009a0c6c160830700c60694549404d804e013407080a1023632ea050c0b7009a00ec0f482c10b7a187c013815d060e168418d85f90062028419580eb06b601cc737404d81b200ec05b830705820c6c01385f9009a0694674404d8a8223bc15888e9009a0fe206cc5ed016d00ee05b803b14460364584403b80760c1c160831b01be4c140e687850fba149c05b85ed009a02dc0a885f90061037e01d8527016e0c1c160831b009a34d40e08a84809b052c901403b834a02dc36c83070d1619e401380df05fe185c01d926d21ce1bb46c18a9310e206840cb854b04ba1eec21c8541209248f42c1804d14f200c42818eff1509037e5118b09016e03662f680e1160d03562778030816f2f6406a80b717b503560138f4517a9034e03085cc81a30d6449480308193005405440af80fe005202cc35b0061009e02c85f9004d026e7ac829f02c216fa02cc05917b5009e02c80150006009c54b82930089021e0e6827080eb19e430a81b12262223c8ae86fd0cb621aa013c003015e009c06a89fc804f01d40018031004e26e45c481291859009e00a80270332264a013c0750136000c00a8031060e06940cc89fb13ca1b6c1ad84e9010e149c72280270c4a450406c8c30804f138c013828703de0f12043c0871432280204dc00312ca066452e40758006005405780d1044e02a4355807501920054054809b118d03462f686d900621bc46f080d10a060f0c45840d180060326115800301a226e2057c00700b217cc5858a970bea00c400a800316f230bc98282870f0e1d3c2f4857d00e6082a02cc0d3002a17d406992e3101a005402c80c9010e037c5ea80ef00123c7407280af0a7103be4be81991599037e06982ad002a016406482f5217a1b8456484ab1e35034e21e8bd5017317d404040af8d6e0164064867f087a4b8c00a880d0172) (ReplayFast.packedGroup 6 0x25434580b1003e024c38a878501363734045835d00e9020e04180b50f35020e05880290106024e29b80428107018c08587170ec6010c04d8033002a069405d804f0dbe490c07690572602028a036c1cd06ba0092032c61501dd018e02a80ed0c1e002a02ac04f0bea000c00a8007004e01b404d8041006601948eb40358b1e002a012c0930015003e0128035001e000c04a831105fa046c6f08e9500e6005e0408199002d012e2008f5c804b17d42f780350096046c05780350236002407680df0b1a00dc02580ad004a223c01a811b00960d4c4638055039a036202ac0550101009601a811b001203b406f858d006e012c056802480ab066c03d40358bf217b427c800f0d263f542328035067e01543da403589f200f400785ed0d263f5468182b11bc2045c08e811b08ca45a43bc86c90d8e1bc415e82b910061e7401a857900c5015606e8401170500d647c88430069003e02a869b001e1194156811d020a043c85e80ed001e046c232869b023a041405f8465001e1a6c1568015023a045c08784f7020a00dc05680e101060e6c697883d23ce043440c408381be19e408d80090dda1e240418f3906a63b2a087c73f057a0126024812c820b041439f936482171504083c09b034a02ea041c0df0106041a084c1991711041e06f8021020e14fc0814107804203040218637005214f4081c19b0175020e2c680270a8e15042a280830176043c01440838106069404440d790be035c2ad86e31c2e1cdc197406d8be601b2080c3ad072103fe1d6838e80630edc01840fd877a00c207cc3bf006101ce039803081ef13a401840f5878200c2067c4dd00610126330804880a703dc02940c78cf2031a05cc53113d1012602481be80a710b402940ab8a561f52054c5371155011600a80948013033c00480ab017200dc0408003002a02a402240ab817202ac06784f5116503ce1ac803080db01b400b40f189f622ca077c00701d9018e326844300c501ae0018f590bde0a7c37090b704fa0cc427887d6800b001403540ed800a2fa2034c00500d10116002804480db001403640e7800a0982062c0050189039600280ec8167001405940e3800a063a070c00511c1037e0028bec81b3001446a40cf800a212a060c0050e0502fe00281e68173001414d40b7800a2c5a058c005073902be0028416815b001467e4095800a0252055c0052291029e0028b70814700145e8409f800a338204dc005172d02660028c3681230014644408d800a2d72045c00515dd02260028c0c8107001464f4081800a25b203fc005130901ee0028a9a80ef001457d4067800a2c3a026c00515a9011e0028b7e808700145db4041800a2b0a019c005165900a60028bc4804700145564021800a26ba00fc00514a500760028b00803300145484017800a299a008c0051479003600289ee80172fbc002c0b9000900262978026800b0204008800b001200340028037194631fc7284011801200340028f5e8017002400680051ebe00340058005121e3942005c00900ce2bd2004c00d0012002c00280768017001400480a3199219fc45d40098c3e0044971880b222619fc0068005004e1554004829f01020eb49dd85ef0c4e15247b085c122e2007c121854b030a0ff488d853f06de235c04d862b09f624e402040098022003400480810c12009c33f8005006e467c5df4009801a0014730802700120724040800b18fe0074728400b8dbe4b8c405911310261d44002911b0016083413f80cf0c4e3d848b8854b01062f2a008c0bb03364b8c4098749001a002400280110fda265c52f84d8802300340028845034a26f2006c00525c620348f1802717ce00345d883e107b202042f78be4801b00640138011001a01fc040400da5c6203c00286771906003478880af176203045df40118022006402380428023009c002801100321fb492392e3101a1ee400b886512562efa00cc019017500764458be68033007400c8845004e4b8c40687b90042046c0d2892b17110086002811b25710066008801904960044353880b2226013405d401d803a0204002800902364ae43538be710261d242f78005164e297c5f2401d82360074971880d0d3e001433b89490e2a320c37090bd26520bd408a920903c622fc915802b014a142c09a8822803b0014006cbe70c262af2004c00501722932002c01d25c620343ee8005001218240e48f4b101e009c00686772216031a00ec07b034d002608d8008803300a4095400d800a2ed4971880d0fba00240028f4b0392046c3044009834e4b8c40687dd00120724006809f1e9600145da400da5c620343ee800903923d2c5e1400981020024002807b1032003401392e3101a1ee43ee880f000a19dc00c861502ca3c445c48bbd063e3e1a00cd2e3101a1ee46ab892b06862e22006c60903a6187c44e86df003217bc00e90ab00f217fc9dd91ef001900768f38dd8803302f45e78088800b00240408005004200cc01b856d1fb100160d3800925c620343ee80191e9607248f1860f0b1e22841a98149010200dc6b380050c4a0a1405580350a3242f434f801d1366023200ec8211292009c7288d0b1a350066040808b0a7e002401b81a7000a00746b38023015600d43128019083245548d58fa7087e024497993ba812314fc1f6864b0b09006601392e3101a1ee41a98019002e))) (q (ReplayFast.packedGroup 6 0x12201bc03b00b201f401b4017802e242202bc0171279015600b8ad2809f005c71d404d802e3a22025c01707f5012600b92b4808f005c5944045802e2bca021c0172539010600b82648003481c000403f8d56000201ec6d9000100ee00b8b88806f005c6044035802e2572018c017062100ae00b8a648053005c59d4023802e298a00ac0010be62d8c3078b648027008c00b8013034a2e2405580268027004c00182bd002a0064014802b00620352015c00100060af47f1801900563782009c0170032004a00ac00100320052018c0311d5500ce00086b3000500ae97d80bd20e2032c0ff802b203900c60008fe3040a0804838901d0be23b62015c5f103f500a600b801906223a240a181391d55008e00280170002006400189431bc2008c25e8eab00e61acc0124023800200846f08019128613f4012801700e6008c75580f704c9009600b8de10032250c7448eab02864322011c00100061acc76740218192000a00fc017128603dc1bd8e892175007607b8eac8037000c00280c88033016c0004011800217cc544400b802e0422004c00109fa22ca001c00100b600042fc80010bda250c0048de11d2a002c00489431bc23a5400c908b0036003c00881fb0006423c07a909109624acc01d4019928600246f080191d29006e929800b8016422200cc031211d00460008011002b17e44a1401181b600240028de10095002e07e908e8013000401e800100b600042f98001002200040028de1025a4ad47448009097a1b64005800f04ca01640398e9706f618748958472801716f40028de11d12002425e800b00e634a43d040118bda2ca2004c0010bf200040088017002a002420a86db1bc20c94744812d019e01cc74f850304ca001c95a80591d2e044488e894c8023004400bc03d0001004600a83110022005600086db2336141c00a40118002105488b80110a0e37847ae4011827207aa004c0010db60024283935c801300042f68008801b17b400040098002005400183111bc210540048503222e0f0c0f5800b9bc200540018e89043601cc74c40098002378400a8003082a00241328e89043601cc74c92531d2e01642f992b4801300040018de1002a0c4420a9117107e00ea003c5f3000100162fc800180aa001c0028000800f00040048007001e005400c83110192422c4268e9500e6007a004c001023600240768679000e0004007800d00220304051804300ca1c4c3e380271f5e002a008c041004200440068007002e0224183808d0002001c06289290029005e008800d015a001c05f800901da19e40008097002e034407983550e221cf411b8745003a103c214801a803b03b433c8007017e002400680ad0002005c0688711046e1cf41aa80f3002210bc00dc00700c219e40bb80e70e563b8c0e68099020240cc497819d24924e9200bc007017e00240769047001500460068011015a001c05f800901da19e4000800f002e00fc7d68026802f02b400480ed0cf201d2008c007009a066403f400d8022001c00680bf001203b433c8001001e02dc00b804d003a01fc8988689033e09fc6c1808500cd005e006800b01da163c00380bf0012153400b4019800e0112006c011000e000401b800f002a0c4400c90fd0036009c00685530aba3abc01890ca803700dc0754019802a030c08e893a8023001c000803700890036000800f0145001e0008003000b24a400281030041001608d800180220034000801910ea001c85e8019222e142c0598f688003001c00185f5003e001c008800d0dc20cb4003801b000601ac00080250045000618280070dc2006c5af800101da006402b80df01ca001477187db014d006e00c88750032001c4a4806b00362ef4033807b013e015422e80ed241200ac23c401b803600a2015c7bd0e7a3b8c05080de8037001c00c86e100c602e40514019800e01ac02a80190056006c44f81e31031006602a800700d6006485e92090149006600380030bde007c0028032801b0044003806b001a000c27d9247009e3c6c15680d7052900360088007000600a400680270bde001403b8018801b0044014804f01da001c0358047014e01c40048f1b1b2e0a9c3db80350019011e0088007217a0ab402380492235011e003806f0052028c005804f01da11740548042804b17bc00240118052001c17a802500d200440238079013d004600380030bde013c076800705ea01ac06f8081004600440538ee30fc61d8c0368d96810301ac06f804f01da01e400c801d01d2002a03cc02700ef134c39c84a080d3001c001800b0176013c07680270b1e117c09b80f10085015e1358006804b001c00185ef004e037c2a78d910f6e444c851800a801b19ec22e86890cbd001e031800d000e03b43cd80290136009400480c100421c5c3b1805706ba010c013892b0996067c45980ba80af018c388873d0e2a20bc76580df00d2015c01940698c3e067c8738f63019a02ea012c00d020e187c36f88ef00d237648f3865100f100360208107009e1e6c006809b0162018c01380250a5600a2012c04f01da14fc30e8711046e007c0e68dcb0eba009203ac76703320202036c52b004d0036031801f00ea002405f808301da1e6c0068077011201b4026407780ea0664010400d812201dc5c4808f0019020e03a804f01c501d605a80290f3603b403180830582) (q (ReplayFast.packedGroup 5 0x20c402b87dd0f1603ec7cb85aa8017016c6f080190082030c30e80510015003e00c801d001e001c00a80110056014c01c858d0d1e000c41d9269009d005600c80410d0e000c36a8029105e00b401880150fba03cc765400f803a378400c8007007e003c026804900e603dc00fc0331d6d003e003803f00b6378400f802500b23a9401990bb01ea003a012c029007e016c6f0801916ae01cc03e8ea4803f001c00c80530066007a00eca4f0032011c02d8de1004a001c039801d007e017c75240258032011c02d8de1000e00fc01280731d49009603e8054801f003c0124049801e012201bc00f006d005600780148023003c008401f801e007a00bc00f002d017e00786f880bb003c6314055801e3212029c00f14e501060078040807b00f49394051807a44aa01fc00f06f500ee007803a8073003c53b4031801e2d42017c00f0061002e007800a805b003c5b1402b801e28ca014c00303d20c1c7b183691062196c9ad40278de61d34043401d801e331a00dcde1004d003e007801a8007006400192fe802700a40108943001e436c0098b628017002c4d040038c52000c0028033000e00846f082c1128600ac007803b058216f40f4802d009201cc07b8eb7003a39da016c00f002600ea013c07301ee00cc756401da50207e2001c0050006007417f8021001e00b430b8a4501ee01642b88026805b18a4001801d000e2a7200ed30503d20a1c3c3874f0416001403940038c52000c02a8629060e0b042de861f000a05744a18de114a207a40398e6c8007001c001401380e60072001c003002607a401982c10b7a00140108de1001e2af45df861f01ee01cc0ae8e768027001c52640038c5229442c683070d0e07a4001805d00c24812001c00303d20c1c00982cd003619e42c6802d05560aa40f48033060e18cc31a86870922003c01785cd0fd21fbc3a487b90efe20cc1918d73051605e42a58039027e0694396855712560a545de402f824200cc1c384c10a96009c70a8d7302ea0a2c4178831033204f401787c90e9e082490781cf029e36e42924013860e1bf43ba88350f0e35cc19181790036003c01380c72732014c009402d8d0e4d5c3b99178800716340018033060e18cc31a868708b6197401681e922f20b3c3bb87750a9605e43a487871dbe0c8c1c380610676126402884bf249203fc010402d8cba0c1c343802d05a21ddc01f874900be034a016c00508b6000c019805d024200b42a584c3004100b670a8175005900fe37e8775106a1e1c36b809d0645000e01f800280b700644a14031801627aa012c025006201cc75a4031803200c402490c901f23aaa024c04100b2) (ReplayFast.packedGroup 3 0x50012016c6f0803b0016030c00380f70006000401f8037006642ea001c03b01ee00340058007002600d40118017220a1a1c0018db28017001c6f08019009a012407b8073003e00fc02e801500010026006805b1bc200640078009008e030c0058001005d002e02d8de10032003c0048047018618740288013033225aa004c00b0042016c6f080190c3a004402680c300a20024021401380b6006a008c0071bc2006401480110066004a008c61d00320164008807301ee009c0228199009600f400ac033048100462c6802900061a1c02d8de10032030c36a8051105e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40966 : (runProg 6 (evenMask 217) (s40966,get4 s40966 0) p40966).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4157 := (m.poolC true [19, 44] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4533 := (m.poolC true [37, 50] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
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
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h16 h28 h29 h63 h64 h74 h76 h80 h84 h90 h93 h94 h104 h109 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s40966 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3825,Z7581,(R u1 Z3 1)⟩,⟨Z973,(R (R Z5032 u109 109) u117 117),Z973,Z973⟩,⟨Z1926,Z5596,Z1926,Z1926⟩,⟨Z2735,Z6616,Z2735,Z2735⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4194,Z7720,(R (R Z193 u76 76) u84 84)⟩,⟨Z1183,(R (R Z5144 u84 84) u117 117),Z1183,Z1183⟩,⟨(R u74 Z2166 74),Z5710,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u57 Z3020 57),Z6821,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4477,Z7841,(R u1 Z398 1)⟩,⟨(R u62 Z1516 62),Z5283,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2279,Z5878,Z2279,Z2279⟩,⟨Z3351,Z6974,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z722 7),Z4931,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1762,(R Z5495 u117 117),Z1762,Z1762⟩,⟨(R (R Z2502 u80 80) u104 104),Z6272,(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨Z3611,Z7272,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3875,Z7605,(R u65 Z23 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5064 u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1975,Z5620,Z1975,Z1975⟩,⟨(R u126 Z2815 126),Z6708,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z273,Z4319,(R Z7750 u28 28),Z273⟩,⟨(R u120 Z1224 120),(R (R Z5188 u84 84) u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2212,Z5738,Z2212,Z2212⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6845 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z493,(R Z4539 u117 117),Z493,Z493⟩,⟨(R u16 Z1614 16),(R (R Z5422 u29 29) u93 93),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R Z2319 u61 61),Z5988,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3428,(R Z7000 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u16 (R u12 Z775 12) 16),(R (R Z4969 u29 29) u93 93),(R u16 (R u12 Z775 12) 16),(R u16 (R u12 Z775 12) 16)⟩,⟨Z1808,(R (R Z5525 u29 29) u93 93),Z1808,Z1808⟩,⟨Z2560,Z6404,Z2560,Z2560⟩,⟨Z3661,Z7347,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4067 u29 29) u93 93),Z7639,(R u1 Z42 1)⟩,⟨Z1105,(R (R (R Z5103 u29 29) u84 84) u93 93),Z1105,Z1105⟩,⟨(R u71 Z2021 71),Z5654,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u120 Z2908 120),Z6757,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4391 u29 29) u93 93) u109 109),Z7778,(R u7 Z316 7)⟩,⟨Z1341,(R (R (R Z5231 u29 29) u93 93) u117 117),Z1341,Z1341⟩,⟨Z2237,Z5769,Z2237,Z2237⟩,⟨(R u126 Z3197 126),Z6865,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u12 Z555 12),Z4614,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u65 Z1692 65),Z5443,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2390 126),Z6056,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3498,Z7182,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z853 65),(R Z4987 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1836,(R (R Z5546 u29 29) u93 93),Z1836,Z1836⟩,⟨Z2630,Z6472,Z2630,Z2630⟩,⟨Z3716,Z7506,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4138 u84 84),(R Z7689 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5121 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2093 57),(R Z5676 u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2954 121),Z6800,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4416 u29 29) u93 93),Z7814,(R u71 Z333 71)⟩,⟨Z1377,Z5256,Z1377,Z1377⟩,⟨Z2253,Z5800,Z2253,Z2253⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6908,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u16 Z654 16),(R Z4910 u84 84),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1735,Z5466,Z1735,Z1735⟩,⟨(R (R Z2450 u109 109) u127 127),Z6200,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3528,(R Z7249 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u90 Z910 90),Z5010,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1879,(R (R (R Z5568 u29 29) u93 93) u117 117),Z1879,Z1879⟩,⟨Z2655,(R Z6544 u28 28),Z2655,Z2655⟩,⟨Z3780,Z7533,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3854,(R Z7589 u28 28),(R u1 Z7 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5038 u117 117),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1934,Z5602,Z1934,Z1934⟩,⟨(R Z2744 u61 61),(R Z6636 u104 104),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4207,(R Z7733 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1194,(R Z5151 u84 84),Z1194,Z1194⟩,⟨(R u74 Z2175 74),Z5715,(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6829 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4486,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R Z1574 u29 29),(R (R Z5288 u109 109) u117 117),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2290 u76 76),Z5910,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3373,Z6983,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z745 71),Z4953,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1768,(R (R Z5511 u29 29) u93 93),Z1768,Z1768⟩,⟨(R (R Z2506 u80 80) u104 104),Z6292,(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,⟨Z3619,(R Z7278 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3879,Z7612,(R u65 Z28 65)⟩,⟨Z1079,(R Z5071 u84 84),Z1079,Z1079⟩,⟨(R u7 Z1984 7),(R Z5626 u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u63 Z2836 63),Z6720,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z290,Z4334,(R Z7756 u28 28),Z290⟩,⟨(R u57 Z1250 57),Z5216,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2220,Z5745,Z2220,Z2220⟩,⟨(R u116 Z3105 116),Z6850,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4560 u109 109),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z5426 u29 29) u93 93),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u62 Z2351 62),Z6004,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3443,(R Z7004 u104 104),Z3443,Z3443⟩⟩,⟨⟨Z811,(R (R Z4973 u29 29) u93 93),Z811,Z811⟩,⟨Z1816,(R (R Z5530 u29 29) u93 93),Z1816,Z1816⟩,⟨(R Z2583 u52 52),Z6420,(R Z2583 u52 52),(R Z2583 u52 52)⟩,⟨Z3675,Z7367,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4078,(R Z7651 u28 28),(R u65 Z64 65)⟩,⟨Z1115,(R (R (R (R Z5107 u29 29) u84 84) u93 93) u109 109),Z1115,Z1115⟩,⟨Z2035,Z5658,Z2035,Z2035⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6761,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4396 u29 29) u93 93),(R Z7787 u104 104),(R u71 Z320 71)⟩,⟨Z1359,Z5237,Z1359,Z1359⟩,⟨Z2241,(R Z5775 u117 117),Z2241,Z2241⟩,⟨(R u126 Z3207 126),Z6870,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z603,Z4654,Z603,Z603⟩,⟨(R u65 Z1700 65),Z5447,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2396 u109 109),Z6072,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3505,(R Z7205 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z864,Z4993,Z864,Z864⟩,⟨(R u116 Z1847 116),(R (R Z5552 u29 29) u93 93),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2634 u52 52),Z6492,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3735,Z7515,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4147 u84 84),(R Z7696 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5127 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2119 121),(R (R Z5683 u109 109) u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2958 121),Z6806,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4434,Z7820,(R u7 Z337 7)⟩,⟨Z1388,Z5261,Z1388,Z1388⟩,⟨(R u12 Z2257 12),(R Z5818 u109 109),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3319,Z6926,Z3319,Z3319⟩⟩,⟨⟨(R u74 Z683 74),(R Z4915 u84 84),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1746,(R Z5473 u109 109),Z1746,Z1746⟩,⟨Z2454,(R Z6216 u104 104),Z2454,Z2454⟩,⟨Z3546,(R Z7253 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z926,Z5015,Z926,Z926⟩,⟨Z1894,(R (R Z5575 u29 29) u93 93),Z1894,Z1894⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6560 u28 28),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3786,(R Z7541 u104 104),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3861,(R Z7593 u28 28),(R u1 Z15 1)⟩,⟨(R Z1044 u29 29),(R Z5047 u117 117),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1949,(R Z5609 u109 109),Z1949,Z1949⟩,⟨(R u62 Z2780 62),(R Z6656 u104 104),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4221 u109 109),(R Z7737 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1206 u56 56),(R Z5163 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2189,(R Z5726 u109 109),Z2189,Z2189⟩,⟨(R u57 Z3034 57),(R Z6834 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4506,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5299 u117 117),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2294 u76 76),(R Z5934 u104 104),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3384,Z6988,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z751 71),Z4957,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1788,(R (R Z5515 u29 29) u93 93),Z1788,Z1788⟩,⟨(R u57 Z2515 57),(R Z6364 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3635,(R Z7283 u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3883,Z7619,(R u65 Z32 65)⟩,⟨Z1086,(R Z5091 u84 84),Z1086,Z1086⟩,⟨(R u7 Z1992 7),Z5632,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 Z2840 63),Z6725,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z295,Z4350,(R Z7765 u28 28),Z295⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5223 u29 29) u93 93),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2224,Z5755,Z2224,Z2224⟩,⟨Z3116,Z6856,Z3116,Z3116⟩⟩,⟨⟨Z538,(R Z4575 u117 117),Z538,Z538⟩,⟨(R (R Z1658 u80 80) u94 94),Z5432,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u62 Z2360 62),(R Z6012 u104 104),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3469,Z7015,Z3469,Z3469⟩⟩,⟨⟨(R u1 Z828 1),Z4979,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1820,(R (R Z5536 u29 29) u93 93),Z1820,Z1820⟩,⟨(R u116 Z2587 116),Z6436,(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3691,Z7385,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4102,Z7661,(R u65 Z68 65)⟩,⟨(R Z1127 u94 94),(R (R (R (R Z5111 u29 29) u84 84) u93 93) u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2052,(R Z5664 u109 109),Z2052,Z2052⟩,⟨(R u57 Z2936 57),Z6776,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4403 u29 29) u93 93),(R Z7798 u104 104),(R u71 Z325 71)⟩,⟨(R Z1364 u28 28),Z5241,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2245,(R Z5789 u109 109),Z2245,Z2245⟩,⟨(R u63 Z3231 63),(R Z6875 u104 104),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z621,(R Z4679 u117 117),Z621,Z621⟩,⟨Z1706,Z5454,Z1706,Z1706⟩,⟨(R u63 Z2407 63),Z6092,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3512,Z7221,Z3512,Z3512⟩⟩,⟨⟨(R Z885 u26 26),(R Z4998 u117 117),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u116 Z1854 116),(R (R Z5557 u29 29) u93 93),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2642 116),Z6508,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3756,(R Z7523 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z4157 u84 84) u109 109),(R Z7700 u104 104),(R u12 Z158 12)⟩,⟨(R u71 Z1165 71),(R Z5131 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2136,(R Z5689 u117 117),Z2136,Z2136⟩,⟨(R u121 Z2962 121),Z6811,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4443,(R Z7826 u104 104),(R u7 Z341 7)⟩,⟨Z1392,(R Z5269 u109 109),Z1392,Z1392⟩,⟨(R u12 Z2261 12),(R (R Z5828 u109 109) u117 117),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3323,Z6955,Z3323,Z3323⟩⟩,⟨⟨Z705,(R (R Z4923 u29 29) u93 93),Z705,Z705⟩,⟨Z1752,Z5479,Z1752,Z1752⟩,⟨(R u16 Z2461 16),Z6240,(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3572,Z7259,Z3572,Z3572⟩⟩,⟨⟨Z943,(R Z5021 u109 109),Z943,Z943⟩,⟨(R (R Z1918 u109 109) u117 117),Z5587,(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R u116 Z2700 116),Z6580,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3801,Z7553,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,Z7598,(R u65 Z19 65)⟩,⟨Z1050,(R Z5060 u84 84),Z1050,Z1050⟩,⟨(R Z1971 u104 104),Z5615,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u62 Z2792 62),(R Z6676 u104 104),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z268,(R Z4238 u117 117),(R Z7744 u28 28),Z268⟩,⟨(R u120 Z1212 120),(R (R Z5174 u84 84) u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2200,Z5732,Z2200,Z2200⟩,⟨(R u121 Z3059 121),(R Z6841 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4526,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5418 u29 29) u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2308,Z5968,Z2308,Z2308⟩,⟨Z3390,(R Z6995 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u16 (R u12 Z770 12) 16),(R Z4962 u117 117),(R u16 (R u12 Z770 12) 16),(R u16 (R u12 Z770 12) 16)⟩,⟨Z1793,(R (R Z5521 u29 29) u93 93),Z1793,Z1793⟩,⟨(R u121 Z2542 121),(R Z6384 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3649,(R Z7322 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3947,Z7629,(R u1 Z36 1)⟩,⟨Z1100,(R Z5096 u84 84),Z1100,Z1100⟩,⟨(R u7 Z1997 7),(R Z5639 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 Z2857 120),Z6753,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4380 u29 29) u93 93),(R Z7771 u104 104),(R u7 Z304 7)⟩,⟨(R u90 (R u74 Z1317 74) 90),(R (R (R Z5227 u29 29) u93 93) u109 109),(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨Z2232,(R Z5762 u109 109),Z2232,Z2232⟩,⟨(R u62 Z3192 62),Z6860,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R Z544 u76 76),Z4597,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u1 Z1672 1),Z5436,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2367 62),Z6036,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3475,Z7023,Z3475,Z3475⟩⟩,⟨⟨(R u65 Z845 65),(R Z4983 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1827,(R (R Z5542 u29 29) u93 93),Z1827,Z1827⟩,⟨(R u116 Z2602 116),(R Z6456 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3708,Z7495,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z88,(R Z4123 u84 84),Z7674,Z88⟩,⟨(R u7 Z1135 7),(R Z5117 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2056 u56 56),(R Z5668 u117 117),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z2945 57),Z6795,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4407 u29 29) u93 93) u117 117),Z7804,(R u71 Z329 71)⟩,⟨Z1373,Z5248,Z1373,Z1373⟩,⟨(R u12 Z2249 12),(R Z5794 u109 109),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6882,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z4906 u84 84),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1724,Z5459,Z1724,Z1724⟩,⟨Z2432,Z6184,Z2432,Z2432⟩,⟨Z3521,Z7232,Z3521,Z3521⟩⟩,⟨⟨(R u90 Z899 90),(R Z5004 u109 109),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u116 Z1864 116),(R (R (R (R Z5562 u29 29) u93 93) u109 109) u117 117),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 Z2646 116),Z6520,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3763,(R Z7528 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4170 u84 84),Z7708,(R Z189 u76 76)⟩,⟨(R u71 Z1172 71),(R (R Z5140 u84 84) u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2159 u10 10),Z5700,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6815,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),Z4470,(R Z7834 u104 104),(R u71 Z361 71)⟩,⟨Z1427,(R Z5273 u117 117),Z1427,Z1427⟩,⟨Z2271,Z5845,Z2271,Z2271⟩,⟨Z3333,(R Z6966 u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z4927,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1758,(R Z5486 u109 109),Z1758,Z1758⟩,⟨(R Z2475 u64 64),(R Z6256 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3579,Z7266,Z3579,Z3579⟩⟩,⟨⟨(R Z967 u84 84),Z5027,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1922 u109 109) u117 117),Z5591,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6592,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3808,(R Z7568 u28 28),Z3808,Z3808⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3830,Z7582,(R u1 Z4 1)⟩,⟨Z976,(R Z5034 u109 109),Z976,Z976⟩,⟨Z1927,Z5599,Z1927,Z1927⟩,⟨Z2738,Z6620,Z2738,Z2738⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4200 u29 29) u93 93),(R Z7723 u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1184,(R Z5146 u84 84),Z1184,Z1184⟩,⟨(R u74 Z2169 74),Z5711,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R u57 Z3021 57),Z6823,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z404 1),Z4478,(R Z7843 u104 104),(R u1 Z404 1)⟩,⟨(R u62 Z1520 62),(R Z5285 u109 109),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2280,Z5890,Z2280,Z2280⟩,⟨Z3353,Z6976,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z723 7),(R Z4933 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1763,(R Z5499 u117 117),Z1763,Z1763⟩,⟨(R Z2503 u80 80),(R Z6276 u104 104),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3613,(R Z7273 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3876,Z7606,(R u65 Z25 65)⟩,⟨Z1076,(R (R Z5065 u84 84) u109 109),Z1076,Z1076⟩,⟨(R Z1976 u104 104),(R Z5621 u117 117),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u126 Z2816 126),Z6714,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z287,Z4320,(R Z7751 u28 28),Z287⟩,⟨(R u120 Z1228 120),(R (R Z5208 u29 29) u93 93),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2216,(R Z5739 u117 117),Z2216,Z2216⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6847 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u12 Z496 12),Z4545,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R (R Z5423 u29 29) u93 93) u109 109),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R Z2320 u61 61),(R Z5992 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3430,Z7001,Z3430,Z3430⟩⟩,⟨⟨(R u16 (R u12 Z776 12) 16),(R (R Z4970 u29 29) u93 93),(R u16 (R u12 Z776 12) 16),(R u16 (R u12 Z776 12) 16)⟩,⟨Z1813,(R (R Z5526 u29 29) u93 93),Z1813,Z1813⟩,⟨Z2579,Z6408,Z2579,Z2579⟩,⟨Z3663,(R Z7356 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4068 u29 29) u93 93),(R Z7646 u28 28),(R u1 Z45 1)⟩,⟨Z1108,(R (R (R Z5104 u29 29) u84 84) u93 93),Z1108,Z1108⟩,⟨(R u71 Z2022 71),(R Z5655 u109 109),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u120 (R u116 Z2909 116) 120),Z6758,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4392 u29 29) u93 93) u109 109),(R Z7782 u104 104),(R u7 Z317 7)⟩,⟨Z1352,(R (R Z5233 u29 29) u93 93),Z1352,Z1352⟩,⟨Z2238,(R Z5770 u117 117),Z2238,Z2238⟩,⟨(R u126 Z3198 126),Z6866,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u16 (R u12 Z564 12) 16),(R Z4630 u109 109),(R u16 (R u12 Z564 12) 16),(R u16 (R u12 Z564 12) 16)⟩,⟨(R u65 Z1694 65),Z5444,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2391 126),Z6057,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3500,Z7185,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z854 65),Z4989,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1843 u52 52),(R (R (R Z5547 u29 29) u93 93) u117 117),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2631,(R Z6476 u104 104),Z2631,Z2631⟩,⟨Z3718,Z7508,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4139 u84 84),(R Z7690 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5122 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2095 57),Z5678,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2955 121),(R Z6801 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z334,Z4422,Z7816,Z334⟩,⟨Z1379,Z5258,Z1379,Z1379⟩,⟨Z2254,Z5805,Z2254,Z2254⟩,⟨(R u126 Z3306 126),Z6911,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u16 Z655 16),(R Z4911 u84 84),(R u16 Z655 16),(R u16 Z655 16)⟩,⟨Z1740,Z5467,Z1740,Z1740⟩,⟨(R (R Z2451 u109 109) u127 127),Z6204,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3531,(R Z7250 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R Z913 u84 84),Z5012,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1885,(R (R Z5570 u29 29) u93 93),Z1885,Z1885⟩,⟨Z2658,(R Z6548 u28 28),Z2658,Z2658⟩,⟨Z3782,(R Z7534 u104 104),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3858,(R Z7590 u28 28),(R u1 Z11 1)⟩,⟨(R (R Z995 u28 28) u52 52),Z5040,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1937,(R Z5604 u117 117),Z1937,Z1937⟩,⟨(R Z2745 u61 61),Z6640,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4210,(R Z7734 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1199,(R (R Z5153 u84 84) u117 117),Z1199,Z1199⟩,⟨(R u74 Z2177 74),(R Z5721 u117 117),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6831,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4490,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1584,(R Z5290 u109 109),Z1584,Z1584⟩,⟨(R Z2291 u76 76),Z5922,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3378,Z6984,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z746 71),Z4954,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1773,(R (R Z5512 u29 29) u93 93),Z1773,Z1773⟩,⟨Z2507,Z6352,Z2507,Z2507⟩,⟨Z3620,Z7279,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3880,(R Z7613 u104 104),(R u65 Z29 65)⟩,⟨Z1080,(R (R (R Z5088 u29 29) u84 84) u93 93),Z1080,Z1080⟩,⟨(R u7 Z1986 7),(R Z5627 u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2837,(R Z6721 u28 28),Z2837,Z2837⟩⟩,⟨⟨Z292,(R Z4338 u109 109),(R (R Z7759 u28 28) u104 104),Z292⟩,⟨(R u57 Z1251 57),(R Z5218 u117 117),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2221,(R Z5748 u117 117),Z2221,Z2221⟩,⟨(R u116 Z3106 116),(R Z6851 u104 104),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z519,Z4562,Z519,Z519⟩,⟨(R Z1654 u94 94),(R (R (R Z5427 u29 29) u93 93) u117 117),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u62 Z2354 62),Z6005,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3445,Z7005,Z3445,Z3445⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4974 u29 29) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1817,(R (R Z5532 u29 29) u93 93),Z1817,Z1817⟩,⟨(R Z2584 u52 52),Z6424,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3677,Z7377,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4082,Z7654,(R u65 Z65 65)⟩,⟨(R Z1123 u94 94),(R (R (R Z5108 u29 29) u84 84) u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2041,(R Z5659 u117 117),Z2041,Z2041⟩,⟨(R u120 (R u116 Z2922 116) 120),Z6773,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4399 u29 29) u93 93),(R Z7788 u104 104),(R u71 Z321 71)⟩,⟨Z1361,Z5238,Z1361,Z1361⟩,⟨Z2242,Z5777,Z2242,Z2242⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6871,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z606,(R Z4659 u117 117),Z606,Z606⟩,⟨(R u65 Z1701 65),Z5448,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2401,Z6076,Z2401,Z2401⟩,⟨Z3506,Z7209,Z3506,Z3506⟩⟩,⟨⟨Z868,(R Z4994 u109 109),Z868,Z868⟩,⟨Z1848,(R (R Z5553 u29 29) u93 93),Z1848,Z1848⟩,⟨(R Z2635 u52 52),(R Z6496 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3738,Z7516,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z141,(R Z4150 u84 84),Z7697,Z141⟩,⟨(R u71 Z1158 71),(R Z5128 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2123 121),(R Z5685 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2959 121),(R Z6808 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4435,Z7822,(R u7 Z338 7)⟩,⟨Z1389,Z5262,Z1389,Z1389⟩,⟨(R u12 Z2258 12),(R (R Z5819 u109 109) u117 117),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3320,Z6950,Z3320,Z3320⟩⟩,⟨⟨(R u74 Z685 74),(R Z4916 u84 84),(R u74 Z685 74),(R u74 Z685 74)⟩,⟨Z1749,Z5474,Z1749,Z1749⟩,⟨Z2455,Z6220,Z2455,Z2455⟩,⟨Z3547,(R Z7254 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z938,Z5016,Z938,Z938⟩,⟨Z1895,(R (R (R Z5577 u29 29) u93 93) u117 117),Z1895,Z1895⟩,⟨(R u116 Z2695 116),(R Z6568 u28 28),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3787,Z7542,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3862,(R Z7594 u28 28),(R u1 Z16 1)⟩,⟨Z1046,(R Z5052 u117 117),Z1046,Z1046⟩,⟨Z1957,Z5610,Z1957,Z1957⟩,⟨(R u62 Z2781 62),Z6660,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z247,Z4226,(R Z7741 u28 28),Z247⟩,⟨(R Z1207 u56 56),(R (R Z5165 u84 84) u109 109),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2194,(R Z5727 u109 109),Z2194,Z2194⟩,⟨(R u121 Z3047 121),Z6835,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4514,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5301,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2297,Z5942,Z2297,Z2297⟩,⟨Z3385,(R Z6992 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R Z754 u80 80),(R Z4958 u109 109),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1789,(R (R Z5516 u29 29) u93 93),Z1789,Z1789⟩,⟨(R u57 Z2518 57),Z6368,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3642,(R Z7284 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3884,Z7620,(R u65 Z33 65)⟩,⟨Z1087,(R Z5092 u84 84),Z1087,Z1087⟩,⟨(R u7 Z1993 7),Z5633,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 Z2842 63),(R Z6726 u104 104),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z296,(R (R Z4370 u29 29) u93 93),(R Z7767 u28 28),Z296⟩,⟨(R u121 Z1276 121),(R (R Z5224 u29 29) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2225,(R Z5757 u117 117),Z2225,Z2225⟩,⟨(R u116 Z3117 116),Z6857,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4590 u109 109),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1659,Z5433,Z1659,Z1659⟩,⟨(R u62 Z2362 62),Z6016,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3470,Z7016,Z3470,Z3470⟩⟩,⟨⟨(R u1 Z830 1),Z4980,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1822,(R (R Z5537 u29 29) u93 93),Z1822,Z1822⟩,⟨(R u116 Z2589 116),Z6440,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3692,Z7394,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4107 u117 117),Z7663,(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z1128 u94 94),(R (R (R Z5113 u29 29) u84 84) u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2053 u56 56),Z5665,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2939 57),Z6778,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4404 u29 29) u93 93),Z7799,(R u71 Z326 71)⟩,⟨(R Z1366 u28 28),(R Z5243 u117 117),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u12 Z2246 12),(R Z5790 u109 109),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6877 u104 104),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z623 u29 29),Z4702,(R Z623 u29 29),(R Z623 u29 29)⟩,⟨Z1712,(R Z5456 u109 109),Z1712,Z1712⟩,⟨(R u63 Z2413 63),Z6100,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3515,Z7223,Z3515,Z3515⟩⟩,⟨⟨Z887,Z5000,Z887,Z887⟩,⟨(R u116 Z1858 116),(R (R (R Z5559 u29 29) u93 93) u109 109),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 Z2643 116),Z6509,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3757,(R Z7525 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z4158 u84 84) u109 109),Z7701,(R u12 Z161 12)⟩,⟨(R u71 Z1167 71),(R Z5132 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2141,Z5691,Z2141,Z2141⟩,⟨(R u121 Z2963 121),Z6812,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4447,Z7827,(R u16 (R u7 Z342 7) 16)⟩,⟨Z1393,Z5270,Z1393,Z1393⟩,⟨(R u12 Z2262 12),(R Z5830 u109 109),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3324,(R Z6961 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z4924,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1753,(R Z5482 u109 109),Z1753,Z1753⟩,⟨(R u16 Z2463 16),Z6244,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3574,(R Z7260 u104 104),Z3574,Z3574⟩⟩,⟨⟨Z958,Z5022,Z958,Z958⟩,⟨(R Z1919 u109 109),Z5588,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6584 u104 104),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3803,(R Z7557 u104 104),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,Z7599,(R u65 Z20 65)⟩,⟨(R Z1072 u117 117),(R Z5061 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1972 u104 104),(R Z5617 u109 109),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6680 u104 104),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z269,Z4246,(R Z7745 u28 28),Z269⟩,⟨(R u120 Z1217 120),(R Z5176 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2204,Z5733,Z2204,Z2204⟩,⟨(R u121 Z3060 121),(R Z6842 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4530,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨Z1606,(R (R Z5419 u29 29) u93 93),Z1606,Z1606⟩,⟨Z2310,Z5976,Z2310,Z2310⟩,⟨Z3424,(R (R Z6996 u28 28) u104 104),Z3424,Z3424⟩⟩,⟨⟨(R u16 (R u12 Z771 12) 16),(R (R Z4966 u29 29) u93 93),(R u16 (R u12 Z771 12) 16),(R u16 (R u12 Z771 12) 16)⟩,⟨Z1799,(R (R Z5522 u29 29) u93 93),Z1799,Z1799⟩,⟨(R u121 Z2547 121),Z6388,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3651,Z7326,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3955,(R Z7633 u28 28),(R u1 Z38 1)⟩,⟨Z1101,(R (R Z5098 u84 84) u117 117),Z1101,Z1101⟩,⟨(R u71 Z2016 71),(R Z5643 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u120 Z2858 120),(R Z6754 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4382 u29 29) u93 93),Z7772,(R u7 Z306 7)⟩,⟨(R u90 (R u74 Z1322 74) 90),(R (R Z5228 u29 29) u93 93),(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨Z2233,(R (R Z5764 u109 109) u117 117),Z2233,Z2233⟩,⟨(R u62 Z3193 62),Z6862,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z545,Z4602,Z545,Z545⟩,⟨(R u1 Z1674 1),Z5437,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u62 Z2368 62),Z6040,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3488,Z7024,Z3488,Z3488⟩⟩,⟨⟨(R u65 Z847 65),Z4984,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1829,(R (R (R Z5543 u29 29) u93 93) u109 109),Z1829,Z1829⟩,⟨(R Z2611 u122 122),Z6460,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3710,Z7497,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4124 u84 84),Z7675,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5118 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2083,Z5670,Z2083,Z2083⟩,⟨(R u57 Z2946 57),(R Z6796 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4408 u29 29) u93 93) u117 117),(R Z7808 u104 104),(R u71 Z330 71)⟩,⟨Z1374,Z5251,Z1374,Z1374⟩,⟨Z2250,Z5796,Z2250,Z2250⟩,⟨(R u126 Z3302 126),Z6903,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R (R Z4907 u29 29) u84 84) u93 93),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1726,(R Z5460 u117 117),Z1726,Z1726⟩,⟨Z2434,Z6188,Z2434,Z2434⟩,⟨Z3522,Z7242,Z3522,Z3522⟩⟩,⟨⟨(R u90 Z907 90),Z5006,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z1866 u104 104),(R (R (R Z5564 u29 29) u93 93) u109 109),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u116 Z2647 116),Z6524,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3775,(R Z7530 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4171 u84 84),Z7712,(R Z190 u84 84)⟩,⟨(R u71 Z1174 71),(R Z5141 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2160 u10 10),(R Z5703 u117 117),(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6817,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),Z4471,(R Z7836 u104 104),(R u71 Z363 71)⟩,⟨(R u90 Z1433 90),Z5275,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2273,(R Z5848 u117 117),Z2273,Z2273⟩,⟨Z3337,Z6967,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z716 7),Z4928,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1759,Z5488,Z1759,Z1759⟩,⟨Z2481,Z6260,Z2481,Z2481⟩,⟨Z3608,(R Z7267 u104 104),Z3608,Z3608⟩⟩,⟨⟨(R Z968 u84 84),(R Z5029 u109 109),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1923 u109 109) u117 117),Z5592,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6600,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3820,Z7572,Z3820,Z3820⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3833,Z7584,(R u1 Z5 1)⟩,⟨Z982,Z5036,Z982,Z982⟩,⟨Z1928,(R Z5600 u109 109),Z1928,Z1928⟩,⟨(R Z2740 u61 61),Z6628,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4203,Z7727,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1187,(R (R Z5149 u84 84) u109 109),Z1187,Z1187⟩,⟨(R u74 Z2171 74),Z5712,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u57 Z3022 57),Z6825,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4482 u109 109),(R Z7845 u104 104),(R u1 Z405 1)⟩,⟨Z1553,(R Z5286 u109 109),Z1553,Z1553⟩,⟨Z2282,Z5898,Z2282,Z2282⟩,⟨Z3359,(R Z6977 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z725 7),Z4935,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1764,(R (R Z5509 u29 29) u93 93),Z1764,Z1764⟩,⟨(R (R Z2504 u80 80) u104 104),Z6280,(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3615,Z7274,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3877,(R Z7607 u104 104),(R u65 Z26 65)⟩,⟨Z1077,(R Z5067 u84 84),Z1077,Z1077⟩,⟨Z1977,Z5623,Z1977,Z1977⟩,⟨(R u126 Z2818 126),Z6717,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z288,Z4322,(R (R Z7754 u28 28) u104 104),Z288⟩,⟨(R Z1229 u84 84),Z5209,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2217,Z5741,Z2217,Z2217⟩,⟨(R (R Z3094 u28 28) u64 64),Z6848,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u12 Z497 12),Z4548,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1637,(R (R Z5424 u29 29) u93 93),Z1637,Z1637⟩,⟨(R Z2321 u61 61),Z5996,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3437,Z7002,Z3437,Z3437⟩⟩,⟨⟨(R u16 (R u12 Z777 12) 16),(R (R (R Z4971 u29 29) u93 93) u109 109),(R u16 (R u12 Z777 12) 16),(R u16 (R u12 Z777 12) 16)⟩,⟨Z1814,(R (R Z5527 u29 29) u93 93),Z1814,Z1814⟩,⟨(R Z2581 u52 52),(R Z6412 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3665,(R Z7358 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4074,(R Z7648 u28 28),(R u65 Z62 65)⟩,⟨Z1112,(R (R (R Z5105 u29 29) u84 84) u93 93),Z1112,Z1112⟩,⟨(R u71 Z2023 71),Z5656,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6759 u104 104),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4393 u29 29) u93 93),Z7783,(R u71 Z318 71)⟩,⟨Z1355,Z5235,Z1355,Z1355⟩,⟨Z2239,Z5772,Z2239,Z2239⟩,⟨(R u126 Z3201 126),Z6868,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R u12 (R Z570 u10 10) 12) u28 28),(R (R Z4635 u109 109) u117 117),(R (R u12 (R Z570 u10 10) 12) u28 28),(R (R u12 (R Z570 u10 10) 12) u28 28)⟩,⟨(R u65 Z1695 65),Z5445,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2393 126),Z6060,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3501,Z7203,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z856 65),Z4991,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1844 u52 52),(R (R Z5549 u29 29) u93 93),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2632,Z6480,Z2632,Z2632⟩,⟨Z3722,(R Z7512 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4142 u84 84),(R Z7691 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5123 u84 84) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2112 121),(R Z5680 u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2956 121),Z6802,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4423,(R Z7818 u104 104),(R u7 Z335 7)⟩,⟨Z1384,Z5259,Z1384,Z1384⟩,⟨(R u12 Z2255 12),(R Z5812 u117 117),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3317,Z6913,Z3317,Z3317⟩⟩,⟨⟨Z660,(R (R Z4913 u84 84) u109 109),Z660,Z660⟩,⟨Z1743,(R Z5469 u117 117),Z1743,Z1743⟩,⟨(R Z2452 u127 127),Z6208,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3534,(R Z7251 u28 28),Z3534,Z3534⟩⟩,⟨⟨Z917,(R Z5013 u109 109),Z917,Z917⟩,⟨Z1888,(R (R Z5572 u29 29) u93 93),Z1888,Z1888⟩,⟨Z2659,(R (R Z6552 u28 28) u104 104),Z2659,Z2659⟩,⟨Z3783,Z7535,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3859,(R Z7591 u28 28),(R u1 Z13 1)⟩,⟨(R (R Z996 u28 28) u52 52),Z5042,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1942,Z5606,Z1942,Z1942⟩,⟨Z2772,Z6644,Z2772,Z2772⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4214,(R Z7735 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1203,(R Z5155 u84 84),Z1203,Z1203⟩,⟨(R u74 Z2180 74),Z5723,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u57 Z3032 57),Z6832,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4494,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1585,(R Z5294 u117 117),Z1585,Z1585⟩,⟨(R Z2292 u76 76),Z5926,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3380,Z6985,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z748 71),Z4955,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1779,(R (R (R Z5513 u29 29) u93 93) u109 109),Z1779,Z1779⟩,⟨(R u57 Z2509 57),Z6356,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3632,Z7280,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3881,Z7614,(R u65 Z30 65)⟩,⟨Z1081,(R Z5089 u84 84),Z1081,Z1081⟩,⟨(R u7 Z1987 7),(R (R Z5628 u109 109) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2838,Z6723,Z2838,Z2838⟩⟩,⟨⟨Z293,Z4342,(R (R Z7762 u28 28) u104 104),Z293⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5220,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2222,(R Z5753 u109 109),Z2222,Z2222⟩,⟨(R u116 Z3114 116),Z6852,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z531,Z4566,Z531,Z531⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z5429 u29 29) u93 93),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u62 Z2356 62),Z6008,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3446,Z7010,Z3446,Z3446⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4975 u29 29) u93 93) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1818,(R (R (R Z5534 u29 29) u93 93) u109 109),Z1818,Z1818⟩,⟨Z2585,Z6428,Z2585,Z2585⟩,⟨Z3689,(R Z7383 u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4094,Z7656,(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z1124 u94 94),(R (R (R Z5109 u29 29) u84 84) u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2048,Z5661,Z2048,Z2048⟩,⟨(R u120 (R Z2928 u104 104) 120),(R Z6774 u104 104),(R u120 (R Z2928 u104 104) 120),(R u120 (R Z2928 u104 104) 120)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4400 u29 29) u93 93),Z7791,(R u71 Z322 71)⟩,⟨(R Z1362 u28 28),(R Z5239 u109 109),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2243,Z5781,Z2243,Z2243⟩,⟨(R u63 Z3229 63),Z6873,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z612,Z4666,Z612,Z612⟩,⟨(R u65 Z1703 65),(R Z5450 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2402,Z6080,Z2402,Z2402⟩,⟨Z3509,Z7211,Z3509,Z3509⟩⟩,⟨⟨Z877,Z4995,Z877,Z877⟩,⟨(R u116 Z1852 116),(R (R Z5554 u29 29) u93 93),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R Z2637 u52 52),Z6500,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3739,Z7518,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z4151 u84 84),Z7698,(R u12 Z155 12)⟩,⟨(R u71 Z1161 71),(R Z5129 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2125 121),Z5687,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2960 121),Z6809,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z4439 u109 109),(R Z7823 u104 104),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1390,(R Z5264 u117 117),Z1390,Z1390⟩,⟨Z2259,(R Z5821 u109 109),Z2259,Z2259⟩,⟨Z3321,Z6953,Z3321,Z3321⟩⟩,⟨⟨(R u74 Z696 74),(R Z4919 u84 84),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1750,Z5475,Z1750,Z1750⟩,⟨(R u16 Z2458 16),Z6224,(R u16 Z2458 16),(R u16 Z2458 16)⟩,⟨Z3550,Z7257,Z3550,Z3550⟩⟩,⟨⟨Z940,(R Z5017 u117 117),Z940,Z940⟩,⟨Z1897,(R (R Z5579 u29 29) u93 93),Z1897,Z1897⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6572,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3789,(R Z7547 u104 104),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3863,(R Z7596 u28 28),(R u1 Z17 1)⟩,⟨(R Z1047 u29 29),(R Z5058 u84 84),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z1960,Z5612,Z1960,Z1960⟩,⟨(R u62 Z2789 62),Z6664,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z259,Z4230,(R Z7742 u28 28),Z259⟩,⟨(R Z1208 u56 56),(R (R (R Z5168 u84 84) u109 109) u117 117),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2196,(R (R Z5728 u109 109) u117 117),Z2196,Z2196⟩,⟨(R u121 Z3048 121),(R Z6839 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4516,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5303 u117 117),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2299,Z5956,Z2299,Z2299⟩,⟨Z3386,(R Z6993 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u16 Z761 16),Z4959,(R u16 Z761 16),(R u16 Z761 16)⟩,⟨Z1790,(R (R (R Z5517 u29 29) u93 93) u117 117),Z1790,Z1790⟩,⟨(R u121 Z2535 121),Z6376,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3644,Z7287,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3886,(R Z7623 u104 104),(R u65 Z34 65)⟩,⟨Z1088,(R (R Z5094 u84 84) u109 109),Z1088,Z1088⟩,⟨(R u7 Z1995 7),(R Z5634 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 Z2843 63),Z6727,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z297,(R (R Z4371 u29 29) u93 93),Z7769,Z297⟩,⟨(R u121 Z1277 121),(R (R Z5225 u29 29) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2226,Z5759,Z2226,Z2226⟩,⟨(R Z3120 u122 122),(R Z6858 u104 104),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R Z541 u76 76),Z4594,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u1 Z1663 1),Z5434,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2364 62),Z6020,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3472,(R Z7017 u104 104),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z840 65),Z4981,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1823,(R (R (R Z5538 u29 29) u93 93) u117 117),Z1823,Z1823⟩,⟨(R u116 Z2590 116),Z6448,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3696,(R Z7491 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4114,Z7667,(R u74 (R u65 Z70 65) 74)⟩,⟨Z1129,(R Z5115 u84 84),Z1129,Z1129⟩,⟨(R Z2054 u56 56),Z5666,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z2940 57),Z6793,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4405 u29 29) u93 93) u117 117),Z7800,(R u71 Z327 71)⟩,⟨Z1370,Z5245,Z1370,Z1370⟩,⟨Z2247,(R Z5791 u109 109),Z2247,Z2247⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6878,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z625 u29 29),(R Z4716 u117 117),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1718,Z5457,Z1718,Z1718⟩,⟨(R u63 Z2415 63),Z6172,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3517,Z7224,Z3517,Z3517⟩⟩,⟨⟨(R Z888 u26 26),Z5002,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1859,(R (R (R Z5560 u29 29) u93 93) u109 109),Z1859,Z1859⟩,⟨(R u116 Z2644 116),Z6512,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3759,(R (R Z7526 u28 28) u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z164,(R Z4162 u84 84),Z7705,Z164⟩,⟨(R u71 Z1169 71),(R Z5136 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2147,Z5693,Z2147,Z2147⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6813 u104 104),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R Z4455 u117 117),Z7829,(R u16 (R u7 Z343 7) 16)⟩,⟨(R u90 Z1421 90),Z5271,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2269,(R Z5839 u117 117),Z2269,Z2269⟩,⟨Z3326,Z6962,Z3326,Z3326⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z4925,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1755,(R Z5483 u109 109),Z1755,Z1755⟩,⟨(R u16 Z2467 16),Z6248,(R u16 Z2467 16),(R u16 Z2467 16)⟩,⟨Z3575,Z7262,Z3575,Z3575⟩⟩,⟨⟨(R Z964 u84 84),Z5024,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1920 u117 117),Z5589,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6588,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3805,Z7561,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R Z7600 u104 104),(R u65 Z21 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5062 u84 84),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z1973 u104 104),Z5618,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z6688 u104 104),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨Z270,(R (R Z4313 u29 29) u93 93),(R Z7748 u28 28),Z270⟩,⟨Z1222,(R (R Z5179 u84 84) u117 117),Z1222,Z1222⟩,⟨Z2207,(R Z5734 u117 117),Z2207,Z2207⟩,⟨(R Z3069 u127 127),(R (R Z6843 u28 28) u104 104),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z4531,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨Z1608,(R (R Z5420 u29 29) u93 93),Z1608,Z1608⟩,⟨Z2313,Z5980,Z2313,Z2313⟩,⟨Z3425,(R Z6997 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u16 Z773 16),(R (R Z4967 u29 29) u93 93),(R u16 Z773 16),(R u16 Z773 16)⟩,⟨Z1802,(R (R Z5523 u29 29) u93 93),Z1802,Z1802⟩,⟨(R u121 Z2548 121),Z6392,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3656,(R Z7333 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4050 u84 84),Z7634,(R u1 Z39 1)⟩,⟨Z1102,(R Z5100 u84 84),Z1102,Z1102⟩,⟨(R u71 Z2018 71),Z5645,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6755,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4384 u29 29) u93 93),Z7776,(R u7 Z314 7)⟩,⟨(R u90 (R u74 Z1328 74) 90),(R (R Z5229 u29 29) u93 93),(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨Z2235,(R Z5766 u109 109),Z2235,Z2235⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z6863,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u16 (R u12 Z551 12) 16),(R Z4606 u117 117),(R u16 (R u12 Z551 12) 16),(R u16 (R u12 Z551 12) 16)⟩,⟨(R u1 Z1675 1),Z5438,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 Z2386 126),Z6048,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3489,Z7031,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z849 65),Z4985,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1831,(R (R Z5544 u29 29) u93 93),Z1831,Z1831⟩,⟨Z2613,Z6464,Z2613,Z2613⟩,⟨Z3712,(R Z7502 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4130 u84 84),Z7682,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5119 u84 84) u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2086 57),(R Z5672 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2947 57),Z6798,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4414 u29 29) u93 93),(R Z7809 u104 104),(R u71 Z331 71)⟩,⟨Z1375,Z5252,Z1375,Z1375⟩,⟨(R u12 Z2251 12),Z5797,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u126 Z3303 126),Z6905,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4908 u84 84),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1729,Z5462,Z1729,Z1729⟩,⟨(R (R Z2448 u109 109) u127 127),Z6192,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3524,Z7244,Z3524,Z3524⟩⟩,⟨⟨(R u90 Z908 90),Z5007,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1871,(R (R Z5566 u29 29) u93 93),Z1871,Z1871⟩,⟨(R u116 Z2648 116),Z6532,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3776,Z7531,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4182 u84 84),(R Z7713 u104 104),(R (R Z191 u76 76) u84 84)⟩,⟨(R u71 Z1175 71),(R Z5142 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2161 u10 10),Z5708,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨Z3018,Z6818,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z366 71),Z4474,Z7837,(R u71 Z366 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5277 u109 109),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2274,(R Z5858 u117 117),Z2274,Z2274⟩,⟨Z3339,(R Z6972 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z719 7),(R Z4929 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1760,Z5489,Z1760,Z1760⟩,⟨Z2486,Z6264,Z2486,Z2486⟩,⟨Z3609,Z7268,Z3609,Z3609⟩⟩,⟨⟨Z969,(R Z5030 u109 109),Z969,Z969⟩,⟨Z1924,Z5593,Z1924,Z1924⟩,⟨Z2723,Z6604,Z2723,Z2723⟩,⟨Z3823,Z7574,Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3835,(R Z7588 u28 28),(R u1 Z6 1)⟩,⟨(R (R Z992 u28 28) u52 52),Z5037,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1931,Z5601,Z1931,Z1931⟩,⟨(R Z2741 u61 61),Z6632,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4206,Z7729,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1193,(R Z5150 u84 84),Z1193,Z1193⟩,⟨Z2173,(R Z5713 u117 117),Z2173,Z2173⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6828,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4485,Z7850,(R u74 (R u65 Z415 65) 74)⟩,⟨(R u63 Z1560 63),(R Z5287 u109 109),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2285,Z5902,Z2285,Z2285⟩,⟨Z3372,Z6978,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4952 u29 29) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1765,(R (R Z5510 u29 29) u93 93),Z1765,Z1765⟩,⟨(R (R Z2505 u80 80) u104 104),Z6284,(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨Z3616,Z7275,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3878,Z7608,(R u65 Z27 65)⟩,⟨Z1078,(R (R Z5069 u84 84) u117 117),Z1078,Z1078⟩,⟨(R u7 Z1981 7),(R Z5625 u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2825,Z6719,Z2825,Z2825⟩⟩,⟨⟨Z289,Z4330,(R Z7755 u28 28),Z289⟩,⟨Z1235,Z5210,Z1235,Z1235⟩,⟨Z2219,(R Z5743 u117 117),Z2219,Z2219⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6849,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u12 Z499 12),Z4554,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1650,(R (R Z5425 u29 29) u93 93),Z1650,Z1650⟩,⟨Z2348,Z6000,Z2348,Z2348⟩,⟨Z3441,Z7003,Z3441,Z3441⟩⟩,⟨⟨(R u16 Z782 16),(R (R Z4972 u29 29) u93 93),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1815,(R (R (R Z5528 u29 29) u93 93) u117 117),Z1815,Z1815⟩,⟨(R Z2582 u52 52),Z6416,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3666,Z7364,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4077,(R Z7649 u28 28),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1114,(R (R (R Z5106 u29 29) u84 84) u93 93),Z1114,Z1114⟩,⟨(R Z2024 u104 104),Z5657,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u120 Z2913 120),Z6760,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4394 u29 29) u93 93),Z7784,(R u71 Z319 71)⟩,⟨Z1358,Z5236,Z1358,Z1358⟩,⟨Z2240,Z5774,Z2240,Z2240⟩,⟨(R u126 Z3202 126),(R Z6869 u104 104),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z599,Z4650,Z599,Z599⟩,⟨(R u65 Z1698 65),(R Z5446 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2394 126),Z6068,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3503,Z7204,Z3503,Z3503⟩⟩,⟨⟨Z859,Z4992,Z859,Z859⟩,⟨Z1846,(R (R (R Z5551 u29 29) u93 93) u109 109),Z1846,Z1846⟩,⟨Z2633,Z6484,Z2633,Z2633⟩,⟨Z3733,Z7513,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4146 u84 84),(R Z7693 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5125 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),(R Z5681 u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2957 121),Z6805,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z4431,Z7819,(R u16 (R u7 Z336 7) 16)⟩,⟨Z1386,(R Z5260 u109 109),Z1386,Z1386⟩,⟨Z2256,(R Z5817 u109 109),Z2256,Z2256⟩,⟨Z3318,Z6920,Z3318,Z3318⟩⟩,⟨⟨(R u16 Z667 16),(R Z4914 u84 84),(R u16 Z667 16),(R u16 Z667 16)⟩,⟨Z1744,Z5471,Z1744,Z1744⟩,⟨(R (R Z2453 u109 109) u127 127),Z6212,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3545,(R (R Z7252 u28 28) u104 104),Z3545,Z3545⟩⟩,⟨⟨Z922,Z5014,Z922,Z922⟩,⟨Z1893,(R (R (R Z5573 u29 29) u93 93) u117 117),Z1893,Z1893⟩,⟨Z2665,(R Z6556 u28 28),Z2665,Z2665⟩,⟨Z3784,Z7539,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3860,(R (R Z7592 u28 28) u104 104),(R u1 Z14 1)⟩,⟨Z1023,(R Z5043 u117 117),Z1023,Z1023⟩,⟨Z1948,Z5608,Z1948,Z1948⟩,⟨(R u62 Z2777 62),Z6652,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4218,(R (R Z7736 u28 28) u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1205 u56 56),(R Z5158 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2183 u122 122),(R Z5725 u109 109),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z3033 57),Z6833,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4498 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1600 u93 93),Z5296,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2293 u76 76),Z5930,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3382,Z6986,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z749 71),Z4956,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1787,(R (R Z5514 u29 29) u93 93),Z1787,Z1787⟩,⟨(R u57 Z2512 57),Z6360,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3633,Z7282,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3882,(R Z7618 u104 104),(R u65 Z31 65)⟩,⟨Z1082,(R Z5090 u84 84),Z1082,Z1082⟩,⟨(R u7 Z1990 7),(R Z5630 u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 Z2839 63),Z6724,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z294,Z4346,(R Z7763 u28 28),Z294⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5222 u29 29) u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2223,Z5754,Z2223,Z2223⟩,⟨(R u116 Z3115 116),Z6853,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z535,Z4570,Z535,Z535⟩,⟨(R (R Z1656 u80 80) u94 94),Z5431,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u62 Z2358 62),(R Z6009 u104 104),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3447,Z7012,Z3447,Z3447⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4977 u29 29) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1819,(R (R Z5535 u29 29) u93 93),Z1819,Z1819⟩,⟨(R Z2586 u52 52),(R Z6432 u104 104),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3690,Z7384,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4098,Z7659,(R u65 Z67 65)⟩,⟨(R Z1126 u94 94),(R (R (R Z5110 u29 29) u84 84) u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2051 u56 56),Z5663,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u57 Z2935 57),Z6775,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4402 u29 29) u93 93),Z7793,(R u71 Z324 71)⟩,⟨(R Z1363 u28 28),Z5240,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2244,(R Z5784 u117 117),Z2244,Z2244⟩,⟨(R u63 Z3230 63),(R Z6874 u104 104),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R Z620 u29 29),Z4674,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u65 Z1704 65),Z5452,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u63 Z2404 63),(R Z6084 u104 104),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3510,(R Z7217 u28 28),Z3510,Z3510⟩⟩,⟨⟨Z880,Z4997,Z880,Z880⟩,⟨Z1853,(R (R (R Z5555 u29 29) u93 93) u117 117),Z1853,Z1853⟩,⟨(R u116 Z2640 116),Z6504,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3754,(R Z7522 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4154 u84 84),Z7699,(R u12 Z156 12)⟩,⟨(R u71 Z1163 71),(R (R Z5130 u84 84) u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2131 u109 109),Z5688,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2961 121),Z6810,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4442,(R Z7824 u104 104),(R u7 Z340 7)⟩,⟨Z1391,Z5266,Z1391,Z1391⟩,⟨(R u12 Z2260 12),(R (R Z5824 u109 109) u117 117),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3322,(R Z6954 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4922,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1751,Z5476,Z1751,Z1751⟩,⟨Z2459,Z6232,Z2459,Z2459⟩,⟨Z3551,Z7258,Z3551,Z3551⟩⟩,⟨⟨Z942,Z5019,Z942,Z942⟩,⟨Z1898,(R (R (R Z5582 u29 29) u93 93) u117 117),Z1898,Z1898⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6576,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3792,Z7548,Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3864,Z7597,(R u1 Z18 1)⟩,⟨(R Z1049 u29 29),(R (R (R Z5059 u29 29) u84 84) u93 93),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1968,(R Z5613 u117 117),Z1968,Z1968⟩,⟨(R u62 Z2790 62),Z6672,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z267,Z4234,(R (R Z7743 u28 28) u104 104),Z267⟩,⟨Z1210,(R (R Z5170 u84 84) u109 109),Z1210,Z1210⟩,⟨Z2198,(R Z5730 u109 109),Z2198,Z2198⟩,⟨(R u121 Z3058 121),(R Z6840 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R Z4524 u109 109),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨(R Z1604 u127 127),(R Z5308 u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2304,Z5964,Z2304,Z2304⟩,⟨Z3388,(R Z6994 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u16 (R u12 Z764 12) 16),Z4960,(R u16 (R u12 Z764 12) 16),(R u16 (R u12 Z764 12) 16)⟩,⟨Z1791,(R (R Z5519 u29 29) u93 93),Z1791,Z1791⟩,⟨(R u121 Z2541 121),Z6380,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3645,Z7314,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z35,Z3939,Z7627,Z35⟩,⟨Z1089,(R Z5095 u84 84),Z1089,Z1089⟩,⟨(R u7 Z1996 7),Z5636,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2848 u56 56),Z6750,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z298,(R (R Z4376 u29 29) u93 93),Z7770,Z298⟩,⟨(R u90 Z1316 90),(R (R Z5226 u29 29) u93 93),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2230,(R Z5761 u109 109),Z2230,Z2230⟩,⟨(R u62 Z3191 62),Z6859,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z543 u76 76),Z4595,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u1 Z1666 1),(R Z5435 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2365 62),Z6028,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3473,(R Z7022 u104 104),Z3473,Z3473⟩⟩,⟨⟨(R u65 Z843 65),Z4982,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1825,(R (R Z5540 u29 29) u93 93),Z1825,Z1825⟩,⟨(R u116 Z2598 116),Z6452,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3707,Z7494,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4115,(R Z7673 u104 104),(R u65 Z71 65)⟩,⟨(R u7 Z1132 7),(R Z5116 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2055 u56 56),Z5667,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2941 57),Z6794,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4406 u29 29) u93 93) u117 117),Z7802,(R u71 Z328 71)⟩,⟨Z1372,Z5247,Z1372,Z1372⟩,⟨Z2248,(R (R Z5792 u109 109) u117 117),Z2248,Z2248⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6880,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4904 u84 84),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1723,Z5458,Z1723,Z1723⟩,⟨Z2423,Z6180,Z2423,Z2423⟩,⟨Z3519,Z7227,Z3519,Z3519⟩⟩,⟨⟨(R u90 Z895 90),Z5003,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u116 Z1860 116),(R (R (R Z5561 u29 29) u93 93) u109 109),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2645 116),(R Z6516 u104 104),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3762,(R Z7527 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4166 u84 84),(R Z7707 u104 104),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1171 71),(R Z5138 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2157,(R Z5694 u117 117),Z2157,Z2157⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6814,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),Z4463,(R Z7833 u104 104),(R u7 Z344 7)⟩,⟨(R u90 Z1424 90),Z5272,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2270,(R Z5843 u117 117),Z2270,Z2270⟩,⟨Z3328,Z6965,Z3328,Z3328⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z4926,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1757,(R (R Z5484 u109 109) u117 117),Z1757,Z1757⟩,⟨(R u16 Z2472 16),Z6252,(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3577,Z7265,Z3577,Z3577⟩⟩,⟨⟨(R Z966 u84 84),(R Z5025 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5590 u109 109),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u116 Z2706 116),Z6589,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3806,Z7563,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,Z7601,(R u65 Z22 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5063 u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z1974 u104 104),Z5619,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6700,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨Z271,(R (R Z4316 u29 29) u93 93),(R (R Z7749 u28 28) u104 104),Z271⟩,⟨(R u120 Z1223 120),(R Z5181 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2210,Z5736,Z2210,Z2210⟩,⟨Z3071,(R Z6844 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),Z4533,(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨(R u16 Z1609 16),(R (R Z5421 u29 29) u93 93),(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨(R Z2316 u61 61),Z5984,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3427,(R Z6998 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u16 Z774 16),(R (R Z4968 u29 29) u93 93),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1805,(R (R (R Z5524 u29 29) u93 93) u109 109),Z1805,Z1805⟩,⟨(R Z2556 u117 117),Z6400,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3658,Z7337,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4062,Z7637,(R u1 Z41 1)⟩,⟨Z1103,(R (R (R Z5102 u29 29) u84 84) u93 93),Z1103,Z1103⟩,⟨(R u71 Z2019 71),(R Z5648 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6756,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4390 u29 29) u93 93) u109 109),(R Z7777 u104 104),(R u7 Z315 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5230 u29 29) u93 93),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2236,Z5768,Z2236,Z2236⟩,⟨(R u126 Z3195 126),(R Z6864 u104 104),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u16 (R u12 Z553 12) 16),(R Z4607 u117 117),(R u16 (R u12 Z553 12) 16),(R u16 (R u12 Z553 12) 16)⟩,⟨(R u65 Z1689 65),(R Z5439 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2388 126),Z6052,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3491,Z7179,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z851 65),Z4986,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1833,(R (R Z5545 u29 29) u93 93),Z1833,Z1833⟩,⟨Z2626,Z6468,Z2626,Z2626⟩,⟨Z3713,Z7503,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4136 u29 29) u84 84) u93 93),(R Z7688 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5120 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2089 57),Z5673,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6799,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4415 u29 29) u93 93),(R Z7811 u104 104),(R u71 Z332 71)⟩,⟨Z1376,(R Z5254 u117 117),Z1376,Z1376⟩,⟨(R u12 Z2252 12),(R Z5798 u117 117),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6906,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z652,(R Z4909 u84 84),Z652,Z652⟩,⟨Z1734,(R Z5465 u109 109),Z1734,Z1734⟩,⟨(R Z2449 u109 109),(R Z6196 u28 28),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3525,(R Z7248 u28 28),Z3525,Z3525⟩⟩,⟨⟨Z909,(R Z5008 u117 117),Z909,Z909⟩,⟨Z1876,(R (R Z5567 u29 29) u93 93),Z1876,Z1876⟩,⟨(R u116 Z2649 116),(R Z6536 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3778,Z7532,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4184 u84 84),Z7719,(R (R Z192 u76 76) u84 84)⟩,⟨Z1182,(R Z5143 u84 84),Z1182,Z1182⟩,⟨(R Z2162 u10 10),(R Z5709 u109 109),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6819 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z387,Z4475,Z7839,Z387⟩,⟨(R u62 Z1515 62),Z5278,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2276,Z5874,Z2276,Z2276⟩,⟨Z3341,Z6973,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z720 7),Z4930,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1761,Z5492,Z1761,Z1761⟩,⟨(R Z2501 u104 104),Z6268,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3610,Z7271,Z3610,Z3610⟩⟩,⟨⟨Z971,(R Z5031 u109 109),Z971,Z971⟩,⟨Z1925,(R Z5594 u117 117),Z1925,Z1925⟩,⟨Z2729,(R Z6612 u104 104),Z2729,Z2729⟩,⟨Z3824,(R Z7578 u28 28),Z3824,Z3824⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40966 ok40966)
