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
private def s35236 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342703) (lf 108863999836230) (lf 57349)) (node (lf 1333088032240467976) (lf 918820090991345692) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 44535388872717) (lf 123151745499200) (lf 44535388872717) (lf 44535388872717)) (node (lf 61030076604459) (lf 1130534363252768862) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 614411) (lf 94560953106443) (lf 614411) (lf 614411)) (node (lf 11215841098488869093392) (lf 1008906378532012072) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14564368581) (lf 1008918473831350348) (lf 14564368581) (lf 14564368581)) (node (lf 8121147495) (lf 7969885227341442498568) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013723795) (lf 6040322059) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 1008900880973955116) (lf 1564735) (lf 1564735)) (node (lf 1008925627905638600) (lf 138001460928574) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3244301) (lf 8191102048734865047574) (lf 3244301) (lf 3244301))) (node (node (lf 12819095703) (lf 1117010364392734806) (lf 12819095703) (lf 12819095703)) (node (lf 56629748359235) (lf 900819988146356278) (lf 56629748359235) (lf 56629748359235)) (node (lf 141302345490649) (lf 1130507971080994852) (lf 141302345490649) (lf 141302345490649)) (node (lf 3211591) (lf 8781623046772594769956) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597575) (lf 3219847) (lf 972881979022901310) (lf 1597575)) (node (lf 24741897609229) (lf 900805694495195164) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376005711) (lf 7896125307828606435400) (lf 6376005711) (lf 6376005711)) (node (lf 1941677) (lf 7305586267904576503816) (lf 1941677) (lf 1941677))) (node (node (lf 112711552835717) (lf 126452897726504) (lf 112711552835717) (lf 112711552835717)) (node (lf 1515685) (lf 963880277192015912) (lf 1515685) (lf 1515685)) (node (lf 122610110881991) (lf 116555346821204) (lf 122610110881991) (lf 122610110881991)) (node (lf 206716307161204) (lf 7969669056758351577100) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 118209782145171) (lf 954873081225707592) (lf 118209782145171) (lf 118209782145171)) (node (lf 1441187619047702576) (lf 8265060173910305767468) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 12765570287405265141786) (lf 74774643081224) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3490077) (lf 8781532967083465801750) (lf 3490077) (lf 3490077))) (node (node (lf 10625756967207314882576) (lf 1117015861950873696) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 1646665) (lf 8412679167994082541622) (lf 1646665) (lf 1646665)) (node (lf 1035953273856082082) (lf 1130534359494672422) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3244369) (lf 855775194034716710) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1122437) (lf 117656804573195) (lf 1071965570347958342) (lf 1122437)) (node (lf 1062946280693907596) (lf 9150539909450900865052) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 53331750395977) (lf 8412679177889687191624) (lf 53331750395977) (lf 53331750395977)) (node (lf 1958125) (lf 7231871349203642138632) (lf 1958125) (lf 1958125))) (node (node (lf 1302667) (lf 918828891312324652) (lf 1302667) (lf 1302667)) (node (lf 135802505339063) (lf 1035944469373550632) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798001593970114710) (lf 8412724221582542372950) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105581) (lf 7453250294686092181516) (lf 2105581) (lf 2105581))) (node (node (lf 6107160603) (lf 109960491778120) (lf 6107160603) (lf 6107160603)) (node (lf 15235342531) (lf 963864885371519020) (lf 15235342531) (lf 15235342531)) (node (lf 14832804045) (lf 1130534357749841932) (lf 14832804045) (lf 14832804045)) (node (lf 3195179) (lf 855785094605422618) (lf 3195179) (lf 3195179))) (node (node (lf 8338730055520019054755) (lf 85766202261532) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564270279) (lf 1035927976967716918) (lf 14564270279) (lf 14564270279)) (node (lf 65428391780391) (lf 1130522265537675312) (lf 65428391780391) (lf 65428391780391)) (node (lf 3440987) (lf 1071957877793341482) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1368199) (lf 963856087935844363) (lf 1368199) (lf 1368199)) (node (lf 12819243183) (lf 9150611967044938924060) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 1117002666804592712) (lf 14295916691) (lf 14295916691)) (node (lf 13651122103079349665842) (lf 891813890416492552) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 3288473609) (lf 954863185621057590) (lf 3288473609) (lf 3288473609)) (node (lf 4228358171) (lf 125351439925288) (lf 4228358171) (lf 4228358171)) (node (lf 5973385289) (lf 126450951569498) (lf 5973385289) (lf 5973385289)) (node (lf 3187075) (lf 7231979437793722482700) (lf 3187075) (lf 3187075))) (node (node (lf 14832345229) (lf 116554273030155) (lf 14832345229) (lf 14832345229)) (node (lf 125907840311491) (lf 918834384642506806) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025162911) (lf 1130494776270176282) (lf 123710025162911) (lf 123710025162911)) (node (lf 3522871) (lf 7305703376888051138596) (lf 3522871) (lf 3522871))) (node (node (lf 56628003282983) (lf 774704903854850076) (lf 56628003282983) (lf 56628003282983)) (node (lf 113263389532354) (lf 1035940071326974016) (lf 113263389532354) (lf 113263389532354)) (node (lf 135805189808295) (lf 1130534361105285182) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457381) (lf 7969876242132420296752) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 548875) (lf 3424627) (lf 999910180299456586) (lf 548875)) (node (lf 7181017131) (lf 1008892084880932892) (lf 7181017131) (lf 7181017131)) (node (lf 100344827939109294114897932) (lf 136347495645248) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13355938164705535279146) (lf 6272523563778688778248) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1663115) (lf 109955994943495) (lf 1663115) (lf 1663115)) (node (lf 11879686289) (lf 109955995140136) (lf 11879686289) (lf 11879686289)) (node (lf 52232775721031) (lf 9150611993433217990732) (lf 52232775721031) (lf 52232775721031)) (node (lf 974935) (lf 8191264170624869285896) (lf 974935) (lf 974935))) (node (node (lf 1286291) (lf 125351036977163) (lf 1286291) (lf 1286291)) (node (lf 516151) (lf 1116987273641459756) (lf 516151) (lf 516151)) (node (lf 1117015867454554312) (lf 1130485978969063432) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3211535) (lf 891813891356016662) (lf 3211535) (lf 3211535))) (node (node (lf 4362330141) (lf 123154631229530) (lf 4362330141) (lf 4362330141)) (node (lf 98531217785703672605851654) (lf 8412634131997808754742) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140752589668572) (lf 1130525563267301412) (lf 140752589668572) (lf 140752589668572)) (node (lf 3408201) (lf 7305703377987562766374) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1335443) (lf 3441021) (lf 891820483728162884) (lf 1335443)) (node (lf 59926672416805) (lf 918820091930968092) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449731147) (lf 8486421118188385828936) (lf 7449731147) (lf 7449731147)) (node (lf 1957999) (lf 828747002958528520) (lf 1957999) (lf 1957999))) (node (node (lf 7527046280383705464964) (lf 7113867275) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 30239992635415) (lf 1035937872303685672) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441649815) (lf 1008922871877861460) (lf 119311441649815) (lf 119311441649815)) (node (lf 17249018073) (lf 7453178237092054122508) (lf 17249018073) (lf 17249018073))) (node (node (lf 963870385950048390) (lf 963880280480464968) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 5570601027) (lf 9150503889449974857772) (lf 5570601027) (lf 5570601027)) (node (lf 6241869901) (lf 1130534357481406472) (lf 6241869901) (lf 6241869901)) (node (lf 3178789) (lf 972859988790345750) (lf 3178789) (lf 3178789))) (node (node (lf 6644080675) (lf 125351439925259) (lf 6644080675) (lf 6644080675)) (node (lf 48933703852103) (lf 1008906378532306998) (lf 48933703852103) (lf 48933703852103)) (node (lf 13134604257418382426148) (lf 1130511270018580522) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3375445) (lf 7969876236634862157862) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11074117765) (lf 774704900767711239) (lf 8191327257303536304202) (lf 11074117765)) (node (lf 3288719403) (lf 963856089278496796) (lf 3288719403) (lf 3288719403)) (node (lf 12396576851988690042896) (lf 1008916274136957000) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2105521) (lf 8191102041038283653128) (lf 2105521) (lf 2105521))) (node (node (lf 1433735) (lf 1026915282100977708) (lf 1433735) (lf 1433735)) (node (lf 105015642841239) (lf 117654858416168) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426882133) (lf 8486529212276024311894) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986864223) (lf 7010555458514021908492) (lf 7986864223) (lf 7986864223))) (node (node (lf 86871888846986) (lf 954875280517398604) (lf 86871888846986) (lf 86871888846986)) (node (lf 1613893) (lf 1035922479141044268) (lf 1613893) (lf 1613893)) (node (lf 1826911) (lf 1130496975025029142) (lf 1826911) (lf 1826911)) (node (lf 3375405) (lf 8191210137324945391642) (lf 3375405) (lf 3375405))) (node (node (lf 55528088969221) (lf 85767947091996) (lf 55528088969221) (lf 55528088969221)) (node (lf 13490495625) (lf 963880277192015936) (lf 13490495625) (lf 13490495625)) (node (lf 13208400242012121219110) (lf 138001998348358) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3178845) (lf 8781623050071129653290) (lf 3178845) (lf 3178845)))) (node (node (node (lf 4899282953) (lf 1008892084880637963) (lf 4899282953) (lf 4899282953)) (node (lf 16040452267) (lf 819749693805658152) (lf 16040452267) (lf 16040452267)) (node (lf 1744981) (lf 8412670172889455689804) (lf 1744981) (lf 1744981)) (node (lf 2023603) (lf 7231979435594699227144) (lf 2023603) (lf 2023603))) (node (node (lf 5436219409) (lf 1026920779659116598) (lf 5436219409) (lf 5436219409)) (node (lf 4228210715) (lf 819749694476828716) (lf 4228210715) (lf 4228210715)) (node (lf 8120967257) (lf 1026943867457142880) (lf 8120967257) (lf 8120967257)) (node (lf 3318163) (lf 7969849200743446724620) (lf 3318163) (lf 3318163))) (node (node (lf 253975) (lf 1035944471588290644) (lf 253975) (lf 253975)) (node (lf 125908377215173) (lf 1008906378532094006) (lf 125908377215173) (lf 125908377215173)) (node (lf 123160269275294) (lf 1130507970409906202) (lf 123160269275294) (lf 123160269275294)) (node (lf 3506491) (lf 972878685588357156) (lf 3506491) (lf 3506491))) (node (node (lf 88859811120685952419553286) (lf 9150359765465805717532) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 112163810721930) (lf 116554273030208) (lf 112163810721930) (lf 112163810721930)) (node (lf 2040039) (lf 138001997496390) (lf 2040039) (lf 2040039)) (node (lf 3408231) (lf 8781623053369664536624) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1106053) (lf 3375481) (lf 1071978769453793374) (lf 1106053)) (node (lf 96218878664867) (lf 1116978477548437532) (lf 96218878664867) (lf 96218878664867)) (node (lf 990904631520952460) (lf 1117015860944044096) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7315742821) (lf 7453115184498247565320) (lf 7315742821) (lf 7315742821))) (node (node (lf 81000833945388945089052676) (lf 112155286634507) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1499315) (lf 6040322088) (lf 1499315) (lf 1499315)) (node (lf 47834326425623) (lf 8265105231896812109908) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986667575) (lf 8191327221019652587528) (lf 7986667575) (lf 7986667575))) (node (node (lf 1745029) (lf 7114063883) (lf 1745029) (lf 1745029)) (node (lf 12819284126) (lf 8265042159511796252716) (lf 12819284126) (lf 12819284126)) (node (lf 52232909905995) (lf 1130496974085505032) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326223) (lf 7231979443291280621590) (lf 3326223) (lf 3326223))) (node (node (lf 794653) (lf 7114276875) (lf 794653) (lf 794653)) (node (lf 127008023060679) (lf 954863182601158710) (lf 127008023060679) (lf 127008023060679)) (node (lf 6913040483) (lf 138001058676774) (lf 6913040483) (lf 6913040483)) (node (lf 3195211) (lf 891813892429758502) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1089541) (lf 3359103) (lf 972885277557784644) (lf 1089541)) (node (lf 90673421238059478307602444) (lf 918820093004709916) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13893198023) (lf 954873078205808712) (lf 13893198023) (lf 13893198023)) (node (lf 7449960527) (lf 6493992579054663139336) (lf 7449960527) (lf 7449960527))) (node (node (lf 385055) (lf 136347495235595) (lf 385055) (lf 385055)) (node (lf 11437260579116744491030) (lf 112156226453544) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 135804653068487) (lf 9150611997831264501844) (lf 135804653068487) (lf 135804653068487)) (node (lf 1153058410315055288) (lf 7969732107153134878732) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 729111) (lf 1008916274136809479) (lf 729111) (lf 729111)) (node (lf 5570650179) (lf 8412670155297269645356) (lf 5570650179) (lf 5570650179)) (node (lf 6510321693) (lf 1130494775330652172) (lf 6510321693) (lf 6510321693)) (node (lf 3227943) (lf 828753601236353050) (lf 3227943) (lf 3227943))) (node (node (lf 11476967587) (lf 1117019160485757030) (lf 11476967587) (lf 11476967587)) (node (lf 44535120437257) (lf 1116992771199811638) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676963) (lf 1130522265135022122) (lf 15906676963) (lf 15906676963)) (node (lf 3490133) (lf 8191327237512327004198) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221798021) (lf 900805696441352220) (lf 8781650096957661364312) (lf 13221798021)) (node (lf 3154468903) (lf 1035913683048022044) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 8412724213885960978504) (lf 1728595) (lf 1728595)) (node (lf 958547) (lf 8781415865796572561416) (lf 958547) (lf 958547))) (node (node (lf 1695919) (lf 1116987274648551468) (lf 1695919) (lf 1695919)) (node (lf 9076653869361651925158) (lf 126450683035688) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288983) (lf 1117010363385987158) (lf 6510288983) (lf 6510288983)) (node (lf 210014640652382) (lf 7969786150348663422988) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1946378253) (lf 1026932871938015243) (lf 1946378253) (lf 1946378253)) (node (lf 55531042054213) (lf 1008900881645305900) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510338127) (lf 1130511268676403222) (lf 6510338127) (lf 6510338127)) (node (lf 3522861) (lf 7305658340891777351716) (lf 3522861) (lf 3522861))) (node (node (lf 125905692565667) (lf 85769020833820) (lf 125905692565667) (lf 125905692565667)) (node (lf 50032947060803) (lf 1035937872303685696) (lf 50032947060803) (lf 50032947060803)) (node (lf 15504007367) (lf 138003608961118) (lf 15504007367) (lf 15504007367)) (node (lf 3318163) (lf 972878686393663536) (lf 3318163) (lf 3318163)))) (node (node (node (lf 900799099506311300) (lf 1035913685262712860) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1450033) (lf 94564040146984) (lf 1450033) (lf 1450033)) (node (lf 12544308438262711230546) (lf 963882477557563468) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1859795) (lf 8191210127429340741640) (lf 1859795) (lf 1859795))) (node (node (lf 1204243) (lf 109955995140107) (lf 1204243) (lf 1204243)) (node (lf 1414164371881672730) (lf 8412535047308448284716) (lf 1414164371881672730) (lf 1414164371881672730)) (node (lf 136903762043093) (lf 1117015860944126048) (lf 136903762043093) (lf 136903762043093)) (node (lf 3514795) (lf 7010456384819777716246) (lf 3514795) (lf 3514795))) (node (node (lf 4228112411) (lf 1117009263874179083) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182341) (lf 1116992771199598646) (lf 125908377182341) (lf 125908377182341)) (node (lf 53332690051161) (lf 137999044706330) (lf 53332690051161) (lf 53332690051161)) (node (lf 3408193) (lf 7969849213937586257956) (lf 3408193) (lf 3408193))) (node (node (lf 819750800901554310) (lf 7822239228152575868956) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 51132727140427) (lf 116555346772032) (lf 51132727140427) (lf 51132727140427)) (node (lf 1876169) (lf 138002265931850) (lf 1876169) (lf 1876169)) (node (lf 3359083) (lf 104465953325118) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1597573) (lf 3473785) (lf 8781532989073698357310) (lf 1597573)) (node (lf 95668988559498) (lf 900805693421453340) (lf 95668988559498) (lf 95668988559498)) (node (lf 1062970472097415308) (lf 126450951569472) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7315693613) (lf 6493929528659879837704) (lf 7315693613) (lf 7315693613))) (node (node (lf 95118293082253) (lf 6040125447) (lf 95118293082253) (lf 95118293082253)) (node (lf 12282388627) (lf 7114063912) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151126) (lf 9150548947436481200212) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781943) (lf 6051207673089068548108) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838659603) (lf 136348770959424) (lf 5838659603) (lf 5838659603)) (node (lf 35738356260913) (lf 9150485875051465343020) (lf 35738356260913) (lf 35738356260913)) (node (lf 12765570287955625001034) (lf 1130511267736879112) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3490073) (lf 8191210135125922136086) (lf 3490073) (lf 3490073))) (node (node (lf 532497) (lf 1035951068658057312) (lf 532497) (lf 532497)) (node (lf 8486430125394151096454) (lf 954863183674900534) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369789635) (lf 1130514568285077542) (lf 15369789635) (lf 15369789635)) (node (lf 3457357) (lf 999900283486847014) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2483134469) (lf 3473791) (lf 8191264204709729747014) (lf 2483134469)) (node (lf 130303739125901) (lf 8265096193911231774748) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040714439) (lf 954873079279550536) (lf 16040714439) (lf 16040714439)) (node (lf 13503516619794991923246) (lf 738665111048454152) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1187975) (lf 900814492534374444) (lf 1187975) (lf 1187975)) (node (lf 11437512784544503480342) (lf 1117004865827602472) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8191327264458147414166) (lf 1026938369496268886) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1711431637323710524) (lf 7453232280287582666764) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1269787) (lf 1026930675263766600) (lf 1269787) (lf 1269787)) (node (lf 14161584323) (lf 963864884297777196) (lf 14161584323) (lf 14161584323)) (node (lf 105180088500219139439820828) (lf 1130512367516958732) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3375401) (lf 765696604417376282) (lf 3375401) (lf 3375401))) (node (node (lf 12013854883) (lf 136348502524010) (lf 12013854883) (lf 12013854883)) (node (lf 12101460473106039078920) (lf 9150593966940080570422) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15369543845) (lf 1130511270421233712) (lf 15369543845) (lf 15369543845)) (node (lf 3424599) (lf 7969786166841337839658) (lf 3424599) (lf 3424599)))) (node (node (node (lf 319495) (lf 918820090991050763) (lf 319495) (lf 319495)) (node (lf 7449468967) (lf 8486511165991677591580) (lf 7449468967) (lf 7449468967)) (node (lf 6107619411) (lf 8486529204579442917448) (lf 6107619411) (lf 6107619411)) (node (lf 974899) (lf 792708306576998408) (lf 974899) (lf 974899))) (node (node (lf 139277) (lf 100059853537291) (lf 139277) (lf 139277)) (node (lf 9076653868811560468630) (lf 1035951066443415592) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287332425) (lf 1117015860944044122) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105593) (lf 909828289194442764) (lf 2105593) (lf 2105593))) (node (node (lf 10478164998020038606860) (lf 1117004865827602439) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 97926681115941660810297348) (lf 9150611975841031946284) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6376087583) (lf 1130522263792844822) (lf 6376087583) (lf 6376087583)) (node (lf 3359031) (lf 7969759141945038684196) (lf 3359031) (lf 3359031))) (node (node (lf 125905692565637) (lf 7379472334386467536924) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291179273090748661770) (lf 963882476215304256) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577781959) (lf 1130514569895690302) (lf 16577781959) (lf 16577781959)) (node (lf 3514795) (lf 855780691592855600) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1138699) (lf 1116978477548142603) (lf 1138699) (lf 1138699)) (node (lf 26941055115281) (lf 100059853537320) (lf 26941055115281) (lf 26941055115281)) (node (lf 14564368595) (lf 1035940071327088716) (lf 14564368595) (lf 14564368595)) (node (lf 991349) (lf 7969876220142187741192) (lf 991349) (lf 991349))) (node (node (lf 1269907) (lf 116553870213131) (lf 1269907) (lf 1269907)) (node (lf 499741) (lf 918828887084367916) (lf 499741) (lf 499741)) (node (lf 123709622493385) (lf 137997837049864) (lf 123709622493385) (lf 123709622493385)) (node (lf 3227913) (lf 7969732112650693017622) (lf 3227913) (lf 3227913))) (node (node (lf 6375858207) (lf 1035945571099918422) (lf 6375858207) (lf 6375858207)) (node (lf 8412670170696942895236) (lf 900819987072614454) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6510338129) (lf 1130494776941264932) (lf 6510338129) (lf 6510338129)) (node (lf 3178821) (lf 891802891542118436) (lf 3178821) (lf 3178821))) (node (node (lf 26940786663461) (lf 8412535038512355262492) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928551710789) (lf 1026938369496236096) (lf 59928551710789) (lf 59928551710789)) (node (lf 61030211084363) (lf 138003608223824) (lf 61030211084363) (lf 61030211084363)) (node (lf 3506539) (lf 909834889216999492) (lf 3506539) (lf 3506539)))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 972886383511928902) (lf 286725)) (node (lf 1333091880732508168) (lf 954848888547180572) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 100344827939109294114947140) (lf 125351037190208) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 58830516477995) (lf 5534653800828964536328) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1155211) (lf 94567328481320) (lf 1155211) (lf 1155211)) (node (lf 11215908654132681342992) (lf 1035927976698888232) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14832804037) (lf 9150593979034708475980) (lf 14832804037) (lf 14832804037)) (node (lf 8121147479) (lf 8191246156226359771144) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161207443) (lf 123154362794048) (lf 14161207443) (lf 14161207443)) (node (lf 4362592311) (lf 1026915279751872556) (lf 4362592311) (lf 4362592311)) (node (lf 1117015867454570708) (lf 138003608412254) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3293453) (lf 6494019608349008805910) (lf 3293453) (lf 3293453))) (node (node (lf 14966579351) (lf 1117010363385823243) (lf 14966579351) (lf 14966579351)) (node (lf 56630687899719) (lf 9150485880549023481910) (lf 56630687899719) (lf 56630687899719)) (node (lf 1153045214564942040) (lf 1130512369127571492) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3227975) (lf 828755801064947750) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1204363) (lf 3375485) (lf 999903577189777470) (lf 1204363)) (node (lf 59926403964965) (lf 9150485866255372320796) (lf 59926403964965) (lf 59926403964965)) (node (lf 7449747535) (lf 918844281186779208) (lf 7449747535) (lf 7449747535)) (node (lf 15906676941) (lf 675614716265152520) (lf 15906676941) (lf 15906676941))) (node (node (lf 112711552966797) (lf 126450682626059) (lf 112711552966797) (lf 112711552966797)) (node (lf 12349489316) (lf 109957203165224) (lf 12349489316) (lf 12349489316)) (node (lf 135804653084887) (lf 1117009263874228308) (lf 135804653084887) (lf 135804653084887)) (node (lf 1693419988264583256) (lf 6272586616372495335436) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 118209782210711) (lf 954873077803057163) (lf 118209782210711) (lf 118209782210711)) (node (lf 1597507) (lf 8412634126500250615852) (lf 1597507) (lf 1597507)) (node (lf 1810525) (lf 137997836746760) (lf 1810525) (lf 1810525)) (node (lf 3522845) (lf 891795194960723990) (lf 3522845) (lf 3522845))) (node (node (lf 1335331) (lf 1117015860944044043) (lf 1335331) (lf 1335331)) (node (lf 44535120453701) (lf 8486466144289054965814) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876069) (lf 1130500274902138922) (lf 1876069) (lf 1876069)) (node (lf 3260753) (lf 7969849215037097885734) (lf 3260753) (lf 3260753)))) (node (node (node (lf 11074084997) (lf 123154362793995) (lf 8191327255104513048646) (lf 11074084997)) (node (lf 1062944631225090188) (lf 963856088204754972) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750363153) (lf 8486466154184659615816) (lf 53331750363153) (lf 53331750363153)) (node (lf 2105583) (lf 7305658325498614562824) (lf 2105583) (lf 2105583))) (node (node (lf 1433739) (lf 954857688062918700) (lf 1433739) (lf 1433739)) (node (lf 101717107859607) (lf 116555346772008) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 8486511197877514797142) (lf 1777753) (lf 1777753)) (node (lf 2105565) (lf 7969759128750899150860) (lf 2105565) (lf 2105565))) (node (node (lf 6107127827) (lf 1117002667811340360) (lf 6107127827) (lf 6107127827)) (node (lf 14161633475) (lf 9150548925446248644652) (lf 14161633475) (lf 14161633475)) (node (lf 14832803997) (lf 1130488178931875862) (lf 14832803997) (lf 14832803997)) (node (lf 3244331) (lf 909828290133966874) (lf 3244331) (lf 3244331))) (node (node (lf 1351717) (lf 900805692213231644) (lf 1351717) (lf 1351717)) (node (lf 13490512009) (lf 1116992771199942710) (lf 13490512009) (lf 13490512009)) (node (lf 61029808136231) (lf 1130525564072607792) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473755) (lf 7969849217236121141290) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1630343) (lf 85767946993675) (lf 1630343) (lf 1630343)) (node (lf 16040468655) (lf 1035913683316555804) (lf 16040468655) (lf 16040468655)) (node (lf 14430134467) (lf 7896161338824648720460) (lf 14430134467) (lf 14430134467)) (node (lf 2056439) (lf 101164197216264) (lf 2056439) (lf 2056439))) (node (node (lf 5435957257) (lf 963870384875814966) (lf 5435957257) (lf 5435957257)) (node (lf 4093992987) (lf 1117018059967332392) (lf 4093992987) (lf 4093992987)) (node (lf 8120901717) (lf 1117019159478976602) (lf 8120901717) (lf 8120901717)) (node (lf 3195139) (lf 7305766414088694906892) (lf 3195139) (lf 3195139))) (node (node (lf 120956816408716) (lf 116557561413716) (lf 120956816408716) (lf 120956816408716)) (node (lf 125908377182403) (lf 954863182198341686) (lf 125908377182403) (lf 125908377182403)) (node (lf 123160269340878) (lf 1130496975293464602) (lf 123160269340878) (lf 123160269340878)) (node (lf 3359035) (lf 7969786163542802956324) (lf 3359035) (lf 3359035))) (node (node (lf 56628540153895) (lf 8264916049926136627228) (lf 56628540153895) (lf 56628540153895)) (node (lf 927853687049044106) (lf 112157300195392) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 9076870067985174806694) (lf 1130522266879852612) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506533) (lf 891809488611885104) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 548883) (lf 3473779) (lf 118759604551760) (lf 548883)) (node (lf 7181033515) (lf 1026906483658850332) (lf 7181033515) (lf 7181033515)) (node (lf 112713566560397) (lf 1026943867054456896) (lf 112713566560397) (lf 112713566560397)) (node (lf 13355929156955920744490) (lf 6493884492663606050824) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1155085) (lf 109960223064104) (lf 1155085) (lf 1155085)) (node (lf 97318457409680) (lf 112155286831144) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232775720983) (lf 9150621000632472748108) (lf 52232775720983) (lf 52232775720983)) (node (lf 974903) (lf 972852292208951304) (lf 974903) (lf 974903))) (node (node (lf 1745043) (lf 126452897726528) (lf 1745043) (lf 1745043)) (node (lf 516143) (lf 7527172396562072010796) (lf 516143) (lf 516143)) (node (lf 52233044189259) (lf 1130488177992351752) (lf 52233044189259) (lf 52233044189259)) (node (lf 3244303) (lf 101165136740374) (lf 3244303) (lf 3244303))) (node (node (lf 532511) (lf 125351037190155) (lf 532511) (lf 532511)) (node (lf 98531217821735768226848774) (lf 8486421108292781178934) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 140752589668568) (lf 1130534359360454692) (lf 140752589668568) (lf 140752589668568)) (node (lf 3457353) (lf 7969786164642314584102) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1597587) (lf 3473789) (lf 7969885260326791331908) (lf 1597587)) (node (lf 90673421238059478307651620) (lf 8265060165114212745244) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6375989319) (lf 918844282260521032) (lf 6375989319) (lf 6375989319)) (node (lf 7449960551) (lf 7969687068957837836296) (lf 7449960551) (lf 7449960551))) (node (node (lf 7527046286980976582794) (lf 9329000488) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 34638307581975) (lf 109958276907048) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804250415255) (lf 9150593983432754987092) (lf 135804250415255) (lf 135804250415255)) (node (lf 17249018041) (lf 8191048000041778364428) (lf 17249018041) (lf 17249018041))) (node (node (lf 963870386419851398) (lf 963880280748900424) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 5033746499) (lf 7896161321232462676012) (lf 5033746499) (lf 5033746499)) (node (lf 6241869853) (lf 1130485979237498892) (lf 6241869853) (lf 6241869853)) (node (lf 3195173) (lf 999881586957221910) (lf 3195173) (lf 3195173))) (node (node (lf 2886000675) (lf 1117018060974129252) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453641) (lf 1026920777310224438) (lf 44535120453641) (lf 44535120453641)) (node (lf 13134604253569890156580) (lf 1130512369530224682) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3391829) (lf 891803991053746214) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221601413) (lf 774704900767711243) (lf 8781623067663315697738) (lf 13221601413)) (node (lf 3288719399) (lf 9150548916650155622428) (lf 3288719399) (lf 3288719399)) (node (lf 12396644407632502292496) (lf 1026930672914874440) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 140753462198448) (lf 6494019600652427411464) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 1695879) (lf 1035922481355735084) (lf 1695879) (lf 1695879)) (node (lf 105015642742935) (lf 1117010363385823272) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973401685) (lf 9150611998930776129622) (lf 5973401685) (lf 5973401685)) (node (lf 7986864191) (lf 7231916387398939181068) (lf 7986864191) (lf 7986864191))) (node (node (lf 85772310036618) (lf 112156226453515) (lf 85772310036618) (lf 85772310036618)) (node (lf 55530505150531) (lf 94565114265644) (lf 55530505150531) (lf 55530505150531)) (node (lf 53332690034775) (lf 1130500273559961622) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391789) (lf 8191327230915257237530) (lf 3391789) (lf 3391789))) (node (node (lf 10773096719422698307588) (lf 1008892084880736284) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14564270217) (lf 109957203165248) (lf 14564270217) (lf 14564270217)) (node (lf 13208400238163494748198) (lf 138002266783818) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3195229) (lf 855785096081817648) (lf 3195229) (lf 3195229)))) (node (node (node (lf 79791760605864921497911300) (lf 1008892087766876188) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12819226791) (lf 94562295316520) (lf 12819226791) (lf 12819226791)) (node (lf 51132995625029) (lf 8486457149184428113996) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056419) (lf 7305766411889671651336) (lf 2056419) (lf 2056419))) (node (node (lf 9731940489) (lf 1035927978913873974) (lf 9731940489) (lf 9731940489)) (node (lf 3422904347) (lf 7379517379178834346028) (lf 3422904347) (lf 3422904347)) (node (lf 8120901705) (lf 9150612004428334268512) (lf 8120901705) (lf 8120901705)) (node (lf 3326211) (lf 7453376395475658784780) (lf 3326211) (lf 3326211))) (node (node (lf 516127) (lf 1035944469373550603) (lf 516127) (lf 516127)) (node (lf 117111478853765) (lf 1026920777310011446) (lf 117111478853765) (lf 117111478853765)) (node (lf 1008928926440472734) (lf 1130511268944838682) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3522875) (lf 7231979450987862016036) (lf 3522875) (lf 3522875))) (node (node (lf 88859811120685952352403462) (lf 819740898383806492) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 113263322349706) (lf 1008922871206674496) (lf 113263322349706) (lf 113263322349706)) (node (lf 1892553) (lf 1130522267014070342) (lf 1892553) (lf 1892553)) (node (lf 3424615) (lf 882809992917844030) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1138821) (lf 3408249) (lf 7305793463174249873470) (lf 1138821)) (node (lf 783720904639398026) (lf 7527172387765978988572) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1062962225558880396) (lf 1035953265466703936) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7315742797) (lf 630578719991365640) (lf 7315742797) (lf 7315742797))) (node (node (lf 81000834017446539126980612) (lf 116557292929064) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466531) (lf 123151745286184) (lf 1466531) (lf 1466531)) (node (lf 65427317907527) (lf 8412679184486756958292) (lf 65427317907527) (lf 65427317907527)) (node (lf 16712130775) (lf 8781623031379431981064) (lf 16712130775) (lf 16712130775))) (node (node (lf 116558702723204) (lf 9329000512) (lf 116558702723204) (lf 116558702723204)) (node (lf 12819218590) (lf 8412616112101741101100) (lf 12819218590) (lf 12819218590)) (node (lf 52232909905947) (lf 1130500272620437512) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211543) (lf 7305766419586253045782) (lf 3211543) (lf 3211543))) (node (node (lf 4362313745) (lf 136347495645195) (lf 4362313745) (lf 4362313745)) (node (lf 127008023044291) (lf 8265096208204882935862) (lf 127008023044291) (lf 127008023044291)) (node (lf 7181475939) (lf 1130507971215212582) (lf 7181475939) (lf 7181475939)) (node (lf 3244363) (lf 909828290939273254) (lf 3244363) (lf 3244363)))) (node (node (node (lf 872488965) (lf 3383707) (lf 999906875724660804) (lf 872488965)) (node (lf 97318390292645) (lf 9150503880653881835548) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972619) (lf 8265096218100487585864) (lf 14966972619) (lf 14966972619)) (node (lf 7449960495) (lf 828752500516749320) (lf 7449960495) (lf 7449960495))) (node (node (lf 647199) (lf 136348770959400) (lf 647199) (lf 647199)) (node (lf 11437512784544503578662) (lf 1026932871938015272) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122609976533143) (lf 9150621005030519259220) (lf 122609976533143) (lf 122609976533143)) (node (lf 893021) (lf 6272640659568023879692) (lf 893021) (lf 893021))) (node (node (lf 5972877321) (lf 1008916276754251848) (lf 5972877321) (lf 5972877321)) (node (lf 6644392003) (lf 8486457131592242069548) (lf 6644392003) (lf 6644392003)) (node (lf 6241820749) (lf 1130496974353940492) (lf 6241820749) (lf 6241820749)) (node (lf 3260711) (lf 828755800259641370) (lf 3260711) (lf 3260711))) (node (node (lf 12013838499) (lf 1117019159478976523) (lf 12013838499) (lf 12013838499)) (node (lf 48933166948361) (lf 8412724203990356328502) (lf 48933166948361) (lf 48933166948361)) (node (lf 15369789637) (lf 1130525563669954602) (lf 15369789637) (lf 15369789637)) (node (lf 3539285) (lf 8781623047872106397734) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1105927) (lf 900805696709787676) (lf 1105927) (lf 1105927)) (node (lf 4228243499) (lf 85769021243420) (lf 4228243499) (lf 4228243499)) (node (lf 5839167571) (lf 8486511190180933402696) (lf 5839167571) (lf 5839167571)) (node (lf 958515) (lf 828759097586614280) (lf 958515) (lf 958515))) (node (node (lf 7600842271574581133446) (lf 1116987273641295883) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 9076653869361651925142) (lf 7114276904) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426882121) (lf 1026943867054456922) (lf 66526426882121) (lf 66526426882121)) (node (lf 210014640652350) (lf 855785093665898508) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 4093878299) (lf 1035940071326973963) (lf 4093878299) (lf 4093878299)) (node (lf 55531042086981) (lf 9150593961442522431532) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510338079) (lf 1130512368188047382) (lf 6510338079) (lf 6510338079)) (node (lf 3178801) (lf 7969741127546529169444) (lf 3178801) (lf 3178801))) (node (node (lf 15369281699) (lf 1116978477548240924) (lf 15369281699) (lf 15369281699)) (node (lf 58829979623499) (lf 109958276907072) (lf 58829979623499) (lf 58829979623499)) (node (lf 15504007335) (lf 138004682702958) (lf 15504007335) (lf 15504007335)) (node (lf 3408225) (lf 1071957878195994672) (lf 3408225) (lf 3408225)))) (node (node (node (lf 109960357789828) (lf 1035913683047514123) (lf 109960357789828) (lf 109960357789828)) (node (lf 35737416622125) (lf 1026915279751708712) (lf 35737416622125) (lf 35737416622125)) (node (lf 12544308436063486623812) (lf 9150548943038434689100) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1859763) (lf 7305793433487435923464) (lf 1859763) (lf 1859763))) (node (node (lf 1812127763) (lf 109960491499584) (lf 1812127763) (lf 1812127763)) (node (lf 1414163271698956314) (lf 819749697295401004) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 123709622509769) (lf 9150621013826612281444) (lf 123709622509769) (lf 123709622509769)) (node (lf 3547567) (lf 8191048005539336503318) (lf 3547567) (lf 3547567))) (node (node (lf 6375596059) (lf 117656804606038) (lf 6375596059) (lf 6375596059)) (node (lf 8412670172896167502018) (lf 7527172402059630149686) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6510338141) (lf 1130522264061280282) (lf 6510338141) (lf 6510338141)) (node (lf 3440961) (lf 7305793448880598712356) (lf 3440961) (lf 3440961))) (node (node (lf 1035923583015338118) (lf 7896026204447548293148) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928820162635) (lf 1117009263874179136) (lf 59928820162635) (lf 59928820162635)) (node (lf 16711983305) (lf 1130525565817438282) (lf 16711983305) (lf 16711983305)) (node (lf 3391851) (lf 972881985465417790) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1138823) (lf 3506553) (lf 891817185193279550) (lf 1138823)) (node (lf 1417261) (lf 8265042150715703230492) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 1117019159478976576) (lf 1695823) (lf 1695823)) (node (lf 7315497005) (lf 828744803935240200) (lf 7315497005) (lf 7315497005))) (node (node (lf 112710479126669) (lf 123154362794024) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416606373) (lf 136347495432232) (lf 12416606373) (lf 12416606373)) (node (lf 122610110882003) (lf 1008922871206723668) (lf 122610110882003) (lf 122610110882003)) (node (lf 16577650871) (lf 6272568601973985820684) (lf 16577650871) (lf 16577650871))) (node (node (lf 3691241495) (lf 918844284206678088) (lf 3691241495) (lf 3691241495)) (node (lf 4362592317) (lf 7822338316140471222316) (lf 4362592317) (lf 4362592317)) (node (lf 12765570287955625000986) (lf 1130512367248523272) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3162395) (lf 7305793441184017317910) (lf 3162395) (lf 3162395))) (node (node (lf 794641) (lf 1035951066443415563) (lf 794641) (lf 794641)) (node (lf 8486466154191170060422) (lf 9150539923744552026166) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15369789603) (lf 137999850012710) (lf 15369789603) (lf 15369789603)) (node (lf 3490125) (lf 1071957877524906022) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4630618117) (lf 3506559) (lf 8781560015069509140550) (lf 4630618117)) (node (lf 97318390243469) (lf 8412670146501176623132) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845519) (lf 9150539933640156676168) (lf 16040845519) (lf 16040845519)) (node (lf 16040911055) (lf 7969732104954111623176) (lf 16040911055) (lf 16040911055))) (node (node (lf 1302673) (lf 900814488306286603) (lf 1302673) (lf 1302673)) (node (lf 101717107957911) (lf 116554273030184) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061571222) (lf 1035945568885227606) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105595) (lf 828755799320117260) (lf 2105595) (lf 2105595))) (node (node (lf 1946378259) (lf 1026930672914726923) (lf 1946378259) (lf 1946378259)) (node (lf 15235326147) (lf 8265105209906579554348) (lf 15235326147) (lf 15235326147)) (node (lf 15101305045) (lf 1130514566540247052) (lf 15101305045) (lf 15101305045)) (node (lf 3408169) (lf 8191120065332397817882) (lf 3408169) (lf 3408169))) (node (node (lf 15235080355) (lf 136348770959466) (lf 15235080355) (lf 15235080355)) (node (lf 119310502125765) (lf 8486529194683838267446) (lf 119310502125765) (lf 119310502125765)) (node (lf 1062975421309026468) (lf 1130512369932877872) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3490135) (lf 855785095679164458) (lf 3490135) (lf 3490135)))) (node (node (node (lf 581639) (lf 918820095219302428) (lf 581639) (lf 581639)) (node (lf 7449600047) (lf 1008892085552283676) (lf 7449600047) (lf 7449600047)) (node (lf 102157552558725185994768402) (lf 1026930673317609544) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 811091) (lf 7969786148149640167432) (lf 811091) (lf 811091))) (node (node (lf 3288473613) (lf 100064886784054) (lf 3288473613) (lf 3288473613)) (node (lf 16711622839) (lf 123152416636968) (lf 16711622839) (lf 16711622839)) (node (lf 66526963769429) (lf 1035953265466703962) (lf 66526963769429) (lf 66526963769429)) (node (lf 17249018081) (lf 101164465651724) (lf 17249018081) (lf 17249018081))) (node (node (lf 10537361549) (lf 1117004866834595916) (lf 10537361549) (lf 10537361549)) (node (lf 112713432342723) (lf 9150620983040286703660) (lf 112713432342723) (lf 112713432342723)) (node (lf 6376054815) (lf 1130525562327777302) (lf 6376054815) (lf 6376054815)) (node (lf 3408183) (lf 8781415881189735350308) (lf 3408183) (lf 3408183))) (node (node (lf 15369281669) (lf 7527046286976412385308) (lf 15369281669) (lf 15369281669)) (node (lf 99740291233317385855918090) (lf 112156226453568) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15503777959) (lf 138001460625470) (lf 15503777959) (lf 15503777959)) (node (lf 3375461) (lf 7969849220534656024624) (lf 3375461) (lf 3375461)))) (node (node (node (lf 106507) (lf 1116978478823964700) (lf 106507) (lf 106507)) (node (lf 35737416605713) (lf 900819985864507432) (lf 35737416605713) (lf 35737416605713)) (node (lf 14832804051) (lf 112157300310092) (lf 14832804051) (lf 14832804051)) (node (lf 958565) (lf 8191237149027105013768) (lf 958565) (lf 958565))) (node (node (lf 1466515) (lf 117656804573248) (lf 1466515) (lf 1466515)) (node (lf 4362575917) (lf 954857684640202796) (lf 4362575917) (lf 4362575917)) (node (lf 136904298930389) (lf 137998776573974) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326217) (lf 828753600967917590) (lf 3326217) (lf 3326217))) (node (node (lf 10671579287) (lf 1035945568885194763) (lf 10671579287) (lf 10671579287)) (node (lf 8412670172895966150788) (lf 8265042165009354391606) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6510288977) (lf 1130496975964553252) (lf 6510288977) (lf 6510288977)) (node (lf 3195205) (lf 7969885242734605287460) (lf 3195205) (lf 3195205))) (node (node (lf 22542605918217) (lf 819740901202378780) (lf 22542605918217) (lf 22542605918217)) (node (lf 42336231399437) (lf 1035945568885194816) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030211084331) (lf 138004682096720) (lf 61030211084331) (lf 61030211084331)) (node (lf 3539307) (lf 107764488208452) (lf 3539307) (lf 3539307)))))) (node (node (node (node (node (lf 548869) (lf 3359091) (lf 111063023091786) (lf 548869)) (node (lf 1333091880732491784) (lf 963856087936139292) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 100344827939109294114947084) (lf 126450683035712) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13355938164705535475786) (lf 5682227753418909384712) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1269899) (lf 9060220968) (lf 1269899) (lf 1269899)) (node (lf 11215908654132681310224) (lf 100062672109608) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 990910679573217476) (lf 8486529206778466173004) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 8121147447) (lf 8781541966586139164680) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013756563) (lf 123151745286155) (lf 12013756563) (lf 12013756563)) (node (lf 532543) (lf 1035922479140831276) (lf 532543) (lf 532543)) (node (lf 1117012018962530504) (lf 138004682154094) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3326221) (lf 7969786155846221561878) (lf 3326221) (lf 3326221))) (node (node (lf 14966841503) (lf 123154362794074) (lf 14966841503) (lf 14966841503)) (node (lf 56630687883331) (lf 7822338321638029361206) (lf 56630687883331) (lf 56630687883331)) (node (lf 123709958095064) (lf 1130514568150859812) (lf 123709958095064) (lf 123709958095064)) (node (lf 3293511) (lf 8781415882289246978086) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335435) (lf 3391869) (lf 8191327250706466537534) (lf 1335435)) (node (lf 33538393350181) (lf 7822338307344378200092) (lf 33538393350181) (lf 33538393350181)) (node (lf 5302214727) (lf 8265060189303468556360) (lf 5302214727) (lf 5302214727)) (node (lf 15906676909) (lf 7969669054559328321544) (lf 15906676909) (lf 15906676909))) (node (node (lf 6346382602072256233604) (lf 7113867271) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1499191) (lf 1008916274136809512) (lf 1499191) (lf 1499191)) (node (lf 122610110881943) (lf 8412724220483030745172) (lf 122610110881943) (lf 122610110881943)) (node (lf 206716307144792) (lf 828747003226963980) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 819742003734659206) (lf 954873081494143048) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4765294659) (lf 8486421102795223040044) (lf 4765294659) (lf 4765294659)) (node (lf 6510321755) (lf 1130522262853320712) (lf 6510321755) (lf 6510321755)) (node (lf 3178785) (lf 7969885235038023893014) (lf 3178785) (lf 3178785))) (node (node (lf 2617548835) (lf 1035953267681312868) (lf 2617548835) (lf 2617548835)) (node (lf 48933166964805) (lf 963870382929657910) (lf 48933166964805) (lf 48933166964805)) (node (lf 59930162274341) (lf 138001058709546) (lf 59930162274341) (lf 59930162274341)) (node (lf 3342673) (lf 7305793449980110340134) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221568645) (lf 126452897726475) (lf 8781623065464292442182) (lf 13221568645)) (node (lf 1062946280693858444) (lf 8265105201110486532124) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12396644407632502292552) (lf 963880278534307912) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1958065) (lf 747672310303211528) (lf 1958065) (lf 1958065))) (node (node (lf 1695883) (lf 94564040146951) (lf 1695883) (lf 1695883)) (node (lf 135802102669479) (lf 1117009263874179112) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348821) (lf 1008923971389489238) (lf 53332287348821) (lf 53332287348821)) (node (lf 1941725) (lf 8191120057635816423436) (lf 1941725) (lf 1941725))) (node (node (lf 85232590831888008332066826) (lf 1117002668079775816) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235375299) (lf 1008900880974168108) (lf 15235375299) (lf 15235375299)) (node (lf 14832738461) (lf 1130493676490096662) (lf 14832738461) (lf 14832738461)) (node (lf 3309867) (lf 972878684917268506) (lf 3309867) (lf 3309867))) (node (node (lf 55528088969251) (lf 918820090991149084) (lf 55528088969251) (lf 55528088969251)) (node (lf 14564270277) (lf 918844280247222336) (lf 14564270277) (lf 14564270277)) (node (lf 65427854647335) (lf 1130534360165761072) (lf 65427854647335) (lf 65427854647335)) (node (lf 3490139) (lf 8781505956480817807402) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1122313) (lf 85771235835932) (lf 1122313) (lf 1122313)) (node (lf 11745452199) (lf 9150620974244193681436) (lf 11745452199) (lf 11745452199)) (node (lf 14430134419) (lf 954875277229064268) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 972878683709308936) (lf 2023651) (lf 2023651))) (node (node (lf 401425) (lf 100064618561590) (lf 401425) (lf 401425)) (node (lf 4228276267) (lf 1117019159478976552) (lf 4228276267) (lf 4228276267)) (node (lf 66526963769417) (lf 136347495776346) (lf 66526963769417) (lf 66526963769417)) (node (lf 3219847) (lf 7453340366678639755276) (lf 3219847) (lf 3219847))) (node (node (lf 1302559) (lf 1008922873824018516) (lf 1302559) (lf 1302559)) (node (lf 117111747322053) (lf 963870381587300406) (lf 117111747322053) (lf 117111747322053)) (node (lf 1008928926440472734) (lf 1130500273828397082) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3391803) (lf 855785095276511268) (lf 3391803) (lf 3391803))) (node (node (lf 88858040197222780681601030) (lf 8412490002516081475612) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 927853687049044106) (lf 1117004865827602496) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1892581) (lf 1130534361507938372) (lf 1892581) (lf 1892581)) (node (lf 3539301) (lf 972874282441506864) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 548899) (lf 3506547) (lf 999917876880851032) (lf 548899)) (node (lf 7181000739) (lf 1035913683047809052) (lf 7181000739) (lf 7181000739)) (node (lf 130305886871693) (lf 1035951066443415616) (lf 130305886871693) (lf 130305886871693)) (node (lf 13355938164155175485482) (lf 7231754255613330292744) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 42334217805837) (lf 109955994943499) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466419) (lf 116553870213160) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 1117004865827848268) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798679) (lf 999873890375827464) (lf 7986798679) (lf 7986798679))) (node (node (lf 1286277) (lf 126450682822667) (lf 1286277) (lf 1286277)) (node (lf 105015575691422) (lf 7822320301741961707564) (lf 105015575691422) (lf 105015575691422)) (node (lf 51133398278171) (lf 1130493675550572552) (lf 51133398278171) (lf 51133398278171)) (node (lf 3260687) (lf 972878684648833046) (lf 3260687) (lf 3260687))) (node (node (lf 237585) (lf 126450683035659) (lf 237585) (lf 237585)) (node (lf 98531217821735768159698950) (lf 918834386655871030) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140752589652184) (lf 1130496976098770982) (lf 140752589652184) (lf 140752589652184)) (node (lf 3490121) (lf 855785095410728998) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1597603) (lf 3506557) (lf 8191246189211708604484) (lf 1597603)) (node (lf 90673421238059478307651596) (lf 8412634117704157593628) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7449731143) (lf 9150503904843137646664) (lf 7449731143) (lf 7449731143)) (node (lf 61030076833871) (lf 8191047997842755108872) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 7527046286980775231620) (lf 136347495235591) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 65425170161703) (lf 1117002666804314152) (lf 65425170161703) (lf 65425170161703)) (node (lf 122609976631495) (lf 8486529211176512684116) (lf 122609976631495) (lf 122609976631495)) (node (lf 141303956054201) (lf 8781343810401557757964) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 7896026205551422750854) (lf 109960223211592) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 5570617411) (lf 954857685043019820) (lf 5570617411) (lf 5570617411)) (node (lf 6510321749) (lf 1130488178260787212) (lf 6510321749) (lf 6510321749)) (node (lf 3162407) (lf 8191327228716233981974) (lf 3162407) (lf 3162407))) (node (node (lf 3422904355) (lf 1117018059967332363) (lf 3422904355) (lf 3422904355)) (node (lf 48933166964745) (lf 1035927976699183158) (lf 48933166964745) (lf 48933166964745)) (node (lf 107598678076771388835266596) (lf 1130514568553513002) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3424597) (lf 7969885243834116915238) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1351813) (lf 85770967187484) (lf 999917870841004112) (lf 1351813)) (node (lf 4228259887) (lf 1008892084881145884) (lf 4228259887) (lf 4228259887)) (node (lf 12396644407632502259728) (lf 109958277054536) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 974965) (lf 828755799051681800) (lf 974965) (lf 974965))) (node (node (lf 1433759) (lf 1035922479140667403) (lf 1433759) (lf 1433759)) (node (lf 135802505322647) (lf 123151745499176) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287348809) (lf 1035945569153761366) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986733119) (lf 7305703363693911605260) (lf 7986733119) (lf 7986733119))) (node (node (lf 86871821664394) (lf 112159514902604) (lf 86871821664394) (lf 86871821664394)) (node (lf 46734412161093) (lf 1116987273641672748) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510338139) (lf 138001058545686) (lf 6510338139) (lf 6510338139)) (node (lf 3440941) (lf 8781623041275036631066) (lf 3440941) (lf 3440941))) (node (node (lf 10773348921001831055364) (lf 1026906483658653724) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 972888033719779464) (lf 1008916274136809536) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 13208400242012120989734) (lf 16845832272) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3211615) (lf 882806693846089776) (lf 3211615) (lf 3211615)))) (node (node (node (lf 79174032212100) (lf 1026906486007955484) (lf 79174032212100) (lf 79174032212100)) (node (lf 16040452263) (lf 900814488306286632) (lf 16040452263) (lf 16040452263)) (node (lf 51133264076869) (lf 954875278302806092) (lf 51133264076869) (lf 51133264076869)) (node (lf 2056403) (lf 855758701360300040) (lf 2056403) (lf 2056403))) (node (node (lf 11879456909) (lf 1116992772206690358) (lf 11879456909) (lf 11879456909)) (node (lf 1414164371881738282) (lf 7527091331768779194412) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 123709622509781) (lf 1035951066711900256) (lf 123709622509781) (lf 123709622509781)) (node (lf 3350935) (lf 8781559983183671934988) (lf 3350935) (lf 3350935))) (node (node (lf 778271) (lf 116555346771979) (lf 778271) (lf 778271)) (node (lf 125908377247941) (lf 1035927976698970166) (lf 125908377247941) (lf 125908377247941)) (node (lf 122609909481630) (lf 1130512368456482842) (lf 122609909481630) (lf 122609909481630)) (node (lf 3350935) (lf 7305766427282834440228) (lf 3350935) (lf 3350935))) (node (node (lf 127005875298467) (lf 7379517370382741323804) (lf 127005875298467) (lf 127005875298467)) (node (lf 1679437) (lf 1026937269984591936) (lf 1679437) (lf 1679437)) (node (lf 16711999689) (lf 1130525565549002822) (lf 16711999689) (lf 16711999689)) (node (lf 3457383) (lf 891817192172601406) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 882809985938522174) (lf 1204357)) (node (lf 95669055742090) (lf 7822320292945868685340) (lf 95669055742090) (lf 95669055742090)) (node (lf 1062970472097464460) (lf 125351439925312) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7315742765) (lf 7969624018563054534664) (lf 7315742765) (lf 7315742765))) (node (node (lf 81000834017453136398098442) (lf 116553870016523) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1466515) (lf 125351036977192) (lf 1466515) (lf 1466515)) (node (lf 52232641372183) (lf 8486466160781729382484) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130743) (lf 8781650052977196253192) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237015) (lf 136348502523968) (lf 1237015) (lf 1237015)) (node (lf 105015575691422) (lf 8486403088396713525292) (lf 105015575691422) (lf 105015575691422)) (node (lf 52232909840411) (lf 138001058430984) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227927) (lf 855766397941694486) (lf 3227927) (lf 3227927))) (node (node (lf 6509797393) (lf 136348770959450) (lf 6509797393) (lf 6509797393)) (node (lf 127008023109831) (lf 8412670160794827784246) (lf 127008023109831) (lf 127008023109831)) (node (lf 7181492323) (lf 1130511269750145062) (lf 7181492323) (lf 7181492323)) (node (lf 3293515) (lf 101166210482214) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2483101701) (lf 3408255) (lf 8191327254005001420868) (lf 2483101701)) (node (lf 97318390292621) (lf 7896161312436369653788) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 8412670170690432434248) (lf 16040714443) (lf 16040714443)) (node (lf 7449927759) (lf 7231862342004387381256) (lf 7449927759) (lf 7449927759))) (node (node (lf 81605370723245044590002182) (lf 94562295316491) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11437512784544503578646) (lf 1035940071326973992) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135804116066455) (lf 1117009263874359380) (lf 135804116066455) (lf 135804116066455)) (node (lf 892989) (lf 828753600296828940) (lf 892989) (lf 892989))) (node (node (lf 729097) (lf 1008916277022687304) (lf 729097) (lf 729097)) (node (lf 13356277955) (lf 954857686116761644) (lf 13356277955) (lf 13356277955)) (node (lf 6241820701) (lf 792710508083281932) (lf 6241820701) (lf 6241820701)) (node (lf 3309863) (lf 7010528444612839030810) (lf 3309863) (lf 3309863))) (node (node (lf 15235063971) (lf 1117019160754192486) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852041) (lf 8486511180285328752694) (lf 48933703852041) (lf 48933703852041)) (node (lf 15369789605) (lf 1130534359763107882) (lf 15369789605) (lf 15369789605)) (node (lf 3359063) (lf 828759099868315690) (lf 3359063) (lf 3359063)))) (node (node (node (lf 73735) (lf 918820090991050759) (lf 73735) (lf 73735)) (node (lf 7449468971) (lf 1116978477548650524) (lf 7449468971) (lf 7449468971)) (node (lf 6107603027) (lf 1008916274808094792) (lf 6107603027) (lf 6107603027)) (node (lf 974947) (lf 7231916385199915925512) (lf 974947) (lf 974947))) (node (node (lf 1187857) (lf 1116987274916986924) (lf 1187857) (lf 1187857)) (node (lf 9076626847213796245654) (lf 136347495645224) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973401673) (lf 1035951066443415642) (lf 5973401673) (lf 5973401673)) (node (lf 210014640521278) (lf 882806691430170636) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 6241361947) (lf 112157300195339) (lf 6241361947) (lf 6241361947)) (node (lf 97926090784102505085681668) (lf 8486529189186280128556) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6376087639) (lf 1130514567211335702) (lf 6376087639) (lf 6376087639)) (node (lf 3244337) (lf 828755800930730020) (lf 3244337) (lf 3244337))) (node (node (lf 11611185285) (lf 6715389547731715719196) (lf 11611185285) (lf 11611185285)) (node (lf 58829979639883) (lf 1117002666804314176) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911047) (lf 1130511271360757822) (lf 16040911047) (lf 16040911047)) (node (lf 3440993) (lf 7231979457584931782704) (lf 3440993) (lf 3440993)))) (node (node (node (lf 109960827576454) (lf 1116978477548142599) (lf 109960827576454) (lf 109960827576454)) (node (lf 35737416622121) (lf 94565113888808) (lf 35737416622121) (lf 35737416622121)) (node (lf 12544308438262509879364) (lf 1008918473160212556) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1728691) (lf 7453367386077380771848) (lf 1728691) (lf 1728691))) (node (node (lf 5570256915) (lf 112159246352448) (lf 5570256915) (lf 5570256915)) (node (lf 532541) (lf 9150404810258172526636) (lf 532541) (lf 532541)) (node (lf 136904298930391) (lf 1117018059967381604) (lf 136904298930391) (lf 136904298930391)) (node (lf 3383707) (lf 6272631657866327261206) (lf 3383707) (lf 3383707))) (node (node (lf 4228112407) (lf 1008923973335646294) (lf 4228112407) (lf 4228112407)) (node (lf 7822338331541218279556) (lf 7822320307239519846454) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 53332690018385) (lf 1130525562596212762) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522881) (lf 882795692287361060) (lf 3522881) (lf 3522881))) (node (node (lf 1035927981061849222) (lf 819740900128636956) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388921869) (lf 117653784674368) (lf 44535388921869) (lf 44535388921869)) (node (lf 2040009) (lf 1130534361910591562) (lf 2040009) (lf 2040009)) (node (lf 3441003) (lf 1071961177267748926) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1204359) (lf 3539321) (lf 7969885257028256448574) (lf 1204359)) (node (lf 26941055131685) (lf 8412616103305648078876) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465227) (lf 136347495776320) (lf 5436465227) (lf 5436465227)) (node (lf 1941733) (lf 7010438362724686807048) (lf 1941733) (lf 1941733))) (node (node (lf 112711552868493) (lf 125351036780551) (lf 112711552868493) (lf 112711552868493)) (node (lf 1515699) (lf 918844280247222312) (lf 1515699) (lf 1515699)) (node (lf 119311441748167) (lf 1026937269984641108) (lf 119311441748167) (lf 119311441748167)) (node (lf 2039929) (lf 6493929530858903093260) (lf 2039929) (lf 2039929))) (node (node (lf 5838921751) (lf 918844280247222283) (lf 5838921751) (lf 5838921751)) (node (lf 4362592305) (lf 7896125292435443646508) (lf 4362592305) (lf 4362592305)) (node (lf 12765570287955624935450) (lf 909801899371872264) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3195163) (lf 882787995705966614) (lf 3195163) (lf 3195163))) (node (node (lf 794689) (lf 123152416636935) (lf 794689) (lf 794689)) (node (lf 8486466157489772093574) (lf 963870381855916086) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15504007363) (lf 1130522264866586662) (lf 15504007363) (lf 15504007363)) (node (lf 3178833) (lf 7231979452087373643814) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630814725) (lf 3539327) (lf 972886377069412422) (lf 4630814725)) (node (lf 792728653582860428) (lf 8486457122796149047324) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1071978770998051014) (lf 963880277460566088) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040911023) (lf 828753600028393480) (lf 16040911023) (lf 16040911023))) (node (node (lf 1433745) (lf 900814492802809900) (lf 1433745) (lf 1433745)) (node (lf 105015777091751) (lf 1008922871206674472) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076770979996205891734) (lf 117654858448982) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056429) (lf 7010528436916257636364) (lf 2056429) (lf 2056429))) (node (node (lf 50029725442067) (lf 1035937874518523976) (lf 50029725442067) (lf 50029725442067)) (node (lf 13624729795) (lf 8412679162496524402732) (lf 13624729795) (lf 13624729795)) (node (lf 15101305037) (lf 137998105182220) (lf 15101305037) (lf 15101305037)) (node (lf 3424553) (lf 8781415875692177211418) (lf 3424553) (lf 3424553))) (node (node (lf 12013887651) (lf 774704900767809564) (lf 12013887651) (lf 12013887651)) (node (lf 13490512069) (lf 1026920777712959542) (lf 13490512069) (lf 13490512069)) (node (lf 1892455) (lf 1130514568956166192) (lf 1892455) (lf 1892455)) (node (lf 3359067) (lf 972878685991010346) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1122439) (lf 954848891969896476) (lf 1122439) (lf 1122439)) (node (lf 11879702699) (lf 9150593952646429409308) (lf 11879702699) (lf 11879702699)) (node (lf 14430150867) (lf 9150611991234194735176) (lf 14430150867) (lf 14430150867)) (node (lf 811059) (lf 855785093397463048) (lf 811059) (lf 811059))) (node (node (lf 5435957261) (lf 900819990092513334) (lf 5435957261) (lf 5435957261)) (node (lf 16644513974) (lf 1117015860944044072) (lf 16644513974) (lf 16644513974)) (node (lf 6510288981) (lf 125351439925338) (lf 6510288981) (lf 6510288981)) (node (lf 2105569) (lf 972878683977744396) (lf 2105569) (lf 2105569))) (node (node (lf 14832345243) (lf 1117004867103031372) (lf 14832345243) (lf 14832345243)) (node (lf 117111478853827) (lf 1116987273641803820) (lf 117111478853827) (lf 117111478853827)) (node (lf 105784551419033653416149022) (lf 1130534358420930582) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3424567) (lf 828759099465662500) (lf 3424567) (lf 3424567))) (node (node (lf 1026915284114751620) (lf 7822194192156302082076) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291233317385788735498) (lf 1008918473160097856) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 127008828350631) (lf 1130522266477199422) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391845) (lf 7305793455477668479024) (lf 3391845) (lf 3391845)))) (node (node (node (lf 221195) (lf 94560953106439) (lf 221195) (lf 221195)) (node (lf 35737416572945) (lf 954863182198259752) (lf 35737416572945) (lf 35737416572945)) (node (lf 14295916741) (lf 1117004865827717196) (lf 14295916741) (lf 14295916741)) (node (lf 958549) (lf 8781532959386884407304) (lf 958549) (lf 958549))) (node (node (lf 1728659) (lf 117653516058635) (lf 1728659) (lf 1728659)) (node (lf 4362575901) (lf 963864884029161516) (lf 4362575901) (lf 4362575901)) (node (lf 136903762026697) (lf 137999045009434) (lf 136903762026697) (lf 136903762026697)) (node (lf 3178765) (lf 7010510428015306260502) (lf 3178765) (lf 3178765))) (node (node (lf 12819095707) (lf 1035945571368353878) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172896167501956) (lf 8412616117599299239990) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 12986944728738600517712) (lf 792723702222815268) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227973) (lf 972867685371740196) (lf 3227973) (lf 3227973))) (node (node (lf 26940786663433) (lf 9150404801462079504412) (lf 26940786663433) (lf 26940786663433)) (node (lf 51132458688525) (lf 117654858416192) (lf 51132458688525) (lf 51132458688525)) (node (lf 59930564976683) (lf 1130525566756962392) (lf 59930564976683) (lf 59930564976683)) (node (lf 3285391) (lf 972885284000301124) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 286731) (lf 3391859) (lf 972888582535184458) (lf 286731)) (node (lf 1400875) (lf 85767947288604) (lf 1400875) (lf 1400875)) (node (lf 100344827939107644646129676) (lf 7114276928) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13355938164705535475754) (lf 6051162634893771505672) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1400971) (lf 4295294987) (lf 1400971) (lf 1400971)) (node (lf 11879702701) (lf 1116992771199516712) (lf 11879702701) (lf 11879702701)) (node (lf 1761367) (lf 1026932872340865100) (lf 1761367) (lf 1761367)) (node (lf 974951) (lf 909801896888844296) (lf 974951) (lf 974951))) (node (node (lf 14161240211) (lf 125353386082368) (lf 14161240211) (lf 14161240211)) (node (lf 4362592311) (lf 94565114052652) (lf 4362592311) (lf 4362592311)) (node (lf 1117015867454570696) (lf 1130480481410842632) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3162383) (lf 855785094336987158) (lf 3162383) (lf 3162383))) (node (node (lf 999903581552459926) (lf 123151745499147) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 98530627489893313900199942) (lf 8265060179407863906358) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1153045214564942040) (lf 137999715794980) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3342663) (lf 828759099599880230) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597579) (lf 3416479) (lf 8781623061066245931070) (lf 1597579)) (node (lf 26941055082509) (lf 7896125283639350624284) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 8412634141893413404744) (lf 6375989323) (lf 6375989323)) (node (lf 15906480301) (lf 8191029983444245594120) (lf 15906480301) (lf 15906480301))) (node (node (lf 7526974222789667537028) (lf 9060565032) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 34638307680295) (lf 1026930672914726952) (lf 34638307680295) (lf 34638307680295)) (node (lf 135804250415303) (lf 8486511196778003169364) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130745) (lf 7010456379322219577356) (lf 16712130745) (lf 16712130745))) (node (node (lf 963857191810515078) (lf 963880277192015879) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 5033730115) (lf 918828889097732140) (lf 5033730115) (lf 5033730115)) (node (lf 6241869909) (lf 1130525561388253192) (lf 6241869909) (lf 6241869909)) (node (lf 3277089) (lf 8191246163922941165590) (lf 3277089) (lf 3277089))) (node (node (lf 2885984291) (lf 1035953265466703883) (lf 2885984291) (lf 2885984291)) (node (lf 40136939708425) (lf 9150548930943806783542) (lf 40136939708425) (lf 40136939708425)) (node (lf 13134604257418382426180) (lf 1130507971483648042) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3342675) (lf 882796791798988838) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1155205) (lf 85764591550475) (lf 999910174259544138) (lf 1155205)) (node (lf 1433647) (lf 8486466129995403804700) (lf 1433647) (lf 1433647)) (node (lf 101553310987325458780586000) (lf 9150548940839411433544) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1941681) (lf 7969741112153366380552) (lf 1941681) (lf 1941681))) (node (node (lf 1302663) (lf 94567328858156) (lf 1302663) (lf 1302663)) (node (lf 135802102669463) (lf 1035945568885194792) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106603593) (lf 9150593984532266614870) (lf 48934106603593) (lf 48934106603593)) (node (lf 140754267504860) (lf 8781415867995595816972) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 711654513434574986) (lf 954875280248963148) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 8338874188302428700867) (lf 1026915279752085548) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1008927826794610844) (lf 1130494776001740822) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3326251) (lf 7453340374375221149722) (lf 3326251) (lf 3326251))) (node (node (lf 55528357437477) (lf 954848888546983964) (lf 55528357437477) (lf 55528357437477)) (node (lf 119310502109321) (lf 954873077803057216) (lf 119310502109321) (lf 119310502109321)) (node (lf 13208400242012121219142) (lf 138001461477438) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3539291) (lf 8191327239711350259754) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4899020805) (lf 1008892087498440732) (lf 4899020805) (lf 4899020805)) (node (lf 12819226795) (lf 1116978477548781596) (lf 12819226795) (lf 12819226795)) (node (lf 963886882651390098) (lf 8265096220299510841420) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2023635) (lf 999900281473581064) (lf 2023635) (lf 2023635))) (node (node (lf 663569) (lf 1008906381149601846) (lf 663569) (lf 663569)) (node (lf 4228276251) (lf 136347495776296) (lf 4228276251) (lf 4228276251)) (node (lf 6510288969) (lf 8486529217773582450784) (lf 6510288969) (lf 6510288969)) (node (lf 3252619) (lf 855760900383555596) (lf 3252619) (lf 3252619))) (node (node (lf 253979) (lf 1026937272333533268) (lf 253979) (lf 253979)) (node (lf 125907840344261) (lf 100061598449718) (lf 125907840344261) (lf 125907840344261)) (node (lf 123160269340830) (lf 138001058578458) (lf 123160269340830) (lf 123160269340830)) (node (lf 3440955) (lf 101166076264484) (lf 3440955) (lf 3440955))) (node (node (lf 88859811084653856798556166) (lf 774704904928591900) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 113263389532298) (lf 963886874261880896) (lf 113263389532298) (lf 113263389532298)) (node (lf 15504023753) (lf 1130514570432561222) (lf 15504023753) (lf 15504023753)) (node (lf 3359079) (lf 8191327243009885143088) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 1071975470918910040) (lf 77978150488493595035746308)) (node (lf 90068884478223274941366282) (lf 85769021030428) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1062970472097464516) (lf 123152416636992) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1941613) (lf 7305541231908302716936) (lf 1941613) (lf 1941613))) (node (node (lf 80999653353768227677749252) (lf 112159246352424) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 450611) (lf 117653516058664) (lf 450611) (lf 450611)) (node (lf 52232641470535) (lf 963886874530332756) (lf 52232641470535) (lf 52232641470535)) (node (lf 7986798647) (lf 1071931485487497224) (lf 7986798647) (lf 7986798647))) (node (node (lf 1745053) (lf 9060565056) (lf 1745053) (lf 1745053)) (node (lf 12819284142) (lf 7896107278036934131756) (lf 12819284142) (lf 12819284142)) (node (lf 51133398212635) (lf 1130494775062216712) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293455) (lf 999900282413105174) (lf 3293455) (lf 3293455))) (node (node (lf 532509) (lf 7114276871) (lf 532509) (lf 532509)) (node (lf 118210990497987) (lf 9150503894947532996662) (lf 118210990497987) (lf 118210990497987)) (node (lf 1859683) (lf 1130500274633703462) (lf 1859683) (lf 1859683)) (node (lf 3162443) (lf 882806693175001126) (lf 3162443) (lf 3162443)))) (node (node (node (lf 7158066364012550996100) (lf 3539325) (lf 8781541999571487998020) (lf 7158066364012550996100)) (node (lf 90673421238057828838834188) (lf 8486421093999130017820) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7449862223) (lf 7896161336625625464904) (lf 7449862223) (lf 7449862223)) (node (lf 61030076833839) (lf 6272631650169745866760) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 253969) (lf 136348502523944) (lf 253969) (lf 253969)) (node (lf 65424633159703) (lf 954875276826345512) (lf 65424633159703) (lf 65424633159703)) (node (lf 118211661586583) (lf 1026937270387376212) (lf 118211661586583) (lf 118211661586583)) (node (lf 16711884985) (lf 7010501415318493364236) (lf 16711884985) (lf 16711884985))) (node (node (lf 188425) (lf 109960491647048) (lf 188425) (lf 188425)) (node (lf 6644359235) (lf 8265096202707324796972) (lf 6644359235) (lf 6644359235)) (node (lf 6510321741) (lf 1130493675819008012) (lf 6510321741) (lf 6510321741)) (node (lf 3211559) (lf 828752501724708890) (lf 3211559) (lf 3211559))) (node (node (lf 11208532131) (lf 126450951569419) (lf 11208532131) (lf 11208532131)) (node (lf 48933703852101) (lf 100062672404534) (lf 48933703852101) (lf 48933703852101)) (node (lf 13134604257418382180388) (lf 138000118448170) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3473749) (lf 972868784883367974) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1613957) (lf 85766202163211) (lf 1071975465952673872) (lf 1613957)) (node (lf 7449485359) (lf 1026906483659063324) (lf 7449485359) (lf 7449485359)) (node (lf 12396644407632368042000) (lf 1117002666804461640) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 958563) (lf 7231889363602151653384) (lf 958563) (lf 958563))) (node (node (lf 1695903) (lf 94567328989228) (lf 1695903) (lf 1695903)) (node (lf 7010591510958326464662) (lf 125351037190184) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769431) (lf 9150621006130030886998) (lf 66526963769431) (lf 66526963769431)) (node (lf 7449862207) (lf 7453277316283856453644) (lf 7449862207) (lf 7449862207))) (node (node (lf 1286173) (lf 1026932874287022156) (lf 1286173) (lf 1286173)) (node (lf 55530505183301) (lf 8412724198492798189612) (lf 55530505183301) (lf 55530505183301)) (node (lf 6510338135) (lf 1130507970141470742) (lf 6510338135) (lf 6510338135)) (node (lf 3457325) (lf 828753601907441700) (lf 3457325) (lf 3457325))) (node (node (lf 11611185315) (lf 1035913683047612444) (lf 11611185315) (lf 11611185315)) (node (lf 1663051) (lf 1026930672914726976) (lf 1663051) (lf 1663051)) (node (lf 16040911075) (lf 138003206307928) (lf 16040911075) (lf 16040911075)) (node (lf 3277151) (lf 891813893100847152) (lf 3277151) (lf 3277151)))) (node (node (node (lf 900799099506311300) (lf 1026906483658555403) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040583343) (lf 963864884028997672) (lf 16040583343) (lf 16040583343)) (node (lf 102762974726248130400632900) (lf 9150539935839179931724) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056371) (lf 7969849198544423469064) (lf 2056371) (lf 2056371))) (node (node (lf 11879456905) (lf 109960223064128) (lf 11879456905) (lf 11879456905)) (node (lf 1414164371881738266) (lf 819749696221659180) (lf 1414164371881738266) (lf 1414164371881738266)) (node (lf 119311441764553) (lf 9150621011627589025888) (lf 119311441764553) (lf 119311441764553)) (node (lf 3449251) (lf 8191327223218675843084) (lf 3449251) (lf 3449251))) (node (node (lf 2080595991) (lf 1117009264881107028) (lf 2080595991) (lf 2080595991)) (node (lf 125907840311429) (lf 100062672191542) (lf 125907840311429) (lf 125907840311429)) (node (lf 1843297) (lf 1130514567479771162) (lf 1843297) (lf 1843297)) (node (lf 3375425) (lf 855774094523088932) (lf 3375425) (lf 3375425))) (node (node (lf 127005875364007) (lf 7527091322972686172188) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388921925) (lf 1035944469373550656) (lf 44535388921925) (lf 44535388921925)) (node (lf 2040037) (lf 1130534361642156102) (lf 2040037) (lf 2040037)) (node (lf 3539303) (lf 909831590682116158) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 7969876249829001691198) (lf 1335429)) (node (lf 94569476931722) (lf 7896107269240841109532) (lf 94569476931722) (lf 94569476931722)) (node (lf 8707854107422429315212) (lf 1117018059967332416) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315693645) (lf 6051207670890045292552) (lf 7315693645) (lf 7315693645))) (node (node (lf 81000834017453136398098436) (lf 117656804573224) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 12282388643) (lf 126450682822696) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151174) (lf 963886875604074580) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781975) (lf 5682272791614206427148) (lf 16577781975) (lf 16577781975))) (node (node (lf 3691175955) (lf 136347495432203) (lf 3691175955) (lf 3691175955)) (node (lf 105015575691422) (lf 900814490588217388) (lf 105015575691422) (lf 105015575691422)) (node (lf 50033349713947) (lf 1130507969201946632) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277079) (lf 7969849206241004863510) (lf 3277079) (lf 3277079))) (node (node (lf 6510092317) (lf 1026943869403299936) (lf 6510092317) (lf 6510092317)) (node (lf 7896134315035445444742) (lf 8486457137089800208438) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15504023779) (lf 1130512369261789222) (lf 15504023779) (lf 15504023779)) (node (lf 3375437) (lf 972878685722574886) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4630585349) (lf 3441023) (lf 909835981749305414) (lf 4630585349)) (node (lf 95119232770189) (lf 954848888949997596) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972615) (lf 8486457146985404858440) (lf 14966972615) (lf 14966972615)) (node (lf 7449927727) (lf 7305649318299359805448) (lf 7449927727) (lf 7449927727))) (node (node (lf 1187979) (lf 94567328645164) (lf 1187979) (lf 1187979)) (node (lf 11437512780695877238806) (lf 112157300195368) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9076798002144061571270) (lf 1008923970718351446) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 761917) (lf 7010510422517748121612) (lf 761917) (lf 761917))) (node (node (lf 153937533648904) (lf 1026930672914726919) (lf 153937533648904) (lf 153937533648904)) (node (lf 13624713411) (lf 9150539918246993887276) (lf 13624713411) (lf 13624713411)) (node (lf 6241755165) (lf 1130507969470382092) (lf 6241755165) (lf 6241755165)) (node (lf 3326247) (lf 7453250302382673575962) (lf 3326247) (lf 3326247))) (node (node (lf 11476983971) (lf 136347495776263) (lf 11476983971) (lf 11476983971)) (node (lf 12101460469257547055112) (lf 1008906379203444790) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15906676933) (lf 1130507971886301232) (lf 15906676933) (lf 15906676933)) (node (lf 3408215) (lf 7010555475006696325162) (lf 3408215) (lf 3408215)))) (node (node (node (lf 188423) (lf 918820094950866972) (lf 188423) (lf 188423)) (node (lf 4228243495) (lf 8412724189696705167388) (lf 4228243495) (lf 4228243495)) (node (lf 5704933395) (lf 9150593976835685220424) (lf 5704933395) (lf 5704933395)) (node (lf 974931) (lf 7305703361494888349704) (lf 974931) (lf 974931))) (node (node (lf 1140957193) (lf 100064618348598) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651826838) (lf 1026943867054456872) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901719) (lf 123152416637018) (lf 8120901719) (lf 8120901719)) (node (lf 210014103650366) (lf 891813890684928012) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 6241361933) (lf 112159515033676) (lf 6241361933) (lf 6241361933)) (node (lf 97926681079912863791333380) (lf 1026915280154820652) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6376087631) (lf 137998776270870) (lf 6376087631) (lf 6376087631)) (node (lf 3309873) (lf 7010528450110397169700) (lf 3309873) (lf 3309873))) (node (node (lf 15369347237) (lf 774704902110019612) (lf 15369347237) (lf 15369347237)) (node (lf 99739700883462732043010058) (lf 954875276826345536) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911015) (lf 1130512370872401982) (lf 16040911015) (lf 16040911015)) (node (lf 3490145) (lf 7305766433879904206896) (lf 3490145) (lf 3490145)))) (node (node (node (lf 109960827576452) (lf 1116978478555529244) (lf 109960827576452) (lf 109960827576452)) (node (lf 35737416605737) (lf 1116987273641295912) (lf 35737416605737) (lf 35737416605737)) (node (lf 12544308438262711230532) (lf 1026932871938129996) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1126035161941164210) (lf 882780299124572168) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1237139) (lf 116557292929088) (lf 1237139) (lf 1237139)) (node (lf 499757) (lf 900814488306450476) (lf 499757) (lf 499757)) (node (lf 136903762043081) (lf 1117019159479009382) (lf 136903762043081) (lf 136903762043081)) (node (lf 3178761) (lf 6493992586751244533782) (lf 3178761) (lf 3178761))) (node (node (lf 6375596055) (lf 1008923970718318603) (lf 6375596055) (lf 6375596055)) (node (lf 8412634141899923931268) (lf 7896107283534492270646) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510338137) (lf 1130534358689366042) (lf 6510338137) (lf 6510338137)) (node (lf 3547567) (lf 7969876235535350530084) (lf 3547567) (lf 3547567))) (node (node (lf 1035927981531652230) (lf 8264961085922410414108) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 51132458688581) (lf 1008923970718318656) (lf 51132458688581) (lf 51132458688581)) (node (lf 136354878750920) (lf 138003205521488) (lf 136354878750920) (lf 136354878750920)) (node (lf 3457387) (lf 891820490707484740) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 909831583702794302) (lf 1335431)) (node (lf 26941055131661) (lf 8486403079600620503068) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 7822338331533634011208) (lf 5436465223) (lf 5436465223)) (node (lf 1941709) (lf 7231799291609604079624) (lf 1941709) (lf 1941709))) (node (node (lf 95118293049477) (lf 125353386082344) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466533) (lf 954873077803057192) (lf 1466533) (lf 1466533)) (node (lf 119311441748119) (lf 1035944469373599828) (lf 119311441748119) (lf 119311441748119)) (node (lf 1693419988264583256) (lf 7010438364923710062604) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 84023517546408279781031942) (lf 954873077803057159) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362575921) (lf 918828888023990316) (lf 4362575921) (lf 4362575921)) (node (lf 12765561280206010400794) (lf 1130514566271811592) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3375389) (lf 7969876227838769135638) (lf 3375389) (lf 3375389))) (node (node (lf 6510092305) (lf 123152416636939) (lf 6510092305) (lf 6510092305)) (node (lf 8486466157489704943750) (lf 8265105215404137693238) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15504007331) (lf 1130525563401519142) (lf 15504007331) (lf 15504007331)) (node (lf 3211601) (lf 7305766428382346068006) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9463472261) (lf 9060220939) (lf 999907975236288582) (lf 9463472261)) (node (lf 1062946280693907620) (lf 954848890023739420) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 53331750412361) (lf 8265105225299742343240) (lf 53331750412361) (lf 53331750412361)) (node (lf 131407076245678) (lf 7010510420318724866056) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695889) (lf 918828891043889196) (lf 1695889) (lf 1695889)) (node (lf 105015777091735) (lf 1026937269984591912) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061472918) (lf 1117010363385856086) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056413) (lf 7305676342096147333132) (lf 2056413) (lf 2056413))) (node (node (lf 6107144219) (lf 1035937872303685643) (lf 6107144219) (lf 6107144219)) (node (lf 14161600707) (lf 8486466138791496826924) (lf 14161600707) (lf 14161600707)) (node (lf 15101304989) (lf 1130525561656688652) (lf 15101304989) (lf 15101304989)) (node (lf 3457321) (lf 828759098794573850) (lf 3457321) (lf 3457321))) (node (node (lf 15235113123) (lf 819740897712603164) (lf 15235113123) (lf 15235113123)) (node (lf 110514274869385) (lf 9150611981338590085174) (lf 110514274869385) (lf 110514274869385)) (node (lf 61029808365607) (lf 138000521101360) (lf 61029808365607) (lf 61029808365607)) (node (lf 3391835) (lf 999900283755282474) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1237127) (lf 954848888546885643) (lf 1237127) (lf 1237127)) (node (lf 11879702695) (lf 1026906484061798428) (lf 11879702695) (lf 11879702695)) (node (lf 14295916739) (lf 9150620998433449492552) (lf 14295916739) (lf 14295916739)) (node (lf 679987) (lf 882806691161735176) (lf 679987) (lf 679987))) (node (node (lf 139273) (lf 900819990360948790) (lf 139273) (lf 139273)) (node (lf 4228358187) (lf 1035953265466703912) (lf 4228358187) (lf 4228358187)) (node (lf 66526426865737) (lf 1117018059967332442) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162371) (lf 1071957875780075532) (lf 3162371) (lf 3162371))) (node (node (lf 121506572230797) (lf 963886877550231636) (lf 121506572230797) (lf 121506572230797)) (node (lf 117111747289283) (lf 900819985864589366) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025162959) (lf 1130493676758532122) (lf 123710025162959) (lf 123710025162959)) (node (lf 3473719) (lf 7010555471708161441828) (lf 3473719) (lf 3473719))) (node (node (lf 1368103) (lf 7895981168451274506268) (lf 1368103) (lf 1368103)) (node (lf 113813212455107) (lf 1026932871938015296) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407143297191) (lf 1130525565012131902) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424613) (lf 882802289357127728) (lf 3424613) (lf 3424613)))) (node (node (node (lf 352267) (lf 94567060045864) (lf 352267) (lf 352267)) (node (lf 91880723694654925561987088) (lf 100061598367784) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 121510599237829) (lf 8412724216084984234060) (lf 121510599237829) (lf 121510599237829)) (node (lf 991351) (lf 891787498379329544) (lf 991351) (lf 991351))) (node (node (lf 10403111059) (lf 9060433984) (lf 10403111059) (lf 10403111059)) (node (lf 4094009373) (lf 94564040310828) (lf 4094009373) (lf 4094009373)) (node (lf 136904298930377) (lf 138000118751274) (lf 136904298930377) (lf 136904298930377)) (node (lf 3195149) (lf 7969741119849947774998) (lf 3195149) (lf 3195149))) (node (node (lf 14966579355) (lf 117654858416139) (lf 14966579355) (lf 14966579355)) (node (lf 1630279) (lf 8486403093894271664182) (lf 1630279) (lf 1630279)) (node (lf 123710025212121) (lf 1130500274499485732) (lf 123710025212121) (lf 123710025212121)) (node (lf 3162439) (lf 8191327236412815376420) (lf 3162439) (lf 3162439))) (node (node (lf 26940786647049) (lf 900805692213428252) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928551710733) (lf 1117010363385823296) (lf 59928551710733) (lf 59928551710733)) (node (lf 61030076801099) (lf 1130534362850115672) (lf 61030076801099) (lf 61030076801099)) (node (lf 3309935) (lf 909835988728627270) (lf 3309935) (lf 3309935)))))))
set_option maxRecDepth 524288 in
private def p35236 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c5c09790f8a237445c02490d700d9445e88b80c1223d445e18891150d7a445c121911f03023574097911aa23f0c4488a911d84c20c4a88dcd2921670134859511990421c7288bcd410622445406c90fd04c201ec10d82330432362c014802d00721ccc6bb8151011e1bf4370871b0626033c0c2818107d638046ae8df501e614540a251158d7a0904122808704ce444286bc0bb21ad444e122911183620862840c3ed215a102c6f78de51bf6016c20f83250746443470084330ad215b42b784872101443e40f877ea21b107c02d8173016a1c1c38586e10dce1e743c184470a960e1a885c8210e110c461888dd28ddf1bbc3874149810a052287fc66f0cc6017c03082d521d5231e05d828a918b04bc6ae473382fa417a38bc12f1aba1b9607b81248d1b1c5c3fe873286231b94188887f1b6a0c4c05d828b0d191b96188887f1b6a0984346cdc5043a0a846c543118d1a0c44189468d8d1a1b92188c311017a032413582611b4237140fe81f91a52362c021806c8dcb231c46290fd10fe36d43368663017606140c0817d1c0235746bb80f30dca37d48568def0982125459c50999066201243fc08721fd21f604490988ddf079436bc6e90e691a3635f86bb0cda198c0c2818102fa38046bb85550a9a14546fa90ad0982162459d43118cda198c538868d062206140be8e011aee155428a8a6f1bea42b4260431194ea220c87f8db50416083437783110c22164c43e887f110229c487e8301061e0c4c15280bd04d609846d08dc503ca1cc4373870b0dae02d406d80e11a8234a4884c03f00d91b5e87783d50dae1814883c835220b209c3f95103857e0492880c735016a1ba4387468d8d1a0c3a87fc26704290f1e1e388d0a1fb05940b381691aee357487bc08521ed43ee0d581e4a1f31a346ae50f781fe053287ac27f21e702d43a9881f0e0d1b966bb90f321de01f428a8b4b0416051438e86e50e1202d40738dfaa1e7053c0a88d4121e3011c05250ef8856109c876cdef215a37d2875c0c701920c5a874c0bb017a0c5a377c6ef061d234602e80728ddf234437786af1ba54326030826b035e07ca468c5f121d22c644688d2900d229da468c8d1219143a637784c3060229ca864d0c900e5435e05e8312a1931af43358043008a16ea539c67f0da6417434f46ef94e643243778b5ca1931aec33190d68ddf29cc2f88dff163217945ad86870b2a432441b86ef0fd6171c1d48dfaa1930c04369505f810a0532539c30114e5341633f905e967b19b43318399073610dc25d431186020c445ac8a738cfe43a237ac2bd1ba51a3615f8dd286230c443468b471a0a0c0453986d710621bd43d490c9098613d427d8b3d166211642938470a1930c4435d86630d6237fc15f81311ab929ce5a386bb0cda198c2a48555167a13d435882bf09750c4634690eb06222d62346cb47169e153470081850d1a03442b44311968e1afc35d8311062e061470085870aaa13d459e431195e202f413582611b4237148648da1119217b453981fd00ea34a2187c311019a0c3a875caf106021a2c874c6d310621bd44088d050d41439e137863f21cb033c18950e386ca1d862a084848d1b061434683168de71bcc3b050df89e21ac20dcc1b9037619da869c4710f621a8c378c6f110351a363468b59169e13a433c90df21a54386340869ea1bf0c042a490dd90221bd441890d98cfe1b52861d0c30ec5435640a86ef0ee60c82346d0d50ac5125e3468383092d435686a90d8a1b71a5486b50d98d2a1b6486bc2db0d6143561808b4f0a9217a45aa90d50f521bd441886870da943562788b310a5a19f4261847108aa2d1a869c67f0d4543460d9802ea19f1bd43b750cd836201240ee50cb8d161b523e9c76f0eb320cc3ac43938afa1eac41387d2868f0e4c1a350c996aa078c5394e4d823a0ad2404c8090cc11eb640b87ac9c53397472682e91c511c663788718a18f1f143ec87688f7b20cc3de50c58f7a430e4198810a1831bbc3ae82b48f6b125c3d488330f6942fe32086c6a17b099410946df86aa003c3bc881f0dbd1f5634f857d102a205c3ea50bb8d1642e618382b2a16f19f4263845308dd42d600a802b06e942ce02e80ef00d942c602e90af879601ca1f1c33d07c542b60448431067a0faa855c28121531cb440f8752a14f02ec05f8568a14b0e64851c5d10bb219da850c0c5019600ba84fc67b0b5e06d635c87df102e20a20d9c1b3036a19da84ec06308620e5a84dc0891a4e426621983eaa12f1a4c2b150958876034a849c0fd08cd424629e8414a11f199433884baa11b0174036508b81ee044a844c53d0831421e31386c6a10b01740778070a10701741e48070a1030e1c223907f8efe12fe40f879c87c7022421883e2897312fc33384b88acf347c28a8d268ac7159c0678562a0fb1ae41908825104e1dc283dc1db03a600ba74fce9f02623ba283cc5450d8d41de29483d30c26146435c87bd20eb20cc411507384d20852304c61307a61822838c6790d4216a4837c8130fbb209c3ee506d845641ae35c874f100620aa834c62720cf14f436350658aae148421486d0a0c714a41e9851ea0c3149428d505f8d421b4c82ec81120b720cc41850598cf21a0c26b86a2a0af19e434286a288c3117c230802ea0ab0a3c18182f505d9414e292854b08b2146234fc6790d3d) (ReplayFast.packedGroup 6 0x35840fd91c0a3a303b411d828aa2bf020c076823b22bd473e40a87728ddb1bb43d251cd836e099410c51cb8d9e35728e4c25f03e1471e35091c58d72204c41388248e7f200c39f51c3826204d46844d599ab204bc6924913a36a244a8e0c2a11abd434e05d80c72261433e33c845509c6149c86946f18de21ec253ac67f0d41244e53a830f1226243c8678d68a2fb20d43dfc8270f7d433e07c915b0296417c453810d017601b40978d1694eb29d418788a505ea0a3c1778767102e1d746e390cf217607e41508d8094eb0c3c6e38d69010a229c08a82dd14ea377c0bf8ba581f2053253acbaf0cc619b42a4854d0aaa2edc5d284f50975205640b881491571c3c05a48a79ad243dc6a748a5914a0c1454c48a5915622944538a7522fa2b268ad8d4294eb353487b8d668f771eec3ec883a915722945698a99061e067409888ab15b6470453a8ac90d12155436a88311066204482c82db15cd47068ad8d7294eb13d42768ae715861a8e33c867f0d461154293881308e21eae41387aa9157456c6b348a59ad243dc6a788a5114e04bc68b88a981de44c2452cd691b6e2a64452821b235a369c10f91ab1a6d22966db831f01ca35a487b8d4f02d21af453a88a523560902452cd6921ee22ac3378663040e0bc43b58777107a22946f086d304d21a2c87e82d9150922963b58777107a1f1c56988a5085e10a436a86570a41229612788a9114a43ca8dfc3eb1bb146f610c8da6a3770c1458351b99aee46de3678d74a36b0c241828b6ea19f0bd48d483210ec7433c3b151b3a1f646c61838284a35f1a242a786d4a35b021410b82150052033482f50f782f643da8d5c08501f2056c0a551a9851e0c2417751419ac618046b7512188aa41d21eac3d52331372635e864a80e7010c03945678ace342a1eac3d5234129be0a085591ae90f5613783d510fe198c33680cf02ca05f40c081850c7e448c8a085df061e130415291211b9237448d48a710aaa29ba8d4c42b04ea09f46a68d67092a469e079912ca2432bfc57e85551ba103c602b8db31b5603c40bb9120a34b0cac00751758856109c8ba51a383020afc18b519f84de05f4189515b81f21cca1eac3d522f543c605d80c121e10f561ea919904de42ae020807380ba01b403980bf0bd618fa1ead19f233221fc07283d5002a1ccc891910321561c5c026918287ab0f548ad910380be0604881515b90fe0f543999123233203948cf90ab0e2e44ce1509182a25f44cc31f50aba316344238bc26f049601640d58717083618fc2de90ab22850f568cc826f01ca467c12581df00b221fc011802b234602ec06781850c7e0fac2de810902fa029489182a1230644bc5388a7521e60f548ad51a3a33246861378312a33f46641378165062546760b481671a85466e2f190ad22b546661389194a32f083c05a910b0e8142c602190b0a32b1af435d864aa32704bc6a15191825e35528c7c12f1aa546366d690ad1b55462e0978d48a23f0164127911ea313021c133821903461c5a8c3c1ab0b8607aa8c2c80f0e61460e0fc81fd1a1935ee113821f1af51be640786f8a303347c8568d1aa2f745ec8bfc05f22fb060415f86e4a2f744a46a3812f0262343c6ce90af80ba0104857517981d601b28bbc429085a45d66cc90ad1b2d44b602b80b5225a047a8b9c8330ec545c68568de8a2df36642e18de6a2db208437f50f3a1e60a028b5c2a521f545a66b08d6f0b8642b46b650758cc21ae483a8804a2cf1b548b2c6b920ea20c28b1d05b0fb545866f4915d1bf142662d4866121321f6a8afc049014944ae8958730a2bb10dc89e515b9b32347c8a180e1215545660b38151016a02448abc707103e1bf28aac04b01511b8601986e900d6079c37b800d0dc21dfc1c45153885210b46f351258f0e1bb605a86ed0e211ba639687350dc21ba437b878522491b9e37391518e1602d28a7c0b50e0e1c2c37086e70dee1e0c892d12500d5453605a83890e16452e4078782a29308dc10a514780b2016c6cb5145834608628a1c1ab03cd4506337866305aa0c3a89fc029043144f6259856ca27710a42168dbd215a36ea89cc601065614541ee5137a15a37b2078c0f101e61ccc6b151298dea09ac030830f06260b2c05d8d4d226244a289acd6d215a35ba899c41b050544c6020806ca25f1afc0b18d331af6358c6d68db3044e054428a89e0a25b1c54895c80f0e1544a60978d148eaf09ac1894283816a1c3c14186e90ead449e0b781731ab544960028388a24701f403f8d62a243125408f511b84d6018415e81f0a22f02ec18950fd836e08626e9c3111ba61bd615e830e86231bd46c5911721ae368418881fb22410c4687e8da122363714130912306260c4488b82351b6a094403f8059030a3804877911f816a1c2c3738731223d448e88b90d701be4486694803f2119446e37a8d8b1b42069488b808306221af4138823f04ce086401487331aee01f488d80e50e2d446e13391170106086400f90d7083643bc06981851c011c5e1258059016a1c2c373830f0e620a940f246f5a22e435c1888237047601246da8dc500fe092438b80c702ca06140c08e011aba43bc02b80e5016a1c2c37387310dea368488d911fa1f60a94187511b83fa01b469446f580c209ac0d786f503e143e613582d48e2f0c4c0648717223634a238bc3130192)) (q (ReplayFast.packedGroup 6 0x3346bf863f0c8a17546dd8dbf0af20eac22648a7a222033c0668d7f0c7e16f438181810c5a04bc0b28055114e46f46ef807d01be486c8a281fd23d5486e213842b1bb242b46eb51119afe1c0c0c0911104ae092c8f5c6451b6d44466bf87030302364c12691ea9aff1c0c0c08d7f21df43bc12c825b1b2543be6d082571bc135fe06f8703030218b48e58165019a030402a8d7f1b4235dc6f08e0121de01f405a8707103e1ca48888db5043208540d181b10436362c0fd9207806a072a888d1cb05d235da6bfc0df0e06060431691cb1afe367c6ef8d75222247ee1748db2a26f44dc6f95111a39635d403e8165019e033406380c100aa086401681a303620fac6c48df303f600d42149145016a16f42e187071bda207c9114d7f81be1c0c0c09207222247ec90d80cd245207f40fd8d7ea45310bc0b2805500fa02d4383881f0ea6060436780cd0182369c6db82152423086c14051fb8e0606048e586cf1ad144463818181240e10bc8e5816500fe44446b08d691aca07f418e91faa40f10bc06f91cb02ca033c0608055242222946b092292246358c8a080b50c0242b41f5870b22d235b41918337101e35ac3c19206a453472c0b280cf019a031c0608055043247a4119802d034634b46af807b006607ec05a91450e0e16f42e1881f1ada488e37b9222a42310bc06f816500aa01f405a91110e0e207c37e870303021b3c03e80cd0182369c10a91e90436484469b52258d9e369a888c0df222147d62e19206a2231c0c06080cf030210bc0b2805500fa02d438488210e3a1d043c8911107ce0fb48568707103e1e743678ddb1bae15e41d58446a22301f421781650d9e364c8de8d011bb21454300820f07b60f7417182eb0d924442381c12f2396350c3168d5b0182033c06687031a92086401683eb1aaa14546a381b11a8a07ec35f86bb1aae16242bc8acca28b44040f34703825e18b46ad91f51a8e1cb48e58d4300fa059406780cd00aa09443818d5d0c7e16f48a281e70e6a1f4438780b501c6355a8a2c1fd0c8a352a381c12f1a8e09443168d5b23ea1cb48e58d4300fa33ec0b280550e06355428a86010d920b8c17580df016a1c24410871d0e821e4410783db07ba444630d800b06620ccc83a815502891c0e8e58d4300fa059406780c100aa42b41f58d5306460cdc2e18d51074e0e243c1880f0e16037c05a462d825e472c0c281831a9e350c6a3862d03fa07ec6a58d450466489a316c12f030606146a78305025e060c6a3872d2396350c03e81851a9e095c06f866f0cc60b640b280cf019a015438181e70b7a18b431f8d4b1aba170c6a990ad1aaa10a405a8707103e1bf4912462d8e5a472c6a1807d01be353c0b28055236a42a46ae862d23f51cb606680c1034606ac10c8d488e0701540978183030a353c8e58d431a8e037c8a282570e5a207c3a98703050a4442381c183025e472c6a181851a9e1cd43e88703244b4894913c2e91a9148968e581831a8601f406f80cd018208548f4821b242234aa8a2c07d04ae059406780cd0182451439a87d10e1e02d41748d49043200b41f58d55083a355a8fdc25900aa03848fd50a98496033c066863f0b7a079c8548284a4470e641d0806aa443209c4038660a43f15bc226521d86122d9a90dc6cf1b25486606780cd0bd218fa90bc6f90ea946f606680c1034606ac8de5215890e15bc2b1521180664842909c5bd0c7d48460a8808ea41f36d41198d8a92ef1afc33186bb0cda01fc0408dad231a42b424a84c10b1236bc2bc8976a41b094c1248db6a39704bc8e5520b819e033421284291bda38042efc5df0c7d482612d8db4a40f0e9c1c452058b7a07ca8fbc5790899472e87b817f1ab605f46a791f71a8e472c8ffc0cf019a47f62eb863ea3ef05fc0be90f702ca033c066805523fe04bc6a78d5b01be095c8fa91fd23ee02d4385880f0e6245140fd8d45046635240d581eb0b7a18fc8e55145819a030487d81e5228a35228fed0f702fa04bc6a7825701be47fc337866303be0b6402a8d4b03fa0c7446c91fca40710bc877512ba25607a2900c6cf1b6947fe097817d21ee0c246a751fda1ee05f46a7831d02fe356c8fa816523f702d48fcc707103e1d4c14251f780fe01ec6a491e91a5547d6213842b1aaa42b46a951119b6e0aac6a5510b801e02d488586e29aff35fc6d18087222147b68f68d76846706c411951e38af2478a8f9c81f23e31e7422651ef80be060c2528126a3db0ba46da477d901e1df28f5c6451b1d1e1e3b68786a3d3020c11a8214a3cf455c05a51e58e1202d28f1c421097f02d422684bf0e0d47866d191df85d236da8e1c087239908ce0438233042d446e0d7911a9ab3470c6ac51dd82fa447253ac67914e9476e12f828b017643f28ecc2f5060a0c828ebc6bd048a090c8e0c25d0431464e41a8765904e1d9287ec0f920bd229685590f7122619bc33188a505a60b54564c17d0ead22968558913114a43dc042866f0cc61af48c9812f1592352c8d580f905b2053412f80bb21fa0a2c1508242a32707fc09782a11a8942ae48988a5238235948558d0b03fa359c6b082c3232542ae8e086bb0d7a0174020806d017a42ac32551c1a382474e02e88a8a383342c48988a523a6464c8eb866f0cc647028ebc9130586359a8eac7a50eda1c128e9c261062606048c951c185a2) (ReplayFast.packedGroup 6 0x48ae02a918f87560e228aac21b22a945c602a91cd0432367c0d8825722e236226dcc05508561b9c02a87830e620e241d38d951b7206ac0fe81e6a2a7454c05a510d903e1e742244dd1874e453a6e5c1fd2289050e1c38487024d026e0a1809b231d361e8f3808e8137372c03e8dd1011210d41f383eb07da0c8c04d824704de376c8868d5081371af46e88089086a0f9c35f83eb066e10641918019004200b41f69247215a372c0a1813b0c7e034c04e80ed013617942f581dd231648ac9248d871bb646946df522b9aa2360c6dd91a5843a0f526e8c143025e48fa6e5c51505d248bc00f801b0042032406582192455050e0a181411b9646946ef826f234637428d2c07d05d236cc04391cd04d2491c10c8d9f1be6068c0d882571b1207ec01a8df900aa038c20e9145016a16f4384863f104210e437191a51bd9372e02f922f1b963544922c26f222f04ec1894dcb8a2a017c91792451b96022421a83e707d60fb41919117048e09bc91b8ddaa22f1af428a8dcb011210d41f386bf07d60cdc20c832307da017c09d80d30c7e026c2f59249222e376a924c13f075648dc1058a209b9737641378dca8ddf1bbc05a524580be04ec9228089086a491c6d3826f222e034a922cdad1bb2099c6e5d1a31b9548be28a814100fa0ba49178187010e47341348219034606c49229247810e09a410c802d086a0faa922c0551bce37c46cc8d850872038c210825703f618fc2de9144a45f0ba40a0842b0a2a01f409d86bf0d7a472c044843507ce0fac1f6802d06460cdc20c922f246e36bc1348218a46f01f4886c0e307564432917c247049a034c10c80ed1b45472e02a8dad1be2037c04391cd04d208641d58d990362095c6c29171816a07ec01a91538e161be403547038bbe37a2316ce01092a357209dc0df0c5a472c06780cd02761c0c6b690ad0bbe48da6bfc42322e11c0e6bf91530e0535fe91787038c5a470c6bf8703019a033c09d920b1ba6095489cc6f51b4935fe381862d027635fc89c91cb2386448c0b28055016a491437a81811a99491638488210f221c748918165248a0514005924105d2375c6f090ad24623762922c0bb0182053c920924505d2375c85681511bb234dc300804707b60fb4053524585d23782920d2411b4d1c4638880b4a4871b3c6f9523f9ab614546aa52399bde1b3c6f6522d825e48a66ae84291aa9482e905825304aa375c2ef8de0a417470c6d38dab0bbe482289cd139245e454e0c2854905d2454a902cdab05d2375a8ded18d085236d28bad209237944e689c9175231f04bc6ad5175a27214548ba90ad232145d609d918ea27318b409d91c3030e06041748d509aff033c0668d7f240637b490591be9aff177c6f684211bd135466eb8ddf215a14546ec4187a31a14546d9413ba39618b48e1912302ca0154381922d027635dc6b1923f04aa02d209dc13b1afe48e49168703239618b48e1912302ca01546a89139016a48141bf86630cda13040c391751ba544e66bf9239239618b48e1912302ca1c24410871d028a03cc9148d4e9aa335fc91c922d0e06472c31691c32246059402a8d51016a44e4902c185237b369c12a8de0a27318b48e191cb030e374c12a918a9aa348e46a88549030a454a6a8c12f1afe48b431680cf019a031c0608d5b0a2a35541f59205066e35426bfd239245a1c0c8e5862d2386448c0b28055022a06046bf8da71bc2095405a870910421e448de91391bb146f68e5862d2386448c916816500aa48e43818de11b4e095405a80cf019a031c06090f187d6481419b8dd4827704ec878517584aa35246d984950c6632f2878d0f1030218b437a8d4d825e3532878c14f247248b43819175239618b48e1912302ca01546d38de104aa054405a8d370e12457c87888211b02086c3718741237948e69168703239618b48e1912302ca015490480b5247248fa8f6d1ed05d247fa920d1ff1b6948fe91687030c5a472c06780cd018e030491b83eb240a0cdc6b552398c5a470c38182e9247236d291ec4810a1148ee1f68191088d48e691791fea46f18b48e191cb246b2294919d1411aed48c630083dca45f18b48e18183231548261299208a40b1c2c4078783064600b402a83a7240a0e22916c703085a10ac7008183118948ae1f58dac897f15e425f52298dea35328a7c055229d47fe3678db2a37f42b46f951bd8c5a470c6d391cb2246033c0608055006a069c007820f064618048df51758d761af4381864aa2a704bc6bf5111a2a637bc2128df49aff377c0c18d4e914f1c1c05a4703a3fe18b2376d20d049a369a316d1cb02ca033406080550c5a1c0c0c091110dda35846c98d9f22ea01f406f88a71b1e0c74141821b042a0ba46c648a78c8a35fa376c0cd1afe18b40608055114e1bb406f92290c8a370c18e90a9034606ac8de52298dda35fc31681fd0c8a370a8dec2191b651bb688880cf019a35fc31f85bd239605940608055237a1bb406f91352446086401681a307d645140408d6ea447448c6b181ab228944d6213842b22691bb606f807d237a229c8888d7f02ca015432292230dda47e605a831d23f1488e06780cd0c7e0304213842b24360c7485481a3035608648c6521b8baa36ea8decd7f03fa191406f86ed084236fa376d1cb1afe47ac03e911102ca015437691bca3d719146b251bd819e))) (q (q (ReplayFast.packedGroup 6 0x366a0e5c0870e0e207c39482150432086c0d181b11af200d40ff81ca87a30cac0438055016a1c2c40787830276170c8c7838d090e15b406882191b7e068c6e5413d810e01f402a80b5013604ec12e82330b82085410c821b034604f46f283d11bcd379635f86bb1b4b10dc2b685691a5f12842c643d18e1220843718707103e1bf403e80551b0634e401a83d0827b01f402a80b50e1220843718707103e1bf469780351b163664698832b0279362e02a85c303f64512697c70910421b8c383881f0dfa01f402a8d851a5e0cac019813d827a023a6c4c25b00fa05c402a80b50e16203c3c1813b1b5a36346c48dab22ba10dc6c58d489b13170c8c78dae918b026c078813b1bea3624888915d118936266da8087239a368418090ef02e201f409d8055016a1c1c385881f101e1bdc3c18d031b8a07f46c48def22ba10dc6ae8d8b8ada03cc1558487225936261958d89075637ea6c4c087027601541c3806b090e00cc01a856d1a82362c06891489a071c2c40787311b6a021c8e68da1060243bc09d8055241e09740fd81a50432079400f8029054a0aac0928d5c81e310ec0788a6f84da47f2078c13b087615b432286e701e21c3c8ae84a106321c566d881331a911c3e3878de7083a37a2387c425083e37c2373c24d04ae363a078c13b0c8a10ec0b8807d00aa02d4385880f0f061cc407886e71b5608a413492128dcf10ec2b6848702e201f48ae83191b1a035c6a4431984d2175431f422980aa365c6d58dbb010e09a410c81fd0346079a078c13b087615b4243805523960cac1c683870b7a0eac31f82691b5d035e07982ab2259026e04d80f1045242b46f680d70e1e0ba46ef81671c021b9c12a842d00fa01540d585bf0b86340c8a240d7813603c47008229215a37b4216808900fa36cc8e68d9f04b2170c06b83191bbe05c438a40d781e236cc07080d704ba370a38ac089239a367c38a90ad1bda29bc8a78d0383fa370a38ad0ad0e2a37b2537d0ad1bda022412e91710e2b0eac6fc422981e208a4387c0e31bf1170612e91e88453026c0788e011be610a41148ddf0b821b9e8948d9e8b83026c0788e01063236cc03e81390b7e370c0fe8a6f223d16fe09d911c863301f409d8055010e47341338d9f04320c5c12c81a303620a946c481fb03ca1cd43e8870f050b059c05a422981e208a48e191fa845303c48fd80f11b3e026c700842900fa05c402a825b016a143c28b86e71b8607f4043825b016a1c2c40787310e0e207c3a98d03050a43cc18c821b042e068c0d8914503ca36242e085bf054e08a483a46e7810e1c2441086e30e0e207c37e80f100fa015412e91e9042a086469f821b034600cc1e8d24f011e0f4409ec13d001d03c606f80f1013649246d28715030e0954901817300fa015405a87070e16207c407879d0f0644a46a886e71bb537466ed8dcd8dea37326dcc03500d53696924809b1b4a37946dc80e101c6376c1308dbe9b73026c92480f11b4a37940c3808901a20fac19b8323048e42b4901817300fa015405a870b101e1e0c8fa82611ba236e42e1917aa3eb026c0c380551aa2364c8fa8dd49bcb022406883eb066e0c8c12390ad240605cc03e80551bca02d407191a38d9e37ea6f2c6cf0e16203c3c1920300aa37bc6f283a70aaa0e1a6d2c0df1b4945ee8bd8d909ba3061c6eb8d97249a36ea6d2c09b240601f40b980f11b4a061c12a8055016a1c2c40787310f061c1c40f879d249242b46e890ad02761b9c8c5c3131bad37466e88de8a10304ec1898d929bc30a9418b4dd184aa04ec02a8d9b1bb606ac2e18317054a07aa6d2c09b249203c438ac17300fa1b3c38a4d3d866e03b420c47158e2a038c6fd471584a6480c02a80b50e0e1c2c40f880f0f3a1e0c8568def240637ec373c055075602242aa854d070e111c19183ed07d103c609d8d3d01e2470c6d3826b062e0b2c8c540f1813634f40c392490112480c0b9807d01e21b9c068824704ce09741f58d511b2636dc19b85c301c207f46e88dd48dcf03c404d8d3d030e492409d80d70dce0c4c87746e78112086401683e907da06c410a821b215a480c0b9807d00aa1aec35e80b50e0e207c37e924f249647a432541879ba63782078cd3d249242b404d920302e601f402a8db51b1a369c12c818701ae1b9c0784187813636d46c68259030e492404480d107ce0fac1f68323246d03c638a813b062e0a940788d492346369269ed249011234f4068824707ce0fac1f683232102470c0c39237a46e36ba840cd3d01a2091c840825d24aa03840718dbea4ab026c92490ad01120fac19b920302e601f402a80b50e0e207c37b86cf24a301546d08def1b8a37940fe8037074e01aa840c09b240134f604d80d72102470c90040d781c2035c0718daf1b7e47a469e508181360c048779249240605cc03e8055016a1c1c40f86fd0d9e4202927c0330125492e69e8d311a7234bc1d585c303f6453a840c08900fa04ec6da82150432086c01681b107d2362c1f69081006a024c6a052498a2a026c901817300fa37d4928924b1b5a49246ec826b04c2037c92752498a2a026c9245253890e04aa925d2510136145492552518136145409d924906263762927cd991b7a49360fe911ea49737d413386cf1bb149263678df4a45f107c071863f0b7a112483f922aa31f107402a832b231d) (ReplayFast.packedGroup 6 0x31404d807d0d9e45c46f992311b65469e38488210e3a1c1c40f879d02e2106c8c8c09b00fa002c0a281910899462e0b8841b01a2031403e84350872379c6cb8257016a1c1c384881f10421bf43c88d8307ae001417491619b56170410a8d390436024a6c1c3f51a7217041748daa870b015400282e900d636ac0fd82331b05072e03e8055083e0eac0e5864521de0e146ef8173016a1c1c385881f101e1e743c1844d0a9e18b21c2c1cb0c8a43bc20f807d00aa05c41c280b4a27348c41fa8d8b9b1a1704698438580aa107c1d5837f0c8a1c2c40787830c5a1c24410871d0e0e207c3ce81710cc619ac2f18d450d761afc2c483ab083e0e1491585c323ee367a6a2c2e91a050e1604d807d00160e140a2819119a918b61bf838707160c8c195914922de37d20e5c3ab083e01f402a81cb1bbe364c0b98645030e43bc2e180b50e0e1c2c40f880f0f3a1e0c226854f0715072e1d5841f06fe01f402a81710c8a43bc21e80b52272121c31680cb0276072a316c07d02e20344062813923da18b48b88233043212546a281a31b16351a89cc70b101e1e0c38488210e3a1c1c40f879d02e203141d5841f013601f402a83870646002c1f4923b0289378601481269ba30154385880f0f0604f41c342858196072e07b8126827b05c403e832b05d2472a04dc0df02761aec35e813d01364474325413da48a026e142809b027604f42b681cb07c3375c8ae84a11a9e04cc6ee4285839637846e88de107c204f40e5809b00fa015489c8187085a367437f8284a273378409d81cb2342376a6f0c3e1013604ec09e85690ade15b424381cb232a363e1d5841f00aa37841378701070e0c8c19591491bb10f860e583e11b1e3742840c2cb062d363e1f0825f0276026c09e85691b96470c2b7856d090e072c03e8055083e0eac6f081871b1e37646d6831704aa0a941658167234e35526c7c055027a026c09d856d090e15a42b783ab083e363a6f0c41f0c7e16f484043e1827a072c04d807d00aa19140c3842d07c244e46ce82858f06203c38582849b3b10b41bf813b0ada121c02a8de106460cac8a4916f1b3a0e2a8a4c08907d544e612c8d9a9bc310b409d856d090e01541c685c31b350f860e5813d0c8a061c216809b027615a42b7856d090e01f402a83ab1bc20f8489c914904aa0a1289cc055027a026c09d856d090e15a42b781cb0c8a061c1d59138a2930dfc8b785c301120fac6c6802d238144e621690818e020e2a1f0c42d06fe1c1c385881f101e1e743c18447070e0e2c1f6832307c245ba6f0c3ab039604f43228187085a026c09d85690ade15b424380551b1f0cac1c38701a3e61dfa09ec13b01a2072c04d8437231604ec06881cb027a0c4c6ed413d8e02026c21980d1039604ec09e8dd9062e0b2c8c8413d883601f40e5809b0876061c09e825500aa050405a870b101e1e0c383881f0f3a0eac19581e88e03072c04d843b030e04f412a84330836034403e813b00aa050405a870b101e1e0c39890810356170c8c781eb1bc2376209ec09b08761aec35e813d0c951bfe12782591b1d04f60e5813d238644e46d3413d8396026c20d80d100fa04ec0a0813f0e021bfc09e85c10626369a09ec1cb013610ec0c38433083634cc09e8d308e03072c04d843b030e10cc20d8dad1b3204f612c813c8dff00cc19583f501221c0437f880f10421e0c3cf87288397037c0e5511f886e37a26ffc06104be034a6a0cdb50b8235020e5c2e9039537b61d884469b9702241f5833700420f9c35e825f01a603b484445df84da177a6d8c13b1b4a15b46f78db1094204cc6ff4dc1a2c2355a6dcc0550b7a45140fe921a9b6337bc8ae8d5c81af05c403e80d69b4b10dc21d8dee9b3b0eac6f847f38fe6209c6cac8350da135fe21d8dfa8e5301541d58387242a111a0e5c171013601f40e583cf0e5235e49238d951afe43b26cac42d083e37ea6bcc3cf231a231620f8dae8e5304ec219856d090e02241f583370646008401690ad0602015446291cd248e0864877825d016a1c1c385881f101e1bdc3c192511af21ca46cb4d7980aa0e1c1c683a70b863652462c13b086615a42b7808907d60cdc19183e707da0f3c8c68da91af20e9c3bf881f0f3a111c6d741cb813604ec07881cb2222457491641cb918a096c0b8809b00fa04ec02a80b50e0e1c2c40f880f0f3a1e0c0e591c31b5a352c6d5915d086e35242b684a1026636c26bcc13b00aa15b42438387075636ba6a5c32b238601546d783ab03d30e1c243921f0ac5072e462825b02e2026c6c4813d0396026c0b8807d03d22cf609d8d9722ba10dc6a3856d094204cc6ce41e9810e096c02a80b50e0e207c3a9813b03d20324068856d0e5245742508d4b03fa2cf49088216967b1c2c40787310e0e207c37b8055005a068c0d881e703ca16f41558b3d1a8a0e846dc4d4b9b8204cc6a54729810e1c2c40787310e0e207c3a9825b027601546dd81fd0e52086c10b80290346079415282ab024a354a394c25b050107a6043813b0d7e1aec10a82190436068c0d88da50e0e207c3948dbb1b0607f490341cb810e096c03e817100aa02d4385880f0e621e0c09d837f039636648b78dbd03fa079c0f481a3001a0a941558219071a35540649252839701f402a80b50e16203c3c1813b06560f446c781cb01a215b424383870756)) (q (ReplayFast.packedGroup 6 0x4b621a80d1018a0eac06b807d00aa0a14096821903621c0c6c98db71b02092c0fe803522a51c0e1d580d700fa01543738701816a1c1c6e8881f23e50a1621a80bf018a0eac06b807d00aa483405a8707103e1e74226844906160fb46c98dd91b6e0fd41f781fd21e634dc8aa8dd4825b10d406b807d027601546d18da7049a02d46e88487092a0a146a440d78276035c8e1825f025a106c3808b3d0e06480c5d7818708521e4a5d7d203027647ec6f28de8967b1c0420d842508561e4e6fc8df11b9615a2380c41b083e108c20e8d9f21da15a42ef8dcb1bcd04b609680d71b9a1c0238ac0b51a7e1c22380c12d01ae0fce8e18ddb05d236ba096c167025a035c09d825f0f2504b609680d702762cf41f987011bbe37946eb4701a38604ec8fd856d05d236ac25984a10e290fce03e8055025a035c12f8b3d241602d438488210f22470c04d86450e0234046d381871bae42b41f98dd8967b04b406b91c3013601f409d8055175e19148ba80b50e1220843c88b3d1b4e061c6ef86c90ad2372c6ec4b3d81ae470c09d91fb0ad2372c1748b3c975f04b406b825f2386018404d807d00aa19148ba80b50e1220843c887011b4e061c3648dd9011243c2096c0d704be04ec0968793862e1bd41658d4c8d930cac918412d825a1b240b8862d086e375a364c12d01ae470c3229175013601f402a80b50e1220843c887931a02369c6eb8187215a10dc6ec8ddf07e718048d383db06620ccc17582e30d920fc41f990748f27035c8e1864522ea01f402a80b5025a351436782e90e3b36cc21b8daa825b191406b809b00fa04ec02a83ab0e3a05c40b7862d030e353c2198dd90656469c3c9880f0f0604b238ec0d7238619148ba809b00fa015405a871d0e1220843c88baf1bbe061c2198dd90656469a5d7c0d7238619148ba807d00aa02d438e82e9238636cc2198b3d8e16203c3c18707103e1e748e18d4b1b591c761d5864501ae026c03e813b00aa02d4385880f0f061c740c38b3d025b04b46e34b3d8a920dfc331866d0982353c24a8cbd0c560e2a38ec07d00aa02d4380c2e90d9e340a096c25f00c20b0c8e481f7005216f40968487071518b60b881731bbd082e35f86bb0af21624105430b8a9e3742105ccd704160c2c6d3413d8e16203c3c1918f245604f46ec40d78276447406b43e18cf234120e5d12b0169035e0e58ddb0396026c09d866f0cc6035c1f086450c5a37a4856915d05b248a46d89177055618c45d7462d885a37ea1f0c645240638042168429237e48e206bc171039601f402a83e10c5a191487780b50e16203c3c18dfb1b3a2cf41f081cb0c5a05c403e80550276191487780b50e16203c3c18dfb1b3a15b4243854901ae3702316c09b0cd6198c21b843b1afe447c6cd85e30b860c1460243e1839619141c2d1a31bf1072e38e83851b26072c09d8d530ada15a432284870ade0f841d587010c59354e04d807d086e10ec2198dd7030e37642e1832b231e469c3c08d3f90421e421c2c3850e3b107c211841d0c8a43b21c2c1cb02761afc35d871d0ada15a432290ef1a5e04ec2b684870c8a01f40b88055016a1c2c40787830c5a1c2441087910e0e207c3ce86f70ad215bc6cb8def01ae354c2528deb076a111c1f683851bce1ca604483e6870b026c03e838507ea48c469c85c11b5518b602a83ab0c591c760b881cb013601f402a8437087610cc87780b50e0e1c24385881f1042203c3ce87910f061c746cb8d991b420cac89c87288e3b01f40b88055016a1c2441087910e0e207c37e8433086e0344062809b0e3a0eac6d28de71b060f6c1eb8601000a458238ec07d02e2015405a870910421e44383881f0dee10ec21b843301361c746f38d83070a0f5a38ec2e900fa05c402a80b50e16203c3c18d031b12170c119914f231e07ec6c241cb813601f402a81cb1bc2367c69f8ddf1b26375c0b98063215a376432290ef030e02d43838709103e208437b871d0f22469c191800d23160e841cc85bd00d245126cfc421083a44da69fcde10396191487792391b3e42b403e817100aa02d46f98dfd05d234fa6fec3a100c601f40b88055016a1c2c4078731064600346fe83989be742b438488210f22026c03e919123ea37cc6a251f5a15a34fe38488210f22026c03e8d3f1a05464638488210e3a1c1c40f879d02e246428f9c79d0a9e11328f6c055016a1c1c40f86f700d6000c8a251cb8512034a6f0c1cb013601f402a80c501a2106c6f08ddf1a02375c0b990ad087237648778187016a1c1c384881f10421bf438e87410f22469c002800b001a0cc4199814505f2472c6d382eb0c02083c1ed86c90c360fc483a51cb8b82085469b821b07ea024a8d3d23107ae369c1fa85c11a6d462e8568dd9013601f402a86bf0d7a0c8c002800b064e01ac0a28dd503f6053c6c083bd0b7201448af841506ed378620d81cb013601f402a8171231643bc05a870910421e4491c90ad1a8a378469f8df3a462490a69fc6cf1be636cc1eb85c107ea34fa6f0c1cb00aa026c8c5841b00fa05c487780b51a8a48e409d8d9f234e0ed41d0870b101e1cc40658323001a0ba46f08487073637f62de830903d5378620d80d10196031406b86cf1ab636cc6fe8219095237826cfcd9f0d9e36828d3d0ad0e1220843c891a7239635128f4c1fb20e1472e0b8841b01a2) (q (ReplayFast.packedGroup 6 0x491c8a4802b066e417c6b58d651ada35848918037074e03840fe806b0dee207c38380b5083e35c209ec2a707a20a14153831121de12fc04d813b1aee0e146b28d6f1ada358404084290a2205d409e915d1a8514460fe80e1010e026c02a80b50e16203c39885111a860aac38081e48a23026c09d915d236d0c46153831107a3470c25f838486331c5c6ae4311850a0a9c87784bf06fe444404d8d77070a35bc6b0816b0102026c6b280e107a246da153c2a714de0a141538311097e1b9c04d813b1ade35b46b083190ada12cc2508d43026635ca18cc09b1ada0c646b180811aca038409e8d75226a1bfa285c5110a1641d2188c311097f04ec87e4311854e026c6b78a6f050a026c6b2813b0cde198c6b083110ada15a409a8d73094a13cc6a182d91ae20aac1d5831d16bd0c4604d8d6103fa12fc1348d6303561094040824d01c2015409e80b50e0e1c2c40f880f0ea61cc418844bf8656026c452863f0bd635c41d5922f08af0f4c55142a7850a04ec0628ba5054d0f9e2eb81f2855b48343768da2854f026c21d813d01be10e420d80551aca35bc6b88d751ada093404083ab097d0a1604d813b050a43f46b442858c8a04ec35f86bd050a0a9c8e190fd070a02241f383eb1a7a37fa153c2a70c8a04ec87e809b027635b46bb8de5236d0a9e32290ef050a026c09d80550dc215b424388c5079e02241f383eb07da00b40158323066e417c6b58d771ac245a401b83a7085a0e343bf87810f0a207c41087d10ef21b8c39a835706aa470404d88a50c22164c67e80552246358c0d59143230e003c0fd82ad054e115c84c48c5850a04ec370856d090e191487790fd06fe444404d80551aee35846b783850b860cac119838d1abe1e140d281fb0fa21cd40f346e18c8a04ec87e83f2870b026c91a4285850a0e1406880c50136229409d8d7f086635c46f8814d0c0200a410c8dae870b19141c28285818a191404d813b0dc20a1409e8ad1238648244624b3d8d9e44da568c09b0dc20a1409e864521de2b42142c0d1018a026c452813b1b4a379421982850c02379a568c0c5027623165d280e308360344062809b114a01546b68d77215a45046b782330b8208540408d5f1a5a086c05a803507ea455c04946e1818a191409d8ba50dc11e4e062813b17491c5e3008d488e0736d42e18d8c8dc3026c4528d770dc2470c381470f8926123c83a46e1813635dc12d83ab01c6106c4528d610b861b84381d141086646da370c09b00aa08cc2e08d5f1a5a07ec37043f3813646e21edc2571b190c2e88786f6850b026c09d8d6d1b5644fc0a6413d82ea05e46ad90f71ae904ae05a910d0e0d03c602a8081224a463a04dc0df0135035e6c981870cd6198c2f18dd70b86338204dc70301ae04ac09e80f10f26106c059809b00fa36fc5378d9b03fa1c5c1048ad281e30f6c09e812b01ae026c09d866f0cc603c49018285061610b421491bd010e473489b8de9215a457416c8dd9063a4872185c1871b6a021c8e68da103fa0c745484285a2763712078c13d0452369c462918d079e109c0788db28453106c92383190e1d04f606b809b061604f41f98dd322520a1459e822900aa0194335866315a618ac104860123362b425d7d0ad0bc52cf609e812b0f2736bc133911687e7491409ec12b07e604f4381c0d723291c060d18217043643ca37fc055016a1c2c40787310e0e207c3a981fd236504f609e83db82560ba46ed413d861604ac6cd8daf1bb6095c0438269042a05c410d813c861704ac06b8dbe825704ac20f8423083a367c8769245061642b46ec82e901e10c2e211841f083a43b46eb8de7248e0ba46bc412b81ae1aec35e812b0c9508a60fe917a827b01f402a81fd025b0c1487a412ba48a04ac09691c314de10e4902412d825604b409d813d045205c40b7862d1bae44f46a74229825604b409e80d7013601f402a82291bae364c856831903fa092c6ec8da7016a06ac3848db9104218fc3c880c3017a43cc10d821f043a34dc6c0804901520fb410483da84530ba406b807d00aa04ac096824d016a1c2c4078731027a08a46d586ff00c617541d083b107320cd46d4422984d20c6431f85bd045104f603e8055087610e43168d971bae095c0fe91f8825b035c6dd843906324782095c0d70d761af4325812d0756026c314812b060209bc31f85eb0bca17a46258c4f0cf63412095c12d14de04ec09581710c5a15b42b484870ade363a095c12d0756035c03e813b00aa04f490680b50e0e1c2c40f880f0dee1e0c398830b05d2364c0fe91ed21f601ac2de82a5000a18fc1c380c9090e04740958d4e8617035c8ef413d81ae0c2c09e86e70496364a09ec30b025a0eac03e8055016a1bfc9238269242604f237fc07d00aa02d4385880f0e621c1c40f87530dee36346d381fd00d6000c188d1b103c90c2e06b8db71b46491c07887031b8504b606b86bb0d7a192c09680d1027610ec185862d2102449a185c0d102760c4c21a843b0756035c03e80550622483405a8707103e1e74226830b05d2377a185c70b101e1e0c1d5805506163764195854f070d0c4621a843b025a470c1d580d700fa01546d38db31b460934380412d81ae1aec35e812d0c950a1687786ff062104b6068813b087604b4189862c825b034409d83130876034406283ab00fa04b46ef917123f5) (ReplayFast.packedGroup 6 0x16241c28579131230042ae831f0d121b4c41888351066209c411880705c2369c1348219025a005c8bc42e18bfa180c17586b90cc205541f884530a7108a61d0844c825b021c35e9113042901be35d809b1b9201bc1348087043206c410a821b01361b9c0b8807d025a36646de8d8500b207e418e80e5045243d2096c09b00de021c13482190362068c00f8017025a02ec067863f05c21b2c0038d0f01ca460c02c831d21510b8600f8017000e1b2c689412d8d7a021c1348215043206c4122801f002e086c373817100fa001c11482e10876034c075812d1a250b86373817100fa0b848bc812d800e343c072918300b204b2170c6bf0d76370c28a85891b7e15e41828c0080df17fc03782e105d2143a288c03f0d950b86337866300de14440c182e08d9717ac038406f80de17fe1748dac8b7f1c3405a4511813612fc0a086bf02c60ba46d18d331b66054418e8515140d050601f805d22f101be04d84bf00ba1afc35d814101d600fc285843b0ad215b42c684f300dd142e174850a829b10740a6450b8d761afc2c48da31b6636bc18e85150af230020a0c6bb01361afc33786630d7a10540a0843b0ad215b42c684a505c30b64285414185d21aec35f85891b4634cc6d98daf07ea0c742bc8bdc8137026c06080cd02ca05046b48d6f1ac2020402c825705c20a9c6bb82330b8208542148d5f1a5a086c01c851101b2035a288c3f51ae10b8613891ea8283026c0a082e087d7376c6ec86bf0d7a34dc20a816307ea054451841418282026c06680c1000e0fac68f82e91b5a17e410c43eb8c8a43bc0a0809b019a030435f866f0cc60fac16c85110466170410c81630bf201f40038d0f1a1234a46868d0700b20aac214803902a203644fd915907a627d2288c09b0cde198c1f582d9028212fc05d80c70a1600fc2df450f8176031c00391091a21142e35f86bd082a058c1748daf1b1a34cc6a483f502a20aac4f7414181360504170c00721a6345a0a0c6630136191433585e30cde05046cc8df522de0b8416c8d5505560c145b642e18306490a0a0c64521de198c33783eb05b2050404585c105c2142c1748d8a8a170aac91342e185d20b8225fc00705d234420a0c6630cd6178c88891470d7e1af420a8163028212fc6cd8d3107ea054418489ee897f1af435f84150612143c285414185d205021f5c09b0c8a03340608183097e0ba41f59240828301f46fd8d41241e0fd406e803922b1026e04d80070a22342a04dc09b000e144468b409b80fa191404d808704ba085410d85c1046605c428881408bf303bc00f80170b7f0f0c0384141800e050468f45118136021c12e83eb87d608620a0c0071a5210a468780590281142e2858bac8a1f170c6f48d3907ea18ac5c6450b97820f4c5c543eb81de0faa25fc0071a520fce3678d2687d7007c00b806c8283001c6878d231a1a341c12b803907ea037406bd1e70125026e04d8645054e05c40b7862d1bb2369c0c38d4f22ba18040a080d687b734bc2b643d186fe35441c2409b800e026c172d1d31a2d026e322809b05d20a9a04dc645054e19bc331809b05b2369c6d68d8d1a9236d415582e11bca47fa170cdb519fe19ac3318dab0bc61c0c5d68bc105ce0b8428b850f0d9617fc2fc907482871b3416f82e50a15026e04d864502860a9a1c2cddf0d7e1aec2c48ddb0af2335a0a1c14301de017c89842a7a46642aa0a6c0e70169050e00382e91a2d02ce0738dda8163001c0738d22813736b43228db50852363402c80071a2203bc02f809b224602c405980b5027703648848d32816736d42148d8d00b21c2c4078783248245742b68dab090e0cac381838c816336b46da84291b1a016404d80b1016a039c6d740b19b6a10a46c68059000e3444077870b101e1e0c912871d06561c0c6d7838907420e8c6d48077808a01da057c03f22f1026e04d825304a2364a04dc3db1b4d001e09d8007029a026c1358317059643f48ce409b82760a9c04483d1000e026c09d80af0622358a057c143013635946b081fd054e42b46b683cf029a02cc05780b1000e01541c28dd322d2450c37483ab1ae10e169228006854f12fc003813b054e0c461338312854f001c09d91a10709053625f813b000e037c18884bf029a050c85680070136015433586631ac235b46b281fd04960a9c6e985e3085a170c91188a323110536003915b000e053409d831184d60c5c15e809b1acd053606f8007027605341238312829b12fc0a1809b1aca35bc6b0814d050b10746b8414d83fa026c6b78081000e04ec02a80b523121c2c1c28d63101e09bc398916b062d050e2df80078136001c25f8d68827b106c21285df1bad001e142813d000e01848e182ad07e605ac8568089079e026c09d814321da35b40a6802b07d610cc59e4143811204ec0a18ba5013604ec02a8d651a86448c6bb80e1085a02d4385880f0f060c448a48323066e35ac1d38387090e12542b68d748287026c09d805521ee35948918d7701c210b405a870b101e1e0c188914900560c8c19b8d6b074e050a1f9c43514dd001e0b5813d215a022404d813b000e2e946b64007850a04f4044813b000e0f460a6802b0f260faa003c6e7054e0f3c04d80551aee35946b09169085a03840fe831122920cdc6b583a723da1ba400381e6862310cc1f942a7a15a026c09d8055086a))))) (q (q (q (ReplayFast.packedGroup 6 0x1c9e3ec87c48e431f643d8471d8fb21e6a38dc7d90f191c5e3ec87208e1f200c3fb470d90061fb2385c8030f311c26401878a8e0f200c3f045fd906617f2381c8330fe11c0641987e688b71db422d46ff8eda2002376c76d0f491bae3e887fe8dcf1ff43e746e58ffa1c9a29cc8210a7117e641085f88dc720843bd46e190421caa35cc82f0d711b3641686b88d97209435c46c990461ae2330c82b0d7118b641486b88c07203433045ff901619822fec8050cc114e63e5853888b71e9c22d400f8dd6003a2fcc6e3001d177e34990de8b83021c85e40ad810602b2054c083015107c603081f087cb02241f243e981120fa20fac06103e907ce03081f283ef01840fb4219810e0862109c087042508560438214842f021c10b439980c60e62092c05f024901d602e8074814f020c05340a581060292055c083015504a602f8128824f017c093407180ba01c20a3c085028d052e042814a8737018c1cd439d80c60e721cbc063072d01b61e7806c8a23001c8c0450f867a4272285c043210912fe0038d2887fb001c69343f3800e34921f8c0071a450fae0038d1e87cf001c68d43dd800e34621e8c0071a250e7e0038d10870b001c6874333800e3432198c0071a110c7e0038d068633001c68542e5800e345a170c00719f10ab602f86e4854f200c3a742838c4e08fa0a1c0f700be434c092413d8c4e103a059c79d0895025e031839e80db01bc8ee806f00da0c3a039c54f167101b6039806f00da43fc4544073827601b6152806f04c202048bf8313233a030406380bb030a01cc036806f04c20c4c05d80c7012e44240378261062602ec0a1828a812f0a9409e806f04c20c4c0c280bb22fe467404b8081000e343c6938d11084e09440d5828b0436083c0598740827b01cc03782610626061405d80c7018245fc8ce8081027a01b611985c110fe470410d801700da001c68585671a1a341c079803902a2036404781450dfa207c38d413d80de098418980bb027a0a2c063910902871af48598242827b001c09e407380de09841898185019e02ec8bf919d012e09c404083011a8e350c67d872d1ab648fc213828b0436050c6a4807304a2301c10782f50e861d141758321101e1f443b887310f2a209c0f583dd100e1a1c19883330cc1050e037917f04c20c4c0c28d43247e33ec13883010d7e17040b18d2b02a2050c5038a2905ea0ffc1fe907c80e702046a4831904a218fc6ab85bd01ce44040f5406f80de01cc141813a82871afc35e8414816b01ec06d82270072023a039c06f000e0ab40378007054e01cc05a91c300de0a0c0038d13063a001c6888d1319f21af48d580f91a0e090482f821f23762bfc0bf85fd0c06050c69340b580de001c05a82ad8506345a153c2831a3d02d603790f70cde198c16c8073016a0a0e07c90d320bd02d687b80071a1e344c68482ab063a44cc53c407380e602d400382831a2d04f668886450c0234a205ac073050601cc03780071a3e1914694800723863444300842904a643dc684805702d6020412f8d23016202d438488210e821e448ed821b041e00340d383d91a1a0fd48e88d068277001c68a407380e6001c172407380de43dc337866305b2474c039409b80ba44c204bc05700b2351a039c139122602140038d1f0c8a34a43008d1104ba0864014905f02fe0fca037c06f2386026c153813b238635a40b58d6304a63594072831d04da001c68580731aca025c6b6805b04da470c6b191231abe08742eb912e8277026c03791c30c8a0a9a057c1af04da01841f3409b8276376403791c31b4e448c04d813d030e18040038d1700c202bc1f5413d827a059c6db80e523860ab404b8dd700b602d438687fd0f9e1c2441087910656369c6808ddb14de10ec6ef85150af20e141eb855d0bfa180c1f882e305d61c3a09dc06f238604ec2ff420b835e07720f4c41d085237ea09dc09b232a01bc04d91c314de10ec285409b8136376403791c31b4e19140c38601000e345c07780610d7e1aec35e8ddb07d600fc03883cb079237742c6840f1baa15ec1f78c808137026c03791c30bfd026e037820b01360ba407791c300c204ea04dc06f2386448c04d8645041605c417481e8850b0e4425e41e9a38645d412f80611b6a36bc21481e91b5617e42ed81f283d303bc02d832b016a1c1c385881f101e1e743c181e9238601841d083a300e201146d4420ba38612fa059c8210e1202c405a409b80de470c8918061000e18b404d8d171bb2369c6ef80ef084e1454059818722ea18044c783d11bae1b243c888210e1202d406c91091a6d02ce6ef8427000e345c07791c300c2025c6ed80b31bae082c02d832b016a1c24410879107ae0fbc6ea804500d90a0e07780612261026e0378645238647ec1749200812f10e42ef406f80de35bc04d8d690dce35948ca8d691ac20a1404080e502d6016418e82830436025c6b1814d810e41ca04bc209215501be037809b1bb246546e38d93012e0b82096c2690c7d025e21d8db701ca059c6c9824b00b2001c68b805d00fa376c0a68707103e1bf418f80cd017618fc28886cb1a6e00c4021815107ea025c0968d7a863f1afc33786630d7615a42b6858d09ea129416c82dc85c3059c03e8db701ca01641258ddf084e02d438687fd0f9e1c1c40f87c90a2a18a435d80071a2e017468086bf1bb6) (ReplayFast.packedGroup 6 0x1d763ae8836997b32f43164d5f9a4a11ba537c67914dd357613281b703e5356e0d785e503b9355e12f8d4a9aab012c0544d53957e2abc1a78a9e9aa310dc3bb4d4f8c2a18ac36588351a81353635d81bf837a06fc33b4d4b835e07ca405c3351015351e214832b0b860e326a2c5770af63a326a1c3ef08023b926a0c6870da534f67fe83b1201534e621c839c9a6f09741094d3180562b442308112929f41bc35044b188c612c41a086768573017c15c45ad8b2616b249cc0510fbd246e49c891b06a2253a49cc353069a24e2697c7ad0fe934b68be851a8573018c25c42b18562196415c4d1b8a2a0f5a689c3b507623c7a687c261051534361308314820b041482f4cfd80a200ba568c59d13671a6433b49a78b76188c31280ac933710dc1ce479788621e5a186c17d04ce0c324c6c0ed015125ee184905720ba1b524bbd05b0da125ae0f18f8c92a716442d4493f8b224262486c53b0d8d231629d848486fb19fc86742f3918a0df417985f51365233633186c6918b263448682f3136601f4040819d133613d427d897b12d61a242aa88a50e4e20ec18286d490e70bd4687437d85e626cc36c837c8f2f0cf41cc437d927e01f4040807b118a266c1be852315a225ac2a0854312a621cc4c6844119f61f0c3e3870b0e46101435a815886fb0df43cb88cd19fa25ac242866d135d1e5e4bb837d19fa25ac24287970cda1b1c30e89a692ef24fc686897712d5231649f88c50b1926be31086c68f2f121468987c3054e1e5a462c53b15a225aa1bec37d19fa25ac1b689a7069226bc3088593118a169c683c74b0fe933f649f8977931a01f40408d1b1149228e69284768f2f186403d807f11450df64a9837d0f2e14dc67e479792a60df46838349010201ec20387970e0634b41b189769a5b013c69683769a1b0bfc67e437d92a60d24040807b12d614cc1be8d07080d0df603e80810f2e1ef4686437386e600641be4d2d85e617bc4d94d2b8db21b1a694c04b08160cdc1ba4d278ce616ea692c7210d99347e36d86c69a370bcc4d98d1b0a4e11543e087ad09c211ba568c5231a3e266c568853d0f82254c4c687ad069a348e22a84749a3f01f40408d0d131a1f043d684d90a460bcc4d9845508de346e1a885ef134d34664098a749a2f18444624d158f561f742d3865b08dd344e03e808108a211744c6897b0a4315542904d118c3a1b1a687c30505e13436452898c9a171a6c2604d098d360b4a683c613135d340636e858c99f31984387860a85e70bcc4c6471f90261a9238bc36d0b750bce179852b0a4e3402179c07d00f61c5c35a82f302b2341a179c71f22e61c5c35a807d00fe263404087bd0a3e197c17947178e2e33e417c88728e2f263433c807d010201ec36486cd0f7a1c5c45281591a01341e4398cf9931a043c4b584e319f1340e26185829a0321cc087896a99ff1b743634cfd821e21ca67dc54d0a3933e603e8081114a11543e08cbd8f5a11c25e0c6e30f3d2e96409869e971b166c2cc802e97171c0c3644b3d89b611c259cc2872395229629388a495a301f404085230a762634452896a94df471434f498f8362084a4bbc9af134e2316040807f114d228e11781c7114522a640a87f4914f164c30548a588aa147a419c33507760e5a418c72922920cdc844417582ea05bc418417582ea3bc40bb8f4882eb05d40b881791de520c60b981711e310c2e1c4830b00d520be77685c31dd520b60bd80ff028d162e31384168b0b162c3618584905703bc0229082905305ec09247cf866a12cc3e746ef80fa016412b81710ddd209e4138421085640da413d047083e40e2412c5a10ced208e2a186c690430d0419f8676903f14f4207481788ba1212407c75d0f821462406c2910545202e1de8398901310843a1480780be0604069480583060492401c6490d8d1f4e3e983209003004c846426384c60a2a3ffc5410d8d1ff631082428fa306143e847f7822603ec15147f189de117487147ed8af6111a3f5c325070d1f9e31c86ff0e6d1f86093802b072d1f7e3c583788fb314cc35c47d7859a0b2433b47d184de42523e7c437072d1f2e20080908f930f2446847c5805a0dda3dcc1b303b91c9639281a08f630cd404b47a7854a44b23d2c4af0eed1e6e21c8799866a0e623cac043211902ce3a180b28f2706041564791866a0ef41bc478f836a16b23c6c5b906f11e2e19d83390ced1e0e0b987428eff1b34395857c85af049c34d82d0859f0b3c33482d681af01ec06b477b80b245120e5c0590395036606c91588eef018c85240f1884a03c2374c05b0dd11dd60718dec8edb10848fb476b8a9225da2b3c0070acd01ae02a806a8b5719ec2d545ad8cf616b20f2c05903c9024e03d8092841f01fc107414580fa05121c4c05b0711023e03d808e87b302041ec438780b60e1a1c6c05b07190e2e02d838a83d701640f541e780b2079a08fc057023d0f5e04083d6812301ec048409580f60252239c67d08e511de33e847688eb19f423a44718cfa11c2350c6790d411a9633c86a488df19f423745af8cf616ba2d3c67b0b4d16a633d85a88ebb205c4044753902e1faa3a8c8170f711d3e40b875c8e7b205c39e474b902e1f7a365c8270d951d16413874a8e87207c4534741903e1e3a39ac7770ee91cc63bb876a8e5b1ddc3a847238eee1c8a395c7d90fad)) (q (ReplayFast.packedGroup 6 0x437c2409095055e421286fc8e31342018c02e896509be437c8429094a1bf0e8491e50bd85424266744889a855f0c2c47182aea10b3a04801838d85420e34842509580c601847d690bd1f5542167bd83b51ef1239e15588e6871b07ec44d432f8196031c2b642af89d62682005c5c304b245448a5838d00160cbc196912d055e0aa434f85fd10210c2e2b7830aa10715a425c50478b2618442d44e498ce2199425e430b9c920c2a7fbc01d002241e4089430b80ba0c2c8238e8c9d2b092c02988ab0dae43ec0f24e4986160e84471805f1c9248f474a83a71e0304bc78e40d980fa036274ac0cb018e018c2b4903e9c930c2c72483ad1d293bc62c885a69d2b017c0978f289d133df40fd8fae9c93139c1858063207938b634b90989c4f0e9c7fd478d804200443c64d478d4a164c3088df28617351c1d883b506160e84471806300be420c91e8e1b825e3c6a6e4c67f0da1351e185805d00c6411c74144438c4e028c20c443f87423722185c443087e0ea41d5830b0c860e846a34dc3860a43626a3c8e30196031c030805f00ba014c01085691d2239247138e9504b2370c716807d02de1c443c391491d12351c24385069b870074063905e86170e8c1d580cb018e017418585691cf524a6065802112510c2e1d0830b1b86372647185089b870ea484a430b8752370c18590949b87032c063805d0ad20ff2185c3a1061616de01080110c3e16dc1bb49298c3e0f92185c47f0d8d00368788e6080070034001830a91d718646e4449788a6125a471cf8911c523a6292916691c73c043578ef111d2238c47583ab0762018c2408ff691d73c0447484fd021e24cc0c8885091c73c04357806100ba38f478088e909fa13c447188dd1b8624a2471cf0111d213c4357806300ba238c6e185e911d60e0c7304dc3823a3c04357805f00ba386a474d0df1b863c042fa802100223bc42f783790d5e23a4445805d112643d444f48e98bde17a4010801106f2018c02e908511d243f40f18e5f1cc20e8c49e50fd80ba237487ac3511cbd370e78090f51b8542168428892a1eb3bc486f85ef1e021abc010801109ee0de487a88dd1116078c2f4893ca1f7046c08b910aa1eb018c878c3ab07623fda86fcf010d5e437c030805f21db04bc77d46f78dee443c1c350df80c2017471e50c1804200442db83789e5b18943634f01a08e4304780805f025e3cb2860cf0100ba411c7485095a08e018c02e8e910756410a841c06300be0eac792c12f1e494206229846e9e03018c02f8f011136411c25c8897099a17d44454f01826a3c027c4c69505b63bca780cf011de2018c02f805d1f120b6c0988e21075215ec7a485ed21053e2602e90471ccd3c0678090810bea4252780c06100be01747804f519ea207fc7c450bd80c6018402e83a9076a390a4d2c9a5098a136449449a59266131c4ba48e991d2078c4d250ab83f207ec72d4281a42e0a0284ad09d21324252778d0471de142a677c812f1c7542960978efea13b42744ba84e71251427626884d512654266031805f08ba12f284ad09509c21374499509592ca139c490508592d2078c470508391ce078c4cc50818196031c349856a9de33bc4842805f1e5a42040979082a10b3bc484081352107018c02f805d1d22389c2468e8291c7225c47181e30bd225e2840c05f1de2018c25c88fb033a25d2780ce4902663c02839c12f1e19417673281311c35411e06580c70ad13bc63578ef0a0730c1c865903786423d7e39a883c9e9324cc0ce88ee9e5f018c02f805d1e133c240978e609e3307f40fd8f5c9e1718940eb8d279a4e0a8a779c06100be0a4416a4ef180be0174785812f1cc53bb61e580748dd3092c3bd41e78dd2079a775c17b1c9b12a409346ff864a0e941c3403f807e1bfa1e3c045078d380621c83989bff09ac8404dfd817e02f431f4dab866e0f9208fc16f01e6047a3f3c05702ee22aa3a3c3450ced1bfe075807084f3016c2e180810c0206ac13c87e703cd09e613c820f841e1d1c37f863884f309e46d586389bf743f40b14df98cc21c3c30247c38e1e1f0a6fac12705b137ce40987dd0b4d37c622e8def8d3619da6f0c6171bc137b602088d09bd30d446f3c5930b4d379629f85889bc30d3c2d347f38fe61812204c6610e1610226eec69b096d376e292854d0a31376631380a30481375e30c82fb038e09dc1184dd5809602b26e9ce3d1f1e0e9c7c84dd18c5617226e6c74b0ecd372e1138eba9b93071c2d74dc58cfa32f26b2c4f71ac9370e2fa85009b8313d46b24db98a7a36e26dfcea504423cba6ded05b0da536ee2a2841492af186c4ab4db98c3e3682467c6b90e6246a2460c8c10c26233a6dbc5370a5625326dac083010e35fe3128d7e9b6313e42424daf8d8a0902142c697050936ae37588aa9b5304fc0468ea2900302dc4004da784e2192a682c679061234126d2c221043a3b226d1ceaf043e3d7a6d0c089010610526cfc5930b51367631688150d49255e30a89569b370f4c28c4d9988aa11c26cbc6911c99364e22984cb08e1363e01180130225363622a84dd08e1362e0418d89810a058a6c2c3d30c15360e31082409b03198438385a69aff075c1214b8b8b2a18541048b8b0c0d35ee8b286d29ae71a146b94d79a18220da6b9c2b50d3e35c6379881c9ad7153428d4d678de211c26b2c6930d61) (q (ReplayFast.packedGroup 6 0x734370872e92ef012c05246e3875e100401d80dd083e0c944bb86ff0f02452c37187a106aa13742234977875e100401d80dd099613441aa8bc1088d25ce26584d109ae32aa4afc0ef1dd9251e03a88d1017e00641cb48e38c2e169a433c6810b2237cc35048458c2e41c2420c3a31d191f9e293845508dd1bc60d2897689234354352438d80f6020475c430b8196031c031805f21050abe80890090c023efa155c3051e4d023e8b6808e80cf07ec7b0400b89220e34031805d00160c2c730400b89220aac03382af0742018c02e86af0a12002c73f857910cd002e1c6849100ce1abc1d082af0a92018c02f82ab0a0e142423c84c10d2e1e34243816d0986018402e842b0de2002c1d185791c8239f42e189988017018402e80531c8a348474785c3133226c4422819b00151e3606580c90c7d0aae15782ab0d511bc602f805d1c3e1ba61d18e228acf152406580c700c6017c02e8021003a19b433183312292417c26084950ace25ca248ce1b09211ab6113809289230e3424846ab8a7e16da354c5490b6f1b742c4438d80ce0e840108011071a11fe2408374871b0e3403382af0a920e84031805f09021abc282847f0cda198c260447f87420e3423f80668b0306940f2447f8b021b7423f45b1841241522bac6f10d49122e031805f0ce21994260447fa47a1ab42c0438d80ce120415783a1071a019c2a4806300be1e3423f85890d5214141c082a288ff017409d90c10d8e1aa4284438d8742019c02e813b08fe1b0c47143818cea19a4260432f8d061a7a033c067055e152415c8063128e0aac1c0832f212a122c81e85790719122e1d0806300be26941d983b520523c8c241848b12bd0e062a482ab05720e8402e8381134a0eb41d48489074a257c2418e768703152415c806100be16dc1d58faf1e520a8424a8f7d03f6225a155c01d002214fc29d811280cf0abc2a482b900c2017c02e85b1128e019c2ba842b0702396c7458e251c8e03a4125849510820a843f38e3b0dae06940fc81e5054a0aac8758e6e870315d42a482b90742122484e82b9070115d6031805d0a920ae402f8e7f1d0238842ba848b12ea0e062c186ab09d62602033c5490572018c02f8067212a0e041da8f231fc6122c6a2438180c6017c7924067928e152415c806100be10ac1d683ab1f5e3ca47f282a102ee125407081fd1efa210403381a50dd20e0474a4d4583fa225a4a3c0631c5a251c1d689678756402a4a3d0030b8b0ed480045b18c92251c2d845b78a920ae402f805d1d1638942bc849512e90cbe2a482b900c6017c02e8e811a8a38842458974855f0e84157832f0b8a259c1d583a7075a16dc72790308b6f17144b382af065e1b741d683a70756001c1d085b72061259e157832f0b8a1b74031805f12ce0ed40998f2292cf018c00383a1207a0ec4780902a8b8b0cbc15783a100c601742e289671ece3a0473f83af1e5639ca7b3c05d0b8a259c1d08f671d160e8c7958e789ecf01742e2896707420ea41d28e771e571b747804f27a1ba29d2780ce4f0b6f16dc36348e3804200444714e4f80420044241853d06e938b6031805d1cc239941d48e6292ef07e437449678196031c031805f0cda198c25e856c925301744a383d08b8b018c02e8e911d060ea474645b18c8e1b1a2c0c48112510cbe2e282af0742017401080111c5a0cbc1fe8e8d074639ec240837512ce1b747fb432f855e171471683a10afe160419783a300ba00840088e4f0b6204ec4bb8e5e9c9f018402e802100220e144bb8e409253259c7fb45b18196032402e80210022007c4948e4f09020dd47fb82a12292251c199821900de08fc2d88e87a34a0e7a727c05d07ba1b1a494c41f00be01744b38e1f02d23a1c72782510c8224a43238e7d1cea09e472a4e878192007c310821292cf120486049478196018402e80212292246e03683ea8b6301741e886c689473a1c1fd8e12865f171402e82af1cc6128c276832e8947017435783f10b0215fc1d085050d8e0a74251849b218219dc73b85b10c3e246c4a3834f12cd38b602e85c500c63a0c010801d1c5a11e424d84669c5b171402e8063055e3a0c1d08e2c9b33149c6cc4e2d80ba018c73085810afe0f9c06580c70ada13b425186c705420a7471b86770b62018c02e90c11ce6018472186471cae187c0fc891b1aa517162e28e1b874e0ec4031805f025e3c8a2e2c5c5055d25de24088e386f20dd43118ff68b8b001c1d0806300be008400e8011092212041bc83750226188c83c8581025e3c9c1d58f2a8923018c02f8f010756386a185ce5f0746398a157c2af11c60c2c1d088670a1110fe0fd8f66855f10fc18580cb018e124415783ab075a17144cc8e2d0ad6018485e900c8b8b01842e28fae855f124421f830b0196031c030805d055e3a4472385c5133238b42b545c591c626842e285c311cf1a7c4bb8810892310fc18588e3134201744b284df2132124473c83a31d151246030830b11c626844b284df00ba4264723805f1c4a10fc03183490d4a204c40887ab20b611cc2288657092225d425e869b11ce1b5284cc30b11c626844b284df087e0e841d590fb0f1a018484c50fb874e42161d59030887f0c2c47189a100c6017484290fb12ca137c21f90dfa1be3a0287dc30b10cf240c0c7810f10cd437e81583b120794216185806300ba) (ReplayFast.packedGroup 6 0x48ee1a687e6a47348e430d8613166948e663686151635418e22a9062a46f005c0168374a46b2f2c1a68bdaa46748cc297852518c948ce6338529193526ce2cb89b29ad711546b55231a462184c30a8b20a463320430d8b50a45f42b425b522b89ba138462b45758aea11ca914c52d0a4e3362272c4e517d5489e13b832089cb13945e3510b8a5a149c60044cd98ae33c46638cef070618ac82244c5a44e131488584cca1ab14b486a5227a45648a4913522d8a4a328a915cc911956134c61952298992137c61f522798ae131c6634f0d9e1a04bc73244cd9932133461d522589a22d0a911c4d709d630fa2b2c0bf0ac9487e2bb857b2045487681085792049486e342868316c944a685687292252130290bc6c90f7a418a90ad2150c261854594521596ba186c64652138a9e2fd2908c61d1a5540de81b86d2a41f15546e4520d88ba13c4242520b8a5a149465050c7866e0fa281fc45d218d1d463a887c0a067011c0524e8da06640fc1d38e8ca41314c42928a529973153465c52078a5e149463b50c789e2431a902c6990b3e19da901ccdf0a4a33aa900c5550a9a331a8ffd1ff19b214ac52e51ff8a4a14c452a51f38ce2199c8f951fda3fa2f742948c00a3fb14942978bdaa3f731fc2948cd2a3f314944e451f78c2a2d1a8faca070a4a28228f9c1ed0bc547b62aa8cc0a3d741bc34f51e1866e477e0278376a05740ac8b851db8cf236728e6c6970ced462630891888de3039437851cba3962f7429b8a08a39714bc2988a00a3931fd43a985c8a3830c1c83e51bf84ee41f28decc9f0a5231aa883c62b22e2441c6a051bb8c26184463451b9965a149459751b7a36e14942958a38a36f326c2988a36a36718548d94da78c52369a4a7c611129e379a8d9d171220e1b428d8c6190d95469e2298cbea33714d48cd5053a0a61a7a8d2c5270a6631da8d1c35306a230aa8d0d1690e514676293852d19ad466e293852d149946563a587728da318ac34386d0a32311546af518f86a63452838c1c720e1463629385330a5a31d28c5c6dd0a7a340a8c4c6151605461e29e8582a29f453c3f151838a6619828c0c5910d0241c28bfc69905a9357e33e8d5ea2fb1a5c1c884b6a2f71a0435051798c52192a3a3c3430e8d45de330870f22e145d62f485f518b145ae308916aa2d3034405f9168a2e316543158604a2df1d2c6f44c87990e186430b8b26990f2d5c30d8c86a2d718543098b22a2d30a2c8a0471da0d608ba203c08d0d9a1c7420351658b7617c41ba48dd801623728b0c049014d4576520853718dd4566138823ea2af184c3088c7ea2ab184c3088c88a2a741bc352514f8e4211da8a2cd150e3d450e1a285a0a28310d4325513f86a644f630b8866a27719fc3438cf2a273164c3089137836a16a289ac26f0c9537e62c986111bf1414e40987bf20a544ce34b85e2a26304fc50e512f8d1215548b3512b8322282a65cc54f1971250e005894291df002c4775129819e0492893c029005608640689148a22f03340679116a24b0d9c221512388c600ba453c611114d447e34583070da52cf640987ab1679431e34984b6a133431c4524cf98e421f8a328ccf90c9e194430587c30a3d33e63648cf90f7a426288bc219222700b48a45111a13620da815c67f20561fd2692cd2508e9443e0fc85c881af037406b510d8a9a153c647510b899e13946174ddb88aa376a862c4551bb619fc862510988ca19da880c509096d43fe2aa8cc2a1f7284487d8a0ca1fb11940908d0aa1f718ac53950eb8a9a3c9a86ec6111815431686286a0a1ab136c23b50c1a1ba1a7a306c5950c56183285ec0c9005d42761b781d983b216ea84dc81514e942563658d18a10719fc8384eed80162142490c00b124137fe33d8dfe898b136426d84c5188d3bae8c986d29bff18442c98cf884f3092413c4da58a7e37ea4bdc68b12f5368e6d28da281e3038c0784de98c223bb2356c0390d5936362938d8c9b6318446f447cb81ba1f2a290c4590a4133ee2928cfa8edb039c3b6476b822a1daa6bbc53b1b610f5e20e83d69adf05fc5e044438a8a110a2d6c6110b5935b60c08dfe9ac703fc7754d61860e432a414c0ff105124a6003909a8f4f01f40408d6f215a35b403f8d63238635849238d770cd6198c8414567829600ac0a480cf229205f4037416f803e032410c801d018e417c891805f00ba0cc418c80f300c60f9c01080cb22920fac212892900c20e14125856707fa15b4243816f00de03943d383169b8305fc08341e58ba60792206c6db1b8108e62068239212a02a400b8019042603441f250998cb6147a84ac0bd017e084c01683e4a107170c2f182f2a07b10dc2508832a06313e42c1502b902a1a82808c4fb0d61402627784849fef1d141164fbf838e18644a94f6784be07da7b0c7dd0e75079e0d781f48007000c0f34f5188763cae0c285689e4b0bd417c8a029e030bd417c8a049d2b149c74a4eed86a616b274ac5350a6628a2740c69b0d320e6a727c35306a22a72716ccb306a6322a711c0412115386e4ed89e506a627726f9c0dd0846035a6a2c59f005d239e33f88e687af0c9c1f783d69a43175470045c1836e1702083c10720bd019e7a881fd00cd2f062198568936303fc88149a58a7e1b744d746e181ee0aec09241e58cca19ac33881b904be07ca0e6c1a503ca)))) (q (q (ReplayFast.packedGroup 6 0x16cc266804b01061874955810f00e615141b08fb30c961aec36e8279252a0b1e1498295005d09e6955804b0692020c148880d0a124bd4084802f03820b1415e81b908a209e42ba8175165e2bec2a48305243909e6584819d16a505d67a688e680e7012c6aa8375017a02ec05f8dfd066a0c4c32586dd0ad201cc85a905f05ba142497a8f4480e7355405e80bb062601bc6fe880d02b6043c91e92f525c20b14163869b02ea09e40398c9b16a60df45a24279a0a2413421182789fd30a5c9824fb38c864bf436344d996322d4c26c8b369e9b0aac7a64f818956127c33b4f459e8a3ef41748ff29e9b498458341cd8b7216cc266804b0c3a085405e826901521c5c32586dd042a099c068880b04d2091c0668217037a068c2e085b9007e168c151815b247a15a416e82a525ea000c37786cf1ee23e8c7378fdb03f200d40e646ef9f023fa4749902720963ecc8278f4d01d207fc21386eea5eb4ae40b84e53a5ea394a880c69b06ea0cd48805305853200ba266c1d709994c0e72b84951c314c06005888aa5ff09b40f952fda1ce01ba824c4e309d230ca13ccfe71f8e412482182791f614b061828c1a899b1334926c10f1a5148ae309902a899b043c266500b86122dc2266c04b01464b0401f861d06ea00b40b0900b047e133410c8cff04ce01ba805c2870c9207cc48d86c6899b012c0518375005a08fc6ae8219019a034412385090096028c1ba8339066a42d41a4803f201613142b58003231a326c23b8721103629d490084cd221b153c65f4c9ba21a326a805c5090ad2377409284b882e348ac9268caa81e3402c8038f971fe6400c732900f1e8a09642e1817101e1490692084e525ee4b52920c2ab24820bd481c52fb981e18ac60652f9860a0bd436a919305e14bde4738f27061210a65b7862b16d9000e8288f7f1fce41248218fb11d22413421485c303f2038400144038c26100a97ac1ff03f238f296bc00b1e914b0630e92d70c3a09a40968219019e10d4016831100de0dd43218822a57b4b0495e52f38d36119414c867699ff14fc67f52d5a31a4b5460852f183ae0912977c0a31b754bb633a82d088e72fd42394eeb860a0bd477582f089cb13945ea8bf309b23042272c4e509be136c5e652eb860a29ca96ad2df25a94b8e97186a510261eac3f38d0516cd4ba67f992e7863a3f4264dcc910aaa326a929c4dd24a5394e7c38f191ca54b8602792e106e94b961848b62a5c734145b152e185221e2a96fcc090a9a3042920cbb1171e2e6c5c1924117714b763a788369a3f14fc68f40fb81f603f433b52938cfe4a4a96dcaad158a131c565458b8a8a162a96cc28f2177078c85d52d78c8a08fa96acbe518122fcc9208bd4a5a7040425e52d1860a3502967cadd03c633ba6d2c0d301323692966c30507c14b2e0eb85baa22344446e452c9860e29ca95ed2bd17e54b0627192c0a57f138c95f52c78022008402e806306f60f32962c67f129d4b0e33f867b129e11b484a52b589c64ad2960c4d717cd4afe26b8c8e9e373c6c27084cb188d20c64189090a57b132c5ff52bb882a20c641883df10f94ae627184eb16194ade27184eb18714ad626b8c96a5674acc26f84c918894ace61c84d3192d4ac65e384d317cd3c761a881b49e37326426a8c3a9c3f3c7470f83ab1e35201625e8805096d37862c98de0a55f14fc1b290e308be4ab4360840f10fa1612956c53f0b194aae00588b8a553081c95440038756000a667c687199d4aa61e7860aa54f0cd41cd46058b261812952c3d318e51d4633f875097eb11542298bf4a5470d24433528b86a64a2a950c4f31a01112e8ea844aa53f14fc931529d8a7e13d42c3529b89fe340294cc5e91a954a5e92e8230a52b0b7415152938d121a2c5d352919a7e1e7a947c0bf0ad94a3694685270a5231ba946cca30a6631f2945c35118594a2622a845919314a1e2938cd29983135c66052858b2a181a894d2492251485e2949216a5071a5c33b8d458b3a3512940c61f06ca103a93fd205005d49f62718abca4f7433c55e47bb805a077224cc689023a35843dd84988a37197c28d47518c22071c3a850718b26184483850c18cfe43028a9d1530b5149e62968abaa4670bec91952778c221d422a5c4590a9549d630f8418a4e71d143b8527188c616748e6526f8c3218445ae4cf999f21f9a3a0c7410df941be6b386a48fc719ec3f14d9f8c32184459a47518d3e41bc6cf454b8d2204742a587510a3549b618383208b7f16fc373855c9a5b1a2422c85551a5a1b5238dc0690e3623aa935c04d041549a62a29262a4cf0d2420b52658a5a46e2039c54d00e5484e2a69212a4c7187c69552618c562c1292fc5930c0d06d60da8de6a4bb1cb43f2525b8a5a149464e45c983c617223a8c751093145be60182fb168d45ae21a874722911f0e3e1860488cf00b423347e3a2de18b238dc7e30e360ee2643d16b190d496657f81c7152144e633d9138a4af130c2385255897612f421b8568a4a7139c2688c2ea4a31524793524f89c2132c61f524d89ce30ea925c46320f536f66de87a8a49310cc394524588c619da921c3cf0692103a920c34d088213641c987e68f831f043d687e684f709ec13985bea46709dc81c4d958d96365285bc34d216d46368c69232880711541e984d9069a110423784030e161eba91fc34d2321) (ReplayFast.packedGroup 6 0x3c629f85450a86148c07884e51fa205c2078c5450a7e150c07892d52016150c29f8545033a4b52078c3df0c3a14fc2a280f10a86148c2018a73098a142415092e6898b29cc47386a510261eac26244038d8645e21efc0f1000618742f283df0a8614fc27285450a463f4426c9215209a100c4634fd1860a19e4793857724620bd484a43df8a7e15142a183df1afb4b540ce900a918f0bec190907d0ee2194c6be8d350eca088417643df8d8614fc2a285430a461a9440987ab07be192c31488e7060a13168d3854d1fa248d486a43df87c23c9c8d3854d204e43540ce9234867305ec09342d79f963b4c1138f64859b09dc10240f18a8a14fc2a185231a1e03c412e82cd0672042416b85e51aad0ce683685090bca343c7f9827104c6403c3679240859b0a84078425d819a231a078c5430a8a343c29f861d0bca4504131825d1a4e0a8c40690b51056013c1ba83350cea19a42848f6702ba201426280f084bb14fc2a185450bca098c68786bf04ba0a2c10a80b7017602fc077856902ba042414e82cc84bb14fc2a185450bca098c68786bf01860334068825d0ad20574084829d23a60b36086850905ba0b34262869b1aaa208423184b6859b14fc2a185090c3a15142918d550b3216ec1a483392202049c166830509690b3696a91b3234e0b3490983de9aab18746aa91649a1f435c68742639bfa098a911c0bf05150f5643f83d5043e0e7a3e5c03b0f95487e74383d0a43b06c410b506da5ea05c427182f70cf2070c13892b7247208248364cbf997e4a9466851fd866e00ba8d3d231234d46ce352871f10221eac82d8477193643628d3c6790d4a367440987ab05ee2cbc5908b1124762d128a0c3e90b320cdc2dd5109802e00b48b25043957a078c6534827884e209a133c26704313a1e43f8e868e6700b4014905f0e66033c81ad14900dd0d0e1a183e48007043c001502b85aa0b440c08126a01b190c2ba8fb2a0172d4c17d900a9fc73f8c377500ba31a320c62b8cab19b2186c91f4fe384f2492a04fc2fb244d000e001803f0c3a027c67f866b0b763f26150813a9f4702ec94745138eca488428982ee9e972d2c3158b48999f1a246674f4584d607ca78bc26f0c7d3c3621b8398859b3f243678fc6813f3c340e9809f059a000c30e85450092103c8a481092141027e7868049059a027c04180a9017211ca201c277158a2b9c2018adc9e1b0b3400180830c3a16ec6aac59b021a35526f7c0d1062537761d8820485af0a4416b47e185ea46a2377c2911bdd12d6737812f1e2d0f7e1748f4a85af0b5c16742cd813e187400185990b76070c16684e501164bd40b882fb14ea4adc40986150e8a082411742cd8c3a00fc04f80030b3200b42dd85e5096a15147a28217081e0f3c3cb83df06860b343f08f0d1bba1bbc2848fa324262c046078c0d0c2a40aa7d1ca7510261efc4738f271d22410c81a8fc725f60e9c1748cfb1795377658492df183a46cc60d46ef8a12377478c86ef1a0a0c2490e4f0d8ad2060c15085091e193d1632486c70a120fca166c30f1e8a0a44284867705820b3478647e18542142497444b5805a0064015803f015202f405d80bf21ae37f40f9905f0e5201bc150829f0a1203c47868821096a1f826a7c19d19b11bbe5b3854d16d1091e72c8fdf074e3f8a04fc0030bca187405186ef013e14fc36e8cff0cd616ec1f4823b048d027e377809f0106353c2cd8d5582124b5c0174d4f8c3a000c9654d299fe64034367900e97174a248d38ca28ddf000c30e8599259515d68a0872888072b545568403157113365ba8b7b09b62e0a001c5e5000511ce084907a858b1a647f4867685570c1480540738cfa353a001c0730436012c01f861d000603b432480a90516102c12f891b20f1000e30e810f1a52000c29f86dd048f3ecc3254003821e01cc0018247055630445f98c1b183a19f429682f70c562e2a155c4e51a5216e42d9804b069200fc041861d14ea204c3d5850925ae04240b08d5507e63ecc16e829d055600bc0e082c5037211442ba8bc7151a2fc45f780690c563a4a155c67904360d241b0878b0d3647f423982f724723672123c00300e6091c0b880730006091c4a185b90b66012c04185090212355416e829d099a00fc1f9878b05820aaa123c2fb0cf229d440e8735048e4adc30a9095060a3c9c913857124f9091e2dc85b3009600fc041850925ae04246aa83f305ba0a7412384cd805e070415e82ab860a3f0a123ca7510261eac1a483610f160aac34d918d0999000e69485b900e6086c025803f0c3a081c6ae8217005a068c1498375054615140ad923d1f660b74152887f042a033406882470ad20e647d1910909ca000c37786cf243b487497d4fa382e2000c37786cf1ee248747d18fdb03f22b72884c2fb007e022c53a8813103a1d1439a9109256e1854116827724fa0c1490f51098cfe0bec00186ef0d9e489c90e927b15994146184830514f13c6615592f69ca74bac9714e339ca638cc78c8f4ea09f13a4911504d860a13927e1cfdb1ee208747e1504b860a2fca813cca10c56327a7e8c30517d13da616a8f4d820619da7a2c6bb21ce192a6a7c3051a9d35567e88f69043a3ef2266c477193501ce01f84cd009601cc07680a908160a2c12f891b0c3a192483c42798d3644220e6c109005d01ce92681cd0b72)) (q (ReplayFast.packedGroup 6 0x2012913c1c7208d4896250850ea4470b4416a81811ed237c40934f1985ee3c62909ce39075a3de23e2c0170f8902b602380aca3fb0a4c1514fe187623f828f8c54106da121213cc279005d35c61848685108635c453a484383c6210a8f4c6bd047e3a1a0d0c5790341475e81a833700dd420602784848f6b420422987b4a36f0c2414782ec9b3711646cd500988ba40228d9c66725d92db61848b6ca36305ac0738710a0e709a410c505d8cfa14d43654e19a0ba04d48394e179c2e04d40978f049c2f46c470c49339c2e04d449951b18262396a70bce3b0262385a8d3c02706ed46862198daaa33705f40a451918ace0c62751c28f05dd10c603f807d1d45099650d854d143107c636d858c836f06dc13281f0867302f484640ff81fe0ce204bc431067a025a8b4c54f033a064450241e583ca355c2dd47ed87521fb22bec42f084615f215bc05700b20ada8a3c6c1047d446607b8128850309b40fb40e181c20a0403550318a761b74818506f8a6a11da3e6c453099241ba3aec75d0da905162ae814522321f32886c541083144063868838a173119425e4f0f85f21b2a6cec6790a6e0bf46ce4efd90fa48ba6bcc68b1af2432a6b3ccf50c2e32324d0c0e90891051e0ad8146933306e40fa4883810e020c11e8882932f107c24686fe92eb10941958386926704bc77c49038d1235e48d746d78dae07aa44dcf0f025e399a422c5911089210e14782b28ab714d453741e1913607844d0800b0bea24ca15cc4531ace1a7a0f0d1011332240c0f082710d021a8440e873523b1078648183052202266477e81e10d021a8440e87351022416c481800b126617c44cb85911086018c02f805d07c218d436a85c30a920ae44ba855b21720c8498186b523d142e6031805d00a609f40fe874323e239fa77ec903060a0324063806100be01741898e3f025e3bf24c2c28f2171259630887dd220a254c87781c3040e08fa15cc00b12660ae42778965219e2612884c4790ced440600585eb12653bce34c8ef2904f1524413458b8146162a302c6110c0943be308925ea1ab1504940509da33646da6f3c62721391c5e3088de68d5b188c38b40db81b61ab2698d0ad00dd104e0168d308823104c3628410a17b19ec8d850b78cf61b2a85ac5290c59424602790b5022541b629990b686eb013c1ba504d8a9a432a20bc0830112105a813c121201f12f478684baa01b048416a42799fd209e24a6c5270a6625327d9c52723213d565e8862b17a536ee06190bc999f13a42758934898b19fc66740f18a92161a06bc1850625000e30e800301e2075c2f28243048a35741448fb31eaa0dbc03881d70c3a09142a283ed0486179410d8d551b7600a426286490c8a1e5c067841b086641e482f831107fa0ccc8779147063e0fc418c81730072035a7d9c00301e2075c806810f1f65403600180f103ae3d5430e85430b6634a46aa500b91a204ea803c3e900dd18f631e82189ffb48048868cd89fcf3e340fd8e5c9f731ca40374fb39eaa18741218087048a16cc3248d2923ae1b1a7acc59b1a513d5630e8243048a16ec143859b0431376e34d92449afb37f43254d558486091414382188f831f046ed40f18bca03c21eac163021235520bac29115a103c60878175098603c4001861d07aa3d546be81709eab1b7495d85829afb05d4078800309ca29d440987651eb10f560ba80030c3a35f40b886dd19fe04348d088d100de0c7c68783d507a135f6078861d1eaa1b746be4f559eaa05d27acc16302724bd495b8f57841221ca7aac4e5231a19e497a84e305f6425430d8f4b89d2319a78cc20904553bbe95884c909be2f22768d22516a505d62f2861d02ea1b740018ed1211242441b0916922913b4630e81750dba03c46bed1a11af90ede03483b69ca70f441ea831e9afb187436e8fb31afa192a6e5c20702720bc26d1c61b0a6646fa0bac10f02e9362632c86d49afb1924687806f0d8d34f630d861517c505d62f280f10006187469e841902e93556042802e82eb05d46be4d3d82ea0d2469e8d5506c203c4001861d0b7210548a480d10806142410a8eb09aab000c0788175069234f485a85b90b6634a410b8d550a123ac26aac25d1da134f659b8b5316122d745ad83050a5a1a1c31586d3106a1eac23b4d298c3a4422401cfb51b963d520bac61d01e2000c69481750b72105c90e85e51f6614241508ded200e3ff47de8edd201e39941fd86011a7a30aa0bacd2901e2000c30e84150bca200c001861d1aaa19cc14982910b76085c1878f190692394c0ba86cf1b463edc75e82271ead355630e85e501e234a44018003021a14241518ded05ba3a1c77785bb0b3236246aa4eef86924b8434d86a510261eac8c681750ac611dc64d8eee9a5334a407880030c3a042420c83372292033c768d05f02c534a60788ed10bca200c30e8509201a1ca406880cf08660c4c6944ed18c3a4502761c08923f934a61508d2882eb1a9440987ab02ea3d2c8058afe9d633ac47dc8ed104423d8a758ceb1043a089c7614eb19d62087c7ac4eef9efe3bbc1138fe69e971a94408905b10261eac0ba900b16923d2c968500b8fce15345974fd1860a0bba743c3d100de231e7438332900703c4001861d1a1e100c262806f1005136605b80c30515131630e91490e520d8420c440381a2488a1efc04511a1) (q (ReplayFast.packedGroup 6 0x1a3c42141b1836241ca9aec54320114d560f1820285731a0c26d852d05714cee00185f6838307b40e052538a761b82927c65d0565365e1478d969ebf1a2418291d91ebe1b528c7c533231d32f633e8cbca32f0e4434b845d096d425633c9094a0d71cd493645c98b2217227e0c6dd0a7a162276fcfc11dbe087c7e94e4b9c963972782c6110c322c1a6e8c5951ba108c617f808d0a6e41ac1184eff8cf619f461a4ef98b3e086277ac5f1000530be27584d709c630ba648d253249e30cc26a8c90933301fc8cb421d9dea087474d48b98b2e4732348c4bd01ee20122ffd3610bfd180e16982d504d64bea2ffd35d15d617fc6f68a6d161a1abc2f48b1503c6180c58791190996047477c8e251dfe07fc7b38f048c0717bc58985e9162a1644575868f26ba29b40f185ff0d5e1a9c6f68b0d26aa22f445c8603002e00a4016934306f21a440fb81bb019a0344135812507324cec25c8e9d08a21524147875c8d230e149348b0b06a6390409a8fa88c072bac53685e9162a078c2ff86af0d4e37b414e88bd117207d41c2935b021204340179123104220122ffc2a315d64d7453685ff161e37b409d86930bde2c4c586840d162214b42f493550cea26647198271162e2bdc308923a8bff2bac14786d926ba2c349aa84530d220a8c33786690d62130c2f785e916262c542c885ff0c061c1c390932908e22c2c2919262a6c30b6c406535f86ee1a9c3c5535d821e4d6e4ec818f15ed4d664ec819116214d5e15186690d6111ee336847b0d8d4d5633d8b130cf217bc58c53538b224ca2370c45d090a013c1bb802b06760cdc19a84b7097a060c88181250dc201bc6f84fe385223f8a9a8c28f24414d3e3a985c8a69b107c224534b860a476c2b990c0a69313a435252858c564a128d7c305235d4d1e09781311c29436615082d49e3b184478e451ba1b220d43b287bf0a360bba991c2f705ea275a781c2ff05fa2c0273ac4332645228e33e88a29c9f39dc1fa8e749aa7393c6a98ab29deb022c10e8ef5044e3c0a9a2c821072d4d0e00b80290225354e6a98e4f069a2a9a93fc10d0212351280fc04f0fbd393e7278d528eff10041fd901e87f30fbc1fc877e9a37109c68d46f7a606107c37b512381fa448a22dc84308b617220bac29102ea49fa9a0c6d90bbd4cfe5c681d72631029e02380a6a67b20841cd533b858e40d433b5339860a2d9299bc61b0c2e2d1a99ac4db14dd4cce014801503b94cc602188d0a52f4a5c2d4532f85f229ba996c54124c5419e30f86dd20cd4cae30b861118f54ca61a988e2a64f1b0c20c532585220a8c68481d5024200ba991c33722914c8617c8a06997b14d465e531f8a6a28624b9c973263e138c2748c90a48b138c922531f92e6331c4b984dd19314c7665d854f19a947268b8859523914c6e06681f2a60f018498351f188ba47c2203c2ff0c36101a38ec2ff0c36023429b871ca63318942dd531786120a3c08e84d71ae54c56104828f06120bdc176531384124672988c307013d4c3e1a48442a61b179c001522d88a60d4c299846ea45348a49168caaa5df189c977530b8ce6199416853098816431a0a3c0f9028d481607292049013039c4045307835e33f2982c335072d01ae01b83b100d534e62ea8d38a6070eac03552fb837207ca902c24f22a11f2602287c8a10b0cd484245e18bba178433b51e382da478a8f9c29723e6481297bc42d0b860e2297ac3a30fd54bb60df8218a5d7176c0f9468d892a0e2a1ecc41d064e0f620f5c1eb0d1a047a7a6c1011e994ba60b5824d0e8533f63c58cfc81c7060c093406b81c601aa973c0e90899083e12a820ea5c70c8c43e5085877a3482824d049210a39e2824c3a3074e3a2a0b8c17109d6412296fc2a3009a044a96aca2d031e2f7a700c45d1c014b4e27184e919494b461828c16a5970c141848b6a96db0c145b64ef7894e127433b4e9d860a0c245744e9986122da2110c5910b95087674c8221043a3a7274cce99043e3bda95dcfe91a114ac634d84baa54b15142074d29805a06ec694837aa51f178c2fb52899df604bc71e5281a50206740c889c0a5032a4c0c789caa42f07cc16c4a35a42e28d42708a16a42f13542658a1482af055c6eb50c385f60bf44ec4db981de01d26dbc017005a0de26d4c5350a6e31aa4c4c613242d258e153822c8993114c2648470921b188c4b1486ba0ae430c82a48658412020c04380851b51216e36e890c8037006c041802700260094291898907aa2194294852510b636e443549898a6214ac6db8db9131149f627c8d0092c715041b68416929b0da480447fd8106021c3fe4949929a258c29489488f870f4c30987c30a31365633e8d949bf319ec6fc51b18c4e41e2725c12f1e0d38c606180c10625360e04180871b0538266da84d89c0f38247188e07043a382a718c21f044238c2717c787236138267048e2f044e392a93dc669054534ae3108d2aa4c3184c29b86caa3d747ac38b51f5a3ea14c42958c0083b318941b881d8a413090c07680a699af482452d852b19ad497e17f85310d9549361a987168563172c158845b8de61fba007c45b001d492e2c88d80836b18440da524589d2329a204c6170811490634c82d89c03130425d84ef1c01172634785c8a2b30bd418190550642081c8ac40998132091291dc303246b0bd483e522fa5a6) (ReplayFast.packedGroup 6 0x17c02e821d025e381a15cc02102de17c430e818f25ae33fc77640cb804205bc0c792d7134a3bb2005c315001617c4680927d0a7a4b1a005c00b1e92032c005802102de26940c788508197018c01080c90172017c02e828b255609dc70b4063a602018c18a84f3112e018c980831509f2224c03184c30572032c980831509e60cbc40987ab02de364c2999067111d0cbe34f832f0d0225e218ac4c900410b3e20f838680c7018c45082b98bd64c02031c063019722bc2fa930080c7018c98085f1113d003e286800e80c7032c031805d079a4c02065c59122f6204c3ee87ab0692219c47186b32602223c1b2889309c611da063c1ff03f238fa030c0a30c4e091200ec0210192031c030805f00ba15f470c92891e5e130c2c1801d01960ae447040cb80c2017c1678ef306020c544b4401d80ba017c00e85831c32130c01090c100c2017c18082cf06fa0c1c472401d80be017470c848b003a15f400881130196140c29f86a889170174010848b00be386427984c88b07008426480cb0afa25bc0b785830dba032c2be896f0916017c02e8e1909e626046c987af0e0e007400881130a7e1cac0e1816f20ce34444ad89b91bd226aa395c0cb00420324063805f00ba203415c88ec8b0714cc833895a8afb122c010805f00ba386427c84c9833a0782245c0cb0042122c087818f1dd9122e49089430016138c35288130f56366449643158b8629ca15cc315060e392a065cf890042032406385f5062a032c2f483070016018449e896b1115032e2fa88dc804323bc01085eb121500860658885057200844068d7111ad032e47785f1120e0ae40e180cb091623d2185c6dd0c95032e2648011003e23bc2f881dd0c42070c483859106160ae4340802102de032c063805f00ba419c0f0864b0d8615f447b87f111f615ac2a7889a8afb136c34f88130fba16ac1a4840f11fe0f3c86244c98022007c47785f103ba18840e1890705721a040b786490d8e132447a90670a82078447b84db24ee243a264c8ef0be2241c15c848b8d022112185c5bd0f190ae647785f51229096e2958f0e8337018402f82dd05224902029c1ff1c8d008606580c700424e7c2b68021274624549cf88fb099214fc47786dd0b06130c27c905911ee204c3d5853f0dba05bc8338d1111ea48b4483402183c200842a688fe804323bc2fa891503c219fc26482b911f60c2c261869f10361cac40987ab09de23dc296800b107e032c06380532182239c3ea825b0afa05ac0cd812b0ad20fb447b80210022122c150847721a20d4c48342b983c20ae408788f68993213426488fb273e4e82185c30b273f23bc2fa891502de018c02e84f3273d132626493a38bea23ba264c4c905b94e7e1e685f10bd60d24483890b227a419c47a44c989920b6c48a44c9a73e204c3d5884d11de132447b927d274306440f0527d8a7649f29cfc2db20b224529cec2f705f227a2264c53509914e6e38b8d079a0e18129ccca4d0aaa29129cbc1c70e5b1cb478c433986724cc29cac9ff027e2f2a754c07b01023aa2696c13f1a5910b67d18584871710b41c54339835e17ac19c514d8cf619f46584093883a0fd422391d50125102629983530811376e192914c84f3376c13c514d80b610b48a6539388b22fa29c8c627211140ee20f8423083a40ea19cc0430671023e0478780a71f10ec2b64339867207ca9c6c0f721a6049a8e3c679238d4e2e21a83e48f0701f43c14c6b985231ac1a88c849c93392484753898a6e14cc50a515da2ba14d42998a32a70f01fc1249150a70b121c82784d118ad3afe03f807b1d7d4a5e17d861904ee071c94b53838a660d4c8a79328a703413c62384e7198d10ce0bf843320be00ac8a44977882a25dc207537fa6fe322430d8b58a6ff186430b8b28a4df49bc5ac861519e94df69a285e2a6f71a1c2a686d485e3081c17847d386061f4c96c53798cf606d29bbc7650f7e0bbc32f9060a6eb286c2958c48a34f004c8d35373849203944cc51358a9a4a726c4c7c70e4e1cc441d8d8884c30c4c1309134a39f473c53a4e499e1a392228dc13f0a56146a1a1c3e3068612f287cc0c31fd243e23c8c0510b721e4295dc30526e543e634d90f925754dce18489eaa6e31174462536f8ba2202a9b6c3050d92459c8b986591e3536266c48f1aa6d70c0c7515369a0b635029b3c6730c053d2e2718f4aa5eb184465452c397de18ac5f850dda1ba303a129c25704a63e0a28cc519181e063c52d52af93fe067450d529d860a4302948c6690cde19d497652658612432a8c7c617231d37463438dd08d1b10ac3464f198c2a3c626cdc5291b35268621189a0a30f13e495743d987de0f6288ac41f25e9433611b90cc9ca74454729481f8c3e207a218c07b0861104e0138412a2cb18449614f6985323da286fc6211aa91f8e30b87e2a1a318748b24fd18db64a7278dc2f51fa130be6178f1aa09315bc9324d6b8a4e35aa61ecc3d0a9e31223bac04d21a1109e21383ef0af20f5c94887748097012c19b840b06ed40a6134898e9cff39fc82483ad07520e9473b4e7fa1be40a41d983af1cfd40a681483b51ce5003600690009f671b748c3426b84d607da28cc191033a283a1fcc6cd1f661c9c1fc8518a693473c9a452a58a320f3c95246e189e21b842ef48238c42208a9b2c3031b2d4d8e3a782b29087)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16226b9c52b0a6e31e26afc69b204d35168b082409a0721442cc886c99fb166c3f24cbd8b32392264fc12705a5324e26b84e319253126182912e945f14cc5174c3d869a186c6af4c358c260f4c8bb4c3185ee2c0a612c5250a5a327a611c2f926453086016801903b9307e8f68cd2974b149c2998ab08acb02ec2b24b8d9236394a4c4c13f13112dd623082c496730bf49304a6d9936372250ec01703aa286e02390de882700642094a15a4d620324c0c59d0fcb04444c0414b82961f9462d49d9833a31424dcd261216a28da0a5c7e50c26309a07cc0f9029526ae2aa8dc28463186c1184981821600ba4bdc27723b125e62958d2c92df14d42938a4e92d703dc16a4969a23e369c936495b93da14dc5b9492d85fa4172447c89723991e36231888e836b1e340da8a1491bb276429b8b0a91af237446b8a18828b29b40a289c2923f0be4184904d0a9a04fc9bb883481e303c48b349078042317448f8bd505ea19ec5c189071446233c627491f8c223182483c02117aa2e0c630810f18ba184417a892d189d21162a484cd8a761332407c3490ecf13b49b844cd89da161a0dac78d0a6230ca0a2c2ff217900860da88ff028a13340108767101e13a45e6480f831e286c3eac5771e4d1d9e41f86a52182204c3b28ea304ca04fc5e581971891008626688ff004214ec36e84c324a2161a010c83f0d4a204c3b28ea3120e4e5429d818f004113364f6818f16bd05160da8145099a05c441f87d5101e130c28d8767183e185c9c490948ecf130c28d8535212a185c3b3813f1845203e4838767a352426c3b347d58986285450e851b14261f54272451b8dba1c7a266c145098606d441f88ff16fa27b45ba84cd0a6a2de428d85491f662dcc272c617212905160da84e502891c7e29e858c89cb20fc47f86a510261d948d49395031e203c50a414591fe2df44f68b5f16ea19fc86085350a924cbc0cb861716f63f045b94117987a15342aa8c3e80431b742b7828f0cf2415c4bd92c91ae6204c40a8549004210bc98b81170eca161c7e08f1b09da308405c8144836b043c0da88ff0e3e13944228c331e4e15346184845829e05c4407c28f0d0a415c4bd92c91ae6204c217816d033a4c5c08b8765219e051478d44e589ca2f344bd854d17951c7e18788ff036a256c38f853f0ade0a3c342814f101e2f1c5e984e3262e184482b897b14e635cc0108a6f102610bc08b85270eca0514751480f8ade0a3c4078923123e30e42c98845098625a40988d7892d31b740784845a62e0a3c342867920ae25ec9648021102610bc31981990a2616fa407c80f22ca4ada407c68512f615247e087e5108a29ba38fc53f0dba0a3c34286790d6e242c17a82b9135e01bc5e98bcb079e164c22a880f26a21524681871e92b730d45e7893b126e15bc62d89438d0a138c98b897b259205b421786330332433c2df490f814615140b141b596fa23fc0878b5f036a13345bd913516f106d65af8b810c222dd417a867f0cf2243c0da916714de2dcc2a4918a9207047448148e98a9a23a249ec19d18ad233e09f852b119d24b6147868b18ba30ec77f84550a4e41d42c98c60924314cc84a491589c62dd2483d131189515f62be89071429243e5ba852716f1242e17a8bc6920f14d42958c3091ff0c141848b5e91f706fc10b48f78cf6360247ac8210eed23be0e3918091db0824877454b827e152a472c7db0e0643ba470c45d111d237629585371845235e2948a129197232c29b85311849232e50d852f1425173e2eb85cf2445232646484a389460fd41f78ed489473fe42008ed88237046c25183ef08023842464cedb200a0fec7fd48c389ae308245fc16f05b122be338867526f909e607680aa8017002c13c477580161dd2450c00b21f1227e005933e9137002c99248978016448a449c00b1a89223e00592829117002c93f4175801605d2442c00b19f90b1600582c490ef002c5c6487180163b0a1eac00b07a911ce005847290db002c7f142c780160b1a433c00b1fd121760058da48827002c209485780162ce23e8c00b0fa12146005907a81a7002c069402f801600ba230c00b08c1115e22b8aaa909b430c4ff82ff15ed21162938533184520fe17a82f913fd1f9630b861118551f5629a853314251ebe0e190468f1b14d42968a1a8e5b357c32b8a6e8e57463c5d2431589c60c522c1c6190c222c5a2bec527263d0d7e1af90468993495c86d448b8c4e028c12144678d0a471a1afc72d0fc90d561e9939a836b0d4c29982f503690cbe0148466862b463c38f42b985ee0bd457b428b98764a2c62e421d86a62f1a109d3852701078630f9088839b0d7c3b0419b801604340e6417981ee049a0b7cf4d024d046e7278e0c81970e9c7d340c9864a0d5205cc617216902a6229935080c73dfc74881fb1f61017e73385791cc501760fc8e588043046c0bc8d72803f1a048e3401d88aa32f2008c67f0a6e471a005c01d00161abc008801f0bd6250a00fc0630042007400586af0022066c18084c30d4a207439a809f003e17ac955401f802217ac0654011803a002c357802102de0ae42fb8011031e06740f084f9134a419c42e887710e221b489f8856802300840ce81e1003a002c35782b90bee13e4008801f03ba02e4064828b098605bc83382130152017446488c3117e4e0c2c888ca80bb) (ReplayFast.packedGroup 6 0x362c751830f2596066c2848dc706461e341e283c107961b1c0f38feb1fda39747f886491f1a00dc37b81fd1f952cae34e82dd0a063a8a4c2c44310e24bba0aac685001e1a7c409876516061a7416e862102aa11ae67f9323068f19bc194c13b21624a520aac00f0d3a0b740878a950d3a3a8c6b8850901eb17ac609400f8d0a1844007933f01ea415c8f59277102620741a491050e6a308c233815506521b741a3861f103e0f3c30286290c9609c48dc43479b92071c70d892d1b3a2c6a0aac00f267e1a1407a8c2320ae20443ac88130eca184423391eb06920d1c3b38154868f03d4007933f0d0a49dc6118329a0ae207439a88110eb21a141818985064207e494040f5a67e003c342869f10261f748238611184603d48ed852b24b103d64eb81c7138102a60c892ba801f1844342869d05ba4d9482b92771022070c08792950cea19bc14686690ce60a549b8800f20ce02a489493770d0a47ac1a4810f24ee070c30892ab01ea119c4a48347200902a682b88110eb2204c3b286850c2202a4233846b0b622caa007c69d0d0a4d9493b81c3252a19bc334867526e223ec8f59057102619e42c9828d24420ca408788110c223ef4243937720ae204c8828d170d0a47ac93b803d0b261844955800f08cd4dde235918985ea119a7dec6110d3a0b7428180a91f7a462423353718d0a4d9493b81c320ae207439a88130eca4dae3109158a6cb1a1434f933f10261f743b287ab208e043c7f18d9924b14cfe34e82dd0d0a1a7c40987dd208e070c94a828d0526437c0a0830f0d0a1a7c408875906120ad40978e5ca66b0f1c09d532f8a62476a992c3cb02754c8e6e789a4a63f216c336813b1aee37b2877c2090c5643ba98ec48b16c143e60c78a5e94c7063c5314b338dba187c4b4472b8e56297a435c19d19511f865eb83d317d10ade3098af8841b0bdc57c40f5a0ae204c3b290f90b622cca007d05710221d6440987650d0a19e414787e110d608349a882b701ea003a813ce67033a2d3a163c669204e0e3c163472d869a1cb2989c1c30692122a92fc2fd05f62752486c61524bd1ab6356890d19f944d689a8a28a5e34bc44f5512b861e0b9244fc10b0222227a52bca57031e44ac6054cbd8b2e32f2010c69d004134a60d78d288fdb039c3f641a181ce0682754c07d1d51453633c914ca6031af46aa52a58a4a4a9259ec52d1679116e347845a8dc31a4c37051c98c564722203c537080d4ba62969334a5bf0a4496f46f787561bda954c0e525d120260b688089a53005c69447c38a521f0a3f6c41f0fd906860b681a08fc714cc3f1489f9b6a227a239c4732009122e24592a90b15437628c861114ae063c89590dc94af282c0ce8a56a5e306744fb52d7809e1fda963c4e309d62f1a955c2f505ee2bea945c9eb05fe2ba2781cf0314114a0e17c89eaa4370be450440a9a4361a7c408875910263fec6118593021e0bd417b8679165602a457e527f85ea0bdc5835257a4ae2c1c17f8a0ea4af0bec17e89e6a4370bd490d525185ea0be4500522f85ea0be4507520b8cce22ba395ca310e5628fa903c62110b547ee0c78a30a3db481c8fd51cd883e1bc21bac6770f1611f41ba51b9a34a0c827c4cf8915f117f618292e488d719e42c9894f08d617f28d2c18f25752e465c885350a4e27d25c8cb910a5627c28cbcb950a5a2eca286c6790d3e204c3b2922105de0bb4286820915dd25ce261858d12e52cae57d9365165546267279313041246228c5d25b194946269058ca897cf4e4c5f34d979b2e294c2948a309b2f14ac29b8c7a93bf0d743f241559cce4dac18181551b2e277a8bed17d09091a5e1c8869720d545f622f87e4a2ef0bdc17c89e4a2cb0bd417c8a0a998313a4660516189ae318a89fc54922f943e631592c8931b08ec4c64edb89de465a76acedb0a6e3b52862c4e921f131962958c649b5336a486289c4a26b149451550c58a5227226d4c5370a562ac2517d0c51b5228ba636cc6d147e14cc5184c6d8a6a14dc63648cf85f2233a5d0c4d717413c1e78381331cb932e64d282dd1b8d307e65c8c1ea263455c67443bb89760eec2605123a34a31a42948c9c9ca7394c5ca4c3185ea30c287fcb95195e2cc42d88beca1f3138c5c950d1a63a153487f50c59b5228f2861c9c50c26274284dc02b0032044a83dc697072213bc835c45d0d2141362998b60a09341245c3853317254126297852d1709118e01584631009409e33a922ea00b0a8c08682c69ff70bd417b8ae893df27bc2988537170d3fe64f5853516c53f8e7f18afa9fd3415c835881c977b2ef4578861115e52ef630a861917793f8e98a8bf09f134c545f14e079e0a462460a49ef93de14bc4fb4d9f9b3e2cc430a8cae9b93381c29a8dc89e9b2f7c29b8a0a9e932adc29b89d09e5f273c29b8ab49a8b351411f48a3869a228a589cb131616184c58b4b138c2a186c61545838b062c4c30a8c5a8fff189c3ff4ef386c60a4c3f24b0396064c5460a4eed833a2eca76dca4f0a5228b276ac52b18ed3b0e82886d29d470c3c9658ff29ccf08244354e538a4e2eaa071c0f701c5393e82491b90a4e2d12724c0ed014d364e6ae8d9281f703ec0894e3f88ca357a5bac36316e9381e5578537138d372629989c49b4b18949784cfd8b3233f26c9c1f304be08fa5bac59706e22dd26c0c53b0876)) (q (ReplayFast.packedGroup 6 0x156e0078303001e13a427584d708d61a145fb855b179916a61b4889e8ab71fc48e58bdd0c26486c8e3450d8a7e3402235c46b08e30c0c007446b8d3a003c261810f257a4b1c27184670be22fb2233c6850d42204c33c859325ca4d446828f2708a244fc96143298c264252181c6850d4220443ac828f060604c415a430d97ee25345e6428d901e253a140c6a1102619e42c9894f24420d24140400f801e0a345428b6f0d4a207439a830d12f62bca186c00f051a2dbc186818f13f50c36007828d16de1a7416e846b033a2eda146c6850d3e207439a800f051a0ca492b830d0606063c19089d104ee279a186c00f0d0a1a7c40987ab061a11c40078329160e0a3450786850d3e204c3b2869d05ba143450484668a1b003c146851888e3003c1948b07051a283c54c92570d0a1a7c40987ab0fba305470388eb038e4cbc2d48349181e196c286876717e214d4238450d801e119e98b8bfc86530a34342869f103a1cd4408905b001e1a7416e850d05ea119c194855b031e2ccc395455b801e1462194c69d05ba003c14683288a1b0a34342869f10261eac007869d05ba0c34194c62106521462186cbf11b32301a146c00f0d3a0b74146830d0ab61c9428686850d3e207439a931110911c9634e850d10d5156e34e82dd001e1a1434f8813103a1cd4146830d0ab60bd4408905b0c3e0c3c392878d19fe3fa413b8849833a2d423c6d1b51b8d1c9630f886b0dba25a22adc10f0ab61c94570931116ad1c96392918f26222c9a2adcac326222cd2186c28d0d0a1a7c40e873510261d94186862503ae4562186c00f04360a340a786850d3e207439a881120b61a7416e846b0ab61e3442486170dee1514051886b033a267c4ce83071ac24b24936842f04e209d413e818b23ca37640b1916d061a0254769486b833a2b6a424c19d19d11e36087855b0d3a0b74007846b0d0a1e348ce8a6e8f1b003c435828c8e4b2b0c8c78ab68def0674640455b85ea0a32235c9a5236a0c3c6e3428d801e0a3493f869d1dea11aa286c61d19fe000c9928dce88d7381c235428d801e1a741468ef518290a36007828d001e1a1434f88130f5611ac359861717c6028c0878bf10a1a11bc59e834903c2303a286c455180d11ae0878bf1212a149c603428d8d0a1a7c40986b50d6e043c5f8918f1a2a4c3c5f1400f8a1a1a9440e8735001e11ac146869d05ba156c37b8725234a027a392c00f08d60a34392850c8def1874352881324be29a430a86f706521e322adcbbd0ab61c943a888488e4b063c4ea455ba4be1c92286c00f08d60a344f5928b14f22ba430a932f16d21a7416e875116d6476c30e83291ff10a36235800f0d3a0b742ad88db0d3a0a3477a8bbc851b1a7477a810f051a0bec3a88e5323b50a36578859322a6070c7fd82a323b63a74146867f0a19236e53482fb0c2a476c0878a7d0a4e29fa2adc46b001e29e4574869d0ea23bd45b5446b8d3a0b7423584670ab51c968ed89bf0a5629fa2adc00f08d6156c17a87251722476c3088849831e27e2392c6210ab611ac007869d05ba0ca4392478d94fa24b44df4725831e4bc237bca81265e26fa2adc00f08d61a7416e862108ce2dac308855b06522e4494191da8ab7003c34e82dd08d6119c5b5861113d62da4941932e88d71a7477a846a88e74494001446b88e6003c34e82dd0c4211ac087855b0c223bb22adc6f7232e156a37bc6a5102644143ee859322a61c5c0e18349091641242adc2f523b511ce007869d05ba236c352855b10262dac3d5810f1e1611cc5b1834906c2413423b455b8b26184435291531026070c3ee9105021e1c5c5b1834927064c721a3d2a90e490a062288d76801f1a7416e800f068e0a042ad818f0d0a1a7c409876508ce1bdc40e87352622119c2b7861d10962124194894313b91bde2d889bc8ab70a040c7834705021a7416e800f08ce1a1434f881d0e6a4a040ce86f685031a1434f88130f561a7416e800f068e119c40c870d13ca0a043c6861518461a1434f88130eca156c7f1478d95f6366457f42818d3a0b7400783470502119c3c6861d06512826276876723e237547c4808d1db927964e087f70bca28323fbc1e31ba11e36342869f10321cfc409869d05ba1e343fb85090bca27940c88bcd00d237b473249e58d0a28244eb89ff1406283430a806903c64d54974822504011fde3fb86850d3e204c3c688190e7e243430a82ff265e2f3403489e52396476a4f2c6ad0386179410081e3181924360c88b008fef1a742f292bb21f51e3633c89c11526243453546f7a622278a233cdb503ae3c2c1518ef30ded0d1e007869d00060a062f8800e82ab3d9c140864a801f1a14007869f10261d940aa83471606063c73389e4868f055434e800f05ba0d1c36e91650f1a148c29e84670c264b523c6c6210d8e0c3c9658dc68def4d0c50d87f6868f003c0aa8a568653216c98f93351b9d0556342869d001e1a7c409876505ba05541a3810f204e1bdc33783291b9d1bde6188cff20ce183c2338e6721fe14cc59143478d3a0b7437b9323068e269237bc00f02aa043c342869d0d3e207439a88130eca4dac595878d0a8a1bda3c6c00f0d0a1a7c0aa810f10261d9440e873526d61a1434e869f1656204c3d586f70a461e346cc8d71833a334a3c6d1bb23111bde14f8109090e07540e7862105ba) (q (ReplayFast.packedGroup 6 0x2be26eac67b2495373e6078a109b93187c6d8c3652219367617a86cb0d721dc4398915886b7028c1ad93909b1704d40988e1c9a2b12045494d07983a0bf45334b2b965642a41138e16902f0bdc68342138986205c10940d984b20362689c20916b1341e17a8b089a0b32d43158cb293cb279465a4cb78caa35ea106c2f5041932a634586d326c620da64ec30926712c6e58d83a9076a3a1258dce8f075a41024eac9d50c2e186458d4c7fa41208fa598cc7f193a32c24eacb310c3631a24adc9d5194614ac5204957861a256a460c957118132761a68351191131fe1a7835118dd319610488d498333c1c7f94c0f8322063c6084bf78a6231d25b4cb691cdd2fd633d913697cf138c8b04bdd8d86058a5dec68b03c647225dbcca5069a31fa5dac34f06a2319a5d9c4ed13dd28fe35f86bd00de475c51f4ba18b7217da578c3a71ef1298e5788a62973f29a457881fd1cc60ebc72f4a6994d22e7c1d983b51fbd2e7e72c83af1ca929a65348e5a973b059c0b4831921ee0cc25c8d0ad100a00ac77e4b87838e2c625b0c68f03c62d825b7d0a903f642925b4d0210762405a4b3cb6912ce0e9c1d8901a96d3405473483ab20252d861e991c8967b0ec41d58fdc967300ac1bc4b358c3a16ea599cf291a263892595d3471d412c8e2a1854506e52c0e934810f06e52c0630e859b0b752bce17f9094823701a408d49679cd60e8c73645c58b8a259a574c641251d27de5748e3c93df14ec2c646e99c3e27dc37448318c3e20c2374c6e91c41084e109904f13dd04ce7cb81331df52bc65788e4507663e9a578c3b5075e39024b3d00312ce3992574cf9107563e52420ce7b10823a0a029c053215638ec0fe8f6280a73e2c0298f5295b738ec7be83ab1ef52a4e027909b06f12a0674481fb07623dda53cc04f06f129a67f08fe494c7391c7d483b11f5d1eee2dc87ba94b3296472283a91c8529661d683b51f55280e7238fad07563eba12bc25104b2095c7e240cb8196280a3ddc7bb06f128fe20c8728943717649a24a0f904242849a24a0d9c6e38e41d18e349407280c7224a099a0e411a501ce410746390a065c0cb07620eac7d240cb81963eaa4fdce0d1c260e8c70749f99caa0e8c72b49f787620e9c79149f387e20f741d183e693a3332c2aa8cde801b00344e88e271cc527be27384d5198d17162e28e63075239822e2c3ad0b890d7e0e3835e93d714d41a8914f1b6127961048b3693ab14d42938a5493a343c41d18e5e937f19ec78e49bd8546013484549b99e16075c96b472b86a61caa348c53b09fe1174349920d077a1a422bec4eb0af9175e7dd8fef0c02175c7fa499d903e171e43e8fc08a5f14bc29485371499156e35b855b18ca2892244c5950c561b4424485c692df25bc29b852913c125be4ed852b163d0a5614a8bdb0a5628024b4c9c90a4e271a4adca030a562fa2302c7dd220a1c5c9218604928725bc64e852b147520c64188fb2922b14ac2948a2a91b729642958cd490d7272c2958acc858b2b4444982c490931a043418bfa901f0bd4941478d89be3662395c7dd0f56169c32d84748d2f021c0418242861b14d418646858b26253c98990468ab7184c4dc450d8c262f7a10ec34f04390a5629b8529140d02663fe88570132034a149c673052a0a4c2dd836106de00ba235d18b24b64a1a1aac03f10560912186c527140d0c0e04b83cc80432fd45f3400f8042003c271830d06060ca65f8818f147d0c0e1868303001e13a42758021065214641aa818f14410d563b383490a761fc483d894d23f6298c89e90f8865300845e98c0f0fe241ec29d876717c630644a6834906510c36010800f09c6043c274830d19510ca689e8c148607003c27184d700422ff464b810f031e2922008c2fd00210086010800f09d6138c235830316c6245419486110be22e52194c9f105fa2e4484a430388d6003c27484eb09ae0084261830306aa14348f8855b0a7625344f6895b16e60bf4194455ba3e227dc5bd89ef170e0bf4309855a8a1b13ac26b85f116ed0d565b28b5f16d214ec4a6430388d6003c27484eb09ae008426183550a1a0c0c3b383490d0a4b145be46858ece0d2433c87f10cfe1a844a7881313f22ce45c44303976627dc5bd83030c220bf4291855ba38e1a0434b8bb48a1b135c4f9850d0a562e72286c2fd174211c6308909486ab2d945af8b6916d61d9c3f8907b06922d84214835516cd11ae0878021001e4314186c4c30a190c0e5d98b9f16f6184483d900925462ed2010c00f06060082140c69d0be230ba010c00f09c6008414086850d42204c3b28fe28043003c1818020851b0a3452240218042003c27484eb09ae0a04342830d0a7611ac4a68af70d42204c3b2931488d717c45e4430d96020c3430a85230a863c0c8e34021801e0c0c010428d8a5632da140c28d0502003c271846b0d0a1a844098303001e1a7433c8a03258e3c949308bd706ce119e16e8f0a851b003c1818281001e138c261869d258e4af42338bec850311c400784eb08d61a1433c86a1102600840eb86ad0b522f144ff883f24c1008600784eb00421a14235800f09ae156c14686a110261f7433c872b24c20a043b387f106921c5c5ef42818ab6003c26b868517f20a3c140472b85f20a36502828d1415156e00784e909c611ac2ad8beb09c613a4392c18f1471) (ReplayFast.packedGroup 6 0x87496391451e4914e62aa88e687ef0d4c23a429587ee0a545db9095239629d4408905b1b8615cc0c78a2a852b2edc58383f7212a14e40c782948a7329d440e87351022416c33f856f08d2280442c8a3110aa253c18291d906920f840c58199049e1d9c31891e5144e26ac29c4bb78c220fdc8fd8be2960f0fdc5838bb7031e2f5a5dbc67f031e433c5ed4b07944a0df451444e5838e08ba1fbc4e50a5214dc30b8a7510261f746cb8b071c6a37841fb910711ae17ac5284bb5811a375a583d2c51b2d2c061a78c368a9713442a54a6d8a5e44d248ac02b1c7d06f62cf81bc88bf149448a41cd88be07321edd0ad00de10dc79586bb0d7e06141ed45cf8d32173a535c2f526d9152e298854a881319f420449b985ea4d2a4cec0e723c526062cf898092df1a1c8e448fb8b2a239e22c87c2918713a466248c18c42192a32ac655238d22de1a985ae915f0dfc25c487f9c5e0e1a396cbb5176d1c2618288b68ce714cc26f872c8afb14a463140dd8242180a049c0dd01250da6023836889232f4c4d58c4c856f34f415b8b0688ef0344872406780ce390c71b42978ce219ac9b341c187a20ccc1f5838507e202045ce841d0de106f614b81c0829b1a6443f85c1042e08540a688fb037a03448f99241095e22ba208c4eb11850ede07782448377327447f838316d906d612c8df280371a7477a801a81fb1a6c33b84bd057e01ba00dc69d01fa0a4400d8db50ce64c6477989b881fb006c2f2869d076e1ab42f88a1d001e426c08980fd0376006c50e83b70d5a003c08980f701fa4d0c86f86250bca364c2f88ded21361a740da93190cd6199483382d90a120c041338d5f05060e6c1388e7f107e12420daca7510261eac07e800f0d3a0d242058411247a42746af8477193606d22adcf7f1f623a440fd9280876f006c2f28625143a003c63f8d5d0ab64d0c2cd8b010be2120c23e84811bda431c680857d209e1a6c6f88d4d076d15f66f6848109060fcc4d7864900a64a022adc36921bd104636e9067076f4bf41b8c91b0c950da663f80a7017a08620ddc4c31abe30ba00dc01b0d3a3bd200dc5e50be2006a0dac8e7253a4b0a00dcc23003606d495b92b90c2a15f484a41b58d3a06ec59a85990cca19c400d800f06d206d44ce85091abe044c0238efd082106d634e81bb06d22cd42cc801b0a0a0e6c6f6851b1cfe308c0da909506e218549ac437194422f4c1b7c19718a90da600d8c230d4a204c3d5867f0ab60dc45899239069a366458f861518f502ae0558dfd1ca506ee1b4800f00361a74848836106de044c07e8d5f037614221b8ce4524721f9c58f861316950da6611869d07be0d2400d8505185e0fcc8489343042e419c352881120b6204c3d58563213a425423b8c9b14da3f1c2fd851883771b7429e836f0c3a38e464c8414803717942f8800f06d2044408586ad0d3a2cd443b81bb11821d9c6118ccf00350da6007836907be1ab414883710d32165c8638e8706e90dc661183690d5a29d440e873514d60dc41db84eb16250dc65358a75103a1cd461186ad06e20ede4b7909486e329ac007836907be0dc41a486ad052223041db8709021621da384cdf1218e3a1a1dbca751022416c40c8709076e370c2a4916924622c1629d85b694d729d4408905b18461ab45828a6b21292c167978f490c5638d46a04a6b94d6063c861496f852a38d44b743b79bea186c57e8b05076e2bda6facbe117b20edc5e241bb8522199443b81bb018238c46fa4e8780de343c74343b787060eda751c4df0fcd2bb630b861915d925be04f896e9d433f9c7b24e519f0a3d6c0fd8e50974f292c48f8ba69d3309dc7db401f803e476a6cdcccb19be33d46cd8c8894d729ac30a8a989d1f1e2c4124b5196a218445a748498106014c42441bb837621dc06181f29107020c86f48499d62220a00fc01f2489124624888491796433c5e34b3b804a009c2d0486596763b4200dc01b23b62192744c1410bee0f2420c4e5793a62ae40468a769c87019c72181f91cad3a166448cdf07a633d2115c2fb045649cc04f48e591ca411a4c6cbe5183a0f4c604482583662092171c7bf220a1b2c17190628c1301244c640998c420262171c2e30c11359e8aa8d6699bb433c66e4e8383f20aca73dce7b14aa14a45194e7b8a6e14ac63e4e6b838e2fd24dcc2dd1371399e0fa81e723f929162748a449cb70a8c0e787e4948b135c5224b3b89d2135c59d4e5599d629840cb8c1692d325a429585351575394e13c864a9c8b48e430d86150fce31ea662c4d71989344e655835319052cf608888e093f30bd417c8a10848f091c59e89f8993321f42c44c6d867238ec0384995993232cc1c18c3a85172cc4145478f8cf61e3a43dcd1319e921964dd887b11aa25744328994945f0a741ba4897805e225c07b84ba8d03156c3408a2e8ab719e4537869f18da3a5440988150ab500d601a93029c77435c1684e39814a03b47094e35860a0a52713c18504c1276e30c89da9c4b042c088802f0f1645f2710c7010d91387e0ce8e1e965b46f4293853318f1195632a8bf493bb277429a852b16590c0e181840e93bb277429389e0984b309466a8527194d387e0c789e29c3b185c35c4e1b860a3a626e7c6170c322c8252ecc0f1b9e067452e4e139bfa0c2a4b2c6d10c56259441a4e0fa66e31da706c6170c32)))) (q (q (ReplayFast.packedGroup 6 0x1f245958935054a0504115824b03f216043978737230a45b43c38755016a3ba47718ee71dc23a7c20f86ff090e4e3205ac0e5044e02d40c7827e84570f0c1e587c9165624d4499814116de27bc5d78c35080208aa61acfa120420b0c0988f14975f405c7ce813105863c42115c0e501b61c1411586ed0fda405a4f7c9ef1d3d2dbe7cf901d058604c4789422ba3aa08aa595c7c923a642bc0a08ec91faa3f6c6f68fd90dc60f0c7eb4b038d824c9a4f7c2c31d6d24d649988e705b924ce85781411bda0f0c3e48ff31da63fc47f586e31fd924be628819d179d24ae7b78f6d1d5e3dac3718f708973429c25c48e78bea37b246fc4a90251216617d91be90a7190c85f463b8c76178a424d16b175d1dfe3bf8d431dcd1c3e6718bb103c62b522ecc3990bb21ddc2569344899f133c829456b8c2219ec9bc91390cc20d240e1870f0915156e2948c348a9719f48c144cb85ea198225ac13f1ad111ee187806e847b1b7429e861f11ce192a115c3a3269907c62fa8062823b362c25a409984ee08aa031c2dd0bd2018c6f6830f00de0f3c17281bb0a21018e16e86af00c60474150810f0182030c00988d1004a07d406280870132136442481f11921047616e86af00c60b746c7823d0bde047211ec6d913dd047616e8063002623446c7823d11be24ac49789350a96214a031c2a11bda0b74357811d00c60b74632823d853a04446df932d26bd0476632823d05ba49a41b98ded00c61abc08e426b9336161211ec2dd0d5e0b740318c65152637b408ec29d1b7d02b63108e0280c709ac16e86d9015a26bc63291191bda11ec9348b23134a058464885010ac6045c11e8063023911ee13580ad268607d46f6911905ba3194357847b1922158c08b855a88f74d0c0fa8a931bda396408e88ff061e362c5b78e6e84d702b416e86d9135e150c3ff8621022231fc23d86a710b102b60568c6505ba2c0c056829d18ca0b7468a8a9309064cb43e286a71c4902b616e86af015a043c6f682dd24d2319488c85ff023a24cc64884cb036e3d9c13588ff1f85132e029825d080615ac08b8062823b2a7c53d8aa11aa604742658f1e926702b40f8c53f03e20b72056c2dd0bfe44646328b2b015a32442b181171efe4a040e38a56815b37b483380ad12653a1e4e1818f151124ce499825d080615b42c24b2b8bfe1b6499680ad13de158c08b8ded1266191c12e826111fe362c812493392662caa11ec1b71ece08f272cc6db20d12ce600a8b389c771d1c1f24de19bc22a5270bc67b0cfa2afa701c141076e01d26dfce7f0d4e4cf2632c5ef05b924ce09a81311266385c1138e02946b0ea472c49bb831e28d248cc19d1511200e9578191031e2f3216bc2d710060ba46df48d59f2210ac7cc48b389b2021c459891911aa26ec1828e98937731944dd41b9a11a0ce471d40dd8d360a4422e8df1022206e406e41d3809a074c06e886c9cd72f5461e8c2c80e72b1454d8ae514ee01cc5734453a5b6114a61eca231ca62c62229caad15722b145658a7708a630f2729c277046139160eb880c9abf4b446964d4b85221a546af810b1a962032721ca6119be3a1443d813f1e6d1996332829684a306ac12889989083210474640dd8ce219ac2cc80dc8c17153430540dd8d36219c06e802e908321041d583b120590746312859b03a216ea1c9c54d0726366271fc1b3037d2fde34d8bf69a530974201856c83cb18740f28d2903e51f0e2ca87c29c6b0d249524e2f8d9e259a6fad21f066534060d78d00967b042c59e4d478d32351a6c4c3050a9a28ac09f8d889ad7110c9778349079e1f0264fc695193e1b6c8084c9f852203140608695193e177c22e85690d761b0c33b903f26de483264fc695193d357e1488d6b1abe073c4064df39be62af42938acc9be7149493c4de1951a0d445444d6b852237846b54d4ba05643246a582d3019a049a6f0c291101a0434084820b205535ae9a18d5f9abe3d144b5c96b2055357e16982d1263605e26a6cd7d00e91f5e24f87d697ef0a648064b018e8e0fa2536cb53032227a2262c4c50da9290e7b98f7507562832297c5a318d60d4c58041bf837e31fa22fc52f08bd24fe33d893e8a6314c429284cf1485117e536845f17ed351e8bf80f72055318e8858c629a7b021c0418240993f0a4401180c11c62327a680d2ff1aae192a44dc69b05220a8c0e7909b137a226c667d0c905a9331671885d32615261608489849937099c8e182d097af0d441a78bd699330334067863e98f719248d84c6397d214945f54bb785423862583c3c5088528c630c8e6a945704fc6b54a2785ba396a4f1c53d09f21632473c6290c0921ae93e89dc90ab21ac29891f88c6318c4292852b13c518c65a2853113c1182e2a78a428ae7254c9b487da852b006c14a92d509d315cc00d82951daa13a22b9c573052a006c30990f88ae70a5400d8f4d182a184c274d16521290a5614a9251052a0bd414a8631022213a435a8c231e0241644099105245e164c3108c7f040e182c1e9932089d30a5417a857310aa18c400782950222117434d8c23243648bc27486a510261f7438b834920121b1435f8c7f10b306fc1b4c3691aa9215614a86310ece0d24962922e8c630a5418a8f248ae70a542b9883f243648bc274834f1a8d15ce007869b101a006c2b984ed24a515ce14a86b70d6a) (ReplayFast.packedGroup 6 0xe344048055000238f40778f8707863e4c049821b044e087c7a7898f1f050f0e02a8e3d0786143a1c6c12d1f2a035405f879d088e10041fa8f8f1f2620cc2878f97077e11aa18bcf9902da01ec7ca8421025a035418b835b8e861e741ad8446862f04b402a8e3d0786249c49884a90b0904b67ca80bf1b220e840968f97076a0ebc1d48e3d1f1e3e4407780eb066a42147c38eb5072e3e6c2bd824f08fe3e6418b816d0eee0e3425780571df511fe7ca812d1f2e0ea47c883af1f1e0e843e7844b82623bea18bcf95025a3e5c1d78f8f076a38f402283a91f220cd405b88670af6161418b8e1b1f190e367ca842100f60354059835b87da0fd41f18f92825b18041d08f95017e112c8428d390baa12a4250835b0f2e3bec7cc80ef01d6128c1c680571f0e3ad429a86fd101209240968f82889718041d080bf1f36194c7cc844b1f1e20cc2548efb00ae05dc23f9288862f02ec05e80b710ce0c5a23fcf950846035407780eb1f0e3ad4127807b23ce11fa225c6531f323e5421180d5076238f407780eb1f0e3ad420085350af2112a329cf95084618041d080d5017e02ec81e922509423e3c7c98397076202041f7802b1c7a03bc0758e4d1f0e3ad477d8535049e015c0b491e68c030e847ca89f71f220e8c1ef8f8e88ff011429a83ed07ea3e4c19b847e8a6b036c8588f4e896b42147c84149829e05440a48f30892f05e477d4473a5121294071446b826a38f21b0c1351f2d0d6e71e8f9513ee0ec44058f8e84ab0ab494441e983d2318c12a8df30bd217bc612846b063f25ec178d1951f7d09566f9922914ea207439a8c6312f607a68c681e92452393c84e86b7045a318a11acc7b00c108b653a8305102620743b28735121e0c84138813905e237620e8c1d10be648da0f4ce4f0a4634ac6318305143a061c0dac30f11ce0b920c3c66f0cc60b6c9b081b9027505ce263849681d301bc5c6911b027502c635f8625016203a42dc8237083103a605891c3045a159c3d3866f0cd6198c33683ed0c4a086c50b836706c20d548c88333070a01640748245063e246c01c924712520fc425f8173036903a68e1838500b2021c1f69309013a08d403783eb07e20f4420e80e9049645e425f8d210fa20f9c1fe832b1a3605cc38a40b18cd6379c11686250436075c12189a705064c24415806f12360e7c1f5833301622e741808d6d0c8a069c0f481870662180412a8057133108b62f784728447445c82f40a795ca12d40538a650a6a2d6c0e3835a814f194c05387710e8a088c6458ae518360bd413b861b011a08b41048cf6814f2b9460d897b032e2d6c0538cee8447088c329c65316b5088e25a81c315ca306c17a897b038e1dc467987650d5a32cc82e822314f621ca329cc1b014e065c67744b5896a14d60538cef033a306a25acae518362d6c4bd82770ee21d1478c8cf686b73bd467940a7a5821b74310835b21ce14d43298621096a191470980a68a6b1964532876f196614d44af476f8ca61b743108d810a7612d43b7495f8be233cc234867b1836196453282fd0ca618a425a8c8b1c5a185c65b88f6896b338c32c8a650dba41a42b384b48cb33bd429f86530dba1884322885325fa0b9474485748ca71b74310835b8512192a053c5f70006029c6d242898dba188410d8c1b04e20a241828ce306b6033c1308659134a299432990691915196604d82e486b7306c18282890dba18844af8a650a7e33fc50e865905ca40d43b7835b00e119664da8857030a19624afcc1b04e2338c36e821b029e194c09f8c8b0a7a1634834895f23211dbe7dc86c68cb3306c13886dd04363f046458ce30ca637945324653a3b21dbc82d87710f7e1d9418282f5027e21cc78d86530cbe19640d69261206e41941074aa18d160c244744a7b827e338a04cc3050131285e2dd86bd0ced28261838a7a94070e842dd8e7f0b3234824f7c6790be229d458991c48e8316e41b94517994631f41a68c4e87f70c9c1fd8d1b0e8202421e5ca5914050bae00c893505d611ec00c802b005a42b443889f285d7003c00c8935005600b41e589070bd207d41c289ef16fa29ec5c08b7f0c2218ac34384bf0c8a486483983d120be0e7c0fc831905d624fc504851716f127be00c8935061244aa49ac03f00e202fc8748a3e879717bc6278003144604fc33586bb23220f2c03885e51bf924ce2aa875490871a2c15992dd21951e1e0eb801a8eab1d5462187870c5631123c3c75510860c04187878712660f846a58c468ae718ac30885729087210c3aa87871266352c2fb484392662f24550875518862ddc0f183071cce3e323c3c93317922a843aa8c430f0e39147338b7703c60c1c1878f8c8f0f2c3c3c38bc915421d54621809f0ee617bc40a884292672f2403182db1266063c0018a1692671d5403182db0bed24ae16d8062908745ec62347c98612210a3aac7550c5217a462383e10f0f0c145e44755988a17a45508c470eaa2c3c33f90710bca31023aaca75103a1cd43108bc923b206740c78c3f233233fc50b473795b6484c1da83a91c6d1cbe30991708dff0c145ea40e19fd63e347f68e5d1f9600dc12583a703fa03822c0c30515350f2e2f8861d079616ec415864a8797142c325427f98be18ac630422b80fe09546ed40b58f9224cc0a08ded07960f0c05a82a1125502d66f683c30796)) (q (ReplayFast.packedGroup 6 0x329c022c591146100ee5f586210d0e00ec655917b103a1cd40f482f523b2471c0c782710c2e28e412280a318cd00ee9b08beb1726188433d81e925ea367201cc2fb04ee0c1c81b403789862af40b88c330bd21b6465390db0b222e4c0f1868f04021cec39c87dd0e0216ac1d28220806b14f429f8294806713742fe400988763c5a002d0a10ad100060008005013638f2002c065026a4a247cb80f708e63e6400480050952237c09380ff1a8e033c79887b1012e3e3c7c98515084e3e52002c00900ca04d47cb84731f324a247c888d5007200cc00289bd08d212047c78dd3006e06047c68f3100fa05b406f80550546070c01a915f04ba08cc75a821b04a605446c34035864a00dc03e816d01be01547c3824d255245443bc914b01920d641c383890c2e123c24982e7127d00160c080cd11aa3e640b680f701be0154151810f006a001409485030d2a0b4201ac14f1f1a3cc403e856f0a7e058c8e88f87063a0d1a002cf8d1e62364424f84ab25da0012019c03900ca04d47cb847311aa00247cc816d251203dc06f80551b220954093869b090e127c7c080331d6a020c023887701063e446c882a3036643343dc823b110a3e0c7c38f8f1ba600d49c340339b2203dc0938f81093e1a6c7988f9901be00cc0a8803b01163cc4151810d021e01140b18027011215147c983fb0b6a0dec7c740459b2206cc3ba8885068a3e3c1fd8f92807701944de8f9909021d9c2778dd304c900e603281351f2e11cc46a80092512037c0bd81471d6a00e40a7882c807303fc24f882901ee019401984870d3602147c88d91054606cc0268d03110a1ee47c78dd30436023c3f540098522002201ad14b0fd50026032928904aa1e4c41480cd1e623e3417492911f0500161748f82800302ec00280011d6a03ac1488254800300d47cc8f950af2108409680d500f60024223879f0f3a1e8c8b686e5007606840488001007200cc4048f4f1c7a42cc7c38273012900ee05d8148806b3e8c02280351f221284259844b1f2d00d601a8f8f01d63ad401d8f950802121c88a878122da04aa022c0351f1e3e5471e80451f224a242528f970dc601ac75a4045894212cc09940359f2a00d4211841f096a3e6a01ac0351f2e0f1c2394035806a11ac26180050cd219d405b8045013a12f419a886721d1027600286690cea0b2408084b3100900d67c680351c7a011404e83c71f2d027601a8e3d01de3e1c126806b1d6a01ec2438005025a3e5405d80b702623bec25982ad1f22219c02d832310fd01ae0758e3d006b036c1b0400980123e541f6809c800b001471e803506c1001605d80eb1d6a05240758eb51f2a00147c78401006a3e5c2bd812d01aa1f2c38286ed089d00160028f91001202fc6c88335077e1762002c0eb1d6a00d47cb80091f2a01ac7c782271f2a107c01a8f97025a02ec3f687a10f3e452c8b6812b000a0e1c243848d092d04ae075821f1d6901ae0758eb5025a3e5406a840100761fb43d0879f22961df48b689970192024477d8469029e388a01ac009006a3e440bb8eb500d606c47c78f95080203bc7c3812d02563e6c4d0879f22da14d2095c05b1f2a107c200812b1f1a04b406a8f511f4615bc243844720fe4452095c0ef1f0e01ec0968f9501aa09340b5812a83630f1c035c177006a3e440358008813b0fd47c9840123423e3a035ceb51c7a3e5420f812d01aa01ac06d87a103623e3c04e8447044f0fb41fa91a11f25087e06a80bb029202420d8c41f080211220bbc00901d611ca06dc4a521d900d600480bf1b2200d204ec56f0ac900d625083c11436266a004c0350011024e1e084a7093a23d201acf950af23e62004cf9901263e440048eb500f6016c7ca812d133a00d47ca8421025a027471e80ef1f0e09247c182270f421e7c8a58d3f22da036c7c9832b07ea25d468d84951e6243dc77d40db9f2a05dc06d81b11e9d05de1f6840127160cdc7c7409d9f2a108409680d5017e01ac3d0844707da0fd42008f931b563e3a035c065025a3e5405d80b71b22452c09a928904aa3e5c07b8179090e1a6c24f82cf06461dd440640359f36016c0968f95006a1db43d08637025a02ec8a5838b0d1a121c24b403580f63e54096899c8013024c7c88f9900123e647c9808101da3e1c02d8f95025a00d47c18249133900d607680eb1f2a01ac01a8237243900d671e8e33006a3d3a004c00900d71bec376806a80133e54210812d01aa0024226406b825a3e542108176801303ac02d8f95084204b406a87a10f3a452c03588090f0600249448f31070e121c07f406b81da3e1c05f824f04923e6c7c1806b07ca00b4839406b81da3e1c1248f83049e3e6c0758e3d1f2a027420590291f1e38cc03540939f32024c10f90ad1f25087e7ca842101760c5c3d0879f0df21df469f916d043e3e1c0778e3d026a4a247cb84a902f1087e7ca824d049e09247c68f9b064e3ad410f83d70f9614540a7919b1e610c9e0758e3d1f3604b47ca90851f1e00dc1f7806b064e0f641ab81ff11c90c5e0968f9501aa111c1fa8eb501da4b9c7c340939f2a3e6421080931d6a03ac1138e3d00aa3e5421080d50f3a1e0c09a92891e62358c7cb4227825a3e540bbc0d50899024e7ca8f99084204b406a807b01263bec02b817706b5087e8428f8e812701ec7ca8f99084204b405e8317090e) (q (ReplayFast.packedGroup 6 0x39c075870f176225bc055898c81cf03ac56a407781ba034c02485ef251a179405385f100ee2b145568ad515ce0d34075407781ba17bc2f2801d01a601dc2f8804901cd03ae1e98d231a5e1cba073c0e7031e3072073c0a701ce26345ea8c0917e61cbc3fa87ad09c23662073c2fd251a029c14880e7194630ec4ca83d30ab61a6c1708b0100d23472073c6130c561a1c33e83051af503762f78049031e2f92055c62b0fee440488f409d8fce01ce2618584803b034c2f285f100ba012430e86dd003a01cc6f2934321360e6420181d706d101ce039861d061501ce2f880d300ba1b7469c8d210b1216146f284a700320d0435f80fa803b01742c285f10bde034c03b8505003a01cc34d82dd1e1101ce06985ef0be2141400e805d098211943388381009201dc1f3861d0dba37941ba811303b616ea00ec0d30bde17c402e80490c3a1b7400e80dd1bca424414f8d26803b034c2f785f10a0a12ac261807707ce179402e80490c3a1b747c08b010b66166c2da801b251a03dc6f28113008e27e41b48073242a02ac00e811b0139037615d82dc81a7017458240b394ce29541e98a32803b31f400e8c6e815739ec5118a55146648fc52040778be2187436e85e51b72353202ec04924921b740698077030a01bc02e857f1e59017603b85e51932187436e864b0bde01dc77a80d30bca326402e85f11336037405980490a921b7410082890b1a039c075853b171604ac1c189bb208901de02e85e50be2266c2f780d301ba02cc2a480490c3a1b747d1938f0156080414480eb025a14ec2bf8b8b02560e0c820904502a20ebc03b902e825b0174069856d01a21b740249249062601bc796412b814e318461687c3189d039e60e8c0917fe23ec5f240d380ba187436e8d290bca02ac64c864a81574e3c325405d80ba037406986dd009202cc2f785610abe18742f28ef50156098c10080a7273a039c25f812b1cf61b745d980491eb234dc13185ef242a3bd49ce80a7046615240398e5113ca1a1c6ca412b84e249242dc85b50362343415581770efe4062073c5f11b71017630e85e50be2384c03a86dd0c3a192c024924901ba034c2f2855f0c7e09b497e8f17176617bc77a80ab0be2039c00d939d1cf601cc095805d0afe214a02ec5f10c3a014c501879b00ce1cdc52c83ad07520172073c55f0092037406985e50dba187432585ef1dea02ac2f885610b721d9c2da85b9038618fc136924925fa3c5c0d8800f0556308c73d812d00e6259c69084a109622da414d8b9e81a7157c2b0861d10ae034c2f28e1281a717bc2af856110ae3bd4024861d0dba034c6a282690c9503766da861d0dba13642f281330c9502ce05986290c3a1b74704864a8167012436e8149044e05cc11b80b30bca18740aa825f01ba0792059c149009208dc2af856110ae080411385ef0be2000c0b9861d0bca029c924856f016612842598f0d101632f4258829f0b7502ce31480010b8640047ff903b131a020407382791dae0fd46468959146618bc0c480b2846f1b742f285f1133605cc0a48201044e17bc05380490a9209fc07583831a2214ec2bf8d05098e400a0b9c1490402089c2f786dd0c3a179405385f10a92012467f827f1cf608dc34380eb02e615fc6884173814e09fc1c1858d0a7634140b984c70f6a1edc28b823b8f56366211bc6dd1766157c2b0861d19fe1b742f285f1009208cc6dc82dd05221a6c11b84a504c20b6211bc69b25c2426c1cc8e7e8467097c0f242278092492430e86dd043f389c03742018be20124924801b0402182428580e88403006c0eb801b0806003c12e85b5036321b42b641498dba18a430e864a81d7052466840498bde3bd47e0853d0c3a1b7402485e50d8e2334336866b0cde02c450b8e7501d5012629e861d0dba1b1c05880488133082404c41a18c2a42520bdc2b7212905de6468be50c560586343903682a32c6c82241498b2a1a1c6398cbf0c2618ac3f941478b3216ea099c0c3018a18fa096c12d155904c629b861b0c5904b66168b1914462f5404682771a6a30f2095c01b155a30b458c8a2317aa023413b83051d9104a6182867f0d3a0f843508f27103a15243c387351dea17947e08129025618544bd8ab682572c9c3158b248253184c30d818f13cd04061b683650bed03be1828b088093187c2dc85e524ea012471c40ed8da244046e840eb8c3e10544bb80ed1af9036e934921106e503560f18000813b063c5ea40959c6222ca048d2f70b861b5c3c2408f904212da035c80d03aa061c34a81cf1c8a0a4436c85e91a56436c6a5806b1b06226c0b08c9b1b5d01ae40681cf1c8a0a443228d5705a20b545fb87d7030247bc2549143167610f442b403780ca00dc14882db0546070c03540559cce000201dd3311c0500de03285e9194e023c6528055165e00ec0e18036811f17bc032406b80d617a4032406b80d61b64032406b806e019416d80650bea019434a86b1216204ec61985010bde01ac006805105221f7a035d0b1027612a424e82970ddd00de5c981e72086015459781d703aa01ac55e8ca50002019461988d100d21abc01b8e4680d717d4032ccab17d60154597806505ea07a484a8055165e185c633822d0e4901963c38ca480ab2fac02a80650c3232942f880030e49019665582fb03d2425202acabd05f607a42f785e9194a) (ReplayFast.packedGroup 6 0xdda18bc317066e3bf20dfc1bf06d10c5e09d910300dd0b9e08782e685f3290c50683b115e10b9e088876702421a5c0ec823705221a6c16f880d0bee0b0c881889311c20e140378333250242b40fc85e30c8a0f420ecc29103b237c431281d70d2e33f20ecc66b0d7e07644a6900b0bca1afc4a6866b03b2121c173806f057a0afc15288d107d60cc41c2891b0102456c1e88319173a039412580f3225a466420d8f1685cf02c431281d7228101c609d90d700e108de173829109e21174840869b030e0b6c9b08c9f046d0b9e24182e685e3168441281bf802e06fa173c4f1241a1b0c86d42df807e0edc0384015802a048434d82df077a42e216fc3c500290b3e54d82c993a6065c56e4299a182297200ac02b002a042c53c4015802a23442328121053200ac34d82c911422fdc09d88b925f50b2600a846502420a64015802300521a6c16490b9112e24541ed89b285930b6c00e923c847f3e0468441b7836e3d9c11f42c7a652196c10942bb8b7224e2146cded07e501061c2804112690a061828bf883b7332c6af8cde822f44c48ab861719010126024869d03b60a0414681171982043c3c38a4510ca18545794117822e076a146c28d03b50a060ed8281051b230c08bc4eb24fa045a140c1db021e0a043088049212a0be4522428183b64b14261927d0a36045c1a7841083b7012495a82811926184484a869d05ea4af208bc4d70ea901260ed92bf0a522f9c14681170a46130c34e8c93185e188c1b385e700910a3695a828d08da4b12146c28d09ae15f4647428d822e130c28d41db89ae045c275927d0ea9045e15b81170a620a3426993752222335c31582ba822f15c415b8cd7051a19fc26986a1022e2064408870d20b6076c15dc5eb11b50ade08781e885373c840978e7c84b324cc627409184b2024214bc43f1cc50a4e0eb82a285130b6c2fa84f100c509fe16d85f509ea018a13ece1f121a275a13cc693053a1e2c80f932d23bd055e17d86190e8a055c85b4275838e1dc43b987dd0e7a3774475426d8a76277c8be42698c2e14cc395426585e2027a131c1d726c1097e37a8d3084b7185404c406b85b601aa12ac54d17d1094e36d84fb04a6231429d86b1125628bc2d986e084a7199c22e892b0d6109360878da884930b6c6a541d38546074c2cb886c846f11740d98e248467188c14940398d1600e2113c683099d084e29983f6840305f408241e5808631b20efc1df1501076e34384888383246c0e041b187920d520bdc291058d05de336920a82e7084c0b8415989c227aa0aac0510f750516481865f093104c626e932906a633e2008ca89060a3a1c0878a8905ea05140948011153a04c40e18a9f0fc62aaa0a8c2eb200d004600881311d0e49a4998813b05ca0b6c187413195123a1c0089361141204c49348149861e37b41724131828a04a454e86171556004454493611412115c8838130828b17bc00841338bde04a2098c5e9155100465568131153a2a245558613026600444e1413395562ab409981c314ea204c3ee9047000604a2099c13115562ab400d81290cfe253c0878d5282632ab448c8aa50262270c0998a751026007409481450a562a8a099c13113862ab433c8a7510261e1c0948aa31556184412d413192322a9429e8a89155a2224446861f01aa29d44088cff20b60fc455592cd1b8618cc4ce412d8c221a12058c6bb016104ae62b8a23032e2f52094c93712762a9c5e7830505ea04a462e86790cfe1a849668f27103a2054217854902da276439a8fc123b2309c13e827511561bac62585f7216a16f43098638825317a45e7830502522df45538c5925b21bcc41e8d410c56316a094c2db0bd2352c206892e82374b3c5dc40ada66202b2075c6131b09039e1b287f109f2278c581842d2065037604f82fb1fee1dc206ac03f07be1062069c2ff0261027673380d480ef0b6c34a829107be04ec80f40738b261e3a02ec3ed09d1012684481410605007602485f101a601dc00d80b300e6365c04e81d7003a4acc0bd812923b5007605980770036034c00e81db001e0dfc02e80dc813b075c92b407380e602cc02480770036034c2f281d7184602743598680813b034c03b801b0166003c0ed801d06fe017404e80dda1fa044a04ec04900ee006c0eb80b300e6308c4f7809d0cf2007433f86a501ba204c537838324c2185458e407380ba01ca06ec0770bca01248e3861302522f82059c5ef1de9027603b80d30bca17bc0248ef5013a289451e80dd146d02762f78ef5009201dc2f285f100ba0274390881b14e9027604e80b3069a286450f80dd87a648aa059ca290f1a284a04ec0b3013a28a47518a128167287c7518a50813b184c2ca862b013a286426f867321c229cc409910505be181a03bc0d30bca17bc2f8805d0092029c77a807714ce28cc5118a4114aa02cc1a6872f0fea1eb404e40778be217bc77a80490bca034c05380dd00ee039c68380eb196a19f4630834d19ca11549468d2481d703ac2f780d3009217c42f280a701ba01dc0738cb518c20d34672845517864a3435a83ff08ea1ea43d9905b0e46056428a8d61183903ae2f780490be2179406980a701ba01dc0738c61196a0d346728455251a11d43d487bd027e147a073c61301ce328c5628b611735039e309928d01ce145c1a683d3155a2ef45c140e78c26))))) (q (q (q (ReplayFast.packedGroup 6 0x1f404b854901fd025e03f8097040207f403d815b1d8903fe0af92f8812f05740fe815b03fa080404b86930b7a01ec03f80ff1d7a0c3c0be81071d7626c425d8d0b09ee1e5a07fc30901fe0c1446c40ff80f601fc16d8eba812f025c0c1807d00fe153c3438eeb11f9025e10081fd0b7a025c0ad807b00fe3afc2e18eb301fe2b2475e40ff80f601fc111849501fe3a6a100c21103fb04140fe8215042e034488941fd80fa01fc79d820100fe01f479e81fd133e18ac0ae41fd80fa01fc0fe420180fa01fc79d862900fa01fc0c181fd8af23ce20c1c07d00fe2414775815f8d0e05762f482f2820b057c082808100f63aa469d815d1a550416082815f03060804218807b00fe34cc8cf8ebd24d201fc03d843121ee3a6c7628d3307c607f475f8495044508060af843100f601fc699823923ba0c3c1008dd90d2a2c0211cc15f020a0a120c1d247222e0c44108810502be01f403d8eab053e3ab2082c15f00fa01ec84b81050176033c0bf81831d52243c74b8563068613dc03a812f1c0904160af8bc1212e020403d8d3b1d52417c0828dc1005219dc2b4807b010201fc76080d1087610dc77c823905e50a7e3678ea6850b01ec03f8ec71d8a1b3c75e4239905e07cc75c4223860a23f20afc15f0f4e1b6441181e9014608e411187a9050a252c480896105ea19f436486170bde262a142c6d900fa020467d854d0e4e20ec0ce88f924ca115426488d8847301f4040807f120a261c01b909910e5088e03e807f22e6088c11bc8731201088e3de807d010233ea0fed0f707c61a4c1c084c11c76033c083415f82be07f206dc53f01b607f6695808100f601fc3d381fd1a66084469d41fd8f4e1ccc05181fd04ce086403780d10e5107f63d390f7010201fc6a48dad0ed610cc6d940db8db6020403f80db0f4e46b46d684331bc9036e11181fd021e14fc06d41fd821e347c30782231bda4a7c11b815b04720a7c0fe864705090a7e4408891112a221c17d853309c2228a0fec1fd00d201ec4fd41fd810201ec03f83e31d8238442e081fd1d710a16040807b1d963b3c70583a707c63b3211cc07b00fe23c445d80111246247417d827712c6152a11bc53f02c614fc1118d1f0db6163427a892b00fa01fc11b82391e6508de03e80811e85088e36d84ff25590846893822283cb159c3d341d980f601fc17f84e4837f008c0158e5b2665069e1308d0105a1050e6a586d921b61a542fa8ded02764d04148880d009a06fc33886650f72050c4de85451a55050e34a86d921b617d46f6813b101a06fc2c793410986069c0a141bf852208fc3eb8cce834f1b6486d85f51bda4d0403b8665095200320a1c5f522ea30dc9c18c28824b04940878142824b186433f821b1846471c8fa8a751022416c0928619034e272c0d9c9b90ae2370a0d3ca75103a1cd44bd414385ee19fc0f48619238d049630c8125038e0bfc84a814f10a904960a782ff0c32195453a881310aa055c8fa411f8c3e192a060c01d0ece13b405b8fb31cea047a05bc009016e4784060811f800a11ec90340b7821e001405b40e194662f940cb8c82816f1d9c05b40c1821e001405bc00f14b9019e39b83cb03f207ec0298a3500cd023e3ff80091e5a1b82004c08f06d613bc002845d0012008c05b80c1211a049407080c10046049416e8e1881e733a40c88a5e801300240e789df011d00263fe800881c31a4c348925480130024002810b011e13bc22e83bd100a1a4c16e408f89de001410d8767201241ec36286c3011e0a7c08f8d3d01e60b747338e5b071e050c18780e102f7003c15541438f2a050c25c411f800a4024361808f01e60b7485981cf0fe24d7472484ef079a0f8c1c788c90fca003c4ae40f385423592047c5f5000a4024362869705ba0026277811102f60a8a002c45d0522076400480f30fe213bc002835d011e0fa403781a70d36432486c80510d36047a0d3c0510d360a1408fc121062e0afc0dc408f80120a440ec80f3000a1a6c22e81b309de3a3c1428121110a37c4150869b0ba638c4168400589de1a6c22e876720121afc02681b3000a20941c7808f214e1e541e6400589de11741428edb15a20484091800481e7076407982370bed04060f2813a81e7040422e829101e62b4434d8009021618843ba82a1018234f488e82d0820303cc14885d31be103ce00493311f910026087800909de1fc4148845d01e61214840835d101a047c6f8810105ce167c441411f8d361af41b48c7f218e084403780d7057e0eea080c7f103b20a4434d845d1be2188417840f380121fc434d845d0d8a1afc0df40098c42044414880091be203cc34b81d9046e1f942cf85f681e70a440048df103b208dc2ce85f68013040416f831d0ece0a9422e84870d7e0ccc1ee8331090a00f402b8009005a0c8c6aa91ab0f4e0c6408f80f30e2617e40d281a7070a470c1cf400982761aec22e8327065621f403782bd00120dc2195c13b0d3611742608e01215a01bc8cc82bd12360f42193c33102761a6c15284870b7a0c9c26090ad00de0af48ad838512360c640d283d1049607aa193c66b0d36128443e806f057a3d442f1431d8d2e0764148869b08ba120425e92b1066a10dc786837705ce1aec81a871f1e550b9e22e80150589040634b81d9046e0a4434d845d02420b9c240804f05be0c5c3c582c50202) (ReplayFast.packedGroup 6 0xf7c06285e5203d0316148866d1bea031492040bb87be02ec06885e51525034602786990522042c23e80c505b238c46fa82c4818b1a6414881ed0b82174c43891e90ced02ee02786990522100c26c85e50c8a2a4c085847d11260b142f186f523ad02c652e809384fa049452b40539b7607ca018c2a1005100ae0288025234e07742a086271b4100a614880290d3245fc1698e31054607b434c83df02760a4498382bb05222dd40df4029852200a41698695174249ea014c3df005217dc00e923d1c3100a6148869505aa43249b040178052005c015833500a600c4718804f005d00c6015833505223a0400b80290062024c0f2403180a60cd41ef80311d020a440278a0e80a70cd4740829100a64c14068847725d60b62029c3351d020a44029809381a211dc1ca921680a70cd41ef803125e60e642cb810b167100c674082910276097c16c847707320e5c24381a2805300ac19a8e81052200a4018812102064c14287867708ee01ba018c3df066a3a0402984af0dde12a418b4029805600a42e892a6805300ac00b812126de0cd402790a0802f00ac19a8e810522005c0128029006219ac2cf887707361e5c1cc87df0f8a043c05f80050a82187c4bb403180520f7c19a8e81052200c402984af09520c5c33b4053a60a033c09340318052009400b8335052200c4240923706f2214440682db0a0a3bdc856825f00de246c1e880b1118d00c600b83351d020a4470c8d5905b619dc23e934300060de2015c03100560d0400c8291004e00b419e805300de002c19f82c5073a033c09380bf00ea208434a85f7003a2cd42838bb680a700c41a0833f003200ac013802d05222344029807100160b1423b839c80a70cf4016829105820af4410891b04ce0a848f44031818a00c486b8074806300c40628477020e0af4148805301260e5a029c37f0a2201b41e88d21233100c6062803121ae01d41f883dd075e0fca018c079020e348406282bf057a0b6c14882a5037a02ec067816502fa061403a8399072e1ddc2c2908f14c616f422e846502e22ccc150803114d2014c12580e5025e07ac0e5403182e238c41808d0f263200c49a18443025e3a2c73c8e910af21cb2018c059005e066c01880472502297414c81df00ba0f842178e1501b238aa0dec107018a0afc740829103ce06f46a884ba837b06f40f341eb9d16108c74941bd895a161408382db08ba05c41508ded0ce2031415e8e31166a17dc88e831100a606f40cd928083cf03146f78396818b3a0414880c50a1e0e5c1cd806f019e176c2e888be818b3a0414880c50952127416c81eb072a40d40f341eb8f2e0e6403780d125f5031608382db03ca03141ca85f7122a000c00e8851003629720f2c399206a07920f3c29109523bdc2ee924083cb0a4485184af0bb649020e9c88f0b2e07720d1c5bd06fe0a94288825f206a01b41c282bf07a20cc412581d3063207ac8cc81a3035618f41cf41d3a33e4662083ce8103a600fc03a80bf07320e5c0f290d70522342408382d083cb02fc86b8a3e83a73a04148813b03ca079c14885f707360e6406281d283cf3a0414886d90bd2436c1cd84a9093a180a0f2d0a30ba2176c7b491b322fe0604257812683b3079c0db41838322063c600415fa5da0cbc10c415da656254c0ae834f18f105762d6895319c1056e05e80bf10b9041e25785e081ff00746b340db8012036c2a490311ff9036e09f800901b6158c7d1809b0632481a06dc13f1aea481c60740978cfa1f62047c4f31f65020617d804480ff17ac053407d8e0e493203dc615250901e603c8d1900f601f403f876510e501ee03d801d121201e44888a751152345a03dc90500f201f40408a7510261efc04b407980f201ec04781911209023e06d807b110e023c45a8079003a03fc2f4890905e6076492e8fbe81ff01ec04788b501b61864083407b831e01e603c8847109e023c42580db00f617bc2f4886f05e6164494b408f82b6023c07f818f1209023e06d86db01fe01f4040807f02ba1fec3fc87310e4e060c00e815f0a562294290851d0a92023c17e86511bfe184c7e08950811f036c36d807903ca23e404788fc82bf01f403f823682bb036c36d815f02ba060e03e8081132214ac45285210a3a25b4422897e82bb020403f815c82bf036c040807f0e4e00740af815d8c1a05720afc07903ca24444c889a905fa14ac33d86cd0c2e419c4aa40ff80f2056c43480ff01b61b6c03c886303ca01f404088a50a42217c430808f8a76023a0adc07900fa02040c8886319f603fe3e3873101fd041e2f78908820b19ec70e40ff80f201f403f8873109d036e48b8079031e21e203cc0791326036c3a487bd010201f4452810f12e1036e03c80ff11a6036c48b807b003a26b46eb88b081ff01e407f87690e4e264c06d807900fa02044528971018214844c140ff922e01f403f887281b701e44d1819d122d01e606d80ff05b601e403e808100f63b640ad8f4281ff041403c80ff061e01f4040807b060a3d1c0ad8ee481ff01f404088b5120a236417b91a90ed21c9c04bccfb120101e6082807d012e152403c80ff116a236417b91a92326499203cc107012e35bc34a87a700f201f403d810905b60a449b08ea50e8e21448664107812e35bc03e807f01fe041c16d8f32820f01f403f830f11b20c2479a40ff80fe)) (q (ReplayFast.packedGroup 6 0x67401280311446315c3108005015a018467f837305160f72012c00d060a0bd400b81290c2219fc84a8f27129e148c2a48349004a043c22e848509da200a012c5230b6e07a2011d1d900160b6c00680170252164c30880110ee21dcc3ee9105102a169c53a83490062001461d828b125a122c51140178bca003400582db0bee00ac009c0031005002e14882a3009a01ac0d780af001a009400585f71aae07cc6ae802b0006075c05e812b014a29d440e873526b2005c0148ede8017003403581af00260ce409d800b05221a642e9867708c2424c011806b03de035c34c8291067204ec3a3800d015e06bc00985d30cee11840e1800b004a099c6ad8e450252009c12c82af18c1009e3aa8683009249dc61c86a31899008e34c829100d60ce409d800d035e004c2e9867708c21a6414882d300d60ce409d82bb03de176c2de80af001600940068027027643dc0af8022804f2f545e58eef0d462f1a011ce29060a3eec7a08ff51fda3fac0b380df0455004e04380130046009c0448e3111e6014c18285d71281002e012800d05221a6c03882a3021e040415d800b010e020c04488f3128a01d44928d7f0b160bd433f84e302962524537400b80d60a4403882a3035e1a6c0808109021a00940058d030ba617da038c69b00d600940388e45000a20342fb81d50672174c09d80fa80e301ac006829100ea01dc406804d035e432403881d280ef003403a806b052234240908ded02760a8c0268d03041501d60088085010e38c447988bd09b209dc03b406b80d60a4403a869b05a238c45fb80251bda04ec96f9223167a044443b85f680d70a4403a869b05a238c416a812317ee01ac01282a3021a040468185f70f72222c257913315d2190c130407581760a440128091005645fc34c82d1030201ac00680111a1e11dc86b831300ea09bc09d8e3302ee26cc36e811f00a1024604880bb804a0a446a3933a81230034401406b804a0a44722880d009a17dc0e7869922fe0b4407b8e3100e20604017889324e205ba012c02501220014035409185221a54048896a8163468c61c40918db2203404880cd2531024634a829101221d5c16940918d2a1ac4012880d067204ec14882cb02f208fc2e986211a01009634a8291004a1b642f482a30c8e097414881a6804b00342f78129002202ec01282770bd2050c7df87db0e0643bc5e94025801a17bc09480110176071c34a82911eba009493582d4804b17bc0068129002202ec0e38f5d18424ccc05890d700ea04ec23b80250d2a0a441658181100e0004188826f1f6a3f4c0d580c301221e949a240919fa60a947e791f3012222141928fcc81870e640a185c31f9d02ee05880bb001a17fa05dc00d0bde17a40a183010252070c2b98b16816317bc34a8291142a0b4203bcf3f1f6a0ba47e54025810a00940438013010638c445e84d903ba0b5a033c00d002229d484188130b262c5c0ab8a2080a30034094867b0b0621340e1801100a219547354051801a235a025cb0b12422c32023c1251622067457b4031970e2f54630825b163100a67aa862b06de288200bc00d00222f444bd8b14801b00341508ded00a2019c01882db0052005c148801d20ce1b742fb807710b633fc363850526860a542098d8f0afe43f4598802f1082011c0258245050e090c3228ef90d320a447c085e305360af4717404b80f200c403380170052003416d8ded054201dc67f9067052a4e7402886dd0d8e15fc420816d10b6457400e85f70d3216f417c8291160202c4413814d01f2032c72181a50de2091c02586451a1e06340c785e304ae1dec584858f146101de00682db1bda00a400b8031054200742fb806720ce0be402884c30522183c32086210c8e47cc1238077052a043c2829271033638c44a4896723b6089438440b1857a259c07792d1038e160203bc029002e37b400682db0542191c12386c5006200742fb869900ce419c17c8051052216dc03b84790ece4424088810b01c6174c0ba92410186035a03bc0790b7a1414598849b094a19dc37485d3025e05a40658e73239a39da033cded0052005c4f94031801a0b6c01885070a12043c00282a1009d00c6014800d05b600c435f8173002e37ac6f183a31bed00c601880518052005c6f68e7e8063003416d82910a0e142408780051be200c4027ca5d003602c2018c509021e16d4058400d8052005c0069331101900ae00e85f6805300c42f280310d320f7c0148291005604ec02780f7203e11f433b8cc50589012e4f489d314c20d7c533402b802e00a401882910d320afc161804b0f1601440158a7880a3187c8ef402b802e00a4018802b021e1a6415f82c300960b6c02883df0dba192491e80672501014624186c6809719ac31d91d680570a84028869907be0a4409d878b0576173c0df91f3005600ba018c0310b7217bc05d40318bee0b6c36c80770bbe352a014c02905b600c402585f70177006c00e800314b9012e0188029002e0a4434c80bb01a249040f685e50c421a5c0629301009601ba062c78b0189034634c83df05220af471885bd0bca188406885e30c861914122804b0382407c3ff8a2e81a319ac2cf833b018b1f9480f40bb8d3200c401480170522013c05d810f0212031420184d91126179432287df0bc60af48eb40c5802e00a401880bb02120a44087804f0d32) (q (ReplayFast.packedGroup 6 0x15242a6855516f63f443aa402580e2009c040804116f202c431585bd0bde04a42c881d9004a1ad434387f312ca0f4c036926916e5010605880710b7a0204008802703b2078c055804101da2f2c68f854d179902c603885bd010200442f781290b22009c0ec86d9170231340f180411a3e49a44118c55185604c461c4025804a2e0431585950102024403885ef02522de46fc83d30ad62dca012c0270b7a02040ec801100e2078c0208d1f004a009c2de808103b200440f18041012201c4315810f0bde49a4094814b1dfe38842e440a58c2e35ea040c0710bde00440488129014a02040058aeb01562c5a052c0a502522bdc048801105720112052c5ef00e102462918071012202940058aeb11fe02be18786d9135e0b9450e8934814b0a94291802700e21b64363809d91fe0522048c091002201c42f78129063e002c5af4091802201c40998fbf0fb61d643e4407d8bd201c2013c02700e21af43628d2a804f004404e812905721b1435e807124c6009c57b8bc517a600ec0e3809104122d7c2d68dcd236d009e36286bd00e2498c013809d025219ec15c860f014a2c2c58b8305015e2c3403e854a815f01c401d8aeb0d161b1435e92630d82183c08784fb11ba03c2052c6c50d7a01c49318011013a04a433d81c704ee02bc6158e53060a02945108533021e30e2057c011013a04a4043c1c704b5009e36286bd00e2498c008809d025219ec15c860f007623fc0578661014a1c1c0138087016209dc585924d162d02c657b8bc517a6071c6f440af856e232a052c09d025219ec15c860f20fa1ae457b939717a5027636286bd242201c2048cbd30b260fb42d186c50d8201c410e86e10eaa17a47aa85391795021e586827700a501c6005800f00e101de22a854d1c6a1f9a038c07700e22c6203cc6dd0c52047a03bcc4f001600445ea8b83120e48cc00e854d18ad01c6000800b120d01ae2868c1480cf014c2938afe8043014c186802108dd018629586ca8037007405982c88007182c9cc400183ae17c42f7862500021a5c119800b05ba0a4a000c5f1001617bc16e86250bca06dc03081b10be217bc00185f1003a006c2f785e50002046c0338001014e078c5c18b8f08820a5a033c01b003a17bc16740618bde119a026c06100ce3324312897d03ae1e1c053806b113e16a40268ef31256396a035c06100ce332431281d70f0e029c03581d11b262fec1318ba3060e2b1c038892b1bda0c3c750407180ce332403087870be6029a035c067199201844be81d70f0e08cc053829304c607c2033c0670c223332033cbfb0cf601ac01d8067014e204440a82f5060a416c31684c50a4606cc2a485b7198501ae33d8bfb17461a2c183800f014e01c441a806b198632ec17a88e880d72fec5d1830700d60c3c2fa892b1b8d01c600780a717f62e8c18380611ac243440388a4700eb26941878a1d0bea23441724071974632ec33d88ce80d701845fd89a5240e291c4968c9480cf29d401d80a680c3018459f8bfb00762b1c5d193110ee21f7459f80671992489c6664061814e2cfc8e7806080cf2cfc2f780a7003a01849a48cc280c32b1c4bd8bfa80a700d401b825500c22fcc02992c32221018601a803704aa014c5f78a8d00762d8c0f185fd051e210a01dc5f5001500d600e8bed00a62fbc01d8bf300c2188453a8813220a019c0e1803517e24b0c30891710c0a1f82033c03b17e629d440987dd003a2fb48238bf080772a340308621003a2fb40298bef0bea2f1c034806709ea1a4c01d800b16c6078c038879700d611ec01683351cb207d45eb8e4080e3002c2318a791cfd01ae786858480cf2a342fa801d00a62fbc1248063013a2d8a030c01d15f62fb40298bef151a3efc3ed875900c2002c3e48b6280c3007403085f517e501865f68afb0c32014c5f788ef15190176005800e80a717a45f9800f00a317ac005404d86c6051a025c5f10015011e5af81c715d6070c2de830505ea18840db8ded018e2d7c34390370c562e02018c079240900ae03c85be805301e413d402380f21c4200bc07921e5004e4b489dd013e255a005c00d00160b6c00b87550046416440988110fba416c0098787025200a436e802b0386411c248402b80f202b4310878702521d5482c881b0e32012400880350d8e001c1f98333026e141424081c50392015c08c8469021e0f7414a805d103e3f0497186de8053008c0098787001a04a400b80490eaa0094308802923b61f3441f810f121500a600681e9004f043c401402597a6067462a4013801a002c01182db004a011c0098128804b002c16d801700460124006801d0dba04a42c18025004e4d6c00b8023009200340088751038e019c5e940278c3e043c83c850505190096006858302520ae400b87550046416440987dd00920044012810f00961d4405888ea804b008c00582db00a20a52011c017001a002c16d8c6117aa24f43aa8bd5004609c417a86ff0d12007462782590252116436a867b106a41dc11e8c2c80472f543aa82591ebd005e00580170542008a00bc00d002e04a400582db00222f545e98a750cfe18444099071129e1f748828af7000a2f1c10e8bc5025a20fc82e89fe8047002c16d8017001a04a40118c61033a0c1462a8f270dba15242668fc118720c546154023804609c400582db002e00340948011031e) (ReplayFast.packedGroup 6 0x3600f85ef00ea007c0068c03015e2d9c0158011020e014c1a884e100822f6c1b9844118020c3c184901709ea0092020c01f0db200ac00680af16ce010430f830f0612151483c80d505c901d60068c03001a2a44083802b002201a4006805306a213841dc87890fba1c5c6034025801a00ac008801f008224ac5488ded021e01a487a8052801b035c00f85ef015e003400f804117560c1c012821b00ea067403f4025801a336c56780af17562d1c8b782770fa5003600f803b004a003400f830514fe2bbc13285e9175902be01d801e8157058c6e58240805717d400f400d803e03b401283a1001a00ac0ce8ba880570e84006801f060a01d40204025804a010400f802b054a0c1c03a819d159900ae020802b015602bc0878ca0815f007c015802503c60a942de86210082076418385a30bea00440578b23015a0d440348e408057035c012801f060e0a9402085f50056067466a402b8a7e269423d82eb00560fa206bc5e9003d009600f802514e2035c5a54025804a0c1c15280df2622071c3b887dd0a46007c2f4802b003e0574076c5f50021037e0128523003e0c1c152802b174a093455d402b836a498a012c19d003e1b64183868b0cf6010406f82fb0c3200948b391c10c5a35ec56688990332062c2a4824f0f5a10bc29f8fc12536161c0158ab1002213ec8368aba81bf29c45a5801f01af17a40558b488197139c008407f968a0004669401f80fe003c00f80cb01ae01fa065c01f019601fc02080ed01be007415b40df8196086c03f80f714e9032e065801f00fe1e1c06f807e81972bfc00f807f14ea204482d804105ea4b346e1862b169204842bb89b9261a032a090c07f003e2d1400e80de803f007c03f8a75103a1cd46038b4b12f62b4a07bc81d0e6a03da00fc01f020f043c020401f820e01fc53a881120b6010460382f51b8608b42a4800b0bd61aac17a807f03d2007c09086171ae104860ce8c748213016c2e541078f0e01fa07dc34f24fa004204cc00b00c501fe0838ad501f6026403f4107813201440534099813231f40838cdf0c2e19ec02081090e0e043c604928d099504260838cdf013231f40209353021e328a083cef50081026602080991dea337a04cc041181202645a680a30a8a243c6fd817f1f82353a04ccc0901322ec4083931519c9041e3b2877126222b5204ccc09020e04245a6861915aa33940e380988213010403e800a820f33640ce8c0882070d4400840cb8d6611c48fb4041819617d402040cb81963024065818f14a90106065800b00822b5407dc2dd004d03660e382cc816319ec30b810520fa23dc84f86f30cba3a0a020c10301b2010400880b1140e014c0ac8c068163002c058818f13e902c602080b100160044183819d031e293451b86db06a2138407d85231d2a041c313908701aa44aa083c9dd002609dc13a871a81f703ec4df8a52816327240c78a908083002c08181090512018c3538041020e002c03180b10ecd04262f486d90022177c6f6810709f609ac2e241038002032c2f78b4d15aa17c4008800b1762302498882770ee61cf42f2870f00d2080a065c00f001617c40078a75103a1cd4409800b0196042407d80f70242049485e80e7020625a2090c9e1031e2bfa07bcacf01ee2d1a08dc5f100b9040e35980cb021219fc0078a750016204c081812520e2039c08d40cb81960a540e1812308be007476a918100ba17ac0904123819603ec84a40cb80ba04242f880ca8213048c084861114a6063c6034123801e03ec84a8523021229d440e873510261f740058107024e17ac0914127852a1ebc6cb41238c4249f408d823d0c0a09c431591d9180904866b98a50823703ec529905d1941046600586271b421a6414884f904da2604871836503da19b4424813c82131e1c06c4107820e060c0ce8a4c820f281c0c88c00820721ac31841018b9a172c367924e81f70bd499040ed85ee068206fc0df01ae017463b861318060bd40ce909519a649f489140df81ae19fc350881d0e6a017406f85f1159e03b407bc97b180503b607682f5180503b65a3822d1805037e02e80d70be20366527818f1805035e33f86a1103a1cd430880d701b2037c503819d23b24b3452680e384e201e206fc67f0d42204c3ee90470c22207439a9105025a043c92c82f523b24254138823d03d1036633f86a110261f7482381c3129e184402e8295021e037c1a980d917b5037e02980d985ea4b3484a862b0bd62cb206bc67f0d42204c3ee90470386017433c814f052a035c2918f0e81af187c302862b0bd6063c60240d193b628b2065ce0f266e186458f40c7854a003a062c0e502da005a061c1db14c102ee36e862119fe15d41f540b184f224aa04ec2ab061e32e2048c6270a7e01f400580d505560c3c17289a4810313746b5407d81462c1c4184071a4fa304408781911421009e008800b1bda01a4155830f1cb9004603885e9004e00445e8818f143d011e0e38e52808319b45c8847a804f002c020802700e2027468f404180fa00445e8819d18a5009633d861910b10046012800b01021fa400880410fee011c4f682fd16bd01060128040808f01c42f78129010220d400887e90016024431591390fee350418080468103009441f80710bde04a433d802501221b2c30880419442063c5e94025801601c40208b79004a)))) (q (q (ReplayFast.packedGroup 6 0xf430780c2802717c456b400f94ea204c3ee8015001e0a540e19047102a00340098679245e02e2007c10f001d004e007810f002a0a540e18a7510261f748238be314ea204482d88130fba005400785a30d3a004c05b8021003231c48d78c80804300b40094019a08e070c0878294801f003c53a88130fba00640e18021017e004c8238621002a2f8c06f86f68043004c34e8053004200b631080de803301740098015101a0064006869d14ea204c3d587dd102a005433c802d0c2e0b1c85a805300ca0c6c875402d94ea204c3d5869d1e9636640298021833a019200cc2950ffa188467f86dd003217ac01092fd00de0fac18586f500d900869248de48033026c869815a802b004c02e8015003200b4001898521350056007801314ea204c3ee8015208e070c88286110b261c5c1a4848b00ba000c9a180670c4e3554050802f02821a7401085c70109008640f81e9001a42541be8f24802b0174044853d0026000c007806700aa4d0c04180a1005e189c00a840f10fa452489384350042457c18540218a7a0a0c3248588802b003453a881120b6204c3d58349002a01243f380211356325a044c01300aa1462042c003215a21f41e690fd0a05020e02e80030026189c00780552686355404190890a31020e00981d5038629d440987ab0fba0d2400a85ab0b5e012432d86b308de0ca202ac10d0146020c02a82348107028c2a281cf07a9019e02e80030026189c042808301121a5c40080e91b1e2f7483c403d94ea207439a91d91b4e4b3200ac0150225004e01e801280c328ac006403d807a043c68c80c70cf2018478280670d95018601e810f1a32031c2d1867900c207a4365819d16a101860638061018500f60878d190fba031c30c812500ba0e8401e80c3012500f6092861920ce003401e871711d6034c561403d87da04942b786190692078440f8141079e0fc4288841f064a11143d0914b0efa0e244a9803d01a6032203bc0770019024e53a88130fba043c029826915162be49138be280c3184430c85a314ea204482d853f001a381c02e89ab25422d02009c093018e017400980030182034453a88130cf2018400640d18b46321a060c05d0026000c2d180c10c2e0342060c679018e29d440a801300ba000c06e80d7138a0c1406040dd9c1a035c50040c3860a030a009c0c70b460034009852b01ba381c84a40dd94ea204c063867900c2183c06f401394ea207439a8813018e039c00990950c1e0372009c3050025039e4ab90bd13ad037e53a881d0e6a037696691d90c5209c418540938b46024a06bd0b50019034e2939094818f031c02092aa818f043c61140c1818e083406080c301a5035693e805c81a704945908af90faa26e2060c0c10b462bb44ea8e0d001649f406a40c1841a0304069860f14ea0f8440e86290e6a0c84138830b01ab06746e740d388d242540f480c3a12a3c9c29186a881832be433f907117c502fe30b88b681770d3400840558d7e1af46aa873302c500fe60b8055031e2984968803e815f14942a688e90d92195c3de906080ff115429683f8807f003429f8c1705ea01fc09c80af0122322407f8e85007e1dc41908271017605040b1403f8a5233d460b82f5220a1b2c326864f007e03aa057cae316b221ec937827701ba022c0b1407f99ea305c571807f16b23d5c3b1809e80ff33d460b82f500fe024401f8c8901fe3a14294865080ff14fc3458689177e332c03ad2a1001500fe43d803f0a52480c2958c890122298201fcc17007e01560ce8cea807f21ec03a805510f6081c60b830505ea188403f8ccb13a2030c8978f5f134a09c4120803f05c1015643d820719ea305c18282f50d6645542fd903704e2376472a80c30dba015403fc6dd10f6188400680c11962149c8a6820719ea305c18282f500162efc187807f04e2090401f82e5134a41a453080ff119d01fe81b85fb238101d603a85eb227501d631086dd001a305c1828055199627447af86d504e220d432587bf0bd632649c78d9b04c2377c833405599ea305c18282f5018213cc658914d08aa149c38f8c8901fe2624078853f14c1007e750801e809f39fc1e68010805700ac027802b00aa17a40264055951e078c2de82a5005607c402a404f80762d92015cbff0d3a29d4409802b00a64af411d800c8057043c0158053008319fc867800c805701745028003052a2f6453a88130fba20540e1867901a62bf43c38bf9208e2ff2001c5f50006003c015810f14b900ae01586c113c500ae2a08365082e35dc33a84f9039a043c0018a2701cd000e01586271b6205041b287f10a82010418184f909fa16a42a084c3027a0f3c221800314ba19fc0278a5724ee1462027c5410ac60ff431386c70c92070c8a3820714ae29d44099105001a013c4538a5b044e2922001cffd21a2307c0018a7510261f7486e8953009f29d44099105001a14ac0e1804f0ffe03e41ee83190b4a054c84a404f8c92451c10388a70a31010601586271b6202840a0854106ca105c09e84430fe2179c08c804f09fa0102027d0ad079901062b1810b0522003423c82c5235604ec1ee831905c20ff41508ffd183e000c1998a750b4a054c0308812805700ac6e490d5229202fc08790328057010401585f11842043c02740418be61fc42f682488057461c073402581ca005a00fd0511c95) (ReplayFast.packedGroup 6 0xbc002817b061e0b740878ded011f397403480d1031e00d201fc2ad1c9500262f885eb005e002408780f9005e043c0078007014e1644001800901ee00fc47b802f021e00241a48767025a071c0914043801e1e3a01fc02f021e003c00380a70b22000c00480f717e900be2fa85e909e20014349906b08ba00bc19a80430f3100be27880050bd21a4c835879708f637b40858111021e117490687610d8a1b0c2ef82a1053a20843bb802f080600fa021c0cf055a403a017c6971c7e00ba002c04b0d36001422e8111011e001c002810f08ba1a6c088808f01f21174002869b0522002c088810b008613bc047800301ee025405b83911db6224c92480fd101902de053867b021e003c316874b015e40241a48ef080871ee415080430275023e0c387b926c101fe00685450a7e150c090808f016e014c06a80e90cfa137403f40b7824214fc00685430a8a023c0ce80d3006e19f422a80b6811f048429f800d0a8615142a680d3006e02cc0478006824304642a282f501aa150c029853f023e00341a984dd0f820f4c009411f85ea03a2047c00d08aa023c3d68212816f41dc00940af814e047c05385230236003405b8617015e0d4c6ea40b7825614f406a818f019102be08d867b0c2e02dc09480d1002e04fc29d80af00f902de05b853b002a03ce0c78052816f185c1f6811b0a46151c6ea806700e2011430b83ed0cf6168c343830511d2459c03680b701e5047e291800d0a8a14fc2a180f5823e185c07a80e902420bd46ea40f58b2204cc09880f482671a1c30b867b11d24dec17a883500a61f749a9411f81a6067406a41199dea001a075c13301d503fe268854f060e051200dc5ef003503c61d0838881cb0e841c3401187560042061c3b1002103061d9801080d301a400840bf89c2004205cc3b50021028626a80108087198c021409385ea1f4a047c67b0171010e02181b880c7149c1c94027801605ea007c11f001e023c08c800301a2002c0318026811f0464078811f09da146a03ac67d17762d546098c8505f60c1c6d14067869e004200dc01b0069013e0008006807f192c21c804e8027004c01f810f018500fe0c780c0802700340608013033a024a009c03f002600740894013818200fc03382fb017e149c33e86cb0ee225ec009403f817e149c33e80c105ea0c1401f80c30a7e023c05080e5225e01d2047c21b0182023c04480e5812203fa044c28f0d160c1417a86cb0d92459c91d875b22e615642ab80e50566094482a403f843602fc09f803f01fe02244899066811302fc10d803f01fe14f429380c1060a34b403ac075011100fe09f80c1060a0bd4293867d011e29ac36485590aae45cc43982ef035a4dcc83e4007800e00fa048c0070121009e0038026813b001c04e4133800e2e9a038c00700e1006e003801a81ff001c07f40db800e036a096c007059d038600380e08257001c52e4095800e0252077c00701dd029e00380a68253001c2c04127800e395a092c00708a5048e0038a6c8243001c689411f800e39ea08dc00713f10466003895a822f001c6824113800e49ba086c007181d041e003881681f3001c9ce40f7800e4dfa07ac007209503ce003920081e3001c8ff40ed800e21d2075c007198d03a60038c1081cf001c63740df800e2e3a06ec0071651035e0038c7281ab001c5f240d3800e320a068c00713a503260038a32818f001c4f440c3800e299a060c007183902fe0038cb48143001c5e14093800e33c2047c007136d02260038cd0810b001c5b84083800e2e6a03ec00715b901de00388ac80df001c59b406d800e2d4a035c0071611019e0038b5c80cb001c5dc4061800e2bd202ec007142101560038ab88093001c5a14041800e2b2a01ec00714ed00d60038a9a805b001c5434021800e292a00cc00713f9005e0038ac4802b001c520401395ce001e08d8006801f14ac006400780ba00540098007002e003c0018c871daa425200ac007002e003c8bb4013800e005c0079177002e004c00789432129004e00380411b3d001e00b80070026003c0794013801e001c06a8caf0cfe3372003c6210032005c003805d052a000c00686dd0cfe00f48678034800f005c0079165001a004c0e1805d000e3b5400a9094800f1b7453a881120b6206439f800f20ce001c1028271023e18a488883e1241e152404782808033008402e800f18164b3431580188043064400b800f033a282a00bc0170042003c0068a75102619e402e807d021e448c00a86cb05ea00d460a8bdf05c618ac07a4015801e00540354021801e00346188021005a0054703402d80ba000c06980c300a5008653a8815001e19e4643810f216a034c63440198bd6339a00bc017001e008460582f5045a045c00c91ed23b500860068a7510261eac00c810f033a36640294019801e043c9694017821e005c53a8813001e19e40f48c310d95005e53a881d0e6a004c703800f033a25ec5a740138236005c087800f139a06440094017802615bc00781e90032046c4e68abf002e004c26d867f0d3e204c3df87ab0c3e01da00bc01309b619fc34f881d0e6a204482d800f113a2acc01091db0c362a546e1830523b2067c2a885530da6093c00b4021801e0bd454a40198026006426d86a510261efc0304019801e046c55f401380ba003c009801d001e2a5400ac6dd05ea)) (q (ReplayFast.packedGroup 6 0x447f8400f861e033400480031bda00fa005c0c31fe10026000803b000217bc000800b0002000c6f6813b259641440048e1b0db2003c00285fd020601a472f83730c3e41e4054400f8b7a000c6f690510012386c00780691336017a005c5e916d9002600085f5000200540058009081a1b6c6f68c9d20a204ec05080691cca13ec2fe80072596040c72f815520d21d0200ac00b061e0054005c0010db6436c27f800a802b00042069119002a13fc6f68e4a802b02d460c400980021b6c00484ff26ad002600085e90011004e2f4800080130004005830f1bda103400484fb223209ac60c800f9bda002c82881bb00d23982004c0011bda002c20680090bfa41440dd80691cc24a9c72f81030bde4b2a004c0011bda002c187840d2232399c00f40078bde0002001c5f50003000400e80068003000c000800924fa04aa001c001000600140058027061e002404c8fed128e023a003c0090255000e000810f00060004002800701aa035c064830512f20032003c013001e001c33d8001000a013c00b80710032008400a800c8033005c009800102560034903856701b5005e00980070cf6003c08d804f0d92416c3308707020a1cc410d8001000a019c013800b25263bc48b386d311ee4de42d7842b0cba06a410782ec8027005c077801700260c1402e4013802e000c00980d5060e037c00080e124fa002a009c017000603dc07c800f000e19ec000808d002603ec033834b0cc21c1c153870b0036101420f80188037001c33d80f9001e000c07b8001002603ec33082a70e0e0d2c0338017084a006602d867b02d604b45da8fbf038e03a4078871d046206548a59386802703e4007800726f2004a00bc003002e03dc07c800f000e19ec0008005003200ac897800c803303dc00780070cf600e200bc06b031e031a001c019000603e400780070cf600040028113002e01ac02480c720fa1a240cb82711af601e403640178006044c00980070b2603e4007867b1462010401a400380320004001800500160c3c00d92070046003400b85550ac639c400890228047000c056401b80160b940888934803300040018026802f000400280ea8013043c000c0090c42005c00086dd134a02446f29249043d005617a8c488003005400b800b001a0024000914d003209c400d85eb0045006e0f4801b0d961b343b8872123b200a200cc017001a002400086210032029c0f4801b00fe453400380230d921b348b9872100520c1405580a301e900a60298d8d01d1008e05381e9000e047c17a8053010203d200cc0510029005e00a800b001a0024000914d000e006c007811b002e0174182912f004204ac04a92a0802f0024000914d001a046c00d800f01e61b343908001000e11541098dc50986063c086851b01a900560048001001a005c08d914d0036001c10d80190106233c00a401988aa008c042818f0031008e007828f119e1a2c02e80ed20ea164c0444017801205ec0068001229a001c310809d002e014c074808508aa1534147868b005e1d7200bc1e9003601fc0bd82f520fa1b24366827122e61c8405580a3002e11540ce821301a5005e00d8083154200da004c02d005200748a6800700460024083801b001a010c293803d002d010e009801d000e42f436487710e06476407188ec80830c14007803990b2063c068402d804600a408380ef0072002c030802d002500e6037801d229a14f400d8041001a44bc9508048805b0074003859300de453400d868b051e0104890800c80530024014819d00d900a60048029033a01f2014c00903d2006c014867d229a00b40258082805b00e42f2811680530c1442c4009820e006c03580530cfa0024003801d03d21b2438185e5014e004c104807a801300d4029806b020e006c0e380130b2600240078043008a00a2004c023020e004c016808b00d6082401a81c700a6187c00d854500120106293800c8013004c6ff8009079e499a016c06b006a071c029801b041208bc3a6874b1f7e16b4014c073014d008e00d8023005a003c07c8041000e4534023805501aa00a403540558082453401680f9001e008c00d86cb0ee2063c4bd80c6808f039c0378053008e0052020c02d003a04aa016c0b30046001c01e914d000e006c01682a502f61a2c083802300821b2c35c87710e62015404f80dd06a602c202ac06b262a004a016c02d01664532016c107004602cc003803d008200b201ec06f007a014a020c02303d214cc00e80dd01aa001c01ec087002500b600d86cd0e421b2c3b8807f005a0374030806b00160674036801d0dba4a840038973245a0122016c01b004625ec06a81190053071c1a980088047006c01a8017007a015433e82fb012e14cc39886cd0e42008c03f8029005a002c0ce807d003a1b74950800712e648b402040298b62004a011c0170cfa006c01a803d05f6015429986cb106a01dc09380d1025248d40cb812d03260624139801d000e0d4c2048407083a00a401186e70dda08a40058125005a121c93288cf0ab902562f580ae809f185c027401b8036001c308801280cb1d6c289800c8037007405985f1001600042f2800d014e006c03280e900ba247c042406582f6025404f8771016e1efc03280831456006205bc27701250256037806d1b12031a039c5eb020500be2c98012801301cc00940058012) (q (ReplayFast.packedGroup 6 0x14003800d13822a5c02a906f0d0e00946de4005800e37b40089051008602fc034801b008e0144007803c8003004c0168ded002200040028b6d05ca002401e8036801300b46f68011000200145b682e50c3e0124006818f139d0016002801d005a37b4008861f00124144172804900164a02006c02d007100260038ded0022005c004802b0061002630f80110206002403480bf001a3a740c792bb0066003e015828c8013164400b80250d0e00b46f6801105ca1b4c0248835106e203c3ee875302c2443c2d54005805a37b4008804b05ca001c30f8049003e005401180250009000600880010012001c010800f0032013401f85910d1e009447191631d850086008804b0d0e00943698017106a00d401d80290fba019c7784009800237b40088007008e0024828804300d202fc00dc02b1cf100260038047005a37b4004801b020639a401590170172008200dc017008e00b46f68011171201a405d8e688013001c008804d0056006a000c01116da00240178a83156a001c33e80010d160bd429980a515bd00260088b6d005a37b4013800700d2002402380531cd1009e0088b6d005a37b40038047004e01a473440278176013a00ac015004d008600a8020808700540214041802a0102014c0150051007e00a801e801f0054007401b802a006a011c0150045015600a8de080a700542974051802a2a4a027c01518d5013600a8d52809700542fe4033806646c2024c03320f1011e00a8372808b0054029403f802a2aba01dc015170900de00a8044806b00545ca402f802a2b0200cc01514f9005e01281e3060e447c65488370cba4d3a006c8eb1ec20362002c59108b500060128013000a187c310800115be01d4004c015195900060028013004a000c30f86bd001200741878ded002e00041b9803b16da14bc80b800d1cd100160098047004a0064017803f000600741878ded000a2db41728cff008a040c01a9067003500be01280130006005e00e830f1bda00145b68017006a014c0ce8036802f005c54b401980322b7c6098b5524660c1c2a4802f19ce03fc0268005000632b418780399bda00d2017cadf007e000c7d98009061e01d40a880011959006600a802f15be304c6568307007200fc001830f1bda006201ccc13033a339a017c049005e0c3c5b68003002a37b4015819d00722a5a024c015006600fc001830f1bda2db4172906919fe14bc0228019003500be606802f002b001400a402f8cf607a4024802f1b3901263088cec808f0094009830f15062db40158003003a37b40028019172d0096001862b004a004402380691509011e008802b004a000c0238ded003a0c3c82880051cde02fc53e4047800637b400180110056009431585bd08520074187800517320c1400c403196d600741878005060a00645ca40258c560094001802b000e00746f682a5061e2a640028053054a16f40f18047008601a405f8e790062391a023c00500730064029403580d202fc0158e6e806336dc0fa402580060a3c01a8591000e009405b801d000a385c1838ded054a0c3c17d86870062045415a80651af100d63158025016e001c5704031860e00ac08e402585ea001c012401980d20062012c6290c6e18d431580250d0e00c4049827116ae00cc46040318056000c18382a5003a0c3c6f68005000e2afc44e828f017e00d4737812f0569009601583070c6a18dc343867b0b2200c401c80030092015c08a8047006a009402585490ee248841548101115e0072024c591060e1a1c0248035051e0ad2025c3070fde1c3439a8839064203146b0404980b2016c1584039806219ec2c8828f0d0e48843ad90ba8063164401c802b060e18d431b868708a2197c02481e32176210c3af874f0a9205b4386877304420c841bf805b065a123c01884b72296039400e40498cbe0c1c3438049056a1d7c01a870d00b20422024c00308a200e40158057022a011c2a484bb003900960128320808f40e4012c169004900d6379874f107a1dcc36a80c50641002601a8008807f00fc004403980720022006c0b9001901160798a3c8043008402280691ced00d601a8098808b004418780432042030473640438bfa040c965404180a6040c05d8bde8003094c000403f84fe000201ed269000100ee27a800080731a9c00040358d260002019c6d9000100be1508008805300042f78b950c222e62013c0f31475008e07989c6803f03cc4f8400d803e008c0ce805300c60032011c02f00120a8401680110046009c01480ca804f000400482a11ede00440138dec805f0044019402d80220c3a014c0291cd900ae00086af0011009e8e9809b1fb202f40fc80271f4100a60008f6f03fe07ec7ec8fa10bda3d9a013c5ed03ed008e008830f20a204d405a8e6c803f000c000801100120c3c6f6801f1c3639b403486af0041007e000801d1bda004418784f5004201a400f8e6d017e17f2010cded00220c3c8288e6d026a408200fc00100121abc745401d8132002200dc30f017e0dcc8289016803302fc73740158012000c04c401180760002007c0010bde2afa005c00109ea146a004c001007600042fa80010bd20c3c0048ded1cba002c004830f1bda39740088fed002a001400781f71fe202e47f984a90f22007a008c30f001237b40088e5c802f067456c4015a54e002e0058fea8023) (ReplayFast.packedGroup 1 0x18001005a37b4022800505ca001c05f8009007a011c020802b202d002602280bf0026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35236 : (runProg 6 (evenMask 217) (s35236,get4 s35236 0) p35236).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4157 := (m.poolC true [19, 44] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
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
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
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
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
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
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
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
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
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
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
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
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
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
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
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
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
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
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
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
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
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
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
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
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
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
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h16 h28 h29 h63 h64 h74 h76 h80 h84 h90 h93 h94 h96 h104 h109 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s35236 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3825,(R (R Z7749 u28 28) u104 104),(R u1 Z3 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z4980 u96 96),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1937,(R (R Z5625 u96 96) u109 109),Z1937,Z1937⟩,⟨Z2735,Z6708,Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4123 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1205 u56 56),(R Z5095 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u74 Z2177 74),(R Z5734 u117 117),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u57 Z3020 57),Z6865,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4439 u96 96) u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1553,(R Z5240 u96 96),Z1553,Z1553⟩,⟨(R Z2290 u76 76),Z5918,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3375,Z7224,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z748 71),Z4614,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1768,(R Z5450 u117 117),Z1768,Z1768⟩,⟨Z2486,Z6368,Z2486,Z2486⟩,⟨Z3644,Z7563,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3868,(R Z7787 u104 104),(R u65 Z27 65)⟩,⟨Z1082,(R Z4998 u117 117),Z1082,Z1082⟩,⟨(R u7 Z1986 7),Z5654,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6757,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨Z292,(R Z4170 u84 84),Z292,Z292⟩,⟨(R u90 (R u74 Z1328 74) 90),(R Z5129 u84 84),(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨Z2220,(R (R Z5764 u109 109) u117 117),Z2220,Z2220⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6913,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z535,Z4474,Z535,Z535⟩,⟨(R (R Z1628 u28 28) u64 64),Z5261,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R Z2321 u61 61),(R Z6009 u104 104),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3456,Z7271,Z3456,Z3456⟩⟩,⟨⟨(R u16 Z782 16),Z4666,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1818,Z5475,Z1818,Z1818⟩,⟨(R Z2556 u117 117),Z6448,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3691,(R Z7600 u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3939,(R Z7826 u104 104),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z1126 u94 94),Z5019,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2041,Z5674,Z2041,Z2041⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6810,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u71 Z324 71),Z4212,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1374,(R Z5152 u84 84),Z1374,Z1374⟩,⟨Z2241,Z5796,Z2241,Z2241⟩,⟨(R u126 Z3201 126),Z6976,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u29 Z615 29),(R Z4500 u117 117),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R u65 Z1701 65),(R Z5281 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2391 126),Z6100,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3519,(R Z7353 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z859,(R (R Z4908 u84 84) u96 96),Z859,Z859⟩,⟨(R u116 Z1852 116),(R Z5499 u117 117),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2631,Z6520,Z2631,Z2631⟩,⟨Z3737,(R Z7651 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4087,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1163 71),Z5045,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2119 121),(R Z5703 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6841 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),Z4330,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u29 Z1450 29),(R (R Z5179 u84 84) u117 117),(R u29 Z1450 29),(R u29 Z1450 29)⟩,⟨(R u12 Z2257 12),(R (R Z5828 u109 109) u117 117),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3318,Z7001,Z3318,Z3318⟩⟩,⟨⟨(R u74 Z696 74),(R Z4559 u109 109),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1744,(R Z5432 u96 96),Z1744,Z1744⟩,⟨Z2434,Z6244,Z2434,Z2434⟩,⟨Z3579,Z7515,Z3579,Z3579⟩⟩,⟨⟨Z924,(R Z4929 u109 109),Z924,Z924⟩,⟨(R (R Z1918 u109 109) u117 117),(R Z5603 u96 96),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨Z2659,Z6600,Z2659,Z2659⟩,⟨Z3780,Z7708,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3837,(R Z7756 u28 28),(R u1 Z14 1)⟩,⟨(R u29 Z1032 29),(R Z4984 u96 96),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z1950,(R (R Z5630 u96 96) u109 109),Z1950,Z1950⟩,⟨(R Z2743 u61 61),Z6719,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4141 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u120 Z1224 120),(R (R Z5115 u84 84) u96 96),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2194,Z5741,Z2194,Z2194⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6871,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R Z4447 u96 96),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5245 u96 96),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R Z2294 u76 76),Z5964,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3384,(R Z7250 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u16 Z761 16),(R Z4624 u109 109),(R u16 Z761 16),(R u16 Z761 16)⟩,⟨Z1788,Z5458,Z1788,Z1788⟩,⟨(R (R Z2504 u80 80) u104 104),Z6392,(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3653,Z7581,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3876,(R Z7798 u104 104),(R u65 Z31 65)⟩,⟨Z1089,(R Z5004 u109 109),Z1089,Z1089⟩,⟨(R u7 Z1993 7),Z5658,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2825,(R Z6769 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z296,(R (R Z4175 u84 84) u117 117),Z296,Z296⟩,⟨Z1355,(R Z5133 u84 84),Z1355,Z1355⟩,⟨Z2224,(R Z5770 u117 117),Z2224,Z2224⟩,⟨(R u116 Z3114 116),Z6926,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R Z543 u76 76),Z4478,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u1 Z1668 1),Z5266,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u62 Z2356 62),Z6028,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3488,(R Z7283 u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u1 Z821 1),(R Z4679 u117 117),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1823,(R Z5481 u109 109),Z1823,Z1823⟩,⟨(R Z2582 u52 52),Z6464,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3707,Z7608,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4053,Z7837,(R u65 Z67 65)⟩,⟨(R u7 Z1132 7),(R Z5025 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2053 u56 56),(R Z5680 u109 109),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u120 (R u116 Z2922 116) 120),Z6815,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u71 Z328 71),Z4230,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1379,(R (R Z5161 u84 84) u117 117),Z1379,Z1379⟩,⟨Z2245,Z5802,Z2245,Z2245⟩,⟨(R u63 Z3228 63),Z6983,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z4516,(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1712,(R Z5287 u109 109),Z1712,Z1712⟩,⟨Z2401,Z6188,Z2401,Z2401⟩,⟨Z3527,Z7367,Z3527,Z3527⟩⟩,⟨⟨Z880,(R (R Z4913 u84 84) u109 109),Z880,Z880⟩,⟨(R u116 Z1860 116),(R Z5589 u96 96),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z2635 u52 52),(R Z6544 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3742,Z7684,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4095,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u71 Z1171 71),(R Z5058 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2136,Z5711,Z2136,Z2136⟩,⟨(R u121 Z2957 121),Z6848,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4346,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u29 Z1461 29),(R Z5209 u96 96),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u12 Z2261 12),(R Z5839 u117 117),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3326,Z7005,Z3326,Z3326⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z4570,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1752,(R Z5436 u96 96),Z1752,Z1752⟩,⟨(R (R Z2451 u109 109) u127 127),Z6260,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3595,(R Z7527 u28 28),Z3595,Z3595⟩⟩,⟨⟨Z942,Z4935,Z942,Z942⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R Z5609 u96 96) u109 109),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6636 u104 104),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3786,Z7729,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3858,(R Z7767 u28 28),(R u65 Z19 65)⟩,⟨Z1050,(R Z4989 u96 96),Z1050,Z1050⟩,⟨(R Z1972 u104 104),(R Z5636 u96 96),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u62 Z2777 62),Z6725,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z269,(R Z4147 u84 84),Z269,Z269⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R (R Z5119 u84 84) u96 96) u109 109),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2204,Z5754,Z2204,Z2204⟩,⟨(R u57 Z3034 57),Z6878,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R (R Z4455 u96 96) u117 117),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),Z5251,(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨Z2306,Z5984,Z2306,Z2306⟩,⟨Z3390,Z7257,Z3390,Z3390⟩⟩,⟨⟨(R u16 (R u12 Z771 12) 16),(R (R Z4635 u109 109) u117 117),(R u16 (R u12 Z771 12) 16),(R u16 (R u12 Z771 12) 16)⟩,⟨Z1799,(R Z5465 u109 109),Z1799,Z1799⟩,⟨(R u57 Z2509 57),(R Z6412 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3663,(R Z7590 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z35,Z3880,(R Z7808 u104 104),Z35⟩,⟨Z1102,(R Z5008 u117 117),Z1102,Z1102⟩,⟨(R u71 Z2016 71),(R Z5664 u109 109),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u63 Z2839 63),Z6795,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4183 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1362 u28 28),(R (R Z5140 u84 84) u109 109),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2232,Z5777,Z2232,Z2232⟩,⟨(R Z3120 u122 122),Z6955,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u16 (R u12 Z553 12) 16),Z4485,(R u16 (R u12 Z553 12) 16),(R u16 (R u12 Z553 12) 16)⟩,⟨(R u1 Z1677 1),Z5271,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u62 Z2364 62),Z6052,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3501,(R Z7322 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z843 65),Z4702,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1831,(R Z5486 u109 109),Z1831,Z1831⟩,⟨(R u116 Z2587 116),Z6480,(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3713,Z7627,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4074,Z7850,(R u65 Z71 65)⟩,⟨(R u7 Z1141 7),(R Z5031 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2083,Z5687,Z2083,Z2083⟩,⟨(R u57 Z2936 57),Z6828,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4246,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1389,(R (R Z5167 u84 84) u109 109),Z1389,Z1389⟩,⟨(R u12 Z2249 12),(R Z5812 u117 117),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6988,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 Z654 16),Z4531,(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1726,(R Z5294 u117 117),Z1726,Z1726⟩,⟨(R u63 Z2409 63),Z6204,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3534,Z7494,Z3534,Z3534⟩⟩,⟨⟨Z897,(R (R Z4917 u84 84) u117 117),Z897,Z897⟩,⟨Z1876,(R Z5593 u96 96),Z1876,Z1876⟩,⟨(R u116 Z2642 116),(R Z6560 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3756,(R Z7693 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4102,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1182,(R (R Z5065 u84 84) u109 109),Z1182,Z1182⟩,⟨(R Z2159 u10 10),(R Z5721 u117 117),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u121 Z2961 121),Z6853,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z387,(R Z4423 u96 96),Z387,Z387⟩,⟨(R (R u29 Z1471 29) u61 61),Z5216,(R (R u29 Z1471 29) u61 61),(R (R u29 Z1471 29) u61 61)⟩,⟨Z2271,(R Z5848 u117 117),Z2271,Z2271⟩,⟨Z3337,Z7179,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z719 7),Z4583,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1758,(R Z5441 u96 96),Z1758,Z1758⟩,⟨Z2455,(R Z6276 u104 104),Z2455,Z2455⟩,⟨Z3615,Z7535,Z3615,Z3615⟩⟩,⟨⟨(R Z964 u84 84),Z4956,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1926,(R (R Z5613 u96 96) u117 117),Z1926,Z1926⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6656 u104 104),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3801,(R (R Z7736 u28 28) u104 104),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3862,Z7775,(R u65 Z23 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4994 u109 109),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z1976 u104 104),(R (R Z5643 u96 96) u117 117),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u62 Z2790 62),Z6753,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z287,(R (R Z4157 u84 84) u109 109),Z287,Z287⟩,⟨(R u121 Z1277 121),(R (R (R Z5123 u84 84) u96 96) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2212,Z5759,Z2212,Z2212⟩,⟨(R u121 Z3059 121),Z6903,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u12 Z497 12),(R Z4464 u96 96),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1608,Z5256,Z1608,Z1608⟩,⟨(R Z2316 u61 61),Z6000,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3437,Z7262,Z3437,Z3437⟩⟩,⟨⟨(R u16 (R u12 Z775 12) 16),Z4654,(R u16 (R u12 Z775 12) 16),(R u16 (R u12 Z775 12) 16)⟩,⟨Z1814,(R Z5469 u117 117),Z1814,Z1814⟩,⟨(R u121 Z2541 121),Z6428,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3675,(R Z7594 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3884,Z7820,(R u1 Z41 1)⟩,⟨Z1112,Z5014,Z1112,Z1112⟩,⟨(R u71 Z2022 71),(R Z5668 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2848 u56 56),(R Z6801 u104 104),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z319 71),Z4206,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1366 u28 28),(R Z5146 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2237,(R Z5790 u109 109),Z2237,Z2237⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z6965,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z599,Z4490,Z599,Z599⟩,⟨(R u65 Z1694 65),(R Z5277 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2370,Z6076,Z2370,Z2370⟩,⟨Z3508,(R Z7338 u104 104),Z3508,Z3508⟩⟩,⟨⟨(R u65 Z851 65),(R Z4714 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1844 u52 52),Z5492,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 Z2602 116),Z6504,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3719,Z7639,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4079,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1148 7),Z5037,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2095 57),Z5693,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2941 57),(R Z6834 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z4319 u96 96),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1393,(R Z5173 u84 84),Z1393,Z1393⟩,⟨Z2253,(R Z5821 u109 109),Z2253,Z2253⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6995 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R Z677 u10 10),Z4545,(R Z677 u10 10),(R Z677 u10 10)⟩,⟨Z1736,Z5301,Z1736,Z1736⟩,⟨(R u63 Z2417 63),Z6220,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3572,Z7508,Z3572,Z3572⟩⟩,⟨⟨Z909,Z4925,Z909,Z909⟩,⟨Z1894,(R Z5599 u96 96),Z1894,Z1894⟩,⟨(R u116 Z2647 116),Z6580,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3763,(R Z7700 u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z194,Z4115,Z194,Z194⟩,⟨Z1194,(R (R Z5089 u84 84) u96 96),Z1194,Z1194⟩,⟨(R u74 Z2166 74),(R Z5727 u109 109),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6859,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4431 u96 96),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5236 u96 96),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2279,Z5874,Z2279,Z2279⟩,⟨Z3353,Z7211,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z725 7),Z4602,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1762,(R Z5446 u109 109),Z1762,Z1762⟩,⟨(R u16 Z2463 16),Z6352,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3632,(R Z7547 u104 104),Z3632,Z3632⟩⟩,⟨⟨Z971,Z4960,Z971,Z971⟩,⟨Z1930,(R Z5619 u96 96),Z1930,Z1930⟩,⟨Z2722,(R Z6680 u104 104),Z2722,Z2722⟩,⟨Z3808,(R Z7742 u28 28),Z3808,Z3808⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3830,(R Z7750 u28 28),(R u1 Z6 1)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z4981 u96 96),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1945,(R (R Z5626 u96 96) u109 109),Z1945,Z1945⟩,⟨Z2738,Z6714,Z2738,Z2738⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4124 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1206 u56 56),(R Z5097 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u74 Z2180 74),Z5736,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u57 Z3021 57),Z6866,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4442 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u29 Z1554 29),(R Z5241 u96 96),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2291 u76 76),Z5942,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3378,Z7227,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z749 71),Z4615,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1773,Z5452,Z1773,Z1773⟩,⟨(R Z2501 u104 104),Z6376,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3645,(R Z7568 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3873,(R Z7788 u104 104),(R u65 Z28 65)⟩,⟨Z1083,Z5000,Z1083,Z1083⟩,⟨(R u7 Z1987 7),(R Z5655 u109 109),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2815 126),(R Z6759 u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z293,(R Z4171 u84 84),Z293,Z293⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5130 u84 84) u109 109),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2221,(R Z5766 u109 109),Z2221,Z2221⟩,⟨(R (R Z3094 u28 28) u64 64),Z6920,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z538,Z4475,Z538,Z538⟩,⟨Z1659,Z5262,Z1659,Z1659⟩,⟨Z2348,(R Z6012 u104 104),Z2348,Z2348⟩,⟨Z3458,(R Z7273 u104 104),Z3458,Z3458⟩⟩,⟨⟨Z811,Z4667,Z811,Z811⟩,⟨Z1819,Z5476,Z1819,Z1819⟩,⟨Z2560,Z6452,Z2560,Z2560⟩,⟨Z3692,Z7601,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3947,Z7827,(R u65 Z64 65)⟩,⟨(R Z1127 u94 94),(R Z5021 u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2048,Z5675,Z2048,Z2048⟩,⟨(R u120 (R u116 Z2909 116) 120),Z6811,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u71 Z325 71),Z4214,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1375,(R (R Z5153 u84 84) u117 117),Z1375,Z1375⟩,⟨Z2242,Z5797,Z2242,Z2242⟩,⟨(R u126 Z3202 126),Z6978,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u29 Z618 29),Z4506,(R u29 Z618 29),(R u29 Z618 29)⟩,⟨(R u65 Z1703 65),Z5283,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2393 126),Z6172,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3521,(R Z7356 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z864,(R Z4909 u84 84),Z864,Z864⟩,⟨(R u116 Z1854 116),(R Z5504 u117 117),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2632,Z6524,Z2632,Z2632⟩,⟨Z3738,Z7656,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4091 u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5047 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2123 121),Z5708,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2954 121),(R (R Z6843 u28 28) u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4334,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u29 Z1455 29),(R Z5181 u84 84),(R u29 Z1455 29),(R u29 Z1455 29)⟩,⟨(R u12 Z2258 12),(R Z5830 u109 109),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3319,Z7002,Z3319,Z3319⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4560 u109 109),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1746,(R Z5433 u96 96),Z1746,Z1746⟩,⟨(R (R Z2448 u109 109) u127 127),Z6248,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3589,Z7518,Z3589,Z3589⟩⟩,⟨⟨Z926,Z4930,Z926,Z926⟩,⟨(R Z1919 u109 109),(R (R Z5604 u96 96) u117 117),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2665,Z6616,Z2665,Z2665⟩,⟨Z3782,(R Z7713 u104 104),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3839,(R (R Z7759 u28 28) u104 104),(R u1 Z16 1)⟩,⟨(R u29 Z1038 29),(R Z4985 u96 96),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨Z1957,(R Z5632 u96 96),Z1957,Z1957⟩,⟨(R Z2744 u61 61),Z6720,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z247,(R Z4142 u84 84),Z247,Z247⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5116 u84 84) u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2196,Z5745,Z2196,Z2196⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6874 u104 104),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R Z4450 u96 96),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5247,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2297,Z5968,Z2297,Z2297⟩,⟨Z3385,(R (R Z7252 u28 28) u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u16 (R u12 Z764 12) 16),(R Z4627 u109 109),(R u16 (R u12 Z764 12) 16),(R u16 (R u12 Z764 12) 16)⟩,⟨Z1790,Z5459,Z1790,Z1790⟩,⟨(R (R Z2505 u80 80) u104 104),Z6400,(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨Z3656,Z7584,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3877,Z7799,(R u65 Z32 65)⟩,⟨Z1098,Z5005,Z1098,Z1098⟩,⟨(R u7 Z1995 7),(R Z5659 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 Z2836 63),Z6775,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z297,(R (R Z4176 u84 84) u117 117),Z297,Z297⟩,⟨Z1358,(R (R Z5134 u84 84) u117 117),Z1358,Z1358⟩,⟨Z2225,Z5772,Z2225,Z2225⟩,⟨(R u116 Z3115 116),Z6929,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R Z544 u76 76),Z4480,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u1 Z1672 1),Z5268,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2358 62),Z6036,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3489,(R Z7284 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u1 Z823 1),Z4686,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1825,(R Z5482 u109 109),Z1825,Z1825⟩,⟨(R Z2584 u52 52),Z6468,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3708,(R Z7613 u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4055,Z7839,(R u65 Z68 65)⟩,⟨(R u7 Z1135 7),Z5027,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2054 u56 56),(R Z5681 u109 109),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u120 (R Z2928 u104 104) 120),Z6818,(R u120 (R Z2928 u104 104) 120),(R u120 (R Z2928 u104 104) 120)⟩⟩,⟨⟨(R u71 Z329 71),Z4234,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1384,(R Z5163 u84 84),Z1384,Z1384⟩,⟨(R u12 Z2246 12),Z5805,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u63 Z3229 63),Z6984,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4523 u109 109),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1718,(R (R Z5288 u109 109) u117 117),Z1718,Z1718⟩,⟨Z2402,Z6192,Z2402,Z2402⟩,⟨Z3528,Z7392,Z3528,Z3528⟩⟩,⟨⟨(R Z885 u26 26),(R Z4914 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u116 Z1864 116),(R (R Z5590 u96 96) u109 109),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R Z2637 u52 52),(R Z6548 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3743,(R Z7688 u28 28),Z3743,Z3743⟩⟩⟩,⟨⟨⟨Z164,Z4096,Z164,Z164⟩,⟨(R u71 Z1172 71),(R (R Z5060 u84 84) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2141,Z5712,Z2141,Z2141⟩,⟨(R u121 Z2958 121),Z6849,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4350,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u29 Z1464 29),Z5210,(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨(R u12 Z2262 12),Z5841,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3327,Z7016,Z3327,Z3327⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z4571,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1753,(R Z5437 u96 96),Z1753,Z1753⟩,⟨(R Z2452 u127 127),Z6264,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3596,Z7531,Z3596,Z3596⟩⟩,⟨⟨Z943,(R Z4953 u96 96),Z943,Z943⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5610 u96 96),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6640,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3787,(R Z7733 u28 28),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3859,Z7769,(R u65 Z20 65)⟩,⟨(R Z1072 u117 117),Z4991,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1973 u104 104),(R Z5638 u96 96),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u62 Z2780 62),(R Z6726 u104 104),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z270,(R Z4150 u84 84),Z270,Z270⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5120 u84 84) u96 96),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2206,Z5755,Z2206,Z2206⟩,⟨(R u121 Z3047 121),Z6880,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R (R Z4456 u96 96) u117 117),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),Z5252,(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨Z2308,Z5988,Z2308,Z2308⟩,⟨Z3424,Z7258,Z3424,Z3424⟩⟩,⟨⟨(R u16 Z772 16),(R Z4643 u109 109),(R u16 Z772 16),(R u16 Z772 16)⟩,⟨Z1805,Z5466,Z1805,Z1805⟩,⟨(R u57 Z2512 57),Z6416,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3665,(R Z7591 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3881,(R Z7809 u104 104),(R u1 Z36 1)⟩,⟨Z1103,Z5010,Z1103,Z1103⟩,⟨(R u71 Z2018 71),Z5665,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 Z2840 63),(R Z6796 u28 28),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4184 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1363 u28 28),(R Z5142 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2233,Z5781,Z2233,Z2233⟩,⟨(R u62 Z3191 62),Z6959,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u12 Z555 12),Z4486,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u1 Z1678 1),Z5272,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u62 Z2365 62),Z6056,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3503,(R Z7333 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z845 65),Z4703,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1833,Z5488,Z1833,Z1833⟩,⟨(R u116 Z2589 116),Z6484,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3715,Z7629,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z88,Z4076,Z88,Z88⟩,⟨(R u7 Z1143 7),(R (R Z5032 u109 109) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2086 57),Z5688,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2937 57),(R Z6829 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4247,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1390,(R (R (R Z5168 u84 84) u109 109) u117 117),Z1390,Z1390⟩,⟨Z2250,(R Z5817 u109 109),Z2250,Z2250⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6992 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 Z655 16),Z4535,(R u16 Z655 16),(R u16 Z655 16)⟩,⟨Z1729,Z5296,Z1729,Z1729⟩,⟨(R u63 Z2411 63),Z6208,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3545,Z7497,Z3545,Z3545⟩⟩,⟨⟨(R u90 Z899 90),(R Z4919 u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1879,(R (R Z5594 u96 96) u117 117),Z1879,Z1879⟩,⟨(R u116 Z2643 116),(R Z6568 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3759,(R Z7696 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4103,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1184,(R Z5067 u84 84),Z1184,Z1184⟩,⟨(R Z2160 u10 10),Z5723,(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨(R u121 Z2962 121),Z6856,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4424 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R u29 Z1472 29) u61 61),(R Z5218 u117 117),(R (R u29 Z1472 29) u61 61),(R (R u29 Z1472 29) u61 61)⟩,⟨Z2273,Z5855,Z2273,Z2273⟩,⟨Z3339,Z7185,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z720 7),(R Z4590 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1759,Z5443,Z1759,Z1759⟩,⟨(R u16 Z2458 16),Z6280,(R u16 Z2458 16),(R u16 Z2458 16)⟩,⟨Z3616,Z7539,Z3616,Z3616⟩⟩,⟨⟨(R Z966 u84 84),Z4957,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1927,(R Z5615 u96 96),Z1927,Z1927⟩,⟨(R u116 Z2706 116),Z6664,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3803,(R Z7737 u28 28),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3863,(R Z7777 u104 104),(R u65 Z24 65)⟩,⟨Z1076,Z4995,Z1076,Z1076⟩,⟨Z1977,(R Z5645 u96 96),Z1977,Z1977⟩,⟨(R u62 Z2792 62),(R Z6754 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z288,(R Z4162 u84 84),Z288,Z288⟩,⟨(R u90 Z1316 90),(R (R Z5125 u84 84) u96 96),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2216,(R Z5761 u109 109),Z2216,Z2216⟩,⟨(R u121 Z3060 121),Z6905,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u12 Z499 12),Z4470,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u16 Z1609 16),Z5258,(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨(R Z2318 u61 61),Z6004,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3441,Z7265,Z3441,Z3441⟩⟩,⟨⟨(R u16 (R u12 Z776 12) 16),Z4655,(R u16 (R u12 Z776 12) 16),(R u16 (R u12 Z776 12) 16)⟩,⟨Z1815,Z5471,Z1815,Z1815⟩,⟨(R u121 Z2542 121),(R Z6432 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3677,(R Z7596 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3885,Z7822,(R u1 Z42 1)⟩,⟨Z1114,Z5015,Z1114,Z1114⟩,⟨(R u71 Z2023 71),Z5670,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u120 Z2857 120),Z6802,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z320 71),Z4207,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1370,(R (R Z5149 u84 84) u109 109),Z1370,Z1370⟩,⟨Z2238,(R Z5791 u109 109),Z2238,Z2238⟩,⟨(R u126 Z3195 126),(R Z6972 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u29 Z605 29),Z4491,(R u29 Z605 29),(R u29 Z605 29)⟩,⟨(R u65 Z1695 65),Z5278,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2386 126),Z6080,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3509,Z7340,Z3509,Z3509⟩⟩,⟨⟨(R u65 Z853 65),(R Z4716 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1846,Z5494,Z1846,Z1846⟩,⟨(R Z2611 u122 122),Z6508,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3722,(R Z7643 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4080,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5038 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2105,(R Z5694 u117 117),Z2105,Z2105⟩,⟨(R u57 Z2945 57),Z6835,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4320 u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u90 Z1424 90),(R (R Z5174 u84 84) u117 117),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2254,(R Z5823 u109 109),Z2254,Z2254⟩,⟨(R u126 Z3302 126),(R (R Z6996 u28 28) u104 104),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u74 Z683 74),Z4546,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1739,Z5305,Z1739,Z1739⟩,⟨(R u63 Z2420 63),Z6224,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3574,Z7511,Z3574,Z3574⟩⟩,⟨⟨(R u90 Z910 90),Z4926,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1895,(R (R Z5600 u96 96) u109 109),Z1895,Z1895⟩,⟨(R u116 Z2649 116),(R Z6584 u104 104),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3775,Z7701,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4116,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1196,(R Z5090 u84 84),Z1196,Z1196⟩,⟨(R u74 Z2169 74),(R (R Z5728 u109 109) u117 117),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6860,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z4434 u96 96),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u62 Z1515 62),(R Z5237 u96 96),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2280,Z5886,Z2280,Z2280⟩,⟨Z3359,(R Z7217 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z742 71),Z4603,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1763,Z5447,Z1763,Z1763⟩,⟨(R u16 Z2472 16),Z6356,(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3633,Z7548,Z3633,Z3633⟩⟩,⟨⟨Z973,(R Z4962 u117 117),Z973,Z973⟩,⟨Z1931,(R Z5620 u96 96),Z1931,Z1931⟩,⟨Z2723,(R Z6688 u104 104),Z2723,Z2723⟩,⟨Z3809,(R (R Z7743 u28 28) u104 104),Z3809,Z3809⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3833,(R (R Z7754 u28 28) u104 104),(R u1 Z7 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z4982 u96 96),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1948,(R (R Z5627 u96 96) u109 109),Z1948,Z1948⟩,⟨(R Z2740 u61 61),Z6715,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4138 u84 84) u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1207 u56 56),(R (R Z5098 u84 84) u117 117),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2183 u122 122),Z5738,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z3022 57),Z6868,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4443 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5242 u96 96),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R Z2292 u76 76),Z5950,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3380,Z7244,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z751 71),(R Z4622 u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1779,Z5454,Z1779,Z1779⟩,⟨(R (R Z2502 u80 80) u104 104),Z6380,(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨Z3649,Z7577,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3874,Z7791,(R u65 Z29 65)⟩,⟨Z1087,Z5002,Z1087,Z1087⟩,⟨(R u7 Z1990 7),Z5656,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2816 126),Z6760,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z294,(R (R Z4173 u84 84) u117 117),Z294,Z294⟩,⟨Z1341,(R Z5131 u84 84),Z1341,Z1341⟩,⟨Z2222,Z5768,Z2222,Z2222⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6922 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z540 u76 76),Z4476,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u1 Z1663 1),Z5263,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2351 62),Z6016,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3469,Z7274,Z3469,Z3469⟩⟩,⟨⟨(R u1 Z814 1),Z4674,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1820,(R Z5477 u117 117),Z1820,Z1820⟩,⟨Z2579,(R Z6456 u28 28),Z2579,Z2579⟩,⟨Z3696,Z7605,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3955,Z7829,(R u65 Z65 65)⟩,⟨(R Z1128 u94 94),Z5022,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2051 u56 56),(R Z5676 u117 117),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6813 u104 104),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4221 u109 109),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1376,(R Z5155 u84 84),Z1376,Z1376⟩,⟨Z2243,(R Z5798 u117 117),Z2243,Z2243⟩,⟨(R u126 Z3207 126),Z6979,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z621,Z4508,Z621,Z621⟩,⟨(R u65 Z1704 65),(R Z5285 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2394 126),Z6180,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3524,(R Z7358 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z868,(R Z4910 u84 84),Z868,Z868⟩,⟨(R u116 Z1858 116),(R Z5587 u96 96),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2633,Z6532,Z2633,Z2633⟩,⟨Z3739,Z7659,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z141,(R Z4092 u109 109),Z141,Z141⟩,⟨(R u71 Z1167 71),Z5049,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2125 121),(R Z5709 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2955 121),(R Z6844 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z4338 u109 109),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R u29 Z1458 29),(R Z5185 u84 84),(R u29 Z1458 29),(R u29 Z1458 29)⟩,⟨Z2259,(R (R Z5833 u109 109) u117 117),Z2259,Z2259⟩,⟨Z3320,Z7003,Z3320,Z3320⟩⟩,⟨⟨Z705,Z4562,Z705,Z705⟩,⟨Z1749,(R Z5434 u96 96),Z1749,Z1749⟩,⟨(R Z2449 u109 109),Z6252,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3591,(R Z7522 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z938,Z4931,Z938,Z938⟩,⟨(R Z1920 u117 117),(R Z5606 u96 96),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6628,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3783,(R Z7723 u104 104),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3840,(R Z7763 u28 28),(R u1 Z17 1)⟩,⟨(R u29 Z1041 29),(R Z4986 u96 96),(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨Z1960,(R Z5633 u96 96),Z1960,Z1960⟩,⟨(R Z2745 u61 61),Z6723,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z267,(R Z4143 u84 84),Z267,Z267⟩,⟨Z1235,(R (R Z5117 u84 84) u96 96),Z1235,Z1235⟩,⟨Z2198,(R Z5748 u117 117),Z2198,Z2198⟩,⟨(R u57 Z3032 57),(R Z6875 u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),(R Z4451 u96 96),(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨(R (R Z1600 u93 93) u96 96),Z5248,(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2302,Z5976,Z2302,Z2302⟩,⟨Z3386,(R Z7253 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u16 (R u12 Z769 12) 16),(R Z4631 u109 109),(R u16 (R u12 Z769 12) 16),(R u16 (R u12 Z769 12) 16)⟩,⟨Z1791,(R Z5460 u117 117),Z1791,Z1791⟩,⟨(R (R Z2506 u80 80) u104 104),Z6404,(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,⟨Z3658,(R Z7588 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3878,Z7800,(R u65 Z33 65)⟩,⟨Z1100,Z5006,Z1100,Z1100⟩,⟨(R u7 Z1996 7),Z5661,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2837,Z6776,Z2837,Z2837⟩⟩,⟨⟨Z298,(R Z4181 u84 84),Z298,Z298⟩,⟨Z1359,(R Z5136 u84 84),Z1359,Z1359⟩,⟨Z2226,Z5774,Z2226,Z2226⟩,⟨Z3116,Z6931,Z3116,Z3116⟩⟩,⟨⟨Z545,(R Z4482 u109 109),Z545,Z545⟩,⟨(R u1 Z1674 1),(R Z5269 u109 109),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u62 Z2360 62),Z6040,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3498,Z7287,Z3498,Z3498⟩⟩,⟨⟨(R u1 Z828 1),Z4687,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1827,(R Z5483 u109 109),Z1827,Z1827⟩,⟨Z2585,Z6472,Z2585,Z2585⟩,⟨Z3710,Z7614,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4070 u96 96),(R Z7843 u104 104),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u7 Z1137 7),(R Z5029 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2055 u56 56),(R (R Z5683 u109 109) u117 117),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2933 57),(R Z6819 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4235,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1386,(R (R Z5165 u84 84) u109 109),Z1386,Z1386⟩,⟨Z2247,(R Z5807 u117 117),Z2247,Z2247⟩,⟨(R u63 Z3230 63),Z6985,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4524 u109 109),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1723,(R Z5290 u109 109),Z1723,Z1723⟩,⟨(R u63 Z2404 63),(R Z6196 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3530,Z7394,Z3530,Z3530⟩⟩,⟨⟨(R Z888 u26 26),(R Z4915 u84 84),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1866 u104 104),(R Z5591 u96 96),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2638 u52 52),(R (R Z6552 u28 28) u104 104),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3752,(R Z7689 u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4098,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1174 71),(R Z5061 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2147,(R Z5713 u117 117),Z2147,Z2147⟩,⟨(R u121 Z2959 121),(R Z6851 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4362,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R u29 Z1469 29) u61 61),Z5211,(R (R u29 Z1469 29) u61 61),(R (R u29 Z1469 29) u61 61)⟩,⟨Z2269,(R Z5843 u117 117),Z2269,Z2269⟩,⟨Z3328,Z7026,Z3328,Z3328⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z4575 u117 117),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1755,(R Z5438 u96 96),Z1755,Z1755⟩,⟨(R (R Z2453 u109 109) u127 127),Z6268,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3613,Z7532,Z3613,Z3613⟩⟩,⟨⟨Z958,Z4954,Z958,Z958⟩,⟨Z1924,(R Z5611 u96 96),Z1924,Z1924⟩,⟨(R u116 Z2700 116),Z6644,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3789,(R Z7734 u28 28),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R Z7771 u104 104),(R u65 Z21 65)⟩,⟨(R (R Z1073 u93 93) u117 117),Z4992,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z1974 u104 104),(R (R Z5639 u96 96) u117 117),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u62 Z2781 62),Z6727,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z271,(R Z4151 u84 84),Z271,Z271⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5121 u84 84) u96 96),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2207,Z5756,Z2207,Z2207⟩,⟨(R u121 Z3048 121),Z6882,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z493,(R Z4462 u96 96),Z493,Z493⟩,⟨(R (R Z1604 u96 96) u127 127),Z5253,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2310,(R Z5992 u28 28),Z2310,Z2310⟩,⟨Z3425,(R Z7260 u104 104),Z3425,Z3425⟩⟩,⟨⟨(R u16 Z773 16),(R Z4644 u109 109),(R u16 Z773 16),(R u16 Z773 16)⟩,⟨Z1808,Z5467,Z1808,Z1808⟩,⟨(R u57 Z2518 57),Z6420,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3668,(R (R Z7592 u28 28) u104 104),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3882,Z7812,(R u1 Z38 1)⟩,⟨Z1105,Z5012,Z1105,Z1105⟩,⟨(R u71 Z2019 71),Z5666,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u63 Z2842 63),Z6798,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4203 u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1364 u28 28),(R Z5143 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2235,(R Z5784 u117 117),Z2235,Z2235⟩,⟨(R u62 Z3192 62),(R Z6961 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u16 (R u12 Z564 12) 16),Z4488,(R u16 (R u12 Z564 12) 16),(R u16 (R u12 Z564 12) 16)⟩,⟨(R u65 Z1689 65),(R Z5273 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2367 62),Z6057,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3505,Z7334,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z847 65),Z4704,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1836,Z5489,Z1836,Z1836⟩,⟨(R u116 Z2590 116),Z6492,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3716,(R Z7633 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4077,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5034 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2089 57),(R Z5689 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2939 57),Z6831,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z334,Z4248,Z334,Z334⟩,⟨Z1391,(R (R Z5170 u84 84) u109 109),Z1391,Z1391⟩,⟨(R u12 Z2251 12),(R Z5818 u109 109),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6993 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 Z656 16),(R Z4539 u117 117),(R u16 Z656 16),(R u16 Z656 16)⟩,⟨Z1734,Z5298,Z1734,Z1734⟩,⟨(R u63 Z2413 63),Z6212,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3547,(R Z7502 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u90 Z907 90),Z4922,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1885,(R Z5596 u96 96),Z1885,Z1885⟩,⟨(R u116 Z2645 116),Z6572,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3760,Z7697,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4113,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1187,(R (R Z5069 u84 84) u117 117),Z1187,Z1187⟩,⟨(R Z2161 u10 10),(R Z5725 u109 109),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R u121 Z2963 121),Z6857,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4426 u96 96),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5220,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2274,(R Z5858 u117 117),Z2274,Z2274⟩,⟨Z3341,Z7203,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z722 7),Z4594,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1760,Z5444,Z1760,Z1760⟩,⟨Z2459,Z6284,Z2459,Z2459⟩,⟨Z3619,(R Z7541 u104 104),Z3619,Z3619⟩⟩,⟨⟨(R Z967 u84 84),(R Z4958 u109 109),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1928,(R (R Z5617 u96 96) u109 109),Z1928,Z1928⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6672,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3805,(R Z7740 u28 28),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3864,Z7778,(R u65 Z25 65)⟩,⟨Z1077,Z4996,Z1077,Z1077⟩,⟨(R u7 Z1981 7),(R (R Z5648 u96 96) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6755,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z289,(R Z4165 u84 84),Z289,Z289⟩,⟨(R u90 (R u74 Z1317 74) 90),(R Z5127 u84 84),(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨Z2217,(R Z5762 u109 109),Z2217,Z2217⟩,⟨Z3071,Z6906,Z3071,Z3071⟩⟩,⟨⟨(R u12 Z503 12),Z4471,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u16 Z1614 16),Z5259,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R Z2319 u61 61),Z6005,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3443,(R Z7267 u104 104),Z3443,Z3443⟩⟩,⟨⟨(R u16 (R u12 Z777 12) 16),(R Z4657 u117 117),(R u16 (R u12 Z777 12) 16),(R u16 (R u12 Z777 12) 16)⟩,⟨Z1816,(R Z5473 u109 109),Z1816,Z1816⟩,⟨(R u121 Z2547 121),Z6436,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3689,Z7597,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3886,(R Z7823 u104 104),(R u1 Z45 1)⟩,⟨(R Z1123 u94 94),Z5016,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2024 u104 104),(R Z5672 u109 109),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u120 Z2858 120),(R Z6808 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z321 71),Z4208,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1372,(R Z5150 u84 84),Z1372,Z1372⟩,⟨Z2239,(R (R Z5792 u109 109) u117 117),Z2239,Z2239⟩,⟨(R u126 Z3197 126),Z6973,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z606,Z4494,Z606,Z606⟩,⟨(R u65 Z1698 65),Z5279,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2388 126),(R Z6084 u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3510,Z7342,Z3510,Z3510⟩⟩,⟨⟨(R u65 Z854 65),(R Z4904 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u116 Z1847 116),(R Z5495 u117 117),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2613,Z6512,Z2613,Z2613⟩,⟨Z3733,(R Z7648 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4082,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1158 71),Z5040,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2112 121),Z5696,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2946 57),(R Z6839 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4322,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5176 u84 84),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u12 Z2255 12),(R (R Z5824 u109 109) u117 117),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6997 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u74 Z685 74),Z4548,(R u74 Z685 74),(R u74 Z685 74)⟩,⟨Z1740,(R Z5308 u117 117),Z1740,Z1740⟩,⟨Z2423,Z6232,Z2423,Z2423⟩,⟨Z3575,(R Z7512 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R Z913 u84 84),Z4927,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1897,(R Z5601 u96 96),Z1897,Z1897⟩,⟨Z2655,Z6588,Z2655,Z2655⟩,⟨Z3776,Z7705,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4121 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1199,(R Z5092 u84 84),Z1199,Z1199⟩,⟨(R u74 Z2171 74),(R Z5730 u109 109),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6862,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4435 u96 96),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u62 Z1516 62),(R Z5238 u96 96),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2282,Z5890,Z2282,Z2282⟩,⟨Z3372,Z7218,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z745 71),Z4604,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1764,Z5448,Z1764,Z1764⟩,⟨(R Z2475 u64 64),Z6357,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3635,(R Z7557 u104 104),Z3635,Z3635⟩⟩,⟨⟨Z976,Z4964,Z976,Z976⟩,⟨Z1933,(R (R Z5621 u96 96) u117 117),Z1933,Z1933⟩,⟨Z2729,Z6692,Z2729,Z2729⟩,⟨Z3823,(R Z7744 u28 28),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3835,(R Z7755 u28 28),(R u1 Z13 1)⟩,⟨Z1023,(R (R Z4983 u96 96) u109 109),Z1023,Z1023⟩,⟨Z1949,(R (R (R Z5628 u96 96) u109 109) u117 117),Z1949,Z1949⟩,⟨(R Z2741 u61 61),Z6717,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4139 u84 84) u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u120 Z1212 120),(R Z5100 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2189,(R Z5739 u117 117),Z2189,Z2189⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6869 u104 104),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4446 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u63 Z1560 63),(R (R Z5243 u96 96) u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2293 u76 76),Z5956,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3382,(R Z7248 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z754 u80 80),(R Z4623 u109 109),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1787,Z5457,Z1787,Z1787⟩,⟨(R Z2503 u80 80),(R Z6384 u104 104),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3651,(R Z7578 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3875,Z7793,(R u65 Z30 65)⟩,⟨Z1088,Z5003,Z1088,Z1088⟩,⟨(R u7 Z1992 7),Z5657,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2818 126),Z6761,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z295,(R (R Z4174 u84 84) u117 117),Z295,Z295⟩,⟨Z1352,(R Z5132 u84 84),Z1352,Z1352⟩,⟨Z2223,Z5769,Z2223,Z2223⟩,⟨(R u116 Z3106 116),Z6923,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R Z541 u76 76),Z4477,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u1 Z1666 1),(R Z5264 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2354 62),Z6020,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3472,Z7275,Z3472,Z3472⟩⟩,⟨⟨(R u1 Z817 1),Z4675,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1822,Z5479,Z1822,Z1822⟩,⟨(R Z2581 u52 52),Z6460,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3706,(R Z7607 u104 104),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4051 u84 84),(R Z7834 u104 104),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1129,Z5024,Z1129,Z1129⟩,⟨Z2052,Z5678,Z2052,Z2052⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6814,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4224 u109 109),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1377,(R Z5160 u84 84),Z1377,Z1377⟩,⟨Z2244,Z5800,Z2244,Z2244⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6981,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R Z646 u93 93),Z4514,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1706,(R Z5286 u109 109),Z1706,Z1706⟩,⟨(R Z2396 u109 109),Z6184,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3525,Z7364,Z3525,Z3525⟩⟩,⟨⟨Z877,(R Z4911 u84 84),Z877,Z877⟩,⟨Z1859,(R Z5588 u96 96),Z1859,Z1859⟩,⟨(R Z2634 u52 52),(R Z6536 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3741,Z7682,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4094,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u71 Z1169 71),(R Z5052 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2131 u109 109),Z5710,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2956 121),(R Z6845 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z4342,(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R u29 Z1459 29),(R (R Z5188 u84 84) u117 117),(R u29 Z1459 29),(R u29 Z1459 29)⟩,⟨(R u12 Z2260 12),Z5838,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3322,(R Z7004 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z4566,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1750,(R (R Z5435 u96 96) u109 109),Z1750,Z1750⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z6256 u28 28),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3593,(R (R Z7526 u28 28) u104 104),Z3593,Z3593⟩⟩,⟨⟨Z940,(R Z4933 u117 117),Z940,Z940⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5608 u96 96),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u116 Z2695 116),Z6632,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3784,Z7727,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3854,(R Z7765 u28 28),(R u1 Z18 1)⟩,⟨Z1046,(R (R Z4987 u96 96) u117 117),Z1046,Z1046⟩,⟨(R Z1971 u104 104),(R (R Z5634 u96 96) u117 117),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2772,Z6724,Z2772,Z2772⟩⟩,⟨⟨Z268,(R Z4146 u84 84),Z268,Z268⟩,⟨(R u57 (R u29 Z1248 29) 57),(R (R Z5118 u84 84) u96 96),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2200,(R Z5753 u109 109),Z2200,Z2200⟩,⟨(R u57 Z3033 57),(R Z6877 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R (R Z4454 u96 96) u117 117),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),Z5249,(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨Z2304,Z5980,Z2304,Z2304⟩,⟨Z3388,(R Z7254 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u16 (R u12 Z770 12) 16),(R (R Z4633 u109 109) u117 117),(R u16 (R u12 Z770 12) 16),(R u16 (R u12 Z770 12) 16)⟩,⟨Z1793,Z5462,Z1793,Z1793⟩,⟨Z2507,Z6408,Z2507,Z2507⟩,⟨Z3661,(R Z7589 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3879,Z7802,(R u65 Z34 65)⟩,⟨Z1101,Z5007,Z1101,Z1101⟩,⟨(R u7 Z1997 7),Z5663,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2838,Z6794,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z304 7),(R Z4182 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1361,(R Z5138 u84 84),Z1361,Z1361⟩,⟨Z2230,(R Z5775 u117 117),Z2230,Z2230⟩,⟨(R u116 Z3117 116),Z6950,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u16 (R u12 Z551 12) 16),(R Z4484 u109 109),(R u16 (R u12 Z551 12) 16),(R u16 (R u12 Z551 12) 16)⟩,⟨(R u1 Z1675 1),Z5270,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u62 Z2362 62),Z6048,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3500,(R Z7310 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z840 65),(R Z4695 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1829,(R (R Z5484 u109 109) u117 117),Z1829,Z1829⟩,⟨(R Z2586 u52 52),(R Z6476 u104 104),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3712,(R Z7623 u104 104),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4071 u96 96),(R Z7845 u104 104),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u7 Z1139 7),(R Z5030 u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2056 u56 56),(R Z5685 u109 109),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z2935 57),Z6821,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4240 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1388,(R (R Z5166 u84 84) u109 109),Z1388,Z1388⟩,⟨Z2248,Z5809,Z2248,Z2248⟩,⟨(R u63 Z3231 63),Z6986,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z652,Z4530,Z652,Z652⟩,⟨Z1724,Z5292,Z1724,Z1724⟩,⟨(R u63 Z2407 63),Z6200,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3531,(R Z7491 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u90 Z895 90),(R Z4916 u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1871,(R Z5592 u96 96),Z1871,Z1871⟩,⟨(R u116 Z2640 116),(R Z6556 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3754,(R Z7690 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4099,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1175 71),(R Z5064 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2157,Z5715,Z2157,Z2157⟩,⟨(R u121 Z2960 121),Z6852,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4422 u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R u29 Z1470 29) u61 61),(R Z5214 u109 109),(R (R u29 Z1470 29) u61 61),(R (R u29 Z1470 29) u61 61)⟩,⟨Z2270,Z5845,Z2270,Z2270⟩,⟨Z3333,Z7031,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z716 7),Z4582,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1757,(R (R Z5439 u96 96) u117 117),Z1757,Z1757⟩,⟨Z2454,Z6272,Z2454,Z2454⟩,⟨Z3614,(R Z7534 u104 104),Z3614,Z3614⟩⟩,⟨⟨Z961,Z4955,Z961,Z961⟩,⟨Z1925,(R Z5612 u96 96),Z1925,Z1925⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6652,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3792,(R Z7735 u28 28),Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,Z7772,(R u65 Z22 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z4993,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1975,(R Z5641 u96 96),Z1975,Z1975⟩,⟨(R u62 Z2789 62),Z6750,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z273,(R Z4154 u84 84),Z273,Z273⟩,⟨(R u121 Z1276 121),(R (R Z5122 u84 84) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2210,(R Z5757 u117 117),Z2210,Z2210⟩,⟨(R u121 Z3058 121),Z6901,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u12 Z496 12),(R Z4463 u96 96),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5254 u117 117),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2313,Z5996,Z2313,Z2313⟩,⟨Z3427,Z7261,Z3427,Z3427⟩⟩,⟨⟨(R u16 Z774 16),Z4650,(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1813,Z5468,Z1813,Z1813⟩,⟨(R u121 Z2535 121),Z6424,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3671,(R Z7593 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3883,(R Z7818 u104 104),(R u1 Z39 1)⟩,⟨Z1108,(R Z5013 u109 109),Z1108,Z1108⟩,⟨(R u71 Z2021 71),Z5667,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u63 Z2843 63),Z6799,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4204 u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1365 u28 28),(R (R Z5144 u84 84) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2236,(R Z5789 u109 109),Z2236,Z2236⟩,⟨(R u62 Z3193 62),Z6962,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R (R u12 (R Z570 u10 10) 12) u28 28),Z4489,(R (R u12 (R Z570 u10 10) 12) u28 28),(R (R u12 (R Z570 u10 10) 12) u28 28)⟩,⟨(R u65 Z1692 65),Z5275,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2368 62),Z6068,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3506,Z7337,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z849 65),(R Z4713 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1842 u52 52),(R Z5490 u117 117),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u116 Z2598 116),Z6500,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3718,Z7634,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4078,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1146 7),Z5036,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2093 57),Z5691,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2940 57),Z6832,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4318 u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1392,(R Z5172 u84 84),Z1392,Z1392⟩,⟨(R u12 Z2252 12),(R (R Z5819 u109 109) u117 117),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6994 u28 28),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 Z667 16),(R Z4540 u117 117),(R u16 Z667 16),(R u16 Z667 16)⟩,⟨Z1735,(R Z5299 u117 117),Z1735,Z1735⟩,⟨(R u63 Z2415 63),(R Z6216 u104 104),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3550,Z7503,Z3550,Z3550⟩⟩,⟨⟨(R u90 Z908 90),(R Z4924 u96 96),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1893,(R Z5598 u96 96),Z1893,Z1893⟩,⟨(R u116 Z2646 116),Z6576,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3762,Z7698,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4114,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1193,(R Z5071 u84 84),Z1193,Z1193⟩,⟨(R Z2162 u10 10),(R Z5726 u109 109),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6858 u104 104),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4430 u96 96),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5235 u96 96),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2276,(R Z5864 u117 117),Z2276,Z2276⟩,⟨Z3351,Z7204,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z723 7),Z4595,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1761,Z5445,Z1761,Z1761⟩,⟨(R u16 Z2461 16),Z6292,(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3620,Z7542,Z3620,Z3620⟩⟩,⟨⟨(R Z968 u84 84),Z4959,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1929,(R Z5618 u96 96),Z1929,Z1929⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6676 u104 104),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3806,(R Z7741 u28 28),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R Z7782 u104 104),(R u65 Z26 65)⟩,⟨Z1079,Z4997,Z1079,Z1079⟩,⟨(R u7 Z1984 7),Z5653,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6756,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨Z290,(R Z4166 u84 84),Z290,Z290⟩,⟨(R u90 (R u74 Z1322 74) 90),(R Z5128 u84 84),(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨Z2219,(R Z5763 u109 109),Z2219,Z2219⟩,⟨(R (R Z3092 u52 52) u64 64),Z6908,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z519,Z4473,Z519,Z519⟩,⟨(R u16 Z1620 16),(R Z5260 u109 109),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R Z2320 u61 61),Z6008,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3451,Z7268,Z3451,Z3451⟩⟩,⟨⟨(R u16 Z778 16),(R Z4659 u117 117),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1817,Z5474,Z1817,Z1817⟩,⟨(R u121 Z2548 121),Z6440,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3690,Z7598,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3923 u96 96),(R Z7824 u104 104),(R u65 Z62 65)⟩,⟨(R Z1124 u94 94),(R Z5017 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2035,Z5673,Z2035,Z2035⟩,⟨(R (R Z2877 u117 117) u127 127),Z6809,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z322 71),Z4210,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1373,(R Z5151 u84 84),Z1373,Z1373⟩,⟨Z2240,(R Z5794 u109 109),Z2240,Z2240⟩,⟨(R u126 Z3198 126),Z6975,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u29 Z609 29),Z4495,(R u29 Z609 29),(R u29 Z609 29)⟩,⟨(R u65 Z1700 65),Z5280,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2390 126),Z6092,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3512,(R Z7343 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u65 Z856 65),(R Z4906 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1848,Z5497,Z1848,Z1848⟩,⟨Z2626,(R Z6516 u104 104),Z2626,Z2626⟩,⟨Z3735,(R Z7649 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4083,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5043 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2117 121),Z5700,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2947 57),(R Z6840 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4324,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R u29 Z1449 29),(R Z5178 u84 84),(R u29 Z1449 29),(R u29 Z1449 29)⟩,⟨Z2256,(R Z5826 u109 109),Z2256,Z2256⟩,⟨Z3317,(R Z7000 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z687,Z4554,Z687,Z687⟩,⟨Z1743,(R Z5431 u96 96),Z1743,Z1743⟩,⟨Z2432,Z6240,Z2432,Z2432⟩,⟨Z3577,Z7513,Z3577,Z3577⟩⟩,⟨⟨Z917,Z4928,Z917,Z917⟩,⟨Z1898,(R Z5602 u96 96),Z1898,Z1898⟩,⟨Z2658,Z6592,Z2658,Z2658⟩,⟨Z3778,(R Z7707 u104 104),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4122 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1203,(R (R Z5094 u84 84) u109 109),Z1203,Z1203⟩,⟨Z2173,Z5732,Z2173,Z2173⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6864 u104 104),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4438 u96 96) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 Z1520 62),(R (R Z5239 u96 96) u109 109),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2285,Z5906,Z2285,Z2285⟩,⟨Z3373,Z7223,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z746 71),(R Z4607 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1765,Z5449,Z1765,Z1765⟩,⟨Z2481,Z6360,Z2481,Z2481⟩,⟨Z3642,Z7561,Z3642,Z3642⟩⟩,⟨⟨Z982,(R Z4979 u96 96),Z982,Z982⟩,⟨Z1934,(R Z5623 u96 96),Z1934,Z1934⟩,⟨Z2731,Z6700,Z2731,Z2731⟩,⟨Z3824,(R Z7748 u28 28),Z3824,Z3824⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35236 ok35236)
