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
private def s29142 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94567328858156) (lf 57349) (lf 57349)) (node (lf 90673421184014633310388236) (lf 9150548925446248644652) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5839167571) (lf 138002266783818) (lf 5839167571) (lf 5839167571)) (node (lf 8121147447) (lf 7453250308979743342630) (lf 8121147447) (lf 8121147447))) (node (node (lf 1155211) (lf 1117009264881107028) (lf 1155211) (lf 1155211)) (node (lf 65424633159703) (lf 954873079279550536) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973385289) (lf 7453223270889304653832) (lf 5973385289) (lf 5973385289)) (node (lf 3227927) (lf 972886383511928902) (lf 3227927) (lf 3227927))) (node (node (lf 10403111059) (lf 7379517370382741323804) (lf 10403111059) (lf 10403111059)) (node (lf 46734412161093) (lf 8412724221582542372950) (lf 46734412161093) (lf 46734412161093)) (node (lf 123160269275294) (lf 675616915288408076) (lf 123160269275294) (lf 123160269275294)) (lf 3178833)) (node (node (lf 1297089471254331408) (lf 918844280247222312) (lf 1297089471254331408) (lf 1297089471254331408)) (node (lf 972888033719779464) (lf 1130500273559961622) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2040037) (lf 882787995705966614) (lf 2040037) (lf 2040037)) (lf 3416479))) (node (node (node (lf 1335431) (lf 100064618561590) (lf 1335431) (lf 1335431)) (node (lf 7449485359) (lf 7822320307239519846454) (lf 7449485359) (lf 7449485359)) (node (lf 14564368595) (lf 1130514570432561222) (lf 14564368595) (lf 14564368595)) (node (lf 206716307161204) (lf 7453340380972290916390) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 112710479093893) (lf 126450683035659) (lf 112710479093893) (lf 112710479093893)) (node (lf 1515703) (lf 1117002666804592712) (lf 1515703) (lf 1515703)) (node (lf 1008925627905638600) (lf 7231889363602151653384) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3211559) (lf 972881979022901310) (lf 3211559) (lf 3211559))) (node (node (lf 963857191810515078) (lf 9150485866255372320796) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 125908377182341) (lf 136347495776346) (lf 125908377182341) (lf 125908377182341)) (node (lf 15101296856) (lf 7231889365801174908940) (lf 15101296856) (lf 15101296856)) (lf 3473755)) (node (node (lf 55528357404707) (lf 1008922871206674472) (lf 55528357404707) (lf 55528357404707)) (node (lf 113263389532298) (lf 1130511268944838682) (lf 113263389532298) (lf 113263389532298)) (node (lf 7315742797) (lf 7010528444612839030810) (lf 7315742797) (lf 7315742797)) (lf 85771235426332))) (node (node (node (lf 1122437) (lf 954873081494143048) (lf 1122437) (lf 1122437)) (node (lf 1450033) (lf 954863183674900534) (lf 1450033) (lf 1450033)) (node (lf 119311441748167) (lf 6493884492663606050824) (lf 119311441748167) (lf 119311441748167)) (node (lf 7449862207) (lf 882806693443436586) (lf 7449862207) (lf 7449862207))) (node (node (lf 1433745) (lf 1035953265466703883) (lf 1433745) (lf 1433745)) (node (lf 4094009373) (lf 8412724216084984234060) (lf 4094009373) (lf 4094009373)) (node (lf 1810525) (lf 1071957875511640072) (lf 1810525) (lf 1810525)) (lf 3211569)) (node (node (lf 86871888846986) (lf 8486466129995403804700) (lf 86871888846986) (lf 86871888846986)) (node (lf 118210990497987) (lf 1130488177992351752) (lf 118210990497987) (lf 118210990497987)) (node (lf 13134604253569890156580) (lf 891789697402585100) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3359079)) (node (node (lf 56628540153895) (lf 136347495776296) (lf 56628540153895) (lf 56628540153895)) (node (lf 1062970472097464516) (lf 1130500274633703462) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13503516619794991923246) (lf 8191264180520473935898) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 94560953106439))) (node (node (node (lf 1368199) (lf 112159514902604) (lf 1368199) (lf 1368199)) (node (lf 417811) (lf 1026920777712959542) (lf 417811) (lf 417811)) (node (lf 9076798001593970114710) (lf 7969669054559328321544) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3547567) (lf 7453340386469849055280) (lf 3547567) (lf 3547567))) (node (node (lf 5435957261) (lf 1008892084880736284) (lf 5435957261) (lf 5435957261)) (node (lf 5033746499) (lf 116555346821204) (lf 5033746499) (lf 5033746499)) (node (lf 14832738461) (lf 8781541966586139164680) (lf 14832738461) (lf 14832738461)) (lf 3178821)) (node (node (lf 4228112411) (lf 819749693805658152) (lf 4228112411) (lf 4228112411)) (node (lf 48933166964745) (lf 1130488178260787212) (lf 48933166964745) (lf 48933166964745)) (node (lf 15504007367) (lf 8191102048734865047574) (lf 15504007367) (lf 15504007367)) (lf 3424627)) (node (node (lf 1400875) (lf 9150485875051465343020) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 138000118448170) (lf 7449862223) (lf 7449862223)) (node (lf 2023635) (lf 882806693040783396) (lf 2023635) (lf 2023635)) (lf 9060565032)))) (node (node (node (node (lf 548871) (lf 1035922479140667403) (lf 548871) (lf 548871)) (node (lf 97318390292621) (lf 94565114265644) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430150867) (lf 138003608961118) (lf 14430150867) (lf 14430150867)) (node (lf 7986798679) (lf 828759099599880230) (lf 7986798679) (lf 7986798679))) (node (node (lf 1155085) (lf 117657073041494) (lf 1155085) (lf 1155085)) (node (lf 101717107957911) (lf 8412679177889687191624) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120967257) (lf 6272640657369000624136) (lf 8120967257) (lf 8120967257)) (node (lf 3375389) (lf 999910180299456586) (lf 3375389) (lf 3375389))) (node (node (lf 1286277) (lf 8264961085922410414108) (lf 1286277) (lf 1286277)) (node (lf 55531042021381) (lf 9150611998930776129622) (lf 55531042021381) (lf 55531042021381)) (node (lf 53332690051161) (lf 828747003226963980) (lf 53332690051161) (lf 53332690051161)) (lf 3342673)) (node (node (lf 2886000675) (lf 1026930672914726952) (lf 2886000675) (lf 2886000675)) (node (lf 58829040083011) (lf 1130512368188047382) (lf 58829040083011) (lf 58829040083011)) (node (lf 136354878750920) (lf 909809593470238742) (lf 136354878750920) (lf 136354878750920)) (lf 3539325))) (node (node (node (lf 1597579) (lf 1026920779659116598) (lf 1597579) (lf 1597579)) (node (lf 4228243495) (lf 900819988146356278) (lf 4228243495) (lf 4228243495)) (node (lf 14832836821) (lf 1130534361642156102) (lf 14832836821) (lf 14832836821)) (node (lf 16711884985) (lf 7969876236634862157862) (lf 16711884985) (lf 16711884985))) (node (node (lf 7526974222789667537028) (lf 136347495645191) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228358171) (lf 8412670172889455689804) (lf 4228358171) (lf 4228358171)) (node (lf 1117015867454554312) (lf 828759097586614280) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3326247) (lf 7969903274725300846660) (lf 3326247) (lf 3326247))) (node (node (lf 188425) (lf 8412634117704157593628) (lf 188425) (lf 188425)) (node (lf 8412670170696942895236) (lf 1035951066711900256) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778806339) (lf 7453277316283856453644) (lf 6778806339) (lf 6778806339)) (lf 3277151)) (node (node (lf 10773096719422698307588) (lf 1026938369496236072) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 44535388921925) (lf 1130525562596212762) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315497005) (lf 8781415875692177211418) (lf 7315497005) (lf 7315497005)) (lf 900805696441352220))) (node (node (node (lf 11074117765) (lf 109957203165195) (lf 11074117765) (lf 11074117765)) (node (lf 11215841098488869093392) (lf 8486466144289054965814) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610110881943) (lf 7453115184498247565320) (lf 122610110881943) (lf 122610110881943)) (node (lf 210014103650366) (lf 7453340383171314171946) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1695883) (lf 126450951569419) (lf 1695883) (lf 1695883)) (node (lf 12819292335) (lf 8486529206778466173004) (lf 12819292335) (lf 12819292335)) (node (lf 6241869853) (lf 855758701360300040) (lf 6241869853) (lf 6241869853)) (lf 3359031)) (node (node (lf 1946378253) (lf 1035913683048022044) (lf 1946378253) (lf 1946378253)) (node (lf 127008023109831) (lf 1130500272620437512) (lf 127008023109831) (lf 127008023109831)) (node (lf 15369789637) (lf 828747003898052630) (lf 15369789637) (lf 15369789637)) (lf 3539303)) (node (node (lf 88859811120685952352403462) (lf 819749696221659180) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707854107422429315212) (lf 1130512369261789222) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941681) (lf 7453232293481722200100) (lf 1941681) (lf 1941681)) (lf 100064886702120))) (node (node (node (lf 4899020805) (lf 1035940071326973959) (lf 4899020805) (lf 4899020805)) (node (lf 12282388643) (lf 1116992771199942710) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882133) (lf 828747002958528520) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326217) (lf 972874282441506864) (lf 3326217) (lf 3326217))) (node (node (lf 401425) (lf 1116978477548240924) (lf 401425) (lf 401425)) (node (lf 6644392003) (lf 1008922871877861460) (lf 6644392003) (lf 6644392003)) (node (lf 6510338139) (lf 8781559980984648679432) (lf 6510338139) (lf 6510338139)) (lf 3211591)) (node (node (lf 6375858207) (lf 963864884028997672) (lf 6375858207) (lf 6375858207)) (node (lf 48933703852041) (lf 1130500272888872972) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911015) (lf 7453277321781414592534) (lf 16040911015) (lf 16040911015)) (lf 3252619)) (node (node (lf 783720904639398026) (lf 8412634126500250615852) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966972615) (lf 1130534359763107882) (lf 14966972615) (lf 14966972615)) (node (lf 2056371) (lf 999900283352629284) (lf 2056371) (lf 2056371)) (lf 136348770959400)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116987274648551468) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062946280693907620) (lf 9150593961442522431532) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14430134419) (lf 909831586185822270) (lf 14430134419) (lf 14430134419)) (node (lf 16712130775) (lf 855785095410728998) (lf 16712130775) (lf 16712130775))) (node (node (lf 42334217805837) (lf 1035945571099918422) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015642841239) (lf 1117002666804461640) (lf 105015642841239) (lf 105015642841239)) (node (lf 136903762043093) (lf 7453232278088559411208) (lf 136903762043093) (lf 136903762043093)) (node (lf 3211553) (lf 7305793463174249873470) (lf 3211553) (lf 3211553))) (node (node (lf 1237015) (lf 9150404801462079504412) (lf 1237015) (lf 1237015)) (node (lf 125907840311491) (lf 1035951066443415642) (lf 125907840311491) (lf 125907840311491)) (node (lf 6510338129) (lf 738667310071709708) (lf 6510338129) (lf 6510338129)) (lf 3473749)) (node (node (lf 15235063971) (lf 112156226453544) (lf 15235063971) (lf 15235063971)) (node (lf 99739700883462732043010058) (lf 1130534358420930582) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 59930565173291) (lf 6493992588950267789338) (lf 59930565173291) (lf 59930565173291)) (lf 3441023))) (node (node (node (lf 7158066364012550996100) (lf 1035927976698888203) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879702695) (lf 8265060179407863906358) (lf 11879702695) (lf 11879702695)) (node (lf 1761367) (lf 138003608223824) (lf 1761367) (lf 1761367)) (node (lf 761917) (lf 909818389563260966) (lf 761917) (lf 761917))) (node (node (lf 253969) (lf 1026943869403299936) (lf 253969) (lf 253969)) (node (lf 3422904347) (lf 8265105227498765598796) (lf 3422904347) (lf 3422904347)) (node (lf 52232909905947) (lf 792708306576998408) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195179) (lf 8781650085962545086532) (lf 3195179) (lf 3195179))) (node (node (lf 1269787) (lf 954848888949997596) (lf 1269787) (lf 1269787)) (node (lf 56629748359235) (lf 1117018059967381604) (lf 56629748359235) (lf 56629748359235)) (node (lf 15369789603) (lf 101164465651724) (lf 15369789603) (lf 15369789603)) (lf 3490145)) (node (node (lf 11611185285) (lf 126450683035688) (lf 11611185285) (lf 11611185285)) (node (lf 59928551710789) (lf 1130500274499485732) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906676941) (lf 101165405175834) (lf 15906676941) (lf 15906676941)) (lf 963856091493089308))) (node (node (node (lf 13221798021) (lf 1008916277022687304) (lf 13221798021) (lf 13221798021)) (node (lf 11879702701) (lf 1026920777310224438) (lf 11879702701) (lf 11879702701)) (node (lf 122609976631495) (lf 6051207670890045292552) (lf 122609976631495) (lf 122609976631495)) (node (lf 3227907) (lf 7969876238833885413418) (lf 3227907) (lf 3227907))) (node (node (lf 1433759) (lf 136347495776267) (lf 1433759) (lf 1433759)) (node (lf 12752191664) (lf 1117004865827848268) (lf 12752191664) (lf 12752191664)) (node (lf 6241820749) (lf 882780299124572168) (lf 6241820749) (lf 6241820749)) (lf 3359035)) (node (node (lf 14832345229) (lf 8486511165991677591580) (lf 14832345229) (lf 14832345229)) (node (lf 8486466157489772093574) (lf 1130512367248523272) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1062975421309026468) (lf 6272631657866327261206) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3457387)) (node (node (lf 1035927981061849222) (lf 7527172396562072010796) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436465223) (lf 1130525563401519142) (lf 5436465223) (lf 5436465223)) (node (lf 974947) (lf 7010528450110397169700) (lf 974947) (lf 974947)) (lf 117656804573224))) (node (node (node (lf 900799099506311300) (lf 1117004867103031372) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1466533) (lf 8265060189303468556360) (lf 1466533) (lf 1466533)) (node (lf 6510288983) (lf 7969687068957837836296) (lf 6510288983) (lf 6510288983)) (node (lf 3293453) (lf 1071961177267748926) (lf 3293453) (lf 3293453))) (node (node (lf 11879456909) (lf 7822194192156302082076) (lf 11879456909) (lf 11879456909)) (node (lf 15235326147) (lf 1035944469642133588) (lf 15235326147) (lf 15235326147)) (node (lf 6376087631) (lf 8191327221019652587528) (lf 6376087631) (lf 6376087631)) (lf 3457353)) (node (node (lf 12819095703) (lf 94565113888808) (lf 12819095703) (lf 12819095703)) (node (lf 110514274869385) (lf 1130514566540247052) (lf 110514274869385) (lf 110514274869385)) (node (lf 127008828350631) (lf 909828289865531414) (lf 127008828350631) (lf 127008828350631)) (lf 3449251)) (node (node (lf 1417261) (lf 954857685043019820) (lf 1417261) (lf 1417261)) (node (lf 53331750395977) (lf 1130512369932877872) (lf 53331750395977) (lf 53331750395977)) (node (lf 1126035161941164210) (lf 7969876235535350530084) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 900814492802809900)))) (node (node (node (node (lf 1335429) (lf 918834388870463542) (lf 1335429) (lf 1335429)) (node (lf 1433647) (lf 1035922479409578028) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400632900) (lf 1130525565012131902) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577650871) (lf 101166210482214) (lf 16577650871) (lf 16577650871))) (node (node (lf 95118293082253) (lf 1117010364392734806) (lf 95118293082253) (lf 95118293082253)) (node (lf 9076653869361651925142) (lf 9150593976835685220424) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622493385) (lf 8781397851398063046664) (lf 123709622493385) (lf 123709622493385)) (node (lf 3178789) (lf 891817185193279550) (lf 3178789) (lf 3178789))) (node (node (lf 84023517546408279781031942) (lf 900805693421453340) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 112713432342661) (lf 125351439925338) (lf 112713432342661) (lf 112713432342661)) (node (lf 123709958095064) (lf 7453232280287582666764) (lf 123709958095064) (lf 123709958095064)) (lf 3490135)) (node (node (lf 12013887651) (lf 112157300195368) (lf 12013887651) (lf 12013887651)) (node (lf 113813212455107) (lf 1130496975293464602) (lf 113813212455107) (lf 113813212455107)) (node (lf 13355938164705535475754) (lf 828753601236353050) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 117656804573195))) (node (node (node (lf 4630585349) (lf 1116992771199516683) (lf 4630585349) (lf 4630585349)) (node (lf 16040452267) (lf 9150503894947532996662) (lf 16040452267) (lf 16040452267)) (node (lf 52232641372183) (lf 1130534363252768862) (lf 52232641372183) (lf 52232641372183)) (node (lf 1941725) (lf 828759099868315690) (lf 1941725) (lf 1941725))) (node (node (lf 81605370723245044590002182) (lf 1117015861950873696) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1414163271698956314) (lf 1026932871938129996) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 12765570287955625000986) (lf 909828288926007304) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3375405) (lf 8191327255104513048646) (lf 3375405) (lf 3375405))) (node (node (lf 6107160603) (lf 954848890023739420) (lf 6107160603) (lf 6107160603)) (node (lf 98531217785703672605851654) (lf 138000118751274) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876069) (lf 7969849200743446724620) (lf 1876069) (lf 1876069)) (lf 3424613)) (node (node (lf 1026915284114751620) (lf 1117015860944044072) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100344827939109294114947084) (lf 137999715794980) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449960551) (lf 8191210137324945391642) (lf 7449960551) (lf 7449960551)) (lf 1035913683047514123))) (node (node (node (lf 319495) (lf 109960223342664) (lf 319495) (lf 319495)) (node (lf 11879686289) (lf 8412724203990356328502) (lf 11879686289) (lf 11879686289)) (node (lf 8191327264458147414166) (lf 7231799291609604079624) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3350935) (lf 8191264189316566958122) (lf 3350935) (lf 3350935))) (node (node (lf 1187857) (lf 900805692213231644) (lf 1187857) (lf 1187857)) (node (lf 1507504) (lf 963886875604074580) (lf 1507504) (lf 1507504)) (node (lf 15101305037) (lf 7453376393276635529224) (lf 15101305037) (lf 15101305037)) (lf 3506491)) (node (node (lf 253975) (lf 1026906484061798428) (lf 253975) (lf 253975)) (node (lf 48933166964805) (lf 1130522262853320712) (lf 48933166964805) (lf 48933166964805)) (node (lf 13208400242012121219142) (lf 6272640665065582018582) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3342703)) (node (node (lf 26940786663433) (lf 8265042159511796252716) (lf 26940786663433) (lf 26940786663433)) (node (lf 6375989323) (lf 1130507971483648042) (lf 6375989323) (lf 6375989323)) (node (lf 679987) (lf 828759099465662500) (lf 679987) (lf 679987)) (lf 123154631229480))) (node (node (node (lf 106507) (lf 1008922874092453972) (lf 106507) (lf 106507)) (node (lf 34638307680295) (lf 7896161336625625464904) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332287332425) (lf 6493992579054663139336) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244303) (lf 972885284000301124) (lf 3244303) (lf 3244303))) (node (node (lf 1237139) (lf 8412490002516081475612) (lf 1237139) (lf 1237139)) (node (lf 15235375299) (lf 1026938369496268886) (lf 15235375299) (lf 15235375299)) (node (lf 123710025162911) (lf 6272568601973985820684) (lf 123710025162911) (lf 123710025162911)) (lf 3260747)) (node (node (lf 253981) (lf 100061598367784) (lf 253981) (lf 253981)) (node (lf 14564270277) (lf 1130488178931875862) (lf 14564270277) (lf 14564270277)) (node (lf 15504023753) (lf 7453340372176197894166) (lf 15504023753) (lf 15504023753)) (lf 3187075)) (node (node (lf 24741897609229) (lf 954857686116761644) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396644407632502292496) (lf 1130525564072607792) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023543) (lf 972867685371740196) (lf 2023543) (lf 2023543)) (lf 954857688331354156))))) (node (node (node (node (node (lf 90117) (lf 1008900883591462956) (lf 90117) (lf 90117)) (node (lf 90673421238057828838834188) (lf 1008900880974168108) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6107603027) (lf 12348989520) (lf 6107603027) (lf 6107603027)) (node (lf 974951) (lf 765703201487142950) (lf 974951) (lf 974951))) (node (node (lf 1269899) (lf 1117009263874179083) (lf 1269899) (lf 1269899)) (node (lf 11437512784544503578662) (lf 9150539933640156676168) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8120901717) (lf 738665111048454152) (lf 8120901717) (lf 8120901717)) (node (lf 3326231) (lf 999907981276201030) (lf 3326231) (lf 3326231))) (node (node (lf 12013723795) (lf 7527091322972686172188) (lf 12013723795) (lf 12013723795)) (node (lf 55530505183301) (lf 8486511197877514797142) (lf 55530505183301) (lf 55530505183301)) (node (lf 1008928926440472734) (lf 6051225687487578062860) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3211601)) (node (node (lf 1335331) (lf 954873077803057192) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 138001058545686) (lf 1663051) (lf 1663051)) (node (lf 1876169) (lf 7969876227838769135638) (lf 1876169) (lf 1876169)) (lf 3441021))) (node (node (node (lf 1597575) (lf 100064886997046) (lf 1597575) (lf 1597575)) (node (lf 3154468903) (lf 900819987072614454) (lf 3154468903) (lf 3154468903)) (node (lf 14832804051) (lf 138001997496390) (lf 14832804051) (lf 14832804051)) (node (lf 1693419988264583256) (lf 7305793449980110340134) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 112711552835717) (lf 126453166162010) (lf 112711552835717) (lf 112711552835717)) (node (lf 16711622839) (lf 7896161338824648720460) (lf 16711622839) (lf 16711622839)) (node (lf 1117015867454570708) (lf 7453250292487068925960) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3227943) (lf 8191327250706466537534) (lf 3227943) (lf 3227943))) (node (node (lf 963870385950048390) (lf 7822338307344378200092) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8412670172896167502018) (lf 8486529217773582450784) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1859683) (lf 7453250294686092181516) (lf 1859683) (lf 1859683)) (lf 3490139)) (node (node (lf 24741763391493) (lf 1026937269984591912) (lf 24741763391493) (lf 24741763391493)) (node (lf 112163810721930) (lf 1130512368456482842) (lf 112163810721930) (lf 112163810721930)) (node (lf 7315742765) (lf 7453250302382673575962) (lf 7315742765) (lf 7315742765)) (lf 774704907143184412))) (node (node (node (lf 11074084997) (lf 963880277192015879) (lf 11074084997) (lf 11074084997)) (node (lf 26941189365801) (lf 9150539923744552026166) (lf 26941189365801) (lf 26941189365801)) (node (lf 119311441748119) (lf 828739306377019400) (lf 119311441748119) (lf 119311441748119)) (node (lf 210014640652382) (lf 909828291207708714) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1695889) (lf 125353654567012) (lf 1695889) (lf 1695889)) (node (lf 1564735) (lf 8486511192379956658252) (lf 1564735) (lf 1564735)) (node (lf 6510321755) (lf 7231979435594699227144) (lf 6510321755) (lf 6510321755)) (lf 3244337)) (node (node (lf 85772310036618) (lf 9150548916650155622428) (lf 85772310036618) (lf 85772310036618)) (node (lf 127008023060679) (lf 1130493675550572552) (lf 127008023060679) (lf 127008023060679)) (node (lf 107598678076771388835266596) (lf 7969903243938975268876) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3408231)) (node (node (lf 88858040197222780681601030) (lf 7379517379178834346028) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 990904631520952460) (lf 138001058676774) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 131407076245678) (lf 6272640672762163413028) (lf 131407076245678) (lf 131407076245678)) (lf 94560953106443))) (node (node (node (lf 1630343) (lf 1008918476045942860) (lf 1630343) (lf 1630343)) (node (lf 1499315) (lf 9150611981338590085174) (lf 1499315) (lf 1499315)) (node (lf 1777753) (lf 8191029983444245594120) (lf 1777753) (lf 1777753)) (node (lf 3383707) (lf 882802289357127728) (lf 3383707) (lf 3383707))) (node (node (lf 139273) (lf 1026906483658653724) (lf 139273) (lf 139273)) (node (lf 5570617411) (lf 1117009263874228308) (lf 5570617411) (lf 5570617411)) (node (lf 1008927826794610844) (lf 909801896888844296) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3195205)) (node (node (lf 6375596059) (lf 900814488306286632) (lf 6375596059) (lf 6375596059)) (node (lf 48933703852101) (lf 1130493675819008012) (lf 48933703852101) (lf 48933703852101)) (node (lf 15504007335) (lf 6494019608349008805910) (lf 15504007335) (lf 15504007335)) (lf 3473779)) (node (node (lf 7181017131) (lf 7822338316140471222316) (lf 7181017131) (lf 7181017131)) (node (lf 13893198023) (lf 972870985852846122) (lf 13893198023) (lf 13893198023)) (node (lf 2023603) (lf 909828290805055524) (lf 2023603) (lf 2023603)) (lf 9329000488)))) (node (node (node (node (lf 548875) (lf 1035922481624170540) (lf 548875) (lf 548875)) (node (lf 95119232770189) (lf 1116987273641672748) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916739) (lf 138004682702958) (lf 14295916739) (lf 14295916739)) (node (lf 7986798647) (lf 7305703377987562766374) (lf 7986798647) (lf 7986798647))) (node (node (lf 24740957921293) (lf 1008923973335646294) (lf 24740957921293) (lf 24740957921293)) (node (lf 105015777091751) (lf 9150548940839411433544) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120901705) (lf 828753600028393480) (lf 8120901705) (lf 8120901705)) (node (lf 3490077) (lf 118759604551760) (lf 3490077) (lf 3490077))) (node (node (lf 1745053) (lf 8412535038512355262492) (lf 1745053) (lf 1745053)) (node (lf 97926090784102505085681668) (lf 9150621006130030886998) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510338141) (lf 7010456379322219577356) (lf 6510338141) (lf 6510338141)) (lf 3375445)) (node (node (lf 11208532131) (lf 109958276907048) (lf 11208532131) (lf 11208532131)) (node (lf 58829979623499) (lf 1130514567211335702) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030211084363) (lf 972859988790345750) (lf 61030211084363) (lf 61030211084363)) (lf 3359103))) (node (node (node (lf 1335443) (lf 1026920777309929483) (lf 1335443) (lf 1335443)) (node (lf 7449468967) (lf 9150485880549023481910) (lf 7449468967) (lf 7449468967)) (node (lf 14564368581) (lf 138002265931850) (lf 14564368581) (lf 14564368581)) (node (lf 136905708208312) (lf 7453376409769309945894) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 7527046280383705464964) (lf 136348502523994) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4093992987) (lf 8486457149184428113996) (lf 4093992987) (lf 4093992987)) (node (lf 52233044189259) (lf 7231916385199915925512) (lf 52233044189259) (lf 52233044189259)) (node (lf 3375401) (lf 972885277557784644) (lf 3375401) (lf 3375401))) (node (node (lf 729111) (lf 8486421093999130017820) (lf 729111) (lf 729111)) (node (lf 8412670172895966150788) (lf 9150621011627589025888) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7181492323) (lf 7969786150348663422988) (lf 7181492323) (lf 7181492323)) (lf 3318163)) (node (node (lf 88255274378863047984037892) (lf 1117010363385823272) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 51132727140427) (lf 1130534358689366042) (lf 51132727140427) (lf 51132727140427)) (node (lf 1941733) (lf 828759098794573850) (lf 1941733) (lf 1941733)) (lf 918820090991050759))) (node (node (node (lf 13221601413) (lf 109960491647048) (lf 13221601413) (lf 13221601413)) (node (lf 1369121227842879504) (lf 963870382929657910) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 135804250415303) (lf 630578719991365640) (lf 135804250415303) (lf 135804250415303)) (node (lf 3187075) (lf 7969849217236121141290) (lf 3187075) (lf 3187075))) (node (node (lf 1302663) (lf 1117019160485757030) (lf 1302663) (lf 1302663)) (node (lf 12819292319) (lf 1026932872340865100) (lf 12819292319) (lf 12819292319)) (node (lf 6510321749) (lf 7969849198544423469064) (lf 6510321749) (lf 6510321749)) (lf 3408183)) (node (node (lf 6241361947) (lf 85769021243420) (lf 6241361947) (lf 6241361947)) (node (lf 7896134315035445444742) (lf 138001058430984) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15369789605) (lf 7010456384819777716246) (lf 15369789605) (lf 15369789605)) (lf 3359083)) (node (node (lf 127005875298467) (lf 8412535047308448284716) (lf 127005875298467) (lf 127005875298467)) (node (lf 1062970472097415308) (lf 1130514568285077542) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 15973843120) (lf 7969741127546529169444) (lf 15973843120) (lf 15973843120)) (lf 109960223064104))) (node (node (node (lf 4899282953) (lf 1035940071326973963) (lf 4899282953) (lf 4899282953)) (node (lf 12282388627) (lf 7822338331533634011208) (lf 12282388627) (lf 12282388627)) (node (lf 5973401685) (lf 7010456377123196321800) (lf 5973401685) (lf 5973401685)) (node (lf 3178765) (lf 8781623053369664536624) (lf 3178765) (lf 3178765))) (node (node (lf 663569) (lf 6715389547731715719196) (lf 663569) (lf 663569)) (node (lf 13356277955) (lf 9150593983432754987092) (lf 13356277955) (lf 13356277955)) (node (lf 6510338135) (lf 972852292208951304) (lf 6510338135) (lf 6510338135)) (lf 3227975)) (node (node (lf 10671579287) (lf 94564040146984) (lf 10671579287) (lf 10671579287)) (node (lf 12101460473106039095304) (lf 101164465954828) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16577781959) (lf 7969786155846221561878) (lf 16577781959) (lf 16577781959)) (lf 3375481)) (node (node (lf 95669055742090) (lf 8486421102795223040044) (lf 95669055742090) (lf 95669055742090)) (node (lf 16040714439) (lf 138001058758704) (lf 16040714439) (lf 16040714439)) (node (lf 1859795) (lf 1071957877390688292) (lf 1859795) (lf 1859795)) (lf 819749699241558060)))) (node (node (node (node (lf 1106053) (lf 1116987273641295883) (lf 1106053) (lf 1106053)) (node (lf 1062946280693907596) (lf 8486529189186280128556) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 963886882651390098) (lf 1130514569895690302) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 16712130743) (lf 882806693175001126) (lf 16712130743) (lf 16712130743))) (node (node (lf 80999653353768227677749252) (lf 1035945568885194763) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015642742935) (lf 8412724213885960978504) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709622509769) (lf 747672310303211528) (lf 123709622509769) (lf 123709622509769)) (node (lf 3277089) (lf 7453367415764194721854) (lf 3277089) (lf 3277089))) (node (node (lf 3691175955) (lf 7527172387765978988572) (lf 3691175955) (lf 3691175955)) (node (lf 125908377182403) (lf 123152416637018) (lf 125908377182403) (lf 125908377182403)) (node (lf 6510288977) (lf 7969732107153134878732) (lf 6510288977) (lf 6510288977)) (lf 3490133)) (node (node (lf 11476983971) (lf 1008918473160097832) (lf 11476983971) (lf 11476983971)) (node (lf 99740291179273090748661770) (lf 1130493676758532122) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076801099) (lf 828752501724708890) (lf 61030076801099) (lf 61030076801099)) (lf 3506559))) (node (node (node (lf 1089541) (lf 100064618692662) (lf 1089541) (lf 1089541)) (node (lf 12819243183) (lf 8412634131997808754742) (lf 12819243183) (lf 12819243183)) (node (lf 52232775721031) (lf 138004682096720) (lf 52232775721031) (lf 52232775721031)) (node (lf 1711431637323710524) (lf 7969903258232626429990) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 385055) (lf 1035951068658057312) (lf 385055) (lf 385055)) (node (lf 1414164371881738282) (lf 963882477557563468) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 52232909840411) (lf 7969786148149640167432) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244331) (lf 972886377069412422) (lf 3244331) (lf 3244331))) (node (node (lf 1946378259) (lf 8265096193911231774748) (lf 1946378259) (lf 1946378259)) (node (lf 56630687899719) (lf 1117019159479009382) (lf 56630687899719) (lf 56630687899719)) (node (lf 15504007363) (lf 999900281742016524) (lf 15504007363) (lf 15504007363)) (lf 3514795)) (node (node (lf 15369347237) (lf 7114276904) (lf 15369347237) (lf 15369347237)) (node (lf 42336231399437) (lf 1130507971080994852) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676909) (lf 972878684917268506) (lf 15906676909) (lf 15906676909)) (lf 85771235835932))) (node (node (node (lf 1105927) (lf 1026930675263766600) (lf 1105927) (lf 1105927)) (node (lf 1450159) (lf 1035927976699183158) (lf 1450159) (lf 1450159)) (node (lf 118211661586583) (lf 6272568599774962565128) (lf 118211661586583) (lf 118211661586583)) (node (lf 3252619) (lf 7453376411968333201450) (lf 3252619) (lf 3252619))) (node (node (lf 1695903) (lf 136348770959466) (lf 1695903) (lf 1695903)) (node (lf 12752191664) (lf 963886874530332756) (lf 12752191664) (lf 12752191664)) (node (lf 6241820701) (lf 7969876220142187741192) (lf 6241820701) (lf 6241820701)) (lf 3391803)) (node (node (lf 120956816408716) (lf 1008892085552283676) (lf 120956816408716) (lf 120956816408716)) (node (lf 8486466157489704943750) (lf 1130514566271811592) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892455) (lf 6493992586751244533782) (lf 1892455) (lf 1892455)) (lf 3539307)) (node (node (lf 1035927981531652230) (lf 7822320301741961707564) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6376005711) (lf 1130534359494672422) (lf 6376005711) (lf 6376005711)) (node (lf 974931) (lf 7453250307880231714852) (lf 974931) (lf 974931)) (lf 9060433960))) (node (node (node (lf 109960357789828) (lf 963886877550231636) (lf 109960357789828) (lf 109960357789828)) (node (lf 1515685) (lf 8486421118188385828936) (lf 1515685) (lf 1515685)) (node (lf 66526426882121) (lf 8781343808202534502408) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326221) (lf 891820490707484740) (lf 3326221) (lf 3326221))) (node (node (lf 11879456905) (lf 7895981168451274506268) (lf 11879456905) (lf 11879456905)) (node (lf 13624729795) (lf 9150621005030519259220) (lf 13624729795) (lf 13624729795)) (node (lf 6376087583) (lf 8781623031379431981064) (lf 6376087583) (lf 6376087583)) (lf 3162443)) (node (node (lf 14966579351) (lf 1116987273641295912) (lf 14966579351) (lf 14966579351)) (node (lf 14564270279) (lf 137998105182220) (lf 14564270279) (lf 14564270279)) (node (lf 131407143297191) (lf 101165136740374) (lf 131407143297191) (lf 131407143297191)) (lf 3473785)) (node (node (lf 26941055131685) (lf 8265096202707324796972) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396644407632502292552) (lf 1130514568956166192) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 991349) (lf 891802891542118436) (lf 991349) (lf 991349)) (lf 918828891043889196)))) (node (node (node (node (lf 1597573) (lf 954863185621057590) (lf 1597573) (lf 1597573)) (node (lf 3288719403) (lf 9150620983040286703660) (lf 3288719403) (lf 3288719403)) (node (lf 12544308438262711230546) (lf 1130534361105285182) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1117028512710705334) (lf 972878685722574886) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 112710479126669) (lf 123154631229530) (lf 112710479126669) (lf 112710479126669)) (node (lf 9076626847213796245654) (lf 9150611991234194735176) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136904298930389) (lf 6494019600652427411464) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195173) (lf 909831583702794302) (lf 3195173) (lf 3195173))) (node (node (lf 118209782145171) (lf 8265042150715703230492) (lf 118209782145171) (lf 118209782145171)) (node (lf 125908377215173) (lf 1117018059967332442) (lf 125908377215173) (lf 125908377215173)) (node (lf 123709958095064) (lf 747674509326467084) (lf 123709958095064) (lf 123709958095064)) (lf 3359067)) (node (node (lf 15235113123) (lf 1117004865827602472) (lf 15235113123) (lf 15235113123)) (node (lf 113263389532354) (lf 1130500273828397082) (lf 113263389532354) (lf 113263389532354)) (node (lf 13355929156955920744490) (lf 7453232287984164061210) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 123154362793995))) (node (node (node (lf 2483134469) (lf 1116992772475125814) (lf 2483134469) (lf 2483134469)) (node (lf 12819226791) (lf 8265096208204882935862) (lf 12819226791) (lf 12819226791)) (node (lf 103367511432038939215151174) (lf 5682227753418909384712) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16779149532) (lf 7453277332776530870314) (lf 16779149532) (lf 16779149532))) (node (node (lf 1187979) (lf 1117015860944044043) (lf 1187979) (lf 1187979)) (node (lf 1414164371210584090) (lf 1035940071327088716) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 12765570287955624935450) (lf 101164197216264) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3457325) (lf 8781623065464292442182) (lf 3457325) (lf 3457325))) (node (node (lf 6107127827) (lf 9150539909450900865052) (lf 6107127827) (lf 6107127827)) (node (lf 98531217821732469624815622) (lf 138001460928574) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 59930162520133) (lf 7453367388276404027404) (lf 59930162520133) (lf 59930162520133)) (lf 3457381)) (node (node (lf 1368103) (lf 125351439925288) (lf 1368103) (lf 1368103)) (node (lf 100344827939107644646129676) (lf 1130525563267301412) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449960527) (lf 7453376403172240179226) (lf 7449960527) (lf 7449960527)) (lf 85771235967004))) (node (node (node (lf 581639) (lf 1117002667811340360) (lf 581639) (lf 581639)) (node (lf 1450129) (lf 8486511180285328752694) (lf 1450129) (lf 1450129)) (node (lf 9076798002144061571222) (lf 7305586267904576503816) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3416479) (lf 909828291610361904) (lf 3416479) (lf 3416479))) (node (node (lf 1140957193) (lf 918820090991149084) (lf 1140957193) (lf 1140957193)) (node (lf 1597507) (lf 9150548947436481200212) (lf 1597507) (lf 1597507)) (node (lf 15101304989) (lf 891787498379329544) (lf 15101304989) (lf 15101304989)) (lf 3522875)) (node (node (lf 516127) (lf 9150611967044938924060) (lf 516127) (lf 516127)) (node (lf 40136939708425) (lf 1130525561388253192) (lf 40136939708425) (lf 40136939708425)) (node (lf 13208400242012121219110) (lf 828753600967917590) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3482023)) (node (node (lf 26940786647049) (lf 8412616112101741101100) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449731147) (lf 1130511270018580522) (lf 7449731147) (lf 7449731147)) (node (lf 13651122103079349665842) (lf 7305703376888051138596) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 125353386082344))) (node (node (node (lf 221195) (lf 1026937272333533268) (lf 221195) (lf 221195)) (node (lf 30239992635415) (lf 954873078205808712) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769429) (lf 828752500516749320) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260687) (lf 999906881764573252) (lf 3260687) (lf 3260687))) (node (node (lf 1269907) (lf 8486276978811053899804) (lf 1269907) (lf 1269907)) (node (lf 8338874188302428700867) (lf 1035945568885227606) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123160269340878) (lf 6493929530858903093260) (lf 123160269340878) (lf 123160269340878)) (lf 3375437)) (node (node (lf 794653) (lf 1026920777309929512) (lf 794653) (lf 794653)) (node (lf 119310502109321) (lf 1130493676490096662) (lf 119310502109321) (lf 119310502109321)) (node (lf 2040039) (lf 8191210135125922136086) (lf 2040039) (lf 2040039)) (lf 3219847)) (node (node (lf 59926403964941) (lf 9150539918246993887276) (lf 59926403964941) (lf 59926403964941)) (node (lf 12396644407632502259728) (lf 1130534360165761072) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 991351) (lf 6494019617145101828134) (lf 991351) (lf 991351)) (lf 963864887317676076))))) (node (node (node (node (node (lf 286725) (lf 1008900883859898412) (lf 286725) (lf 286725)) (node (lf 90673421238059478307602444) (lf 1026915279752085548) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5704933395) (lf 16845832272) (lf 5704933395) (lf 5704933395)) (node (lf 974935) (lf 7969759143044550311974) (lf 974935) (lf 974935))) (node (node (lf 1400971) (lf 1117009265149542484) (lf 1400971) (lf 1400971)) (node (lf 11437512784544503578646) (lf 963880277460566088) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769417) (lf 7969732104954111623176) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195163) (lf 111063023091786) (lf 3195163) (lf 3195163))) (node (node (lf 1286291) (lf 7822239228152575868956) (lf 1286291) (lf 1286291)) (node (lf 55531042054213) (lf 1008923971389489238) (lf 55531042054213) (lf 55531042054213)) (node (lf 122609909481630) (lf 6125012663782550487052) (lf 122609909481630) (lf 122609909481630)) (lf 3244369)) (node (node (lf 2617548835) (lf 963880277192015912) (lf 2617548835) (lf 2617548835)) (node (lf 58829174317131) (lf 1130507970141470742) (lf 58829174317131) (lf 58829174317131)) (node (lf 16711983305) (lf 891795194960723990) (lf 16711983305) (lf 16711983305)) (lf 3473789))) (node (node (node (lf 1204363) (lf 1008906381149601846) (lf 1204363) (lf 1204363)) (node (lf 4228243499) (lf 8265042165009354391606) (lf 4228243499) (lf 4228243499)) (node (lf 14295916741) (lf 1130522267014070342) (lf 14295916741) (lf 14295916741)) (node (lf 206716307144792) (lf 7453367402570055188518) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 112711552966797) (lf 7114276871) (lf 112711552966797) (lf 112711552966797)) (node (lf 16711622839) (lf 954875277229064268) (lf 16711622839) (lf 16711622839)) (node (lf 1117012018962530504) (lf 7969759126551875895304) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3260711) (lf 891820483728162884) (lf 3260711) (lf 3260711))) (node (node (lf 963870386419851398) (lf 7896125283639350624284) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 7822338331541218279556) (lf 1026943867457142880) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6913040483) (lf 765688907835981836) (lf 6913040483) (lf 6913040483)) (lf 3539291)) (node (node (lf 55528357437477) (lf 1117009263874179112) (lf 55528357437477) (lf 55528357437477)) (node (lf 113263322349706) (lf 1130514567479771162) (lf 113263322349706) (lf 113263322349706)) (node (lf 7315693645) (lf 765696604417376282) (lf 7315693645) (lf 7315693645)) (lf 819740903148535836))) (node (node (node (lf 13221568645) (lf 963880280480464968) (lf 13221568645) (lf 13221568645)) (node (lf 26941055115281) (lf 8265105215404137693238) (lf 26941055115281) (lf 26941055115281)) (node (lf 122610110881991) (lf 7231754255613330292744) (lf 122610110881991) (lf 122610110881991)) (node (lf 210014640652350) (lf 101166478917674) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1302667) (lf 1117018059967332363) (lf 1302667) (lf 1302667)) (node (lf 516151) (lf 1008918473831350348) (lf 516151) (lf 516151)) (node (lf 6241869909) (lf 7305766411889671651336) (lf 6241869909) (lf 6241869909)) (lf 3309873)) (node (node (lf 86871821664394) (lf 1008892084881145884) (lf 86871821664394) (lf 86871821664394)) (node (lf 118211393151171) (lf 1130494775062216712) (lf 118211393151171) (lf 118211393151171)) (node (lf 13134604257418382180388) (lf 6051225692985136201750) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3424615)) (node (node (lf 88859811084653856798556166) (lf 7527091331768779194412) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1062962225558880396) (lf 1130507971215212582) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1958125) (lf 828753601907441700) (lf 1958125) (lf 1958125)) (lf 94567328481320))) (node (node (node (lf 1122313) (lf 1026932874287022156) (lf 1122313) (lf 1122313)) (node (lf 1466531) (lf 1035927976967716918) (lf 1466531) (lf 1466531)) (node (lf 53332287348821) (lf 6051225685288554807304) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178761) (lf 7969876242132420296752) (lf 3178761) (lf 3178761))) (node (node (lf 3288473609) (lf 1035913683047612444) (lf 3288473609) (lf 3288473609)) (node (lf 6644359235) (lf 8412724220483030745172) (lf 6644359235) (lf 6644359235)) (node (lf 1826911) (lf 7969903241739952013320) (lf 1826911) (lf 1826911)) (lf 3227973)) (node (node (lf 4228112407) (lf 918828887084204072) (lf 4228112407) (lf 4228112407)) (node (lf 44535120437257) (lf 1130494775330652172) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577847527) (lf 7453250300183650320406) (lf 16577847527) (lf 16577847527)) (lf 3506547)) (node (node (lf 7181033515) (lf 918828888023990316) (lf 7181033515) (lf 7181033515)) (node (lf 14966972619) (lf 1130522265135022122) (lf 14966972619) (lf 14966972619)) (node (lf 2056419) (lf 101166076264484) (lf 2056419) (lf 2056419)) (lf 136348502523944)))) (node (node (node (node (lf 548883) (lf 94567060553772) (lf 548883) (lf 548883)) (node (lf 97318390243469) (lf 8412724198492798189612) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916691) (lf 1130511271360757822) (lf 14295916691) (lf 14295916691)) (node (lf 7986667575) (lf 7453277330577507614758) (lf 7986667575) (lf 7986667575))) (node (node (lf 42334217707533) (lf 1008923973604081750) (lf 42334217707533) (lf 42334217707533)) (node (lf 105015777091735) (lf 1008916274136957000) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709622509781) (lf 7231871349203642138632) (lf 123709622509781) (lf 123709622509781)) (node (lf 3522845) (lf 999917876880851032) (lf 3522845) (lf 3522845))) (node (node (lf 1745029) (lf 8486322014807327686684) (lf 1745029) (lf 1745029)) (node (lf 97926681079912863791333380) (lf 1117010363385987158) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332690018385) (lf 7453178237092054122508) (lf 53332690018385) (lf 53332690018385)) (lf 3391829)) (node (node (lf 11476967587) (lf 1117002666804314152) (lf 11476967587) (lf 11476967587)) (node (lf 58829979639883) (lf 137998776270870) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030211084331) (lf 8191327228716233981974) (lf 61030211084331) (lf 61030211084331)) (lf 3383707))) (node (node (node (lf 1597587) (lf 1026920779927552054) (lf 1597587) (lf 1597587)) (node (lf 7449600047) (lf 7822338321638029361206) (lf 7449600047) (lf 7449600047)) (node (lf 14832804037) (lf 1130525565817438282) (lf 14832804037) (lf 14832804037)) (node (lf 893021) (lf 891803991053746214) (lf 893021) (lf 893021))) (node (node (lf 7527046286980976582794) (lf 136347495645195) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228276251) (lf 954875278302806092) (lf 4228276251) (lf 4228276251)) (node (lf 52233044189211) (lf 7305703361494888349704) (lf 52233044189211) (lf 52233044189211)) (node (lf 3408169) (lf 1071964470836330564) (lf 3408169) (lf 3408169))) (node (node (lf 5972877321) (lf 918820093004709916) (lf 5972877321) (lf 5972877321)) (node (lf 8412670172896167501956) (lf 1117015860944126048) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15504023779) (lf 882806691430170636) (lf 15504023779) (lf 15504023779)) (lf 3342687)) (node (node (lf 11611185315) (lf 123151745499176) (lf 11611185315) (lf 11611185315)) (node (lf 59928820162635) (lf 1130494776941264932) (lf 59928820162635) (lf 59928820162635)) (node (lf 1941709) (lf 7453277323980437848090) (lf 1941709) (lf 1941709)) (lf 918820095219302428))) (node (node (node (lf 1351813) (lf 1008916274136809479) (lf 1351813) (lf 1351813)) (node (lf 1369121227842846736) (lf 9150548930943806783542) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 119311441649815) (lf 7969624018563054534664) (lf 119311441649815) (lf 119311441649815)) (node (lf 3195139) (lf 8781505956480817807402) (lf 3195139) (lf 3195139))) (node (node (lf 1433735) (lf 1117019159478976523) (lf 1433735) (lf 1433735)) (node (lf 105015575691422) (lf 9150611993433217990732) (lf 105015575691422) (lf 105015575691422)) (node (lf 6510321741) (lf 7305793433487435923464) (lf 6510321741) (lf 6510321741)) (lf 3424567)) (node (node (lf 10478164998020038606860) (lf 1116978477548650524) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8486430125394151096454) (lf 1130507969201946632) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676933) (lf 7453178242589612261398) (lf 15906676933) (lf 15906676933)) (lf 3391851)) (node (node (lf 819750800901554310) (lf 819749697295401004) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1695823) (lf 137999850012710) (lf 1695823) (lf 1695823)) (node (lf 958563) (lf 6494019616045590200356) (lf 958563) (lf 958563)) (lf 112159514787880))) (node (node (node (lf 79791760605864921497911300) (lf 112159515033676) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12416606373) (lf 7896125307828606435400) (lf 12416606373) (lf 12416606373)) (node (lf 53332287348809) (lf 7453178234893030866952) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195149) (lf 909831590682116158) (lf 3195149) (lf 3195149))) (node (node (lf 5436219409) (lf 7379472334386467536924) (lf 5436219409) (lf 5436219409)) (node (lf 13624713411) (lf 1026937270387376212) (lf 13624713411) (lf 13624713411)) (node (lf 6510338127) (lf 999873890375827464) (lf 6510338127) (lf 6510338127)) (lf 3293511)) (node (node (lf 12819095707) (lf 1008900880973791272) (lf 12819095707) (lf 12819095707)) (node (lf 119310502125765) (lf 1130507969470382092) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577781927) (lf 882806692101259286) (lf 16577781927) (lf 16577781927)) (lf 3408249)) (node (node (lf 94569476931722) (lf 918828889097732140) (lf 94569476931722) (lf 94569476931722)) (node (lf 16040845519) (lf 1130507971886301232) (lf 16040845519) (lf 16040845519)) (node (lf 1859763) (lf 7453340379872779288612) (lf 1859763) (lf 1859763)) (lf 819749699509993516)))) (node (node (node (node (lf 1138821) (lf 1116987274916986924) (lf 1138821) (lf 1138821)) (node (lf 1062944631225090188) (lf 1026915280154820652) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1744981) (lf 138001460625470) (lf 1744981) (lf 1744981)) (node (lf 16577781975) (lf 891813892429758502) (lf 16577781975) (lf 16577781975))) (node (node (lf 81000833945388945089052676) (lf 117656804737110) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7010591510958326464662) (lf 8486511190180933402696) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136904298930391) (lf 7969741112153366380552) (lf 136904298930391) (lf 136904298930391)) (node (lf 3293473) (lf 882809985938522174) (lf 3293473) (lf 3293473))) (node (node (lf 3691241495) (lf 7822320292945868685340) (lf 3691241495) (lf 3691241495)) (node (lf 117111747322053) (lf 1117015860944044122) (lf 117111747322053) (lf 117111747322053)) (node (lf 12986944728738600517712) (lf 6272640659568023879692) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359063)) (node (node (lf 12013854883) (lf 1026932871938015272) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385855918090) (lf 1130494776270176282) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030076604459) (lf 7453223280784909303834) (lf 61030076604459) (lf 61030076604459)) (lf 85771235328007))) (node (node (node (lf 872488965) (lf 100064887128118) (lf 872488965) (lf 872488965)) (node (lf 11745452199) (lf 8486421108292781178934) (lf 11745452199) (lf 11745452199)) (node (lf 52232775720983) (lf 1130525566756962392) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056429) (lf 972868784883367974) (lf 2056429) (lf 2056429))) (node (node (lf 647199) (lf 1035951066443415563) (lf 647199) (lf 647199)) (node (lf 1414164371881738266) (lf 9150548943038434689100) (lf 1414164371881738266) (lf 1414164371881738266)) (node (lf 50033349713947) (lf 882806691161735176) (lf 50033349713947) (lf 50033349713947)) (node (lf 3309867) (lf 999907975236288582) (lf 3309867) (lf 3309867))) (node (node (lf 50029725442067) (lf 8412670146501176623132) (lf 50029725442067) (lf 50029725442067)) (node (lf 56630687883331) (lf 137998776573974) (lf 56630687883331) (lf 56630687883331)) (node (lf 15504007331) (lf 7453340366678639755276) (lf 15504007331) (lf 15504007331)) (lf 3375461)) (node (node (lf 125905692565637) (lf 136347495645224) (lf 125905692565637) (lf 125905692565637)) (node (lf 59928551710733) (lf 1130512369127571492) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906480301) (lf 999900282681540634) (lf 15906480301) (lf 15906480301)) (lf 1008892087766876188))) (node (node (node (lf 73735) (lf 1035937874518523976) (lf 73735) (lf 73735)) (node (lf 11879686289) (lf 100062672404534) (lf 11879686289) (lf 11879686289)) (node (lf 122609976533143) (lf 6493929528659879837704) (lf 122609976533143) (lf 122609976533143)) (node (lf 3285391) (lf 909820588586516522) (lf 3285391) (lf 3285391))) (node (node (lf 1695919) (lf 774704900767809564) (lf 1695919) (lf 1695919)) (node (lf 1556664) (lf 8265105231896812109908) (lf 1556664) (lf 1556664)) (node (lf 6241755165) (lf 8191237149027105013768) (lf 6241755165) (lf 6241755165)) (lf 3440955)) (node (node (lf 1302559) (lf 9150593952646429409308) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 74774643081224) (lf 1646665) (lf 1646665)) (node (lf 56631493189671) (lf 7453223278585886048278) (lf 56631493189671) (lf 56631493189671)) (lf 3285391)) (node (node (lf 26940786663461) (lf 7896107278036934131756) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449747535) (lf 1130500274902138922) (lf 7449747535) (lf 7449747535)) (node (lf 974899) (lf 7969759141945038684196) (lf 974899) (lf 974899)) (lf 9328869416))) (node (node (node (lf 109960827576452) (lf 963886877818667092) (lf 109960827576452) (lf 109960827576452)) (node (lf 12349489316) (lf 918844282260521032) (lf 12349489316) (lf 12349489316)) (node (lf 5973401673) (lf 6125057697579801018376) (lf 5973401673) (lf 5973401673)) (node (lf 3162383) (lf 909834889216999492) (lf 3162383) (lf 3162383))) (node (node (lf 1204243) (lf 774704903854850076) (lf 1204243) (lf 1204243)) (node (lf 14161600707) (lf 1117009263874359380) (lf 14161600707) (lf 14161600707)) (node (lf 105784551419033653416149022) (lf 5682272791614206427148) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3195211)) (node (node (lf 14966841503) (lf 900819985864507432) (lf 14966841503) (lf 14966841503)) (node (lf 119310502125705) (lf 1130525561656688652) (lf 119310502125705) (lf 119310502125705)) (node (lf 9076870067985174806694) (lf 972878684648833046) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506553)) (node (node (lf 26941055131661) (lf 8412670155297269645356) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553310987325458780586000) (lf 138000521101360) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 958565) (lf 7969885242734605287460) (lf 958565) (lf 958565)) (lf 918828891312324652)))) (node (node (node (node (lf 1138823) (lf 954863185889493046) (lf 1138823) (lf 1138823)) (node (lf 3288719399) (lf 1116987273641803820) (lf 3288719399) (lf 3288719399)) (node (lf 12544308438262509879364) (lf 138001863278660) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2039929) (lf 999900283486847014) (lf 2039929) (lf 2039929))) (node (node (lf 112711552868493) (lf 125353654517850) (lf 112711552868493) (lf 112711552868493)) (node (lf 9076653869361651826838) (lf 1035937872572366920) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136903762026697) (lf 828755799051681800) (lf 136903762026697) (lf 136903762026697)) (node (lf 3227941) (lf 7969903271426765963326) (lf 3227941) (lf 3227941))) (node (node (lf 118209782210711) (lf 8412616103305648078876) (lf 118209782210711) (lf 118209782210711)) (node (lf 125908377247941) (lf 126450951569498) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101313244) (lf 7969741114352389636108) (lf 15101313244) (lf 15101313244)) (lf 3391835)) (node (node (lf 8338730055520019054755) (lf 963886874261880872) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 927853687049044106) (lf 138001058578458) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1941613) (lf 6494019610548032061466) (lf 1941613) (lf 1941613)) (lf 126452897726475))) (node (node (node (lf 4630618117) (lf 918844284206678088) (lf 4630618117) (lf 4630618117)) (node (lf 16040452263) (lf 8412670160794827784246) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038939215151126) (lf 6051162634893771505672) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986864223) (lf 7969786166841337839658) (lf 7986864223) (lf 7986864223))) (node (node (lf 1187975) (lf 1117015862219309152) (lf 1187975) (lf 1187975)) (node (lf 499757) (lf 112157300310092) (lf 499757) (lf 499757)) (node (lf 12765561280206010400794) (lf 972878683709308936) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3522861) (lf 1071967769371213898) (lf 3522861) (lf 3522861))) (node (node (lf 85232590831888008332066826) (lf 963856088204754972) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 98531217821735768226848774) (lf 1130480481410842632) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13134604257418382426180) (lf 7969876222341210996748) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3506533)) (node (node (lf 30239321546787) (lf 1117018059967332392) (lf 30239321546787) (lf 30239321546787)) (node (lf 100344827939109294114897932) (lf 1130534359360454692) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449960495) (lf 909811792493494298) (lf 7449960495) (lf 7449960495)) (lf 1116978477548142603))) (node (node (node (lf 1122439) (lf 954875280248963148) (lf 1122439) (lf 1122439)) (node (lf 1466419) (lf 1008906379203444790) (lf 1466419) (lf 1466419)) (node (lf 9076770979996205891734) (lf 7453160220494521352200) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3449251) (lf 972878686393663536) (lf 3449251) (lf 3449251))) (node (node (lf 139277) (lf 954848888546983964) (lf 139277) (lf 139277)) (node (lf 4765294659) (lf 1008922871206723668) (lf 4765294659) (lf 4765294659)) (node (lf 14832804045) (lf 7969885227341442498568) (lf 14832804045) (lf 14832804045)) (lf 3350935)) (node (node (lf 778271) (lf 9150620974244193681436) (lf 778271) (lf 778271)) (node (lf 48933703852103) (lf 1130534357481406472) (lf 48933703852103) (lf 48933703852103)) (node (lf 13208400238163494748198) (lf 7453232285785140805654) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3359091)) (node (node (lf 1333088032240467976) (lf 8486403088396713525292) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 6375989319) (lf 1130512369530224682) (lf 6375989319) (lf 6375989319)) (node (lf 2056439) (lf 7453277329477995986980) (lf 2056439) (lf 2056439)) (lf 125353654517800))) (node (node (node (lf 352267) (lf 1035944471588290644) (lf 352267) (lf 352267)) (node (lf 34638307581975) (lf 8265096218100487585864) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510288981) (lf 7231862342004387381256) (lf 6510288981) (lf 6510288981)) (node (lf 3293455) (lf 909835988728627270) (lf 3293455) (lf 3293455))) (node (node (lf 1466515) (lf 774704904928591900) (lf 1466515) (lf 1466515)) (node (lf 1613893) (lf 117654858448982) (lf 1613893) (lf 1613893)) (node (lf 1008928926440472734) (lf 7231799293808627335180) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3457357)) (node (node (lf 6509797393) (lf 100062672109608) (lf 6509797393) (lf 6509797393)) (node (lf 13490495625) (lf 1130494776001740822) (lf 13490495625) (lf 13490495625)) (node (lf 1892553) (lf 7305793441184017317910) (lf 1892553) (lf 1892553)) (lf 3375485)) (node (node (lf 26941055082509) (lf 963864884297777196) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396644407632368042000) (lf 138001461477438) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8121147495) (lf 828755801064947750) (lf 8121147495) (lf 8121147495)) (lf 963864887586111532))))) (node (node (node (node (node (lf 548869) (lf 1026915282100977708) (lf 548869) (lf 548869)) (node (lf 97318390292645) (lf 1035922479141044268) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107619411) (lf 138003206307928) (lf 6107619411) (lf 6107619411)) (node (lf 974903) (lf 8781415882289246978086) (lf 974903) (lf 974903))) (node (node (lf 1663115) (lf 117656804606038) (lf 1663115) (lf 1663115)) (node (lf 11437512780695877238806) (lf 8265105225299742343240) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510288969) (lf 8781388844198808289288) (lf 6510288969) (lf 6510288969)) (node (lf 3277083) (lf 972888582535184458) (lf 3277083) (lf 3277083))) (node (node (lf 1745043) (lf 819740900128636956) (lf 1745043) (lf 1745043)) (node (lf 55531042086981) (lf 9150593984532266614870) (lf 55531042086981) (lf 55531042086981)) (node (lf 1843297) (lf 6272586616372495335436) (lf 1843297) (lf 1843297)) (lf 3260753)) (node (node (lf 2885984291) (lf 1008916274136809512) (lf 2885984291) (lf 2885984291)) (node (lf 50032947060803) (lf 1130511268676403222) (lf 50032947060803) (lf 50032947060803)) (node (lf 2040009) (lf 7969885235038023893014) (lf 2040009) (lf 2040009)) (lf 3506557))) (node (node (node (lf 1335435) (lf 1008906381418037302) (lf 1335435) (lf 1335435)) (node (lf 7449468971) (lf 8412616117599299239990) (lf 7449468971) (lf 7449468971)) (node (lf 121510599237829) (lf 1130525565549002822) (lf 121510599237829) (lf 121510599237829)) (node (lf 16712130777) (lf 882796791798988838) (lf 16712130777) (lf 16712130777))) (node (node (lf 6346382602072256233604) (lf 9329000538) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 2039993) (lf 8265096220299510841420) (lf 2039993) (lf 2039993)) (node (lf 1117015867454570696) (lf 8781415865796572561416) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3309863) (lf 7969885260326791331908) (lf 3309863) (lf 3309863))) (node (node (lf 7896026205551422750854) (lf 918820091930968092) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8412634141899923931268) (lf 9150612004428334268512) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7181475939) (lf 7969759128750899150860) (lf 7181475939) (lf 7181475939)) (lf 3211615)) (node (node (lf 55528357404677) (lf 1008923970718318632) (lf 55528357404677) (lf 55528357404677)) (node (lf 1679437) (lf 137999044706330) (lf 1679437) (lf 1679437)) (node (lf 7315693613) (lf 8191120065332397817882) (lf 7315693613) (lf 7315693613)) (lf 819740903416971292))) (node (node (node (lf 1155205) (lf 109960223211592) (lf 1155205) (lf 1155205)) (node (lf 11215841098488869093392) (lf 8412679167994082541622) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135804653084887) (lf 7305541231908302716936) (lf 135804653084887) (lf 135804653084887)) (node (lf 210014640521278) (lf 999900283755282474) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1433739) (lf 1117018061242564708) (lf 1433739) (lf 1433739)) (node (lf 516143) (lf 9150593979034708475980) (lf 516143) (lf 516143)) (node (lf 6241869901) (lf 7453340364479616499720) (lf 6241869901) (lf 6241869901)) (lf 3326257)) (node (node (lf 1286173) (lf 1026906483659063324) (lf 1286173) (lf 1286173)) (node (lf 127008023044291) (lf 1130496974085505032) (lf 127008023044291) (lf 127008023044291)) (node (lf 15906676963) (lf 6272586621870053474326) (lf 15906676963) (lf 15906676963)) (lf 3457383)) (node (node (lf 88859811120685952419553286) (lf 7822239236948668891180) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1062970472097464460) (lf 1130511269750145062) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1958065) (lf 7305658340891777351716) (lf 1958065) (lf 1958065)) (lf 100064618266664))) (node (node (node (lf 2751537157) (lf 1026932874555457612) (lf 2751537157) (lf 2751537157)) (node (lf 1466515) (lf 9150620988537844842550) (lf 1466515) (lf 1466515)) (node (lf 48934106603593) (lf 6272586614173472079880) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227913) (lf 891809488611885104) (lf 3227913) (lf 3227913))) (node (node (lf 5435957257) (lf 85769020833820) (lf 5435957257) (lf 5435957257)) (node (lf 5570650179) (lf 8486511196778003169364) (lf 5570650179) (lf 5570650179)) (node (lf 53332690034775) (lf 8191264170624869285896) (lf 53332690034775) (lf 53332690034775)) (lf 3162439)) (node (node (lf 6375596055) (lf 954857684640038952) (lf 6375596055) (lf 6375596055)) (node (lf 48933166948361) (lf 1130496974353940492) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911047) (lf 7969759134248457289750) (lf 16040911047) (lf 16040911047)) (lf 3539315)) (node (node (lf 90068884478223274941366282) (lf 8265060173910305767468) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714443) (lf 1130525563669954602) (lf 16040714443) (lf 16040714443)) (node (lf 2056403) (lf 972878685588357156) (lf 2056403) (lf 2056403)) (lf 136347495235595)))) (node (node (node (node (lf 548899) (lf 94567328989228) (lf 548899) (lf 548899)) (node (lf 130304007577765) (lf 1008900881645305900) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430134467) (lf 1130512370872401982) (lf 14430134467) (lf 14430134467)) (node (lf 16712130791) (lf 7969786164642314584102) (lf 16712130791) (lf 16712130791))) (node (node (lf 42334217674757) (lf 1026938369496236039) (lf 42334217674757) (lf 42334217674757)) (node (lf 101717107859607) (lf 1026930672914874440) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441764553) (lf 7305658325498614562824) (lf 119311441764553) (lf 119311441764553)) (node (lf 3178785) (lf 1071978769453793374) (lf 3178785) (lf 3178785))) (node (node (lf 116558702723204) (lf 819740901202378780) (lf 116558702723204) (lf 116558702723204)) (node (lf 117111478853827) (lf 1026943867054456922) (lf 117111478853827) (lf 117111478853827)) (node (lf 6510338137) (lf 6272631652368769122316) (lf 6510338137) (lf 6510338137)) (lf 3424597)) (node (node (lf 12013838499) (lf 954875276826345512) (lf 12013838499) (lf 12013838499)) (node (lf 58829979607107) (lf 1130525562327777302) (lf 58829979607107) (lf 58829979607107)) (node (lf 59930565173323) (lf 6272631660065350516762) (lf 59930565173323) (lf 59930565173323)) (lf 3408255))) (node (node (node (lf 1597603) (lf 1035927978913873974) (lf 1597603) (lf 1597603)) (node (lf 11879702699) (lf 918834385582129206) (lf 11879702699) (lf 11879702699)) (node (lf 990910679573217476) (lf 1130534361910591562) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 892989) (lf 7969885243834116915238) (lf 892989) (lf 892989))) (node (node (lf 7527046286980775231620) (lf 136348770959450) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228210715) (lf 9150539935839179931724) (lf 4228210715) (lf 4228210715)) (node (lf 51133398212635) (lf 7453277314084833198088) (lf 51133398212635) (lf 51133398212635)) (node (lf 3457321) (lf 8781623064364780814404) (lf 3457321) (lf 3457321))) (node (node (lf 729097) (lf 9150503880653881835548) (lf 729097) (lf 729097)) (node (lf 1630279) (lf 9150621013826612281444) (lf 1630279) (lf 1630279)) (node (lf 15369789635) (lf 909828289194442764) (lf 15369789635) (lf 15369789635)) (lf 3408225)) (node (node (lf 15369281699) (lf 125351037190184) (lf 15369281699) (lf 15369281699)) (node (lf 44535388921869) (lf 1130496975964553252) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941677) (lf 909828290133966874) (lf 1941677) (lf 1941677)) (lf 954848892238331932))) (node (node (node (lf 1613957) (lf 1008916276754251848) (lf 1613957) (lf 1613957)) (node (lf 1369121227708629008) (lf 1008906378532306998) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 135804250415255) (lf 5682272789415183171592) (lf 135804250415255) (lf 135804250415255)) (node (lf 3219847) (lf 7453367404769078444074) (lf 3219847) (lf 3219847))) (node (node (lf 1695879) (lf 1117019160754192486) (lf 1695879) (lf 1695879)) (node (lf 12819308721) (lf 9150621000632472748108) (lf 12819308721) (lf 12819308721)) (node (lf 6510321693) (lf 7453367386077380771848) (lf 6510321693) (lf 6510321693)) (lf 3522871)) (node (node (lf 10537361549) (lf 8412724189696705167388) (lf 10537361549) (lf 10537361549)) (node (lf 8486466154191170060422) (lf 1130511267736879112) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15369543845) (lf 8191048005539336503318) (lf 15369543845) (lf 15369543845)) (lf 3441003)) (node (node (lf 1035923583015338118) (lf 9150404810258172526636) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436465227) (lf 1130522264866586662) (lf 5436465227) (lf 5436465227)) (node (lf 958547) (lf 828755800930730020) (lf 958547) (lf 958547)) (lf 116557292929064))) (node (node (node (lf 79174032212100) (lf 1117004865827602443) (lf 79174032212100) (lf 79174032212100)) (node (lf 1515699) (lf 918844281186779208) (lf 1515699) (lf 1515699)) (node (lf 66526963769431) (lf 693629114774667272) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244301) (lf 999903583229689918) (lf 3244301) (lf 3244301))) (node (node (lf 9731940489) (lf 7527046286976412385308) (lf 9731940489) (lf 9731940489)) (node (lf 14161584323) (lf 9150611997831264501844) (lf 14161584323) (lf 14161584323)) (node (lf 6376087639) (lf 1071931485487497224) (lf 6376087639) (lf 6376087639)) (lf 3342663)) (node (node (lf 14966579355) (lf 1026915279751708712) (lf 14966579355) (lf 14966579355)) (node (lf 13490512069) (lf 1130512367516958732) (lf 13490512069) (lf 13490512069)) (node (lf 15503777959) (lf 891813891356016662) (lf 15503777959) (lf 15503777959)) (lf 3424633)) (node (node (lf 95668988559498) (lf 9150503889449974857772) (lf 95668988559498) (lf 95668988559498)) (node (lf 1071978770998051014) (lf 1130511270421233712) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1728691) (lf 7969849213937586257956) (lf 1728691) (lf 1728691)) (lf 900814492534374444)))) (node (node (node (node (lf 1204357) (lf 900819990092513334) (lf 1204357) (lf 1204357)) (node (lf 1062946280693858444) (lf 9150611975841031946284) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 51133264076869) (lf 1130522266477199422) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577781943) (lf 909828290939273254) (lf 16577781943) (lf 16577781943))) (node (node (lf 81000834017446539126980612) (lf 117657073172566) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9076653869361651925158) (lf 1008916274808094792) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136903762043081) (lf 8191102041038283653128) (lf 136903762043081) (lf 136903762043081)) (node (lf 3326241) (lf 7453376422963449479230) (lf 3326241) (lf 3326241))) (node (node (lf 5838921751) (lf 7896107269240841109532) (lf 5838921751) (lf 5838921751)) (node (lf 125907840344261) (lf 1035953265466703962) (lf 125907840344261) (lf 125907840344261)) (node (lf 123710025212121) (lf 828753600296828940) (lf 123710025212121) (lf 123710025212121)) (lf 3424599)) (node (node (lf 15235080355) (lf 1035940071326973992) (lf 15235080355) (lf 15235080355)) (node (lf 99740291233317385788735498) (lf 765696606900404250) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13355938164705535475786) (lf 6272640667264605274138) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 9328459783))) (node (node (node (lf 2483101701) (lf 1116992772206690358) (lf 2483101701) (lf 2483101701)) (node (lf 12819226795) (lf 918834386655871030) (lf 12819226795) (lf 12819226795)) (node (lf 48934106488855) (lf 1130534362850115672) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056413) (lf 8191327237512327004198) (lf 2056413) (lf 2056413))) (node (node (lf 647215) (lf 123154631311456) (lf 647215) (lf 647215)) (node (lf 1414164371881672730) (lf 1008918473160212556) (lf 1414164371881672730) (lf 1414164371881672730)) (node (lf 12765570287955625001034) (lf 891813890416492552) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3326251) (lf 1071965570347958342) (lf 3326251) (lf 3326251))) (node (node (lf 6107144219) (lf 8486457122796149047324) (lf 6107144219) (lf 6107144219)) (node (lf 98530627489893313900199942) (lf 137999045009434) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1035953273856082082) (lf 855760900383555596) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3391845)) (node (node (lf 15369281669) (lf 1026943867054456872) (lf 15369281669) (lf 15369281669)) (node (lf 44535388872717) (lf 1130514568150859812) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 7453340374375221149722) (lf 1957999) (lf 1957999)) (lf 1026906486276390940))) (node (node (node (lf 188423) (lf 1035937872303685643) (lf 188423) (lf 188423)) (node (lf 1450157) (lf 1116992771199811638) (lf 1450157) (lf 1450157)) (node (lf 9076798002144061571270) (lf 828744803935240200) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3318163) (lf 7969903260431649685546) (lf 3318163) (lf 3318163))) (node (node (lf 7600842271574581133446) (lf 819740897712603164) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1556656) (lf 8412679184486756958292) (lf 1556656) (lf 1556656)) (node (lf 15101305045) (lf 8781532959386884407304) (lf 15101305045) (lf 15101305045)) (lf 3473723)) (node (node (lf 253979) (lf 8486529180390187106332) (lf 253979) (lf 253979)) (node (lf 44535120453701) (lf 137997836746760) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029808136231) (lf 7969732112650693017622) (lf 61029808136231) (lf 61029808136231)) (lf 3309935)) (node (node (lf 22542605918217) (lf 900814489514475564) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302214727) (lf 138001058709546) (lf 5302214727) (lf 5302214727)) (node (lf 811091) (lf 8781415881189735350308) (lf 811091) (lf 811091)) (lf 123154362794024))) (node (node (node (lf 1138699) (lf 116557561413716) (lf 1138699) (lf 1138699)) (node (lf 1499191) (lf 9150503904843137646664) (lf 1499191) (lf 1499191)) (node (lf 8120901719) (lf 6272631650169745866760) (lf 8120901719) (lf 8120901719)) (node (lf 3211535) (lf 107764488208452) (lf 3211535) (lf 3211535))) (node (node (lf 1812127763) (lf 8264916049926136627228) (lf 1812127763) (lf 1812127763)) (node (lf 15235342531) (lf 1008923970718351446) (lf 15235342531) (lf 15235342531)) (node (lf 123710025162959) (lf 6051207673089068548108) (lf 123710025162959) (lf 123710025162959)) (lf 3244363)) (node (node (lf 999903581552459926) (lf 918834384642424872) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 13490512009) (lf 1130534357749841932) (lf 13490512009) (lf 13490512009)) (node (lf 1892581) (lf 999900282413105174) (lf 1892581) (lf 1892581)) (lf 3539321)) (node (node (lf 33538124898341) (lf 8486457131592242069548) (lf 33538124898341) (lf 33538124898341)) (node (lf 12396576851988690042896) (lf 1130522265537675312) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 958549) (lf 7969903257133114802212) (lf 958549) (lf 958549)) (lf 954857688062918700)))) (node (node (node (node (lf 1204359) (lf 963870384875814966) (lf 1204359) (lf 1204359)) (node (lf 4228259887) (lf 7527172402059630149686) (lf 4228259887) (lf 4228259887)) (node (lf 12544308438262711230532) (lf 1130534361507938372) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1693419988264583256) (lf 1071957877524906022) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 95118293049477) (lf 126452897726554) (lf 95118293049477) (lf 95118293049477)) (node (lf 9076653868811560468630) (lf 9150620998433449492552) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9150593986187843240136) (lf 7010528434717234380808) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3162407) (lf 8191264200311683235902) (lf 3162407) (lf 3162407))) (node (node (lf 819742003734659206) (lf 900805694495195164) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 125907840311429) (lf 1117019159478976602) (lf 125907840311429) (lf 125907840311429)) (node (lf 15101313240) (lf 828755799320117260) (lf 15101313240) (lf 15101313240)) (lf 3440987)) (node (node (lf 1351717) (lf 116554273030184) (lf 1351717) (lf 1351717)) (node (lf 927853687049044106) (lf 1130507970409906202) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315742821) (lf 828755800259641370) (lf 7315742821) (lf 7315742821)) (lf 85770966990876))) (node (node (node (lf 9463472261) (lf 954873081225707592) (lf 9463472261) (lf 9463472261)) (node (lf 16040583343) (lf 8486457137089800208438) (lf 16040583343) (lf 16040583343)) (node (lf 122610110882003) (lf 6272523563778688778248) (lf 122610110882003) (lf 122610110882003)) (node (lf 7986864191) (lf 855785095679164458) (lf 7986864191) (lf 7986864191))) (node (node (lf 1302673) (lf 1035953267681312868) (lf 1302673) (lf 1302673)) (node (lf 499741) (lf 1117004865827717196) (lf 499741) (lf 499741)) (node (lf 12765570287405265141786) (lf 999900281473581064) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3178801) (lf 8781623067663315697738) (lf 3178801) (lf 3178801))) (node (node (lf 711654513434574986) (lf 8265105201110486532124) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 98531217821735768159698950) (lf 1130485978969063432) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13134604257418382426148) (lf 8781532961585907662860) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3539301)) (node (node (lf 30239724216359) (lf 1117019159478976552) (lf 30239724216359) (lf 30239724216359)) (node (lf 112713566560397) (lf 1130496976098770982) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449927727) (lf 7969903251635556663322) (lf 7449927727) (lf 7449927727)) (lf 1116978478823964700))) (node (node (node (lf 1237127) (lf 954875280517398604) (lf 1237127) (lf 1237127)) (node (lf 450611) (lf 9150593966940080570422) (lf 450611) (lf 450611)) (node (lf 9076798002144061472918) (lf 675614716265152520) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3514795) (lf 1071957878195994672) (lf 3514795) (lf 3514795))) (node (node (lf 3288473613) (lf 85767947091996) (lf 3288473613) (lf 3288473613)) (node (lf 5033730115) (lf 1026937269984641108) (lf 5033730115) (lf 5033730115)) (node (lf 14832803997) (lf 8191246156226359771144) (lf 14832803997) (lf 14832803997)) (lf 3547567)) (node (node (lf 2080595991) (lf 1116978477548781596) (lf 2080595991) (lf 2080595991)) (node (lf 44535120453641) (lf 1130485979237498892) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911075) (lf 7969741119849947774998) (lf 16040911075) (lf 16040911075)) (lf 3391859)) (node (node (lf 1333091880732508168) (lf 900814490588217388) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 7449731143) (lf 1130514568553513002) (lf 7449731143) (lf 7449731143)) (node (lf 2023651) (lf 7969786163542802956324) (lf 2023651) (lf 2023651)) (lf 126450682626059))) (node (node (node (lf 614411) (lf 1035944469373550603) (lf 614411) (lf 614411)) (node (lf 65425170161703) (lf 8412670170690432434248) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526426865737) (lf 7305649318299359805448) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326223) (lf 108863999836230) (lf 3326223) (lf 3326223))) (node (node (lf 1728659) (lf 9150359765465805717532) (lf 1728659) (lf 1728659)) (node (lf 55531042021443) (lf 1117010363385856086) (lf 55531042021443) (lf 55531042021443)) (node (lf 123160269340830) (lf 7453160222693544607756) (lf 123160269340830) (lf 123160269340830)) (lf 3490125)) (node (node (lf 794641) (lf 1116992771199516712) (lf 794641) (lf 794641)) (node (lf 14564270217) (lf 1130496975025029142) (lf 14564270217) (lf 14564270217)) (node (lf 16711999689) (lf 7453367393773962166294) (lf 16711999689) (lf 16711999689)) (lf 3391869)) (node (node (lf 90673421238059478307651620) (lf 8265105209906579554348) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1728595) (lf 138001998348358) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 7010528451209908797478) (lf 8121147479) (lf 8121147479)) (lf 94564040146951))))))
set_option maxRecDepth 524288 in
private def p29142 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbc7c0865b1f3e02fc069815502ea02ac05383a5074e051c00481711e9900260158f8103060064030807d044e3e5c02b80091f462e6c5fc8bf301ee0f842598595072a3e4409e4fa383b607cc327806f16a5193e113807d07b616540f386b10c9e19dc07480b880132ec45c98bbb176e03dc07480089f3f08ec166828b05b13e5e31a823b1ede08447c282cd05160a4c5c14f8580563e0401780d302ea05c41d28b8116f62de45c58b8f03e616542598a089e9b3d345bf465b8f8217a432d87ff851609d232dc02b1f0200bc00c8635047602047b7821103760b0c7b182cd0156029c069815502ea05c41d38147074a196c5c08b7f171e2dec5bc8b8b044201f407483e1096607cc3ff8f708cb718d410880571e9a3ddc2ca865b12f93dde113807d17e62edc61681f301d20f847b8465b8b2a25c44d982bd04be181c14186cb0cb61b4c15a84b3177607cc5fc4f4d97aa2e645f38bdf01d2088403d80f700130f8425980088f8318d43e08f9701023d347b6823b1f0a08447b7c19303dd3db67a68bbd1f2e3dbc5e98f6d03ae3e7a7b6cf771ed93e8613b8f9c9edb3db47c28bfa9f3f2d747c5c03f1ded3db67a68bd31f2e02043e081f10c6a0904108823703de00ac7c08bab00f63db40748f4e9edb08dc7cb808103de00847b783cd1ed2035c0ba8c389e9f087402c8f709e9b3e5c7b787c103e2082c106804917d22fec03e821b1e9a032c0aa817502e230e45c88f6900ae03a47a78bd31ee207640378b5c9e9f018411d818b1e9e07327a6cf8b019a3d347cf8b5c9e9b3e2c0668f6d02523d327cfcf9700923dbc0374f9d848e3c440e14f8b9f2e1f0410680491ede0b647c58ef716b93e6e0268f1c9f331dec3424f978f823e147cac6350426085c04282371f253dbe3e086350176030412a8f6f0426085c7c9c18d03dd3dbe3e0825517f63d8c06180bb03e2027407783a118660b645ae8c2f1eee0a2c02a807f17a608740ec8f6e9ddf0e9c78b83bf1852307c619805b07a20b741ab868718720f9428085050a0e10c477746f98ef21b9a343c3d100b6058c05c86750cf2192c32987010dd60fd427383368cab1dec33b4009827a1a14343864f0caa19dc37c80b900120e423e0c7c118153e4634387550df1050604181409f1f0b3411982d89f1b17a42ee805f00c20a6c7b24f8b9f1605c47c44f8b859a0a347c4c12917213e060b68f529edb04a45c889fd81f2047a3e0c7c11ef62fa41678bfb03e609cc5de47c193fa302c1508f65059a1f040608f6c93fb3e044fe4f6d847608cc5e98bfb03b207545ae8bbd008601ba4fec8010ffe3ddc7bd8be90bce177405f817502e205b461c8b91175603dc7b68c2f1e2e30a4230843913f93e1e3c6875c9f0b0b3c6054f7b810a3dea781c0871e053e0e32b86a69f0318dc2f385dd02ea05c40b68c39175613bc27484b3185e3c5c230851d13fd1f0e01f806e8e9b1e043a647c1981625c43e28f7b17d207943e087c31eee0b3c5fd8f6f18653dfe146811e9efb1a9c05c86570cf93dee11b81ea9ef30dec7ae4f7782aa055c0ac8bab17223dce0418f729eeb06240e14f4d9e9a2e427b9c10102893dc612380b90d7e1de433a4f6f81da091c35f864b0cea02e41e783d11ecd3db65d58f6d1ed201ec2598a0903ca04f4342864f0cee02e40758c329edb051c0a48b771ed7011c0534f6987ba0f647b3cc291e2e30ba7b2c0cb019a0b327b1c0bf01820b327b0c06104763d7e0c581cc9ebb01740394f5b80c208ec0c581ce9eb303cc16c4f578bf61914763861e9eab018c1758f509ea7020c0a24ec98bf63b227a8c5e70bba0d341a783e908b53d3e1458c0a9e9b0a3460546cf862a137421746618cc21b3a0cbc4910c5506560ca81970be13cae2708f2a9e97106c38986230cbf197c3ba46638ed6198c3c58f498bf6191a7a3c613054a18aa7a2c18f00613d0e0c6804903713d0630386468d931e343644f3f8a2a1c343c0872e9e7b17cc7734f3b88da0ccc75d4f39822e0a1279bc5ad0c751d863b085da8e1f1dc43874f35809a06e2799c7230e661b6238dc78d0e35197632e86cd05093cc638587158f1a1c52797c25b04a6035a796c02b005a14da795c09b02a53ca630684711e4f045c21e4f25846a07a2791c4dd0b620c741e04f21802e00b41924f1f846e07a278ec05d01e601ba78dc05d1e330dfc039439d85e60e7278bc08707c60bcc1d24f158ac217c2789c2491e231a7c3bc86be9e1f02fc06185009e1b0d342b0856b0be13c2e06480cf00613c2631987390ee21e0a0c7c18f032217c2783c06307c60d2a782c08716b63c0e1f283a49e03184427d4eff87da035a77ec0ff08253bee26c83c69df3177c2f5845a9def01740374ef581f2043a779c4d907953bc602e837d00e13bbe19b83f51ddb1b9c22fc7790e010e7604383e30739116622f85e108b113fe5a984b316b513ee27f80d309f53bae20784110bde09d4774c1b7035e00c2773c6010912188a772c5e71dc7138431d4ee1896e18cc38d8edf8f1a1df276ec5f30c4214fc76dc76d0e6f1e0439b4ed983fe3b5e31986bb0eb61e1276ac5e71da716d4768c4d90c753b3e263838b09793b3626184b89d9717cc2fd85750b6e3b2631086451d8f1dac762c78d0f153b0e2f986010c451036205840d00613b0626184e7080e12da30fc5f30c3d) (ReplayFast.packedGroup 6 0x40f63f0828f173940de38486dd0ce540d635a872b0ce13f3604080f1041a3f3232cc6590e11408e0c9823503dd3dbe3208b9094bb08c40e64a4b8c4220ce319876d0f021dfa357c75b0d5d1f863f08833013e40dc0418f73203e03ec7a980d101a605bc81c8a4b02520b0c16b8635167a297413e8b451ebe3dbc5a18b47042a07e48114a5d96b62954274903514b9292e2ee85e7171e2cfc035903d14961184162864114522e441a185c294970b14525503d858a13bc52a503b825604bc59f4833858a20ca81bc7e1058640dc5bc812916820174020806f01e60b5a81cc0bf0196196a81bc7e100be03e408f8173175240d45d38511058a297281ac6370a3940ce1a184609e9717cc2018483098a3d2a32fc65f0e253d7e1188f5e9ecb17ec31047e18c4609cc04f85e904ea1f847e28f65059e2e4c5cd81d5200e2e5411f856903a51f862f48275173e020c07d8f5301961f827f4c78f0e3b1e0438e47e18fc22e7c7b18fe90252196c5a047e181f63f140a18f530fc2042405f806f02522d32311c62317f940be07d81448edf1dc43b7501b8cfa02e23f0cb9f1ee62e1204fc09f05860b144be82a105a9027e04f90330fc2239c7f4cfe91f8a2de2473cb830e1b3dcc5ce46d18f021c3204fd033013e188e7e28b9c813f0b3c04f902f0c46406a04fc7e1057a0afc4b888e71f2a026404f806f02523f145a046238bf617cc368878d0ed604ac3115033973e3dcc5c282d70fc204a45a6903181e6196a817d01d054225f2816c3a5182540ae0f78bd8a0532eac813c641175140961678b9ca0470b144e650218c0a13ac3234f7382d63dca80fc08301f6053c0a1501d84be0b1415a501b854e270280ccb990b2a2e92789c0431e2513fe27f8b4089e704e42798ba8871b0e3480ac24105b13f7e07b8fa69e9b086c10e8bbe81eb015c5f38bdd01ea059c7a6464985c200421c6c241071a3f9c11f86491fbe0a2c7bb8b4503b609cc5d64fdf871a09047f39015047e405c8088f7b0ffe0b3406981750b8615a45be8bbf1fbe2f4402b821b1f3e3f861ee83d91fc1405e0b8828d059940561208fe7047e05b48094649871a09047f3901712d608fc31b8fc50c920104023901502a604dc46a501792d608fc31b80d307da0b3428e828b12da13a45e8464992d60e341208fe7047e3f147899015026e235432485c2a02b2e545a0828b02520b340b88b789f8b03ec7c046498c6e09041c68fe712d616dc161810b12ce17dc26284031f8a106c38987330f26192427284e90a3a25b27e2c4830af625ca7b5c0bf018a3daa1c6c38d201a08fc7bbc0411e2701740378073018615f42e1438da02a40347bd80e9071a005c7c087ff1efe3c4c5d7804d1fe10e361c68f771eff017c0b88f7e9eef3dec1c68f810ffe403407490151e262ebc1398ff09e9f3ddc2e14f139ffa2d1a5d7c23f043a01647a783cd0b86154c7898fae871b403411f80e9202a08740dd80591ef600940169017017e034c0ba85c3074a154c082816d014e1ffc1398ff1175e25ac4b88f71071a3f1280bd00d047e404a80ad00d047e0554809c2a1059940460ac815716f1403e2ba8f171f8940361209006a017079c05c86550d6140260218f1aa00f18d42e5500582522de2801c129171540060948b889fff2f7c78b8bdc9ffb04a45bf4ffb80b20884325c0b90cea192c35f824c9ff3021411b81eb03e23d3a7fbc1890aae07227facfa51ee93fce3b486a29fe307540ec8b429fdf1da43334fed96a63c5c5a84fe79fce3fae02f8fe982e20a344fe4fdf81b203945a2805d1fbd3f9e0048b7d025204ac5a28bcf1e3301740208f189fcb03bc0374fe387b60f7c7f0cbcb1e2e2f227d3c05701723e9c08c4fdf81ca037c5a287c316c93f763c686d09fb7034c1664fd99e2e308a5b4c6b116d209227ebcbcb0aae30827eac77b0cd93f4e13b8f749fa32e545d285571e2e2e8a76fc5db0c663b7c3ae478b8c8e18cc76f878a9f9f308c7e38c309f0f14fc2ed8f870e693f3602480a69f971dec3584fa59f4a1a8a7e4c0591f5d3f1e1f48fa89f8b2f2c5a98faf01ca3c4a7e1c157029202e404a8fc18cea1de43354fbf809602aa7dec0350cae01b40e28665001e192c37383389f230f6c1ef8c208cb302e432c867e8caf1a7c353864b0cae19943768f908ca7194c7ddc67901713ee605c86750cf2192c32986650dd63e467c8806c9f6f1da43754fb5841607aa7d9c05900b62f227d8c18303dd3ebe0c481c49f5b00ac0f74fab80b2070c7ba818317aa08dc0f74fa988aa14127d1c59505c212cc1cb464f9e2e309a07ac0f501ee3e045cc40098f82002432782d89f0b2e8c78b8ba49eef0f347cf42478126091c3368b698ef61b0232dc04100dd193e7ca8f7b0476018431b828b1ec60b340e680c501a605540ba816d003200bc0c1818b02a60e9432d864f17362da45d88bd517f22fcc0a484b303f223d2327c057175e3ddc32781f303ea2d8a7bbc057176e3e8c7bb4baf8c6e054c5b38baf17322f7c5f381fd029212cc47a465b82e203147bd8f8516fd002611d80610012062c32d82d89f4f1a047d2c7690cf13e7e05c867d04961b1632b86c49f2f057c0b18b8e9f23001c19c47ff80f601f45cc4009801208ec03085e90ffe07327a6c4390231196e14581cc801318d411d80811ede08443e080190056)) (q (ReplayFast.packedGroup 6 0x2f447f0807b01c6052c5e08f9f03e207ac1578bbe8297171c0a5465981a2052c34f80c500aa1964071907b0b8e2fe4840818303123e1283dc65902961a7c0ec85c717f13e160f78be68cb33e4c06980d10296170c2a98f6f02aa031402a907b0cb2038c7c2908903de00bc0c183a5181601fc5d250898ffe2e640c48c0a9f0b0f641ee8f848cb3038c03d907b1f26052c0aa80550b8e42243258658a113034c06885c3018a0f641ee90832102060c0c481ef1ffd420e2b38bf0a0f7052c0ec85c701c619641e98bf48cb33dbc0a5907f00f63e4c0aa80550cb241ea83fc5c7173541ee06980d10296170c2e3856717e22fd4288905586be0fea7c9c14b166a05c47c98229043a171c5f64f9382962cd40b88bc5043e41520a5cb3502e2052c7b4cf69045608b45e24f6997a608a460d414b81c62cd40b8869f1ede055406880c500aa052c5e98bab183630e47b4807b017219d43bc86991f262fa40f781eb030606340f88bbd03ae41d601b81a89f273dbc1578baa8297038c59a81710d3e3dbc0a58bd118322ea47c9902b855e2f9a327c64f18593e4e7b78ba900f6055406980d10196031402a81ef005e060c0c683a5177630b40eb803707b6302c05c85530aae19d461387791f61052e0718b3502e23e4c0a5902b20f6034483a81d903ae2ec283ac3e102aa015403d80b90cea1de435f81710c8203440628bd917da07ac834c1f1049140ae59a81711ede19045cf414b9f260f847b7815500fa052c5ca8b9b03b2420a7c9c3e101c63dbc0aa80d3018a01547c98f77172a40ac3ff8b99203202e42ca8f17074a19e47e88ba305b60bb43b48ba10dd641a2815cf6f02aa034c06880cb018a01540f79051208600bc0c18b61172601e401a81d70172302c33a85530aae1de45d18fb18cca41fa7c9c3e101c6055402a807b0172052c33a87790cd62cd40b8864100f603440628bd903d641440f8907516d93df63208bd88297038c0a54b798aae41a20a5cb35018a034c0b883e102aa015403d80b90cee1dec34286b10dea052c1d083a71e2e19d43bc87010c823054607851106be0fd20a5c07b07c205543208bc520562cec60984b30b2a079c1ca839705560ac431e814a966b04a47b78b790d3e2e3c06280d301a22cd45bf81ef005e0e945c584b316fa06345bd81d70c6e2e3428e85111359302e7be81c4966b04a434f8b8f1f262df46058f6f16f201ec0aa80d301a201541118b351722170c2a98fb1038a1a9c395867d0172039c5c64fb183b2171c5c04b3582522df4111869f171e3e4c6058f6f16f201ec59a815500aa3ec45c584b30b2a18f415582b101c602e433b877b0d0a1ac437a81e7072a0e5c0a5c5a9001a0b9c1748edf029604f27d8cf6f16f201ec0aa80d3018a015478b83a517120b6c1768557170e0d6c19c86eb0ed219e45afc0e301711a7e0948f6f02ea05cc5c28b7916fa1a7c0ec81d717022dec82190868d3f04a40b98b7d18163dbc5bc807b02ea2e1411480e302aa034c06880550d3e07142a98fb10b862e045c8855717123c5c5c583db017219d43bc866b16bd3ec612082d6981703440628183031207bc5bf469f80aa04a40b98175170a3dbc5bc8b7d01c63ec4114869f0ef21afc844824d181542260b981291ede2de40ba8b850d4e1cac3388b5f96be421e1578b7e96bf3dbc0b98b7900f6038c06880c503d641440f8907516bd3ec603d822902aa034c06880c51f621a9c395867d01720abc5bf81ef005e0e945c583cf1719421678881c6a10708ac02a80e50c95420610e80d301a2170c2a981c51e233c44126507f869a0d54036475f8f021d7c2ed507d8a0e0fea83dc641178940ae06880c50306062481550798862141c27d5075806a41d283bc5530b8541d60a48092a0e72fa48218bbca0e3089410d8beca0df09cc16a4f6f82523dba836c0d301a20f5c1ed8c27187215ce2b985c2a0d708b45f4506986b60ce2833c553039d417628883fa9edf3dcc0b78b8f02da2e1482e8b7d1ede419606980d120bf15a42e1505d82de05b47b9815501a6034402a905f02522e145c780e304523e4c832905d017219e43b486a31f62075c5bd904316fe06240e485530b863dba7d8c0d1018a3dd40e18fb116fd41960b682d6a0c70f847b44fa59f4a071a830c64117d1417e094816d1ee60b145c2505d80fa01e45bf905116bd3e4e1ec83dd17163c5c5c44c0b97da09f45c04655802202e432a864c980f1cac35a48e780aa17a42ee8129025e2e0c4738c0701f2017c0ab90591812302c090812302e20a5a605c431089a2ffc1ee80b90cf21da4375833d0aae171c6054bb197622f540428f92a0af415c5d55043831a410a22fc51108bd416e3bc870107f5416602f81730892048282bc2af17d11b963b486e4a0ab171c5e050538dba1bba828c081041207aa827cfc10171413633b80b888bf0f4c05c83fb08be19d2825c15502824042824cbd5208f0abc5f65045810a408a821c085040e07b2820c4c3080e139c25c4f5f80c23d7a7b2c5f31ec940f611781ee9eef1f841508f768da71e04369500581f63d4a7bbc09f1ee61f842f485dd1f8a0a6204fc7e1013e40f45cd8f77168207645ce8b95051e40127bbd03d0c6a0174020806f01823ddc2e5503f80ba40c281ed0250fc217a42ee903d05420a6281ec7e10bd2177481e82a1052d) (ReplayFast.packedGroup 6 0x4925afc13b096630bc5b88bdf044e418c0b1807b00aa2d7c09d84b3185e2dc45ef8227026619e43b486a32156304c1668277215a3efc5e54b71827612cc617906302c601ec5b890a11f612dc607280db17e641445b850b197962fcc857c1d91ff53ec602a8085204607bc5e58021005e060c0c6822b176e02e40eb80370cea302c3bc85531f623f5a856c0551eea076460082cf17e542ae3208c2ea143033c064813b096630bc831816300f604cc02a902303de2f2c0158183031a08ac5db80b903ae19e43b486a3038609dc08f82cd214209f460950a983b23f62800c3cf00aa0b84800508d80aa40061af83389fb33c447ba4fbf85263f627c8c1f11f7d3dbe02a902303de2f440c682291f222eea5f7c05507ba194c02a86eb0d460ce41ad8bc717de06240ec81c497733dbc05c491f8ef21c041fb468786b63ee2324c1d9181504ee09d90010c9201ec846808707ce0e841d283a705b6247c10c823f182a1a1c2de491f8c6a423404383e7074218dc1d282ed07960b6c00d8023005e0e9c8538f170c9204ec09985c301ae0274078809b0aee15f40dc8ffd2152247c5dc8c15212e2fd2854c5bd176a2fc484bc1f30719423609d8fd982524282324c4b3055e3f64010801d0046033406781ef211904ee09d8139212e192460c823f202e3022324c07b055e2f9c04290230472429c0f78bd1185a060c0c682291776075c01b8c3100aa039c1e78c0b0172154c33b85c30ef60fac3268649184d425e02f8fd9215216f411f8133202e12cc84b808707ce035c12d82d8a15312cc02f8fd92152425c04383e707420e941d382db2156086411f9091182942ae31a84b3212e021c1f383a10c6e0e9417683cb05b60e9c02f813301ae170c078809b0afa247c60a901705b1247e09b835f2122079448f5097982608fc84b50a980be04cc31b86352152021c1f383a1214e0e945ec82ed047e405c1e580d701e20b62854cbdf182608dc84bd01718013f66259813900f60abc7ec8177010a408c11c81ef0306063484b90a7810a08e40f7802f07ce0e9284bc055184230ac5e58bb707d6039c1e9822903ae170c2a98c0a9fb30abc09c83dd096601ec09986370c6a3e4c04383e707420e941d3802f05b60bb41e58fd921222f8411c81eea12301ec343c0e706be1a1a7ecc219043e035c0f780f117a93e4e02a8bdf1856038c0429023047207bc1af8bcb031a08a45db8f918172075c01b8f6f8cf23fbc03646598ae6308a0a5cc3908722e42099c0e302963dbc06980d1026619645d18f170ae6425a59ac3d51fb1196659a8f910cb12cd684886598296411459a865901a2034c099906d0f82089c7c98b87859e2f5a59ac65902963e4c0998b35170e3dbc82287ff02aa015405c90a7059e05c45c150a78cee1dec37a86850ffe0554853813d001a428c1578c0f18363c5c8498c12a14f02fc06281472146429c1578c0f1e2e05246098b6d0b2a011c1ca83a70151429e1578c1aa147428c5ec467f8cfe02e2852c641185942865c784b31715426e6148641184d423e094908197220f6c5c5506da0da08941138c0f0ae6306a836d04517b22f742b9906a970f2e1c8488f9182ea13941578f90a0cf2f741578c0e9f4741ac8334b87970e3e8c800c129171d3e8e5c384b31f463c5c8014fa3826640025c3c14b026641140bb8171055e16f259ac0d301a22cd48318c2720da419259ac573184e0f4c61145bd981e306478b84b3182505de7ff84b317cd04ce7b7814b208a1ffc0aa80550cb2423c0998bab1732428411380b8826704cc59a909b211e19647b7814b208a1ffc0aa8055170e3e8c05c90a5065e17742f3846102ee16f43e04fa3966a426c7c98f6f029641143ff81550cee1dec342813d01ee42045c24b87966a426c84786591ede052c82287ff02aa01545c380b91f4642960ba906797b2089c60d4fa3829641147b781770f82089c7fe4b87a1362e1c27281751f212e1e0948b35211e052c06980d1019603145c784b317160e9483382ed170d2cd684d908f0cb23dbc0a590450ffe055402a811102e22cd45ec8c1b044e02e433b877b0dea42947d18c12a14b3dbc0a590450ffe423c0aa80552136196460d8bd9044e02e406980d1019603147f0c3a520ce0bb4606413382663f822dec22716fe2f9c21c85bd15f93f867f081711f260b3c5c1c12917053f860a3909b211e19647c98f6f029641143ff815500aa2f6460d8227029202e45b686771f9a3dac3bd8bb303e219343588fe0a137423c32c8f6f029641143ff815500aa41ac05c909b2141415e82b82af20f5428e83d8be8a143423c32c814b1ede034c06880cb018a425c1d2906705da2e8284dc14b208a1964157909b17d1427e21584a8a13b0e9c0bd83f4a137424483d509988722e2a84bc14b208a3dbc84acf7720322eaa849c595072d42460a5904502e63ff2835c22520d5419e33c87690dd60b6c017805506b6419c19c508f8cb20f7c1ee8c3902e63e22846c3a517bd422e1678c08a1030b3c5c14fb980aa3ee283dc64117cd419678b8c2ca05b10e47d34fe1829641145ec8f6f0ffe034c0628055006e061c00881e705b616548164f938c6a19642e54f9182522cd27c2cf9118520f5c6174b35983205cc5c2469f8cea02e232cd06502973dbc0aa80d1018a015434f8b3502e23e4c32c8b95178a))) (q (q (ReplayFast.packedGroup 6 0x60c007827704fa07bc19f8b8b019a2dc21c3c07b00aa02e433c87690dd604cc17083871782192406a850508620cdc1af8bcc8c93021433a87790d3207ac0f781f1030606345d6803703b606a21c3c2e1010a015405c86790ed21bac099855720020cfc218850501aa07bc5fa81830c9104d6042807b00aa02e409d8133045e410c34381eb03de07c40c1813520a20e1c61050518c6e3ed61f485050a022d8e2228520870f19dc3bd864d0cea1de4335807b00aa2ed45b78037070d04d603d8055017219dc3bd864d0cea1de43358b63006e3e245e58b6505c204d27c4c0550aae075c6054b638cee1dec32686750ef219ac03d8055176e2d8c1708035026b04d40494bfb845a01ec0b08055017219e43b486eb02662f7c5df8bfb17ba3f1c1f48fb516fd2fee2ab900117c12ef609d84f3026630bc5de8f851f8e3e225decbe9010a408c5e982c31ed2058403d813300aa02e433a86790ef21da433286eb1ff62fec0ec8bbd18523f1c1f48b911f6b141407b827d08623e9a5dec2e1177a0d7c6194bbd810a04cc02a833700da10c401a80370a0a2ddc5de80d51f693fee33c87690d462fa4042902317a60b0c7b4813300aa41cc11781d7030a07bc0e18021005609dc13e811f172113ce1f684f31f7f08f482f44f382660fb428285c716f213cc5dd8fc7088a2dcc60dcbe5025a2dfa5ddcbbb18420f3c6114bbb87ae0f446154b79843e08a45e044f38266171c1f6816100f6015405c86790ed21bac35184f316f22f7433e823920ed2de61f685050862058403d8fc716e62efc0bb8b7e96e708e42b385c28cfb01545e48bdd17e2021411c81ef03b2060c0e244f382660fb4282843100aa3e4c170833f066e154c1af85c304722f820bbc0f704fa3e9a09dc13b02ee13cc78b8c270cfa2eec1578c1902ae30e45bc822707be01ec02a81892116155c7fd8c0a8cfb04ec0bb8c3909e63c5c61383df010e01ec5f3902317a208ac2ab8b730cfa30640b08c1a96e705dc5f380e516e608bc5fc4c1b810e408c5e88c1b1e2e309c7df8fb91ff707645fc4c1b9e2e306c6134fbf9e2e309c043822f1ede306e1af8c3089e705dc2798bbb81ce30c2343c22f20a113ce09d8177187230b41ed8687183213cc5bccbd121160022279c13b02ee30e403d813121162fe40ec84f31ff519f603d813300aa0214811823717a207bc166822b0306063413b8bbb03ae070c353872b0cfa2d7e0ab80b88d0f05dc343904520551a1e0bb902b02ee2f4409d8c3907b601ec0b08055045a02e43438bf903b208b43254687810a19dc3bd864d0cea1de4335817700f60154117905103d607bc5ba81f1030600d41c3cfbf01260e1c09ac135002105de071817702762d7c5bc8c1b0ca6089c831816300f6015405c86750cf21de43b487010dd6424400485bd0d0e3052848c13b20c601ec0b1817716be306c329822700aa02e433c87690dd619d43bc8701216e307e60a8c05859e30125f7c03700d92de65af813b2122307c5bc80e501ce30541198bf496f304ec5af81772122307c329808701aa0e9417682db04323c5c831816300f6015405c86790ed21bac5bc8233215e2fbc2ab8fe696f304ec32980550b7a2f145bc8c0c983f021c06a83a505da0b6c10c8f1720c6058c03d8055183e02e407390a18c8230ca60fc6410cf21da4375906300aa30a460f835b09de0cda848c0e302ee04ec8488653044e2d7c78b906302c601ec02a80b90cea19e43bc87690e0242cc85090ae9fcf3f9c5e150a18d461bac34390a0a15f194c5e490af17e142ce09d906300f6058c0bb90910ca6089c02a80b90cf21da435186eb0cea1de43808b5f1e2e42cc85bcf170d0e42d660782cf17fd42ce8508c229f633ec45e250b184ee0b32850c227026601545e68c150312155c16682770391424609d8b5f02ee306e0b1807b0c82306a777c2ed01e20f2a60dcc1b01ce30ca60dc22520c6015405c86750cf21de43b487010dd63c5c614906318661a1e02a835f010e13bc274833707ea0b6c1d383a282ef04cc7778177208a2f6411d82cd05263ff20bbc13b1dde194c5af808720c6058c03d81771836035410c8237045e0e942de8bc517da0bb42ab80e503b21a1c6064c1b82ee04ec777865316be2dcc60d8f69044208ac5e08fb1859e2f0a60dc08703de00bc1d183a7031a07ac0f88f1720c6058c03d80550c6a02e433a87790cd63efc7d890510b95194e3e08c1a82ef3bbc5af8f170276418c0b1807b00aa2fa45df8bd9045605dc5b98653214105de09d8be9177e08ac0bb8b5f010e03541d083a5074e0b6c84850a18d0204cc166827701ea2dfc80b8bd69ddf2d7c0438eef01aa08641d083a5074e0b6c850904502ee42468488be0a1433bbc06a8219214208bc85880e501ce2fd2858c13b16be3c5c04383a505da418c0b1807b00aa02e433a87790cca1904855c05517a630a45fd8c1f03b200e41ad806ca14304ec8304eef82762dcc777904520c12dce07280db01ce2f845fa905116e53bbe09d82c31ed22d7c831816300f6015405c86750ef219ac3208eee9f7f00d404b4fb196e62d945b78b6306be155c0eb8fb89ddf021c03d813317d207ac0f781f1005e06341d18bbd074e3bbc01b809716ed2d7e259813b20c6058c03d8c2f16be3ec4609823b0466038c8584fb1896604ec8554b718862) (ReplayFast.packedGroup 6 0x15d45bd86370a3a0d7c1e88335211a155c82e8bd096f70abc7fd4335826a01ec0068335027a05ec58841c7865e0cdc19e82db05c2417c7eb8c2e82970d7c1e8807b00aa052c60c8bc502c6171c3298f690aae02e433a86790ef21da438086eb07f613ac19e414b86be0f44197807b00aa05842e38f6907de02e460e84310296033c09981c6829701ec0b080d5019204c482b814b1ede410c0f7843916f6060c7c48b7c983b19e43b486eb0cee1dec34286750ef21c040b080c906be0f4409a807b00aa0cdc16d800d0746427409e4b5f80560482363c0550cf21da4375813b066d0cee06781c781f2048209dc16100f60b841578f92826b038c0e3833b027604cc09a85010a0a18dc5b18c22838f04d45af8fbf038e002436341c7838e04d409d81330a0a140419d8b5f1f7e194c1ea9045086201ec31b82310d8e0b3413b829302ae14842228bdd1712089c7ef4b5f827604cc09a863516be1b1c2e58bbd8a02141431b85e90bba08cc1668521059e112414d4b5f867604d42e38b5f0432170c2b39083043a2f225afc1350b8e0cec36386ef8266015411f82cd0b8609dc2a9856721062f240ec90848d8f0cec09d8133026a14140e3839b981e3f1c2228b85025a305a19dc135038e0e6c801833b1f7e002460a433ba0060e6c09a81c7027601ec02a833b0ca60f7c7d8866d16bd0cee801839b026a41a437783d706760d6c5de8087074a0bb460e433b826a0e6c801813b0266141421881c7067608fc60a433ba0d201542e18553179a2fd482d81d90d8e0cea834cbcd043a2fd2377d003073604ec09981350a0a10c40e38055182a08fc2e1855320b62f345fa833f03b21b1e377824d0dba1b1a82dc2db05c2417c6155003873604ec09981350a02141c2828431038e401c60fc35f07a20154801823f0cde0cdc16d82e120be304a1cdc1c70736307a5c3c29305990e6e1cd8231026604ec09a850117de411428385050862071c03d805507a20d7c8018653170e304c5ef82cd044e09dc14981571fbe2e2a5c3c055026a04ec099850508621404283835f07a22e1a801c3d10b86154c801439b826a071c09d807b00aa171c32983df0736416c7d88b5f8dd61da433c8b5e9f630f7c19781330a0a10c402a8fb105b60b8482f8fd7177a0cf282fc0870749416e1158bcc9f630f7c09985050862015419f855717990e6e0e381350b8e194c1ef813b026614042838505086201ec02a835f1f620e6c82d905f044e2d7a82dc055026a04ec09985050862140428381c70b8e194c1af905aa0bf0cbc7eb8557010e0e945df802f2079416e1ef90038cde0cf21cdc3df065e19d433c87790ed21c0437583f5066e0cf41d382db07363f5a7d8c35f038e04d42e3865307be04ec09985010a0e14142188055170f0b8419b866fa0b61b9a09ac13b0c6a0fb42e581c702760fa485a813b07da18d42e581c7183e04ec1f686350b9619bc09d83e501aa071c099813518260b341499002826b0f3403d81c702760fb43298135044e015409c80b90cf21da437586750ef21c041af82e1070d19be0e3813b07da194c09a822707ca0f3406a807b0266015409c80b90cf21da437586a31f6206242ab9001039242c4609413582760fb431a81350b9519b6110822b178104d60e38135208a2e1a09ac1c702760f3403d8139026e19bc33681350d0e2e1e5c38bd8826b071c09d83ed0ca60f941e68b67026a2d92337c1c702760fb432983e5079a2f7c5e58135845604d2336c03505c20ebc04a866f0cda1da43bd86eb0e0609220e3c0e3038d3ffe1f48c229f6b018411880d696ef2fa43438b76838f0abc0e34f5187aa3efc7b34c3786ca0fd25f7c087074a0bb401183a10c6a08c406b80f11de515ce11e8572972304cc5e3850518522e44222812d186d2f967e78b8c979f01542a98c0b03b2420a5c8cc291f8e2e420bbc16100f605da5e3c3e907da30a25dec35f18552cd61f68c32849301541af833720f20fd20e3c161027601ec0e3838304922dc48538bbd166a3d9a5dec3df07a230ca5b8c3831ffe0f445f0424982660f942828431010e0e9417682db004600bc78b82c300aa2dc481190a703de3da411780b90cea19e43bc87690cca1bac8558bbd04922f225dec055066e0cfc1ad8557178d2dc609983e50a02141c04383a505da0b6c1d083a707063ffc5ed8b7106b61b9c3bc870107ea2f820e3c13b026613cc0e38f851f8e423a0e3cbbd045a058409d807b0266015405c86750cf21de43b487010dd6071c8228bdf0d322f747e383e916fe1414222812d17c92dc609980550a0a10c419b835f17c11a66170904500aa2f841af8387866e10c483e84fa838f2ef4116816102762fec09a81c70276058403d83870c9304cc5e48fc707d22df42828445025a2f3a1c3c085045a015405c86750ef21afc0998387019a035428282491f8e111432481d90d3241a40f646998cf21da435186750ef2199402a802f030606340e281c30aa609f47a88b7b06aa2fba324cbf7025a2e02124c0850cf21da435186750ef21afc116813300aa2fc40ec824903e207b40158183038609dc13e811f171109261168248870f0214099863703d607bc0f88183031a3ed433a87790d322fc45da81d920e9071e042822d00f6058402a80b90cf21da435186eb02660cbc1c38bcb1fae2fcc0ec81c5038e)) (q (ReplayFast.packedGroup 6 0x1a660079045026640ac2808bef055e1a6237bc127001e08c48228061026a01ec02a85c71f4602e433b877b0dea0a3c5ec865305d2304c0438fe0824f003c1188133024e18f616682cf05262e0a1d5c3eb17fd0ba6170909282330cdc00682e102322e2a093c12705d2058432483e9181d0ba6093800f208a171c7d1813500f6015405c86770ef61bd437b8b3b17b2303c3298f1707d2304c60c82e78b2a3f5c1ca82e705d20ac4155863d07560eb476f46f7801e41142e38fa300f6015405c812716f61904157866f97ce0fa45ee41278b8e003c09a807b026601541af866f02c2057c3248653170a0f9460982e11fae1bdc3b486eb024d19be00790450b8e3e8c09a807b00aa02e433786770ef61bd44738c190ca60f9460982e11fad239e00790450b8e3e8c03d8055017219bc157904517ce0f9434cc6790ed21bac33a87790e02411434c8bde8cdf0d7c2e3800f026a01ec0998055017219e43b486eb0cde194c4738127824e2ff2473c4e5065e17742f38461170a10e457e85b9067919be03d805501720a3e15786411ff5049e1188061051e29740e9802b0aa6049c218833c8c9305840b18c18838f18dc288851d038d0b1e27586c6838f2c4c0f282c717b104ee33c87690dd64004846813b1825003e09985e90bba003c11982cd059e0a6c0e386490b8e1f0483183df1f9d19261e683d1177a193a1cdc5f31d91071e0e38c05001d071e0ab839b001e171c3e082cf178604cc16781c720a22ffa0e3c13304660b3413b86370a3a422c03d8055045602e433a87790e0204d42888b130b72071c035905c8737171c1af800f0f820b3c5e1800f059e01ec11588e6838f3e9405c417784463dd2007c00f182a003c09a81330bd217740bb81c70b8e0e6c6118f171f8e0a7c8408b911fc609f42dd8a5487370f7c61941c78b8e418c61c83df07b6419484d417782c2003c03d8055038e0e6c2e38f69017219e43b486eb18663ec432481c7001e0e6c0b0807b00aa04cc2e38f69017219e43b486eb18663ec4282843109ca05dc5f2439b826a17942ee80c901aa0fa41f683e5166a3ffc5e68c2b0aea155c58e859517f6092612b81ea838f003c2e3814ba14230c2007c24902962f14007813316be141428085c70862141c1cd835f0cde071a5afc13500f60fa41f683e5181e194c609855705c240047eb86e90d0b1dec37a414b829609261e883d5079e171c7b3414b801e04cc31b814b0a0a14042e38f6916c604cc28284310b8e01ec0b08055017219e43b486eb038e19dc3bd86f50cea1de438086650a02141c5e48c2902ee2e242248c2506d20fd41d3824918420cd604383a0849304d403d8335075e424c5b7868717b9071e02a835f038d052e0b0800f026a01ec02a83e907da0f947b480b90cea19dc33c87790ef61da438086f50dd6052c5e48bcb17a60b8460e8248829701ec0b08055017219dc3bd86f50cea1de433583e507d20354064813502960d7c5e38c21176a0e541c88595000e30ba0a5c07b02c2015405c86770ef61bd433a87790cca0fb41f483e5026a052c6108bb5066a0e420a5c2af00f6058402a80b90cf21da43758ffb17f6155c8218fb92002075c5db400f826a01ec02a814b16be193c5ba8c19178a303c0b180631e2e304c2e38f690ca602e433a86770ef21dec33286850dea3f5c16d800f1f120d541a6855300d6302a327c3d3079e193a5bacb5f0296171c7b4909b1fbe3c5c03d816100aa02e46168c35055e2dd261ac35500c601ec0b08055017219e43b486a305b6003c61a834c985b3c5c33b877b0dea04d403d8f9320ae30b45bd50579e2e2dd633b877b0dea04d403d8b751ff53e4e33b877b0d0a19d43bc870102c23e4a801c70109d60fea002c055017219d43bc866500da0014605425984b2035a5afc14b026a01ec02a80c901aa0f345af8c191676303c0b18f1707d6304c7b48653017219d433b87790ef619ac34286b10dea3f5c003800d001e0b9c174813d057e400c5ec82b10b2a079c1ca863d0b520eac76f50038d0e07ac5b681f1075e025a7ebd09307222f641d7868716d93e2678b8c13026a01ec02a86370c6a0b6c003800d05be01b409e8c0d03ae051c5d9836f0a9e01447e683c7064d2d7e1e6814b026a01ec02a81611f123da405c86770ef61bd484d8f1716f62d7c5ba8c2da12642925bac641185a2f9c1c88687075e2dd25afc14b00aa04d47c483cd00f605847b480b916f6426c0998fdf1fae0da41aa86790ed21a8c06782db001e0abc5af8431069e30d62a982c503912d7e1e680d5019e03240bb8641171e2f9c61a81ef089a2d7a7efcbd10c822f4a7ebcf170cee1dec37a8fd716f605841e680d5019204d403d86411ede30b48498be69faf19dc3bd86850cea1de43808161079a3e4e09a807b001a04f40bd83fa9f1305841e680d5019201ec1f383eb18422f2411480b90cea19dc3bc877b0cd61bd45da8391000e0abc617cbdd0d0e07ac5b781f1012d2ed61d78b6f0d0e0abc5ee433580aa001c157806d17ba075c8218bb4829701ec02a83d106be052c2e38f69066a30640b180b90cea19e43bc87690e021bac1fd84eb038d0cd60a585c71ed20f4403d805502c20cd405c4c1da1260ebc5becbbf0d0e2d9219ac05507a20d7c19785c70cf21da437581c70cee1dec34286750ef21c040b085dd0bca) (ReplayFast.packedGroup 6 0x7965f48557177d04ee0028f77175604ec82281e4827700145d5822d06be039c1e68f77172a155c09d81e5a0320f94813413b800a0154821868717262d840eb8fbc826b0014814412784522efa08cc00502662e8c5ee8fad028903d60b28169171e3dcc5d4400f8172247c33a400581c60012004cbc50ca617942ee8575181e155c58e4005824e003c002800901ea04641e680b5026a01ec5fa8fbf179a07645d781e31365046609d8bf481eb003c16b40b7879a429c5b98bba8013003c09a80b701ea07943e080090c960b9c08c805500ca17942ee89b30b72078c2ca900f13610b9e07a80b7000a04ea127c05503b2093a09dcbe1046e04ea0f2c0f5016e0014099823f059a079410d833b04ee01ec5e682931f7e2e34173863d01ee057c816433b816e079410d813301ea0b1e11f82cd04ee0a3e02a90a883cb03d411f80b7000a04ee09982cd04ee01545f0808520463dec0f78bcd03e2060c0ec821d1f3903d6002828f01ea049e007900681eb03d400282af182903d605b8005179a2f8460a8229010a08e40f5816103e203d205bc005001e2fd2002c00f000a0f3405b83d107aa0f3c3278f671ea21bbc0938f1718260abc279412787aa0f441e78f67181e308485382af16e100160078635000a172a08cc1d91fcd03d603d805503b23dc2002c005026603d411f82cd02323efc14583aa8233003c08c81270dde3d3410e8b731791049e099823f059a09dc03d805507da0fac5e48c2703b208740b18ff901723fd45ee411997e20fac5b985730dde199c5ea40f5800a03d48228fbf07d6419a07ac00501ea04cc08c812702c2057c3248c0f1f522e12093c00501ea0464007813500f601540938c0f178a3c5c5b981d9043a304c5ec80b9031219dc5e7877b0b861bd406380c11ee207c40fa81f316da2ecc02480ab074e078c1ca4127855e003c03d8055000a03d410f80b90cf21da43518119024e08e45b985c30aa619f208cc07b00aa0fb41f586491792303c114833a81eb003c5f883eb16e64122002c00f0c6a172c07a835f026a16dc00282c3047e170c2be85770af62a3c54885f51d91001607a8fbf026600140b086490a0a14042188507183d001607a835f001e01ec0998055023241c405c86750cf21de43b486650dd61a8c09d82af178a07640028f7500da154c13b80070b860cdc0668431022e04945c2413b801e411a08cc00f023204ec5bc821d178904ee08c80f500f6015405c8127214e08e483b813a824f01ec02a80b90cea1de435f8bbf03b2093208cc00f17da2f5485384f30d8e2fe207ac00f0c6a172c09380d502660fb407a8649170e3e5a07ac3e707da049c82280d506be0cbc0078135026601542ee85e7058e0b3413b828b0526118407a8119043619640f28afc82330d7c007807b00aa02e433c87690dd61a0408c865918120e5c84c465997f210e45c040f5865e2f9c5ef8b7f05c203d421c868320a60cda163c3e707da0d7c007807b00aa196483880b90cea1de438083fb058e0abc60c42c78cf21da4375835f00aa0b1c60982e109d60cda32cc3e707da049c822835f001e01ec02a8bd917ce2f5410f8658824f003c31a81270b95192e7b4866d1ed9049e06a800f026601541f681270166058c3248bd117f20b340ec8277049e3f645f3424f81aa03240f781eb030607c47ce412787da0354007807b0266015409382cd04ee093c5e88bf903b2087405c8ff50ded093e007824f03c2192c473cf4d0ccf088c5e0464b849e04cc06a8127059a09dc1f3835f001e01ec02a80b90cf21da437586a30c960e5c8568bca872f01ec02a80b90cf21da437586770ef61bd409a82e120020e5c2a981e31e9d192e06a805517e60b8419b8beb0872405c5c0424f81aa049c1f380c906be003c03d80550c9607bc0f5802b031a07c437b88e7043a2eb401b81db00da199c3b486c3049d239e06a80cf001e04cc02a8bc117e62ec4170803703ae01b433287790dce0cdc218843902422e0237bc0d50192192c0f581f107ce015405c86790ed21bac35186f71e9e3dc42a981d920022f2a37bc13301aa0b3413b80c917822ec40eb8faa8c9701545ea8bbf043a0cee0ec864a824f0fb406a80c906be01ec0938c191ede40aa093c3e701aa03241af800f00f6015419d812703de06343638bc517da2ecc10e81d9006e2ee2363c35f001e01ec02a8b790cb302e433a86c70ef2400a19dc3e7018603241af800f00f6015483880b90cea1de438083fb07ee0b1c1d38bc518262fb41d783a903b23dc45b68f911819049e1f3800f00f604cc02a8bd517b2087c05c86c7086210e419d8b7e801f04cc00790450462049c1e686f714aa19648318b3b0ca60f6c4734b3ba0c604cc81590511845295637b83cd07ae0f74473cc3118562fbc28046f7879a0f441ea83cf0c9e3d9c280857317de3082173c3eb1845049e0938c0505cd1a6605c86850ced18f61f68c3085cf049c007828fa08a30541578be0824f055c093800f026608c431e4127824e003c0998699051e0b9c60c9051181d0b9e8228133205614141578bdd08aa111460d428f80f60154093800f04621a6483680b90cee1dec37a9045026a171c1478b3b17b2194c6078f1705ce304a34cc127001e411409a807b0266015437b85c71f4602e433b877b0dea1a645ec865318320ba42808bef1825)))) (q (q (q (ReplayFast.packedGroup 6 0xb8405c86750cf21de43b487010dd60e1c822806106aa0d5c038804517b50466822814a8167002482287ff00c200143248293169a304c5ec8c1901e60f6425980b30ca63e8c2ca88a50232303c17486f50ef619dc05c80dd0f862db2059cc1907b200145a680f3208a018413f8c150166303c0e3805b05c202e433b877b0dea0e441d48c0d008a01ba149c0090b8e411481582af20c109fe1f58572849f08e42e1424981da0f4c05c41e5855e2f7a099c67b017103d601f805d1fc9002616b8009018a03440aa80f5173e2e945ca807f00b208a409990951756410c34381eb07b62e4c5b081f10076079406e807483cb0ebc5d34133848241fa07ac00901ea04ca09acc15182618dc31a8b6d078e054c1d78149125903d607a800901a20314002813516a60abc5ef827903dd04d62e38f6901ea002406880c50c6e17a42ee8135053e0794821868703de054c13c807b000a2d1459f8b5d16862cf402c827d07b600ec0a480dd121e3f0c1c5890683cb00242f485dd026a0a7c07a814b017e032c0f2803f049d079631b8635078e054c1578be1177e2d9c5bf83af029209f448140f5801203d4099c00520722d3207ac00901a2031407a82af04922f7a07ac5c71ed217742f48135053e04cc044868701ea07941578b7c83cb09f484340f5855e03d20a5c005055e2d1a099c5dd0bca15d47c28fb30c6e18d41e381530266052c5e68b65075e05241628902829718d431b83c7058a07940a54133855e04ca09ac0090b8e03440628173028a0abc09a90a284330ebc0708fc2826701ec6198b7720e60ebc070803b1f850026004800504322d02004c009000a08645a6400980f6171c0048085045e07ac0f886872086058410c813284f303cc0108019049f0ddc0384133800a04cc5a94219801202141178135826a07ba099c00516ba0f6c5a280590265052e0a58a5283cb155c6118b6f075e16e451b414b94ca0e2c51a413581e604d20a2c00516ba04ee3208b5a826b008400c806e826700145a28b5716862cf4114803b075e038403ad04f012d002603a85c7212a05840af864918262f643298b851f8e165409c800882330cbc2de811880eb001403a8127a07e2d3203ac5c700ea0abc84a40758b8e42542f485dd00ea0a7c5ec8bdf177e2dfc5f4827d01ea414483d40f597d22ce42f285dd17ba15d40f28a5314ca0ab415484b5095e18fc2c9858b1dbd01d603a85c701ea425208ccc190c6e147460a8511162503d607a80f300be196a07ac005055e2d32059c0eb182902c600280eb16ad01d65ef85c717d20f6c5df8059000a2d1c079805f01621ffc03a80b3017202d606e87c316cd02ce5f483db177e016433c87690dd6428c7e3850517ba10c417081e5067d01d65ef8be907b62efc02c80b100ea02e40758be080eb2fa41ed8bbf00b200145a380f30cf21da43758f7d0cde0b840f28be106720d541ab8bdb008a01d2058c0b1044a088c5e240b1824e2f62002c13301ea04ec002823b059a0a4c8029010800b04cc08c8087029604640438279027602c405980f5000a04cc5ca8b9b016a2e6411b82cd03de09dc017824f074902d613c800517362e540ec81191e2e2e8c1c1813b016a02c405980f500aa04d43e08fd11f5e195c1af8ba6826b04ec05880b301ea04cc1634119826a09e409d80b1016603d4002813300aa2e545cd81d9023202147bd823703de07c416681831f410466002813b016202cc07a813302320b1c5cc413b826a04cc07a80e3043204d40a282791e2e03d400280550bca17745ca8ba31736076410e813b0f8215d41ef855721121f7c7fc414581ea3f1407a81450266086611d82cd051600145ce414581c603d409985e90bba09fc10c82cd05ce020c7b98145053600ac16781ef11ce3ff2173c0f5000a2e5410e9025173509fe09a8279000a2e6c5d28b9504fe0f3c5d3427f83b200145d2807f01ea04cc02a80b91ff219e408c8b990ed208fc3518fd3059909e607a8005026617a42ee8233059a0b3c386829a8297051401682e7074904ee78b8005026601541f390a720be00b41768f5317422e6c5d18b950ffe00e41ad80e503b201b433287790cea02e41e88ba6826b04cc80240f585ae001409980f5200a2e7a07ac5c7026618dc31a80f5026a41148028119010e0e841d28eef1f6904d609a85c702664014002813317462eac8289026826b171c7b480f5000a04cc02a81350a0a10c409d8383010e0e841d283a7005e00b416d82ed1ea62e845d58b951fa200e41ad83df067e1b9c37486ed0ef21dec39586e10c9a1a9c186830b207a00147bb859f0a4e2cdc02a87ff173206247d78ff70022075c13f8279080a3e1a09dc0f5026604d428284310b8e3da4802832f1f0a001402a8bab172a2e9408c855705c2410c19f8b930dda06140eb872b0d4e071209ac5c70266401409a4119800a425207ac0f50232035406480051eee04cc59a83e5174e30ac0a28595005607bc5f041198b8e052c07ac0c90b8e0014099813b023203d41ca904520d60cea1cac0050276046407a85c71ed20e5208cc0d5019200147bb8133178e41441f281190b2a30821cac0c902660cee81780e7079a035406480051eee01545d18bab1e2e40645d290430d0e07ac03f8b9316c207c405c8037075e3f0404b413b8192171c099902f02750b9e0648133205d) (ReplayFast.packedGroup 6 0x61c163c093206a079a14fc2f105de17c214ec1630d3d091e34e86b280e70b1c14e829f00e6091c72143878cde1b9c28a42479a46368c0a48353043a075406f803b03fa091a039c29f043a0a740c483871f961b040398d0d01ba07d41254073853e01cc13b8189043a0a741c386b31fe6070c0ec81d5180e19c435282af198d1a9635280df03ea0abc6f681490086024c7ae803d06fa3a4a352c2af1a690e1e0f3838703ea34321c3c1e7055e07d469a429d853a0b1e1638e60853b03d414f8073053a368c7248ca300f6058413b81291aca03e407281d9043a01640978e571c86416472c8387038606141a943879f06406c1e98e54853b0a7c10e80f500e609dc0c4829d198e07640bb86a11f960e1c0f3429d853a07641578c6c853b062403e821d00b209dc0bb86a10d4a3e0c7e5867903ce0abc0f881f318da3654072812902b6353480d80f9053a051c0c0812f09da36fc82c8dc0853b03e47b58271024209cc30c8296852b0a542f1829c853f366c14f8e20848f01e4123407580f201d2384c05918151bfe06e8fc28dfb018c786428f843a0a3a37bc0e7186d1bd61e9905c89ff001427f406d80aa01b22a0c5f50a81150e2fa8542838701640e1409780f2025a0f3c07d03cd04f603d813c8673016c19c409380f2024a1c9c07f07250cde02d8336867f016c19f433d80b60cf20e4c0590391071602c81c4872301fc1c8409580f2025220fc5f7083d10762fb841c883717dc20d46218be61882312c5f30c4910662fb84188a8b17d42a2453d8bea14f229fc5f50a7d1bce3b887608de31dc43a246ef8ee21c5a366c7710d991bae3b887388cdb1e0433640118ed2004234ec7690d391a7e3bc869e8dbf1de437946db8dbe1b6a35ec6df0d791a3636f868c8dcf1ccc39846e38e661c8a36ec7330e311b1e39987128d7f1ccc37f468b8e661a2a35dc75b0ea11ad63ad87468d631d6c37e46a78eb61bc2351c75b0e7519463c686508d371e343a546938f1a1d02343c6dd0eb11a0e36e872c8d031b74384467d8e561d5a33dc7550e5119e63aa86928cef1dec37146758ef61a6a319c7890c6519be3c386328cdb1dfc31946678efa18ca32dc7850c6519663c186328bb71d9c2ed46578eca176a329c7630bb519463ae85da80231944008417780b205da327c06114b9065e30881968c9b02147924649810a3c7a057c081015d02ae04080aa839b01840e6439f810e0e7a1d1c0870745074603081d0839f01840e741d380c2074a0f7c08503dd07a604281e883d702140f541ed810a07b21a6c0630699047e02f811e824b017c09240a9810202a2053c081014d02b604080ac8247017c091412180be0482038c05d00e104fe041813e8287020c0a1434f80c60d3a1a8c06306a10d2e031834a826b0e0c09a463f800a3fb231ec2f31e0d16f60028b5c8b1700145ad4573800a2d622b4c00516ad13ce0028b52896b00145a844af800a2d3a202c00516910eae0028b46874b00145a243a1800a2d0a1cbc005167d0e560028b3c849300145a040b9800a2d32039c073017238847308db702ae392403d80f900be047c0b98e9f04920e1e0f98ded04e639b2124c189043a01640f386b10ef619dc1248e9a853f0abc700414b80be27f205cc2c7029601cc14f8da31c02328c03d816100b2076407c821f00be048c0978e431cae02e401b835384e6374a05cc0e5089a11247298e5907ba02e433a87790cca01b41af8e5486771d6c35d429f829601cc02f829f00b206241578c6d01f2047c0918daf02e637040ad80e500fa087c19d877b0d62079c0f982731b290cee33b80b907ba04bc6dd844d1b7d052e0a5807285cf16d410842ad86ee36f41e88dba829703e402f9039023d01ce0a582ad1c4239846db8e491af2016410e807b02be062407480f51a6a07d40a481e70d621ad43bd872b0cee19c405c8093006600f4749805d00e60dc474d83d11d2d0ab615682c79b5a0abc71d42ad843e03d41568059058e368c6b28d2304fa037c1738dd3008604ac72b82e980f60174039837b06ea39547278e53076e00f41e88fc285cf037c02c818503aa07f47ce42c7831201f410f82af1a1a037c0fa81e70d621dec360824a855b380414fc2af1b35052e0a58cc7052704a46bc427f8e020fe20a5c14b18da09e60948d4c82970abc0a5423d84e63772112c1291ab907960318352829735940948ca28277385c13e8d70826b02cc004806f1f1a40c2059c12700df0b3c004c2d705aa02cc030800902620a843f08a5d003200ac7a980bf00de02cc822800516a62d1c2e3859516b9049e0028b4a816702cc0028126816700247b985e90bba0a7c81f80b28233017432d40b382621f84041800516a6171c5ae8595168e08bc0f7802b1ea605bc09d4009801241140599095023241145cf815b173208945cd80e9047a00145a08f13173609fc5d1805b047a41145cc87ff172607cc2b48f4e823302cc00490450b8e425205ac18b037102ce16b80b3182600248228bd90b8e194c2ca8005169a03cc03086370c6a305409a803f00e20dfc1be8c170a420f04606851307522b12059c0b3001241140f240b38012046405982af01e6411403080b48167002482287ff0166171c08c8161055e052a0e3c34308b9052e8228fa3046201845f48be107b6052c5ee82790ade073a0a5c0f300b6)) (q (ReplayFast.packedGroup 6 0x1f0e03d807f0f06228438f870f08f2130434488cd080610643e0c3050b0223023c6c76d1ec91e262cf87468f0f1b4439b853d0bae106225fc07b00fe0ffc20488a1112613bc25f47858b5618ea3c1c72311411e0630c84608eff1684464477d8cb61aec2cd46b98d361ae2344c68911411dee3b686248ef30c742a846898d12132426287788d1301ec03c877b0c5e1a240a6877c8d131a247ee877b0c5e01ec03e88a100fe1c6c25e85d905711dee3bf877b057e1ee23bfc8a10be601ec03f80790cce19bc38d868b0e4605343bc477d8f721dee450810b10fe120c3b347798f72042c43f47758e1e1b523b8c10b0f7112ee27484ba8ed31dd430f476780f601fc39184030e3e1d96387841a8ec719dc38147618eda187a3aec76f0836174c30f42598a6214bc018425184a20962391c4c50e451d6e3b78ec28eb3167431d475780f601fc26084d711421c8c43f47559066187a3a8c18d03d11d2e46488c10e8f01fc03e87408e8b080c0d287de8e83149c2cd473184be0b1415d4723880612f2332c4e11e56035c040815286db0bac1b6834a8aab012c0544165866a417c1768ef282c305840af855482c305846a581671b7105860b2816102d2353a2aac16302c235ea258c03f01510d4e0b58101027d0bde02881b9005e042c19542c781e6011477842b182d6047a13cc2eb08aa09e2149c22303120b1a0bbc0e1007a0edc04b4033806605dc700903f194604bc0948e431cae35941498feb1c9208a40718da302ae01ec02c82f71a4600d472a80f920b239641e982b117710bde7f58e490452368c0ab807b00b2395402380f101f2416472c80e307a6144433f869f0d021994158806d07ea00dc1d38dd3041a02aa158c35506be0d947298e4f089a10ac391429383ae0d4a0bbc17701c61cc20bbc2f70e620a4c6de8daf025235347f58db702b604bc6df80f920b23704111805900fa0f4c288901b0d3e3e0c3808745058a05da149c03305ee1cc414984b102e20ac2258c2930446016403e84b1056203e47f581211d123a142aa815d07a6113434f8e7d0e020d7c37a44b1852612c407c8feb20b215560978e8689630a4c158c129059e35c2149c22300b201f40ab87410526044407c8173055e3a6c6088e9f025e0f4c2888e9d20361a7c0998f830e0219ec158874502ee3f2413b860b050a048c3658431089a13d474b84b10aaa1d7a3a2c06b07f51d060ab822300b201f414980f902421d041578e9b1d3e04bc1e985111d3a1a7c226870120aa3a5a3a0d059055e04bc74e4293855e0a4a39cc5370be11cc601987310e7231b239dc4df0c751ce665c82af059e331a399c4e101550bde6cd8731192204a470b8d5d1fd60abc71042f585ee0bd42f84731a07e00ca396c4d9078104ee09d8e6c8e57098c13a472986de0d3238cc3d30d3d1aa602f817101ad0dfe0b9811e848f005477b41ab89ba18ea039c17500e5061e0c381e7048e06aa1bdc10f01fa09d2174c48f08121b3a156c51307e908f616e8336806708f40198e5a844b170434386a8806708f40198e4281b70a7c1944073847e3bfa019c23d1b5e08940c4821d00e607d40f38c0701be01f402c823d02ae0524394901b01b600cc01e8cb91cea3a141e88e7d06e23d72039c23d1b5e08f4697815701d201f4112821d00b208f403980f51972076409781291d0e35c40b880f9023e048482c8277089a3a240bb837b1cf909e61f4834a847b09e41568e3b1a5238341118dad02920374174823c85df05d428242e983f20bba06dc03501b60b1a156c27900e6089402c821d01d20ba46d18d0d00fa06240fa81e71f963fac6a68159209a0ab40948c6c855b01041568f5c85d30ba438c821d03120dfc01a872886ff3fac0948cfe85d303a410e805906fe348c65182e91fd63592174c12b1cae010417446e7876e02521bfc72d00660dfc3958731007a3d747f5837d1afd0dfe39680e9043a0dfc62481f502920bbc373437f825600cc074821d0e6607d40a482ef007a3d741bf900906fa3aa21bfc37f1bed1cce78d8d428e5b062410e872918921cb4398cfeb19fd1cb610e81890e5204ac78c8d428e573fac62e472981d205240fa82c6844b366c1128e0084f301cc07a8279195e04a47f58d6884f303d4039827919461c667f581291ac91c5e7ee866684f301cc13c80c1017e404a347c02f064d0dd62a581b884f31c640c48059043601f407a84f3010201cc13c81d503b232046368ce30092055c07683750d3e406c3478c0703ce07c405380ab028e0e9c0c0800f0a0e144c288835519ca339c31484a9094e3c8c20484470ce3063c0dc427981ea01cc3388c6d1fd609e2338c71900e61c5c07481891fd604a433882731aa91c8e31484a48e3308946cd4717844a01cc38c80c1017e03bc0c4821b059a09dc0bb86a11f961c5a38cc2251f1603a437381890ce11c5e0f381f30dcd0dd61e683d307a20f546738cd919d205d403183748e270bac0f2470d84ee3e9a1bdcf8306f519c60f986708dcf09cc64046c180863bda13fc69f04fd1ace16e83388d4b05c40a5469d85d60dbc194467184362da40f3437b87ba406a1bac23f01ad089603982251c2e03a40ab821b01ea34640fa814905de37240218f5d1c623fac6ae8057025638cc1bd83751c4a38ac01e83b707a201d2112cc911c2e3fac11242ef8076) (ReplayFast.packedGroup 6 0x21404381f1004e00540dc80c7039a020403b80830b261e843e487970fc61a2c0d381a10faa04dc6838d471b2e368c045811502260e3c0088da904560f6c7dd468b810a020c4618d8e8b27169c04280870c720af404181a51b1e374c6eb8b4f0b2614fc39f86bd03fe09042e541bd829a02345a182a710761d6c2f985b7037a3b240f88027002a06e406381cd0176021404182c30d1606943db882d1dee227409b8b611b2d1a2e0638027039a02140418b791b1d06f615e87a10f921f7412f85a70d1606f415c468b898217cc38b43898be60b14764414d811a0a9c41d875b03c605321c2ccf51a0a09f4685414d89820af42f987bb169e2dbc26e886d0b520244319868d029906f609b87d4811f075c0ea8c9a811b2d0c153883b0eb6219c36c8273171620645c480c7004e0734043808100ee021431d85ad0b562d3c34587d91b9a230c6e98d0f1b86354410e87a70f2a1e843d6838507120234047815901ee06f432a4b8b90322e240638027039a0214167863b0b561a2c3ec8b7996f2230c3d347d9834a1e840bd87d88d17031c01381cd0d1620b25c4c1e3169d206640c81e30f7605ec45b4819818e009c0e68087010202140418d071a8e365c6d182731b1e07f46ce82cf0c7636842d68da504fa0ebc40c4b6d810e02041e346d9854e20ec3ad86d896cf149c29f4b65859a0b5a461c081010a05246874867818e031404382cd00111b665b780c9018a148428e848d0a091a2e13980bb023216b404380850d160b3c2d58867113a2db4461468b8b5a0b5c161808101061a2c0f187bb0fc621b45a7809116ca34140eb8c3a8d17097c15e82b30db21a2c2d587b7113a0af40428083099204dc0a68b6716c92d3e5a787ba8eb70204041875b170f136c0a9475b818e0324062801d01061d6c3328b7c8ebb132c3ae4b858cb22e0e3b7862496ff209c44d86011e951d6e5bf85a9057a17cc0858b810eba209c241875b0cb11d762f9847b0cde1964363875c970317cc40e8879106720cc7734b7f89a21334085887896fb0af42f9881910c63b9c3b78b7b0cb2132c085885e96f7168c4364b799ba2354413e8dc296ef0e2c25b4b758806106a5b8c60d1e712d8e200846b083520ee5a1883b16c61efc09b88ae96df009400a810e96c709cc5b14b6d83c60e2c5b78e4896c72d8c40a8b6d0982137c27084db110a21c445788bd0bee2dc45b9c40308fa106a5b8c5a9057a1f0a5b7cd6504fa38025b6c0810106054a5b4c52703c60e2c2cd4b6783fa36725b2c081010a020c6818d8f03ea36425b1c081010a020c10a863902a520ee139883b018e009c0e687e9017600540418ef716c635140948c6496c7021404188d303c62d7e63381d71b2d20ee41d8815058a2d7a5b0c27d189e075c6a24b5f8176020400a808501062d641678d4b1dee04a46354b5d8abe17c25adc08501060ae45cb871696b316bc10946d78d761b5a32dc65b0d4614f25abc2c510452d4e14287770c412d4615e819a969f04dc4534b4d8c022d3232ec65d0f212d36142861f0eef19843bb4b4b8cba1b525a4c5a310692d1e27484b88cbf197c20d4b458c2218aa5a1c025018a047a5a0c6f30f211d963b28658967f1f0c20c4b3d8be61d5259dc2350326073a59ccb37031615dc0dc4b3784622bf259ac9a3131e0c0c4c14a558b4616e4336878f14a9066e2d181e30cce3f7415941998332066c2f84afd8316073a394c2eb0e51143e287851319d929760eb818503512956301864494a739e41b28e8a946b0fac1a849fd845e07a248fcedb0c4123361a080309143017c45048c98a4e150a432c8c1107a0c1443248c1860e0c0442948b59fd212e2450c06308b1224e259839090ff08ec0e6486b80a200c242bc5330c2e17c212ac2550b6a027410948318aa216c42d980ae90130fa41a8433b87c60cea278c4f10b76190a3e0c2c51d861ee676386468f0708cc166477f9d8a190a3b8c63107721d1a3b3c5250a7d1d5e34987348e8f1004232902108361d1638787908e4b135c31d46b189ae10ba344c25705b10cb6358832d0d12161c46646eb8bba18ea358c8a10d12233403d807f0d6222d426184e909761c7c37186ef0f261bac43f84911126101c8108f29058620c415282d48dd7118c26187668d631a2446688a100f601fc24a849b112621fc30284ef0e461b8c3c98647054e0ee616182d486770bcc1a6432d90ae01ec03f80790dd622d419684c10eae21fc26e84df10d61ee445083f109761c8439286b10d1a0ee4317814c865b0cb419d88090efe21fc21785e7097d0cee3a2832d0efe21fc217833b0bce18ec2d588c08e8b215c3c1877110fd1bae42b86eb0a4112fe2d7863a867710bc25f872106761d12375c4d70eae21fa196c32d0efe21fc18e88c105fa23242cf85270e8e14f4375874e8eff215c3b8c8a100f601fc3e087228e971f0c20f47458b4e01e403e8744865b21ac196874b09aa1dc23a5c86b065a1dfc17e807f00f20eec37d869b123e0c4c3a5491f809e247c193478385821dc2196c86b05fa01fc03c887f09a20cb43bf83ba865b01ec03f86fb0e361e0a191c32300360cb248fc6890b022332473c04b077e0bb419248a58bda15423e1c6c70cdd1f0634488cd0f821314201871f0e1e120420c475789821f0c45a875709b21c7c43588a10e1e0c043efc4030839))) (q (q (ReplayFast.packedGroup 6 0xc143acc5270a791d5626d851c8e8f132c3a3472f8c721b660a9804701551afe35f873c8ccb186422b4633898613a425b458f8b6a02941094515809602ba0decc8b1c260d6c70a413b8b72156a064cdfd1c2e165470f40c783420072062c7150879007603b81bd0276053400e8515018e18ac062880e818f009400a849b021d031606480c7018a183c40585c3059a16e41628e708a2b01dc0a680c7018a021428a87bb03c60b341628e3e8a2b01dc0d380c9018a020c28a81370a0a36d42c781e309de225a2c7c0850106367a28ac077058a14540f188a68a2b031c0628085059a38fa1c7c4d316c5007609d814d003a01dc40a87bf071e02040418871012218cc457413b803a04ec0de825f0b1e1452319c1371a11163e45e88d3115e130c40a85a303c622bc15e8b5b026e042c3df4515803a04ec45e81bd110a205446981fb899617dc2c741c7834a378209dc077010200a400a813b0cca042c3198b450d16118c0fd8325038e21e4428889b10c613142018301083234b4385871b096e12561d78e76838f01dc319868b0cca042c0148015168a07ec19281c7057a1fe43f884950fe9071e03b86330d1604ec332810b005200545a281fb064a118c4338515038e12543fa8b7b0db221820e3c7f11096071c36cc4030db114563fc884110ee217c0e383f1098614543978c030cd91c5e0d285448c6718cc332810b10ce1ff44468875057a071c23e86d9080622220e3c59d1dc6071a36cc4cb0d1b17dc3b24665827618cc03b8b6f032e1ec406480c50106222427e8664827718cc03b813b16de065c446817b0f61086609b8d9e82771a3427084df098201dc10c81bd0af604ea367c5a116d104ee5a180c7018a021c166813b0d9e1b644008b5710ee228c15e85f714a91b661c584e910c51b3e45b84e9114d1a36433863b00ee031c06285c9059a0b4a345c497168919f633e8d01075233f233ec3af076636020fdc4e103f518ce21881bd00ee032406380c509fa0b3431982c51cdd199609b8db48c6713ac277889a8433031c01381cc83f7021c04081fb06f20f0a0fdc087010200a400a858106520f0a0dec1bd104607ec3d3810b04321fb22c8c5870941086640e8219104d12561f883011ced08662fb84c316920af43e18b7283f705ec41341bd80ee208c0a687a7026e08643f641a7892a2d1200ec077034e00740de81fb0b221e9a046c5ff01190e3e26c838e8b23208c09b8219810a020c6cf81e3106907ee5a1886700ee069c00e81bd0b22086433281fb0e4a226a0fdc5f3018e020404280270106132409b825f057a367c6848d4903f618cc36d82b504fa07346cc4665834e00745a18077037a164410c825f057a17cc04080150106167433284c9026e18cc5ad8d091a921b6c0fa81f9056a36ac6c9827d16723662332c01d0b22097c44d863900ee0b54161852108c612345a68117111108663da87b309ae086430082bd0be60e3c3d684c71495164e3b686208b2300740de8b6e8b1f097c1628b50837b042c0de43db8cae091e3638418837b05345bf8878803b069c0bd81bd003a0af42f9810b0f66130c773876d0cda08662d187ba803b086400e84cb098621da116c4e1078d007628382bd0192031c062801d010619945be85a90eba2e0210cc077037a1ebc265825f0be60b541618b510f75071e2d48b7a837b0af42f98b490f4e042c40e84cb0cde1b1c2658b731045069e03b88670fda069c3fc81bd0f46134c15f825f0c02071c11687f90fea08642c9422d900a134c15f84d90eb20f6a0e3c5f3010e021423d861f0eda19b4123875f101e163c2c88e42837b18040a6822d1009069e3f680771686200404380810106042c3d181371a1236bc6a481170ffa10240d3848d1b66122c3f886cf0fea0ebc6d841a78f4605ec402407790ce2d0c153883b00ee06843f680c7004e07340de81a70f46071c3e28087002a009c041863b100204dc1c785ab0fea203c0dc838b1b3636540ea8dac8b270afc26983db900204dc2f98384871f16b45b641c78f460afc30085f30982071c3fc84dd10021fd409b8219070b18cc36d901c838f120c26081c6848f100c40041a78fda18040d3422d899611ec0e3c61f0eda1b445ba8800837b031c01381cd03421fb406480c5003a020c16781bd038e1e8c33287f50433168440741c78b3a021c04080850106051c5b7863b09ba20043fa81370b420e141da8032837b06840de87ed038e1e8c5b788010b92132431d821909ae201210cc5f31065071e0a6810b100a1d743fc41bd8fda180415f87a3034f042c3fc8f4b1001068e24c842e83430204042825716b105360408083170d023e30a81c6811b11a43aa408b8cfa406a03bc2a710762d0c040808501061d6c046814d011601dc3d08b6f09ba1f543e681370122341a03bc27300ee031c01381cd017600540428dc3011e37340ec81a118ed023e04180851b1e031c01381cd059e2de203bc0c7004e0734043808100ee02140d181a7037a023c6ac8c891c02345402b81db1bf6171c1678e071bfe380c1ed822d0431023e040808503ae023c6298c3f059e327c13e81490f4d06f605d8246834f02ec00a80850106365c0eb8c670343160c038408b829a02345a182a710761d6c0638027039a07c405d8015010a020c0dc81bd01161f743db868b1dee227409b8b5e8117) (ReplayFast.packedGroup 6 0x17466e850f18b610d4445408b86aa0a9404587db10ba0d7c1ad8361102a221475548158fb62174045836106b60d7c0028355102a3aaa42ec2a501161f6c031805f10ba0da40968d8490bb018c00283551d660d9444b8ea68fb7022c152835500c601743ed885d113a337466d8363112e333244ec05d0fb621741aa889d19d60d5c44b8cd2913b01743ed885d06aa0d741ac889719a1226e3318f64912f221440ac8150c75212e0118013109522160118013085a1364192487b80c6017465b8cbd06ba32ea438c1d50e11217606780cb00c6017c2f385dd08ba14123fcc05d10ca10123edc06300ba33c466f835d19d919562e4863a84f710ac3ed408b8caa0d5402e802300262214045858b19da0d5c4388cd481170a9432a888506aa145c13d835700ba008c00987f90116049c4388cb48ff3018402e802300260e944388c8c8fb721ec3ed408b819e033402e80230026008404587f908560c943ed827320be21941d081ef0012084442e888da12e0eaa3fcc05d095e18ea045c3d100be017443d8c5902b2223465082230b8a1fe42e48cd7199e022c655488d819a00842d781e890f710ac4204865819e0174011905f0165217602e84050c75151e67183b3189509ee32a805d054a32ec2a3848d04f5151e02e86290ad2145c1aa84a50c7609bc223843f108217c466885470b5a219442e830310f5221602e865500c6337c011801f110a108421f8412910b195402e8063054a337c1aa8884911313145ba488580ba018c65b8517096a033c0658505091a111c31d827304de31fc2f8854700c601744208ccd00c2323c2e48cad0b5a07544328b348cab195443ec35b06ca018c02f81291b0921c6215884b86520c942d887da8cab00141aa8023003e004c171842b06520c9408785b11dc50b8e031805f10e20d7c42542a5854a0b8c32a4879996a0d5c65d477f8c3e1dfc3b5487786be3aaa172c2e519b92076214878485cb3a9c1b28eb2850309cc14082e4867f018c0308e2f103a38b2172cdf506d237ca171c06b0fad0a060eb87d684f7033c0658504801b155c1158fbb1f6e0cfc00682e505c63e9c140827b0c3e19443b542a58a0e0a9243ac50108b1218e293859f0a7d21562f585df08b90a9615286548fb7007c0098ee3021d195602e87db0fb233b20e1c21d00a6406c7c1865503850a963ed8355054a017c42a909f10c60d6c438c1291b011bfe03d86fe90c7033c06580630a023ad242ac7db10aa0d84431486d8a4a14f2431c05f0252362a430cdf903ae38d242ac4870fb6018c7594833825235b2417c35b1ced1f6e417836506d21f6c1aa82a500c6017c419909f109704a46be48358bf6190a417c7db00ba018c3ec8cde904f16d405283ca8fb70d5c1af80cf019601743ed850119a91fe606780230ff11f6e1aa87db104e0a94254482786ba20d23edc35d104e1f6c41a4827819e032c02e85010b151f6e1aa87db102b008c00985ad0a9a0c9a3fcc5ad073d1f6e213863a8e2f217c65b45918b4e1c5a152c8250549125e261878a854b209c31482a5092e16443ed835f06ca018c2158e728fb7209c24b849d0216213c0bd87a88b23209c314806100ba322c4138497093a12443ed88170b2221123edc827092e1244314806300ba1fe42c8857b105e0ccc65b4591822e209c314805f00ba315a24bc84b092e209c2c3802300260a942c083290c5220543e5805d0f9e16443ed48158b0215ec01180130652018c02e87d5102a21840e08cb5196e0d5c42a486180ba205c2c8c3051969125e41384970b211f563ea87ce892f0a944258581104e18a40118013092e0ca443088170f9607042bd88548cab0454089865490c3018c42fc35f06ca39ca425c8270c52212c030805f10a304a46ad484b80c2017464548418046004c2a68328907716cc31d480b83ae202a41ac7d900c60174678835f1d7120ce031805f06be20b60948d869053100420c4827854e1f8a412c61305461eda411cdc703b6382a40ec06300c201741ae8369191d206640c846508f2211240cc84f08ce222a40ac829038222fa407c1d503ae32ca152c7d90549202e02f805d100b355c0948c849003018402f805d192a1ff60948d5e8fe31fc4445848710891fc62388475109d1f5643e81c110350a963ea87fd00be363415281290fe11ff63ea82a5025e1fc23fac825116607043eb47f180c6017c02e8cf118c610dc66f42a58faa1fc43fa805f00c6116415287f98fa2207c0e0857b11211fd602f806100ba38dc64b812d1ac11fc602e87d9197e1f543ec805f00c611647468e831aee0d8421b858710891f8e3f1812f0fc6017c3f6c1291ae91f8e02f805d0fbb32f40958c568fb3033c06585008fab18a43da47cd80c2017c02e87c9992e04a46b047c580c6017c02e8d6f025232da3e1c7d1022e1f1a3dfc1d903ae37623ddc8a504e91ede030805f04c60a6a3dac05f00ba35cc0948cba8e13087438447b38bd617bc0ce47b182d61ebe22681208f5b0b741ac833680e3061411581c4807f00fc03847a7808a3de21f5c3eb06991e8e06180c10b851a1e176839e844b06540e6407181de01c2045c05b0aae01fc2ca8189011608940e2408b811617060f386b70d0e1702045c245011617023d0d00502a51c8635d87208f2f1db439b853c8f2b10243b2c6190be11d760208f5c8eb7)) (q (ReplayFast.packedGroup 6 0x130c4a54b5b89d22d6a5dac04701e2029a5d9c4ef09d22c1a5d8cbb1162a13244aa4bb18986133c4a641cb8bd617840e54baf8986237a0e5c1cb0ae92eb62778b0097573b6c30f487590ea2e025d4c5f317092e9e30a85f0974b2e9449784cd12a92e9626a84cf158d2e865d084cd099e24a25d1c4d511c12e8656084d5129d1bc63a786f10ab5230e46181e8973f27c426189f283ef167c0fb8b84915f16bc4574933973e130c2648932973f2b742678930923f167c48f87589737169c33642478eb2091c39e4b9988022bfa4a2c4d312892e5e26284d11571230e29888c2972b13142658b12928b131426589448c8716e43018642967f100c59f453f860e1e1a0fbc5270c4a1db439b874d0a7e07dc3a04b93834a3b7255bc4c509a2132c55b4b9189b214625bccb790e792e3e29285fd1db92cfe2fb8b3e971b0eec35f854297170eec35f8758971316dc2e54b8788d211ec5804b7f8b3e2dfa5c0c52b0b72165a565cacb0b4e16944f64acb942a16a45654b7f8b4616844f443258aa2160c1924b7d809202a25bdc93b09aa2aba5bcc6c7083d2dce593846516112dbe784853e96db08fc2e54b698c2a15d25b0c13712392d7e30284ef0f152d6e2758af890b7003442d4859801a21625abcf3305712d56069811e96a316e458b4b4f862e1ffa43ec40f00611d062cf87408efb10742e6c6c70e79166e3be85cd0b9e166c39084bc8efb199c3be871b10f92d2645b879090eb17ec43a874e968713a42758ad2967311bc2428a788c67100c3194b039dfa17c252ec4110be129567629020912f2a0c579889715b5294e2778b02924f2cb42748b209197294c65e48c987ce172a331c6630c3d230e0c68550917f0c641e548bd863e06d60da8550916f1dbc7b248af84ae172a453c66d0f19229629388a38bf63b723d4c00d0f5120fe006883e913b11e423d84651515225e2dc8f3a9117136c3d047c18c0e1f02126c0ed04990a3e072828e9097167c42544278076109a442c4c516e51d6e2cf875a904f00dc52e46e781c21b9a25dc4c309751bd607586f48347135c0d14391879e0e423ffc4e1104d1fe62cf88c88f6304043d842b182020ac2386c0051e090cb603d807f174a3c5c5d1807d173241145ca90a7175617942ee832c886b050c016814101a6417c0b6800882bf008406681ef003e032c7a987ff00be01741cb824901ee018c25a8023019e417c27983d70ff201841d2821d086a162c282843102be0024074870d05991f6e2b187da90fb175c25e432d8aae15d4196487b87d211141b648798932146243ac76f0c4121ce247842e90cb06942d3876683a708c40e9418b8316074242ec5ef05350fb61f681750a012106262884090970c1c464484189a61344493482d860e0c144c0482395e60c1c56744b181de12c240ec0411de920660c681b880eb03841ea8074902b14d4018477f8bf61dfa1c8c2df07520e421f5c56707d519360c9864c8117208c0ec808a8fe3136c25f428981f20a2408f47db8bbe17942f581950462073a025c04b014d1d8e1b183b7007a03841e882dd0ec61eb43748fb70cee1c14185847d07e91d8e1b183b7007a0384235847106161d8c1fa479d88d611c423b8aea8f37169429e47978bfa14943cb86208f33169476e4733817a004c39980a68ed30d5c67646dd898a100c20c450f80f201fc68c443b882617c2198c0cf0196018c02f887485c73a3c74485951c8d09ee2ff843b0dba1da2049cfd50125022e0eb8dda80d305fc7dd400d85c609ec031805d001a21e465b400d84f60b8c1988069011613941aa806300c2017c02e80530c5212a4253815d084211842ee86150f3200346708ccd191e336c1f0822b01d614443cd881d11620c0c13f400d84f60b8c034862906aa022c272806300be0cc425384a90842118430a879908620574231806100ba0f74287800d06ae14446468cd70aae22ca006c06100ba014c6498b5519de155c45988cb0f3a05fc0064799819e03342e1433181160cc419f470989b6043a287c05f00ba3164286c35718bd10d627280cf0196018c02f805d0046007c2f385dd072e417c7a98461087213fc44342e390fa0b8a213c1fd012d0b8e13d82e2867f139428e427b80d20d54011801304f60a06215832484f70a04034808b09ca0d54031805f085618a4252827b0bce1774230427b86aa09ec03442a580c6017c2f585df08c10a06034842b06aa0a0402e8127108218ea140c35500d201740938427109501a6034808b09ca2284031881506621434152833f086a3acc2888280886b0d54031805f10320d9c1b48ea51b0a10b421a88728a1b139419888a106aa0174286881906c20d74219835910e610b4668450d89ca2284030805f0a1e0d7c71a8d8b04e610e46fc81d70fa10cc600f81c38026136c26b810e80d3022c27287db00d2070c19885190a1d0cc627288a106aa14643f841c380c6017427288a100be336c66e8c5b0a1a10d428c888a80d31394450806300be01a419f81c306d23614733843510b9070e031805f105901a640a84e51142018402f83dd06c20d7c71a8d8b1cd209cc0b3843901ca07646fc879900d206143848331038521760ec87d0902b018c43d881506c20d7c74548159d020da473f47db90ca1952287c4e51142017c02e8ceb18c2144421c888a854b1394450806300be) (ReplayFast.packedGroup 6 0x138426085ab04961a542bb82a90f7609d439582d505b20bf42a485ef0bc6042416182530952171c19282cd05d605d40b884611856066c5ec87330665066e3bd84ff08da2f342fb819a8ef718943bd876b0da23b1420f8b431e910aa62bb82a111ce12a42d584e11676130434a857705522ce463185f31eca2a043b685a3057a19b2154c2a917b21ccc5968ac716562c541c585b91d7d1cce2f98625170a1db436882bd13e6279c4ec8be514050aa615484ff0e662f2c7bd8bcd17bf066c2fb8be303c62bd25e6cb2115c607ec52b4bcb85ae37bc69c825303f207ac72542a98be60aa41618f57113613a45e38cdd13930af45c242a98c4a1db438e85f317960b145f38b85057a0b1415489c7139227145ef89cc97972fec5e64b3b874614bc176855091cf171c16b8cc7047e3f6a399c73309d20b1464b4733858a295a362c9a103822b9a34ac257042d092e085803f049606cc02485ab0d2a338431d46958102138439980ab018202fc06180f11846404c16b424b82a2092a348caeb158e0c0454c45d58162003a0cdcbcb09fe13a415e878b0baa180c0cd8b328c97095c10882d7046f08dc0f744ff93de282c4fd8ca917d9092e2d58577007e02040a3863b0bca057c09383a10aa2239c00482cf080a03a467382491fd6055c1cb80f719da141c0c086910d2a3e64362813d09fe22340f880990422092c0398b3b0c9522367bd888c99db17742f3909f0ae6119c7aa845c99cf239c0048f8119ca3c8405281ed11193396017802b1ea63e040698ce3a0be002224fc29b052e05c40904485893e121465b440f8eca29742074bed97da278265eccbd1cba076470d4ce184e6049a282c0bf0a09337650485b9140d313e3028c4e99b308ec0e74cc7847e170a658c3e9069930ae231845908cd1d96131876497330af480e49879962398c1ad8e66919330ac5cc8ae2866b232419a474793061d1c4c34cb79442289423d8a2a993f16a41024c7b85d6099a3dfcc9f18f61efc6e24bd189122f420c3c03703ae061a52ec61914b91ee6082803084cf0994133803084d717ec31282c30f7109a6134826a995f034c1a6444f889e110c2f84c6398c62ce2654ca1109d2282a64fcca9193d09ae13580308f9700343e54ca38906122453e45d38ba610625fac4eb15fd2d0e5a18ca296732ce45fa8aea9953076c0ea8c8a892b125473a422d814a08b244ec89d1485328e56a84ef15b92ff623e8bfc993f38243df8ca8992f295c51c8a4314562fb452f40fd81fa03fc2f84c358bf630d2640cae315220fc455f4479820611721f8c3f108f131b64dc81c116552d7e2638b5e88f30c0423c8eaa96932d2441a4c6b89b618ea62ec48318b9319e009802300ba018c195838098cb17ec48f4c5f8906317a62ec47715a50e6662e848108d62a2a0b2cefb02ca0e647814c638906122c4e94a818906122c5404c5f88ee2b6262ecadb08ea2a0a62ccd8118b20d7c6be437f88ba0dfc22b4c5389b614823f7c00d0fdd313e3018b0a9877373c6f585951bc5165e2938596987313bc2038f26986f136c249852087f340dc1fc4bef97de199a61ac6050c0e2932619c2a705a930c634287028a0b030c2824c2f985e13142638aae985f2b8c2688abe985b0c1c1828a6e9857100c2038ada985313145874c2788ee2c02390c7211d9d30962378ad697e728ec2628a4e96ab2fcc5aa4c239e5e0b6240ac6150be214ce2998814984316b418a83c0983f120c4f94c1d8c02305260dc051064e306601781b8982f176425c46978d021a5a60ac5270b3e2e4a331c5fb0cc5267e265899e970740845c18790818b03143b54b678b3e2d9a33dc4070cf5304e2d3859f14391b7e36f866a9823197c3124b7f8b4e167c4fc4b678c3e3b6c5b3467b8c1a045c273867a8b9b1734425467b96fe12e2099c1330cf613d245ac605080e13bc45a8646981f264c26389ac981b013405a4c0b89c23cda604c4cb173d301e2938598980b132c2618ade977707042ad4b7f977610f2565cb7f15951bbe20384e70dde4102601c3070dba2ffe2e68544848f0c1c1234bfd890e11c453c4bfb89ca226a5fcc48108d62a1a5fac4871505103e2078ee897e70f9419a4875881e17c2255c4ab10e92fc61c182fd07812fbe38d84b897db0c041f884791e7e1b725f5c71f0e1e1b725f4c40709ce3ca25eec3e5073d2ade55b8bdc97cf2f9c2d485a113992f9e51b85a313892f9618086dc97c32f842d485a113f12f8655685a313c52f7e2018ece97bb2f7426684c315492f7655384c715b92f1e5e385a10b4627925a3c403168d2f665ec85a10b46279a5eccac50b52283a5eacf1708ad2ce623e84811531227652f84791455225e26584c51629127e51d847f14490cce54c8b2d160e2cac19985b91d7511b624f8aeb112e2bd2233c467113a2ce4236446797b22f542334bdb89862b8a5eccad515d611cc53e4bd588d211fc54344679532119c583446d95b611b45414bd388e22bfa5e8c47709162a1a5e7c0c309f92f3675085111d452d5678b833516aa11825e5cbcb0b42168c4f74bcb943a16a45684bc99d1239ec1d98d32978f28242d48abc978b13bc41a44ab9eca229c3b58ec50956190a3bfc4eb08de1dfa5e0c4cb09862b825dfc4cf099a24b2377c71f0dde3ca25dec2ed07452eee377871e9773011c0534bb7899e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2af256ecb511631197e30684690cbd1e6e183879a948b01345ec491984c62f6415082d31a260a5a3cec2ed20bd1c9e26989188c1f1e74307848309122b52378c4831a05183e3ce8b070f3a11f456d459395f613ac5884467970214ac37841cf81a2073a09eccf119e6190466541138216291409e811308ce2fcc2c944678c2a183c23384690af22b922c9c1130aee2c3a09ec1130c2a15dc58041138bf2164c5228d29148a18545ed8add0da634ac30a8a45058a097c0a385f9090618945a686631eae1dac08a811307c213d4364813d0e4e0a0c15d8fcb0312088c0f38bab0afa2a1a695c6d1098a100c241841a9a530b1412f811708ee2d325edca450c2a2f6c56e4d2783c6097c16282bd05652b7656a8add08ee2fce2fc86250ed61c5461c4bdb857a2e143698a45192e078c5ca4a458216185c7b2876d0c2a291451d84690da2293c5f98b748833100418384d10831225e44b8bdb15d508b62da822c9a4703c402480ab1dc63f3268cc3bf177904fe07d813e8e3303ac38c406d80720d940364d158ace28d2689cb370aee3032687c35f00d9343603180d700520d320cac195039d1ace1e883570d650dbe175836e88bf057422f433987be155c19c41ef86ae08f20ccc19903dd328e21c833c87270f3c16f839290d70a7c43540e782e60482036c0e700d92d7607683fa8b83089c2e045658aca2d721b7c36f07d51cbe2d6872e90ef328c43b8cd299470d5c1ad8cea96732ce42458ca299f709d467bc04d021d2fb6241848915c9112e22584410be11576292855c83e72fb40fc81f319f52fb667b81f51aa52fae5f58bec9a17186422d4d0989c20f02682c8331969326e596847d15e932662ba85889913356c0948c8a8e8b1d1436e4c8189a613545554c7988122e9a1e4c5b1079131de24c85208793137418e83c886370c6c4394c418b6a3b8a5acc081010a2d623a4c74918ee30f40f98c4098ef07d40fc8c78987f32242ca8c98976f1024246845c9627414c6404749987e31dc0fe8c9a836b16cc19081b48df32edc4a984c9162519b616084cf0cd91afe7cd82d8877b16941de86bf0a89198633087488dc31be43704d0389122b9a5ddc60b177511e623c837e9a03111431e4cfd847608920ffc2bd03fd1a3e00c868e99eb011c0574cef8c9e3d7c676c26504e9297652e80308eef0b14300881f0eee3d9240fc1c1103d339e31a82110e6533962888180906b13a441a4ce399c60bb40044bab8eb611fc5d54cdd89ae1234654c04f085d325e162825f056506a63508675035121ce20488729903056c075867e98ab08e40f747ed8bee134c33647dd8fba04bc3f64c5198a204bc0948d6a98a3320462a48b998a204bc45c4c81825632ca628cc8502563142631c4d708561482627c3e50d0d30ae0b681408c93066432443e3886a0922125c25f056908d603e807b1a0d073648d84e91231064e0c9823503990406080824a83cb0f8c17981e4855b0d741564c2180ae01641434c1f8b5e0842608c0f9024504960b88124970711bc5c14c07880211a46084b419682191a5fac5ef0bc6116a5f6c9fb08fa28425f5c489183d04f627a813d1f321c9a5f3c2c514b12f9626e83ca97c716dc4574be1857e19b25efc5f3057e13544534bd985421caa5eac25705ad2f367818bd489733ccc25c4bcb87b20f4c1f08ebc8cbb181c32e8f40829f03b41fb413f829e04fa5d9c19503a11eb61e884370f590f5e1eb82e1066d22e60948d569167181432e902083933e0c0e448b1899a19b2443cd77025232fa427c1372081207e12f82829007156c27584e9110d1fd6275881e8faf018402f85ed0bbe0a6a2adc7d70ab622e40068587109d197e200865f0c3d156e4018bb3116600344278583116214942fe8257179616dc310839b0ee60b0c35a82d30ab60a843fa4b938b3e1cdc3a68767172624ca5e5c8af10052e4e0cf81e10421200e5d988b3001a213c2c188b10a4a17f440185a717252f1e21085f0976700342be884e9737185c3db494585420a52126c2210499165e2cf85969267167c60348bd89ba30823bcc94512651d662da88bc884f167c3ac43c58b621de206fc0df084d0f0e1e2863907852e162fa8b9a96db013c790810e968713a47a043c98102021c1e44a5d84d2297259fc4c5167d2a9e2f685df053122762fd8c4e890b121444e4a819eba049a4e4cbb317ea2c5243ac61910e9239e3d185ca8c672fac319488d89122a9a0ffc1e303fd0e36202838d07290c9604383248ef71dec71e8d2b03f2377a3bdc77b03e607f4693477b9a2607d46ea4733880a002444683a0845f08bc0f546e783c60aca154c0451eb9092e0b581208337092c2d5819b09b60aa20cdc24b033616ac26f82a8871b3dec1c681f507550fc601e86e6855318ec2f2833307e215420cdc24b03360aa41f84691831a07b21f8c1531f8a41ba154c19b03661384260819b05522ce4631848307e213fe13982d888db2db416643f1857a17cc0cf824115022f840f18ed885531384260819b035e06dc7ae827305aa0b0c32482a9095215dc2a783f10d222a644dc806b19a50fc627f8bdf19010aa616184a90a9e18943b58ec51e920aa42f984e9178e27244f889d707e227920cdc24b0b56066c31d85e50aa20cce0af81530106339407d8fc5009e0024192c2ed00610aa65ec87328337) (ReplayFast.packedGroup 6 0x197e16c820f1ad9070e0e1801f0026043a24cc2bf19a107ce0af806100be0a841b0876483d3318445c41c38046156c0e181e90946118c0f983311a961db43688499103620842658b748933352c3b686d1054a10945b484990f9a22143ea449980c2017c02e889f03821f22212c4e900c601843bb82c5113e1854765433191020cc427488aa866320dc30388ab110a1c2c76282c50c8d07ce01187d883d3008c0f48023066107a62ad80cf0196017430785030fc609cc45c880118c2202c3fa8cf08387008c02f805d05421edc30c8d630fb9008e0af8023097e16bc0af8725003e07a2011c01f0386008a0f4c0130e11008e0af80cd017a018c02f805d0046004c010863b16021e1405581e9037215f42e485371ab207cc633838105fa09bc21285f10bf235a44088807123e20320f9c15f0c762c043c285c918a2124c24c8013004206e406681e9017a02ac0f988110fd61fec3fb87f309a2197a628c15f002600846b68bd89173017c02e827318a2358445c4c6180be0174167880104e6202c630827d199535b63c281b883e7017c02e81f31ad704a43a44d698e921dec09681f29acb0f4419b4d638216128a6b0c06100ba076c0ea8c949abf02942da82169abb018c030805f06c21e023d2c17b0f49341602f805d1a093566030805d0f7d355e275888690f3135c43c4d5589922f825d9c1db19292da6031806117662da267fc4d718ed297615e82bf11fd249615e82bf11d921562ca8e5a83ff1af40ff46e1963613a459343df876e00f41ab82dd0d661b84186433d87be0cf236bc61908ba21542f385ef0dad21d62fa85f715dd025e1e783af07ea40dc04b46d790ea297233ec67d0dae33fc1db8d88924716d4779408d924624bc4928841011911a6234847b134d024e04986e8974713345d141e78312088c0f3464d8c9a3dec14b4a4b8be6292a6a9c3e7073d0a7603d829c99bb337477c4b7b96f6134c268892e9aa305c416a4d4f80fa086c7dd4d3788622f442388a989a4b13441838b790f350f1e5e88a8b090e2c1a025c3c700960f02609cc13159a16a450b4c138b4e16944f745d99826285c2d18b30856b1b4c38e82b50bb23b32691c9030b4a242a68dc91b09922a32688c47b1111340e2748c1699bb32c442a4cd189a604dc20184b98972092a60bc1370992305a446c4090d610ed675885111d590eb62f681948333120c44641878bc617a42f78198806716a42d285a100660ed41d68d251a6e312c68d8d110452061a666c2c51e8114fe2d2853e8277180c09d4ca387ba328a0ffc5a303fd053e1ea814e98731264629439387520e4a0f7c3d103dd30c61058f42871b3e541c6472d8b5a1cb260fc257183d1a562d78694846b01e411a4c0988123372255c5f30955192e2d7864a811b17dc04643db8bee0f6a0fbc5f303ed2e362d28b8c9807181461c4bd38b4a300a324c48917a50e663248398968f141c6044877898a2d1a42eca8509d62a3238bc04d1e891bde1068d2286cf0f641d48511072230c437b423984721d421b0c5e110b90b96172887706c20d741ac8cd085cb0b9438b836706c6336a38bcea506d23332337c7171cfd12de2ef85ed0bca340a1c3c66f167e1b8c1c384b69a9b12dc69ac3831a1133e62d7873a903f182c40f48b3822e22ca5fec18d18a92fe626f887297df07040ef48b3858a097c4594bb38b6e2d22062c0c50c3d2b56264813717dd14fe268853e94f30d0c30a840908ad229e2f988a693b7136c28d49d98a4a2eea4eac1a51879274e26c851c835307540c281fd007606a209dc52b02750816160809109aa3b5c102466d8b5219b23c3c583033519262458477090629e2178cbfd17f229f423a8ad4852701f480541f39a6a07cc67c424788ba03e41bf423b8382045c143415185e205420cac299053608ec0ca4151854e09d44b1824713aa1d7409386110b02276c0d389d90af617bc5d987bf0b92054431d42479386097c14989d3048e100430682750bd2178c31584630b0215ec4ed89dd0a4a194c32b86a30d8e1e6c20d89d109823cda178c2a30e550a4e149849b05130a9c1444293821623b40bd89d8851309d42f1862a848f17d44ed85f30b0227820b9c5250f350546153862b08c6065c4eb81510b4a2744270817b11d905464e984030a72130431b817b11da13844e88323060e091c60187870dba067c365871117b209d435182d502a2270c2f7825d0f360b0c3248d2d0ba20a0c720803b02fe0a4a08fc409085e013c193802d05e20bb4175845708ba05cc7bf811f051200243ca440f84c6103a3afc25f0ebd1a2e153868a9a9712243124d479e5e0b5a6a2c4d10f1523364668d439f8a054a685c2730535233626d83ec8ccb342c332811b1199305e7a4878f0da61c7460b82b48f3b0f943ce4c7b80c631ea3a5c5f70e9534e666883af199d1b5e33e8d7e86031b5c18089949a6b02240f98d5103fa358a59ac035007600f463e498985ea0d2a449c0190056043a180cb350dae0c044c4487d82120414299482d809e036a36bc82d16690ec682f83c2870f0ea41d883868cc30f6444940ff81fe21f22ccc81f0cc22eea159c5990dae0aca695c0470151340e17a834e97e716a42d28a048e5f16bc3974bdb8056005c0dc404380863d725d5c2bf16792e0617c83a296a3137479b4b018b5a3b4257dc5a50b3e)) (q (ReplayFast.packedGroup 6 0x135c0af445b85862f521f0c48d11190a4e3e084e5039a05f626b8d29122e057e246851a819f142c01080cf0cf6057c162817d14fa29ec0f3c2bf1a0505f623d8a8d057e04dc22d415f8cf61acc231848314f60afc16285f3182e0e1427285a5172229aa067c50b004218943b6853b02be079c12f86250ed61b2430082c505061db436982bf192e062480e81371eae08ac3e083e1169a059c61080cf151a2eac373859f02fa0a4a0f3c6d3057e19dc80e415f8c4a1db436982bf192e407409b825f0ed61b2430082c505061f047ab83e1169a059c2838677057e18042f980cf14f62eac373815f0b3e079c27a86830d6d1c261608b848a7718943b6891d058a3d5c2db88af124a23b40678b848a1700842f9878d1202289c29d8be10b3e28a2242c1371519116e80e83ff916e1b520bfc4d90a41044e16c82d50f0605d43aa40218216008459c8021090a0b147ab825f169a04443e084e50c4a1dac762876d0da212a4384817f0982138436b8113168629ec616841e82ff12a43e082c51eae0f84312876b0d92180412f828304562d340b38c211d8a1db41ff8b430a162124373817f13ae3e7c2d7825717ee18ea1ffca7d1e962a32089c6010be62a5c29385b90ebe2a541ff811308b51c261628a9316862a3a242c021144e288465b8a250c4a132c3b6848505861b9c5ea89c28dcf0af45c24485996e289433184e9144500860858485058a1b9c23180208dcf1f042728754890b289c2fd848505862f544e18975182a28a2242c5fb1442226c24284e5022a274c50f46d790ba13a42778a86892f13a424b465d822e13bc32e4385826e13241c246bb8a4e2a82359c48314fd19ee2418914890b118c24280218042226a33bcb61151d033e067891509a6132453d44bd83c612f232dc5f50cb519b612d85ca8ccb04dc2038664897b0e2c203813716ae12f2332c7210d9d197e09b867a8caf1cd434d89328ca710241e3455b9242122448d454795361224549453b9202132451145038a0614ce29983af075234b2299ce75076e34ba011c0230a8e0ea41db8c488a0734c474283b31ced13f654884771509139e657814a884b03c4056400380061b5a207c0030e2d03fe00180fe881b000c29943c7800620521b0c00310f90cc60018664864b000c6a3430b800621aa12cc00304b10a96001832484d7000c20742678006099a134c00304d109460018c2283ff000c1284073800601ca0f9c0031e5d07a60018ee88387000c77540d78006035a018c003006106fe001840c83571d0c5dd4177857a2cf2092c28d0249057e2ff8401167a187c3b686d10ebe14ec41441158a7e1d82067c4c50e4d033609b88890eea092a065c86303fe1cfa05ec2bd0dcd01a6293838b0ca6195c35d86e30e820aac76740679a6e0f1a031c5ad1de5017e00181090f71017607c8120804734e462240038196000c153882505b2007e3c182d480270d6c713400d85ba0c2a001c00d00061f9400987c70c02007c03187ce803f156c085817b0f3d004e006855b0006033c065805f00ba0a8401185031aae1f42006c00d0006004c67f87ce8027000c3f280130542019c3e34013803e004c20a810f09b6000c3f2848300be017416a865f0fba0b0c13a8bd9092609743e387c31699019e30080639e961f4a030c4010d19014e2d88ed080471f5c0f9400d8f96000e001885b00060034011881700a620fc2418ec30eda1b44030855b107e00340af8b01107a13440af801f0026043c20f84db0f0a2302030c00300a620fc241800d0046205c28384a900be01740f487dc80a700340018023102e17cc0af80610ab63cf43b680630fde014c31d81ab09be20f433687a880c701842d780030ab6057c39d817b0f5101860af84d70c7612fc029c00d0006008c40b87ef001a16ac4298c1d10b1008e0018023001a211423b806100be251400682c30cc613bc42340238006008c031805f0812186422e878108c61394135805f00c22512011c06100be20fc011894509060b0c33184e505423572011c4a500be017415087dc804313944ed400380a6019c21880210006008c2ad80cf0196017c41b8471022e22ac27e84e71b1a10a425140678046014c2ad80cf0196140444c88a1091e008419840538042000c011855b00a6019c6a5876d0da2156c244806909be10a40f487a480d301a468887c1103501a63e0882080cf008c2ad802100d2200a029c0210046156c029806700d3139427482a5084a2082033c0230ab612241dc866280a7033c065805f00ba140c40188868043008c2ad815f00c2017c1508361052a1f5c5cd87650586014c44c84890041014e0658023019e0a843eb815f00be01841b087650a06156c02e8d56804322447ab85b91129000e011855b0386042c3e487a50046070c06687d5021634143e687c505ba156c43987b507a2017c030805d191210541aa8053038206fc35986e91f6e3f5433b8021074e0c2c001806718ae045403440218ab6033c06580bd002602a4010850300ba1edc38440218ab6033c0658013004206e40f881770a06144469947d5819a017c02e83790fb91f263e48bd8819b057c31d85c9054203340658b648f93160c3e447cd82be1e123e4c15f0026008425f81b88cbf057c00980210cbe18ea3dbc06100be01743db81d719111ede6f485111bc91c2665f85111975) (ReplayFast.packedGroup 6 0x159c17249cd8ad60bd47858988931f31fc6438c3d18ea320c63e855707bd254e63f8c8306ae31f24a7cc93191a0d5c647401380260d941af8e228027004c7164945988a312c1ab8c468e8f1d1c4c24939987e324249bcca119ae1654667493586ca0d6c6c24933871a0b4a126cceb19660934679493188ea280242fc475135501de1508076905f15a425783570969153626b854d0c7610ac2b944ef961213bc58d466f8cde217c4178cba890f121c23a8b068d6f2f6413182cb0d6d24961538bd904c6184c16482cb15fa1aca490c1171355247e08b8a62923b134c3adc30516f21d6a48dc11714bd245e0f189fa922b134c262894c90bf217c1ab8cb481ab03547ed490984ea013477a45718ae20a6a066c2bf01991dc620087710d1924162818a748fc304dc3f049018ac6336229ec3070a7923ee2928d24895712ac4c847cd8f9a2aec2618ac28ab323c426a89e2886714ac2dc86430866156247cc59f17151d363a684d5098e23d23a6c8ef09922792213c7370e9a109c5f8859685270a4c56f84c9126923b60b28b9091cb25442648b1091c3238426489ac88ff28b4517847f143d1f163e28903098e241a460c9090992293a3bac77509a2132c562447f88fe222229ec7370da214f42eb841c917302140408214916f16e45dd408d8c5a0232412c825180a30a245acb0f0992253a455ccb91982165464e403f807e0b1c10b47d78fae0f0a450c1e50701227e26b831a913318742c18398912b24fc2648af691232d3c0cd488d8a5a31e209dc1c102750a963ff82a50459220639285e7024e068c3ae4775955a133457444798eea043a133c5e308f20d0413344858c2a10242468484878b0f141e4853a8f0314b43c0466d8b5a19b227ec5df09f921f612b8d12855b03ac156485b81d6216a199c637066521d62f9887490d7130c6a645998c161662233c5b908cd21761318cfa8e33057438c42ad87a20ab242dc15d19c92166027837a90a70afc15e88f0908f0af44234849857e23aa423c2bf11f9211640b81a2907f0c14516483d9e2e1e7423048378986133c4a34821972a2082414c4630a42183a412cc0515c920865e08ae89037206c4a584c71259206e26484d515791f565df87d509aa2b1240bc30f0569102e20582b4902b0af415f88f89023122461346838d062684266898e900711dc5514407880e13bc56a47c3891e29e23dcc7c309aa1ee2400c48910050236420808d09aa1324552475f900232043af467b8cf624e4268892c8cf7134c26a8aac811b18c4420867b0119203647184d51329202e15f83848e432d6c3904807972e2aa42638ade8a8f2e1c2a347cf8bfa1f3a401c4831475164e2c984e914a51c5e2018b7683cf079c38b8ac09003320449b47fb857a0afc47d47f794b611ec51f47f5805a006c08747f38c2a0d0c2478409048d1fc6075827e8fdf354416a817508c111e62f784788fd709d4084826682e305d40b88458864b030405f80c3059a0c923f2cba31326133c46d47e38fc6272c2cf89cc8fc7168c2d38a608fb309d45ed8cf68faf006c05347d5977e254a3e9cb7f13ea168c57647a98f5228b426a89048f53134c26889028f1b1ea4269878c8fa3239426a89968f9f17fc3008a488f9b131c2668b108427084c10847cb86420c4c01847c98f9227442d089de8f93168c2d48a748f8f13e40af47c589aa13245174485890a0d1c12347c3928e131c49447b989922ae225ec25f09791ede15f82bd11a9039e07c80e68f6b2d1c5cf84c5140503f607e810e8e871d0c56184d115cd1ea64c784d511b91e3626888da8a7714bc3c6446988d214ea3d2c50313011e7e26484d515751e3e2ad800884d704d4600421396fa084a0f4c1e90a5e09aa3c6c53105691e062978cdc8eeb3cb407e476188ee120c56b475f89a224aa3a1c4cb099a2aaa3a0c02f003606e239dc50315911c9e00b80aa892f0af424b4721975a2c3a38bc4d115c91aee13182a117b2303414b46b7981a1ace02e829a8d07132c26889928cf7131c4984677817e2f3a2adc0b30719151e6128ae48a77267423789a08a172f6c20942b5821a0ad227ec5eb0ae21182242cc09090913d631c8520890b0c9c446414381f6050a001ccfb1126046c00142058b52081215ac10700610a4e26984c5128d079e26684cb1551033e07c829a80d303fc5d34021804228ac0348921019e2a6454881e1857e0b145a184e9026e0ad43c740cf9536033c4908a91058a132409b817d116a2a2a0bec48d18c62232067c92115062a4415f825f0bea181c09b8403203a1b5435d86f280d3008454d8a2b00d22a64067825f058a2a442fa860709d2100c35d8b4080d3008454d8113145601a4067c10b150501a6550852704be17d43038069019e1b5437984031521033e5508c9703c2078c4f08273183d01a655085f5057a278412b87f117aa3e5454880a5080601a453b40218042142c067829302fa12142a381e709122a320f3c2bf058a17cc09b81e7070a16942cf8a710fc22d42242c17d0042142c067829308c60b1424284f517f6057c27e44f5857e0b142f98c1709de0e1427285a502be2e445364485858a2a3c26482bf0cee2a3c45a8c17151213940af417d8042142c06782930ab60b145fd817c852718943b686d305260b143e082bf0496139409b8d29150a057c0bd848482bf))) (q (q (ReplayFast.packedGroup 6 0x95c34a85551ec60b5a0c2cb510d1e10b43c24135815e010c083804900ee1f2c021804900ee102c2b98b51015e145408382a70b12154c09a8ca90c7600c42e485c504de0bac14f89130ada203c5308185038a1a847f986750d86093441381ed0ef504d6021842d015f01241538043015e118c1938066815f010c02480af005e0a9c1508135094e10a413e819d0d2a12fc1d18d2b1ec600220cec049015e00bc09a82a7094e09f40ce83a301661cca0cec0af0086012409a82a704ca06a42c485350bc22f1c2e4856d0c7e067209ac0af026a06a62d585310aa104d605780430ae60124017826505420a9c09a84230c761724172834b01aa0b5a09ac5890a6a15cc2f8856b05c902be0248077054e010c20580af08c61ac403340af8c960124153804300ee1eec2c48107015e129c2b9810d04de273417240af80920a9c02180770f76162420581070542043413782b5081a09f405781a9026a1c941d084af072a07b41d581f913de0c0c50b41358b12048c31a85c9139a17c417d81f70ada0e0c009813501170cfc04581d906be261a09ac921026909f6580872d0c7a20ba0d4c5fb159602bc0d48725086a09241d0839503da0eac0fc874d05562cf20d4c0af159616242fd861f0eda1cdc20685530c6a17242e289cd0be20bec2b6801304fa0f7c19f81a903ae151219fc95303aa261213ec0130706048c0fb84d7026a09f419f86628f7716ac2a8852f05691ade4c08963131a236426a82c1114d071603881c5043a39aa1efc01307be022c0d481d906be398a1efc013128a263c0ea898719560f7c656463f9ef60b5a313c9bd159a01ac01145e1808610a431d41a980260d6c1b28d410116261c6f98eb7035201c225bccc506ae3322024c75d0091126e05a84b680c7171464c404985b2010c024806304ea135c2f4865488431eec6454063808601246318062864f135c29040638092010c26b852100921a240218271020e178400e849b00c600842d5888080c7108424d842f09ae018c169838d0f0a2a142c4856b0cdd07de62c8935064d04d64bd88d712c225f44bf897709aa07da031c4d700c61d043c284af0ad204d41ab863e80c7018c1d180b30b921c922f0c04300921a2421785e10856189c2a78c1a8c4f16b447645e18086041c131804909ae17843c285770bba121c24f45e180921a2402186270d62178435b89188c4f010c024849b0d12143660684b793ae1622243cf5b166e0b4a217cfcd05b10126021804904ea17a4217842d0c76172416c442f80922f6413a8487051217b42f78043085e18e42a8802100ce232a243c04304ea17a425384290c76172409e43519762282c4e78a111402197c47f43278a1a316a024c049064e153c2bb8043094e041c033848706a2034c09087dc890f13ec17284b6864f010c02484a700ce15cc5a886890e82121c0288326890f01242c486890086129c0338573021a02d40dc89d705b2172431d8423031e15ac54440498af61a2402180490c5616042ee874116a20d3c0868327015e206478083a305ca1b5c4e140498af61a242c08741069e1a24021842b0c4e121c27d86d70b16262c2c087410b162d441d181b900921a444e1c2e30b8e04f2171c2e3179229d24c5c421031d121e215866e80cf121c0334985995a261c1ab8caa90bf122c42f448797a2121a4bace1b025a356a41fc0c1017e096c5b247bb9c2a0d7c70c474785e21d1a3b4ccd50ed2337a2a4c83f146512de36b8e8c827b0a9c16c40438eba010a092c64f10fe0b5a021c7bb054e12941cc89df0086224c5ec81ed027a16ac2bb81d1096e0b5c2e58125146a186c2a4880f12ea262c4c2896303c6045c6b3480f9386203c64281d91bbd270e7078bb31b9515262b982e50a92260e02780fc896f1eec15384a5073215cc09e878504b6010c5ec89df112607b42d58577098212dc2a4804f150d244e6428df906be37d225bc89303a20e642528551096e0b946088983122620145dc89c303ae31340fc8ca49387372c68e81f91c09244e4e189e10eee277209ec7bb054e010c5ec8589004204f443082d7054e12941cc857300862f64172856b01aa09bc4c4413d827a218602783e98fea0ca209ec7bb054e0b3c2e484a5073215cc31d84c10086224c5ec864f0b8e00844ef81ed0b121294172856b0ac218f41cc8a830ae609bc07e8989008e0fa41e1813d10c20c044898df11ca207e469e486190c2075c1b28df0922725cc4b48c0712cd23564b7897111aa24744b347bb80862f6416c82d504ea21642e485c719de17a42f185ed06f61eec31d801b008e244c14485890aea29ae06a834a92270b0c23184a5094215ec45584d9074619bc2818913143e29ac0668a6e93bf010c449864a8087010c4ef4a358aee28d2544c2e500412a1e30d80fc93bf09cc13889df0d121f642c084a50fb92a0e5418c94950b01340c785f1081e14bc0dc4983930a260c603898c950738a41b28e3494f7153c5244a79844608ac6534a6d9b8a345c0fc8dfc915703541a8485590aa076445548559c72215472f4747997a1d1a530cc951c5e0d7c71a494f844608ac1148e4c8027004c4a74a5b8f9e2cf2529c5031331293e2818a36949330641944a3f9ebe3d841694a2d8ad62622512cd211a76165469f49df9822098c48449d784c61ace30b82970596098c30b86b293a3) (ReplayFast.packedGroup 6 0x15dc12b82530b92171c3c2825b118615442608517015a050c2918b810026008c04587c9014e06a40198a9f14562a4430581c101c900ce2fd861f0eda1dcc36886b5006622dc5108b75144500ce3fd8ba88047118c011844d00d60754094867c8047062403587b703aa00cc5d482c512fd004e11a8551170214bc2f584a90a0e118c01180a700260cbc37e844d079a05840ea81d7159e28e456881c11271075e2fd861f0eda1dcc36886af0d4e11fc5f781df06d621a44a787f083ab1edc4cb899912ca266c2d184aa80271da44a2815d166a004a053c08b143e29dc3bb8a72802708d40098769128a01644a780a701ba1bfc13f8c6e826703fc02182a700ee00c413780af16da0a84086411f98e2332c1578ca4821b15dc2e481930aa102be44680ae81ff00c415385c70b12010c30a8077054209bc099810d16022d442548893105a1fd408f85eb01fe15d402383490761071640281d70ff904ce32787db18f2224a086c031054e096c12b80ad04de172431d84c10b8e0b3c2c4804300ee0a84218810d08c610a425485170646141c0e280210fea0e8c1538133159601ac3db8ba90c4e2694474891d138107162b0844a82671da40098189128a05740538059045201e406e83a30c8204cc0a18c73096633a2086c26f0c2a043408f85eb0aea138c228851e823f185478a8246821b09bc083810d023d06be80b846083532a745148777154106260c484b706b60d9474c419d804624dc4cc41899d2a330c1af8e9082bf06bc2968068826b06242e040e58716119a018c2730061029e1ee83d319b5022e4b186b70b522602018c0430062022c05380530b620f142f385dd0bca224c2a8831f021e03e441e8009046e339a053c08b0062029c02185ab091a2db42a885eb0bca177c29787850b96145c1f582d71fd61182053c08b00620a8402185770b56064c2a88b6d0b5615dc3e3815f0e4a0c4c0a58cb10bba2eda045c031054e0a84053808b1602401c2c480210ace2184417408b8062039415382a10086029c449802104de118c191807705ae04947f580d50c9608dc3fa839f0116172c31c851d088a13e400981f7059a0304695813502520cfa045c73300421624191855f0ace01a4009804701160c8c01081f7026b35ac46a40e5814e0c8c15382a10086162430a80e50bce12bc1d08405048e0c040ea856f0749039601884f5054e029c44982a105ae21fc072880f046e192c010848b00d604d467a8748826b12044fd40e5814e0c0431d84c1054e224c3258acb0f6e229c47489bd136a25cc4cd89c101220e2c47c40a78062010c246817f0062010c15082a7090a1622018c0e5014e0f1444985b1054e0f1425480770542010c2bb81930aa20c4409a831f0062172c07c845907da0b5a0c9c5eb0bbe14bc3c084e7048d04d62d6836f0b95029e09a804f07d2039409a804f014d04d6153813509520a8407285ad0b1200844e885ca826b039408680a785ae3fac16b82a116a210d482583a11ec610141c680d5065a029c074900d05ce192c11f83ed0b86064c85381830b16154c1d284f307b221c208fc6150ca618dc08f40e585420b5c0ce82a7026a12a408681070086102416b826f00ee039209ac2d7054204d44498125054e2ce45b68feb008606a43c085ab0aa106a640783011b0604a4669413585ae0a8409a819d9ec634aa09ac10d020e010c20482d704de01dc15380e5871a0f1c057c5890f0a10b4057404997b20b32021c75d01ca04d42c080490086039409a82a7009e042c191832905b2302c17680b281cb012402180e5054e18ac2c085dd18160616085832281cb010c072810b0086066c0248399064615cc79b40e58092010c26f84e103360c8a024c0e50092010c09a82a70af6042c25082d5124a14740ba8f8e826b010c08584a481cb012402181350216314c17885730c761724169818501ca15ec7a388aa81cb061409a80490086042c62982f10ae618ec2e482d301ca12fc3c2810909361d045354185826a0124021810b18a60bc42b9863b0b920b4c16184bf0f0a039417281850af63d1c0c58746830b0b942868020826b09cc072c0490086042c5ec82890732066c2b9863b0b9217142d6802100e30b942c485530ade203c54183011be2334c7578e6500e208ac0728f108093010c26f84db09420124021806f8b02066a024c06f0092010c26d84e109be18dc082810905aa0b64344823304b6171c3a081b90826009c0c783a3026a15ac1a7413589f60b941f786d70d52221a037c0490086137c31b82a704da16240ce82e50ac215ac2b385f105ea22bc285404985122f6402184df09b60bc402488cb00410126144858900ee2f6402184df0c6e04141b0826f00420b942b582f50875010e3ae804904e6010a033c84716ce2052021c049054e0a840218107024601bc09a806709ae06a481d8784826b04d40218107009201dc15381c506420c4c2a68031094e15cc0c241c580de06a6024819d854e0a84010413580de012403b82a70542010c01080af83521eea037c04300920a9c15080af026a019c42f84d700de095c60f84bf080a064c7f883a480df019c26b885f08c601bc3c2819c80df01bc1768bbd1e062e42037c06f0e6506765a88515091624c40358475156a250c584809113a904d60578043085602bc02482a1008615cc5a88185026a)) (q (ReplayFast.packedGroup 6 0x4c0858263148a2f64010801f168a04f482183ab00fa095c2e3887d0b021d0452485bd074a0a6c059856904560164226870d016220bc22f4021800601bc009801b0d122f6452280210006006c08280430c32098c5228bd9002600945a280b5150a110c14d40258086006c30c8003020a098c5228bd9002606e405a8a850b120a6c22981cb0b8e0b62010c0270371006e00180430036004c0a6807105b1006e001801b0216007c2c080130d12000c00d85e90026042c00f827510ce17742f387410af6010c09e8c3301aa02e200fc4a90159006e0098689000601bc018801b003a1d040018013009e017c0c8801f0212292440c82530086067c2e385c905aa3b8c37b83a3059a05d40318021168a118c01282e30a0613a4537406380c62d1459c88ca80c7112c337404f84e2006a012ca8d14fa2a4c5e98a70803f042c001401b8482007400180130086042c13a87eb021217bc2f1826513fa094c12d808b003e029c1a2834705e6343416a86a902aa05d41618cc702da2fd4397846309523b8c0558acb003605443d28905187606945138a9303f629fa00dcab7003600941da804f00c628542dc873a80c7018c512875b092a278a031ca1913f223ec4f6404f809e1cec56e85b9149e2bb430585f7092d013e0e3804e804b0c0401280630a0627a2031c303060a278a012c0250e76018c0e08a6c80c7140c2a4402586060c140d280cb1559006e00d80dd14a61d6c4d0401f828a035416a401b8786140c560400380261a2400d80130006007c021401b8026000c2f482750bba179c021842f0f1e3c5c16a87ef1f1d000e00982d90036000c009804305aa0b2c0be861904c629145ec885d01fa2424012829b166e14b427e813309ee07fa00dc01305b2000c031801b036e010c0098257003a0b54580827102be1e0c00981b70086000c12b817d021e00b45b68425034e034c1cf834d0cde01da031c2570006006c021801302fa012613887d88037010c009800304ae00740be82d51602094c0d3850704ea012461580d50bde178c0aa8d5109f21fbc0458f7b073a029c1bd801b017215dc01084250b8e018c06ec23500d6140c4438bcb191632ec62180dd00b229e413f40638602013e419819c8007004c0938002803f17a413a842f126617a413a8691075610bc00f854f072a0f8c0a486370c6a12bc01e85c70ad20f2c2de83b70f5624b42dd82270dfd007e2f48275085e18dc2ee86350bce1d0409980b307462f3421583ca8007004c02180030c22065c00f8a4504c6224c07e8909154e240414d401f8006007c00986890086065c027813d008618442c081970fb217bc2bd80c704b603940a280b91e2e1f5a027c04f14f62162001c01f0026010c07f8bd9148a047c0d981a116a2162430c80630005047e02180ff148a2f6400f80130c32098c0ab81331212047c07e41578812041c0c78a85079206e2099c2630fb103fe00980ff05b104964ad8b1b1016298a064c855019103fe0928257003e04cc07f8bb502ae013419d8a7b0785055e12b81250266007400f85ad002609d42f680a70aa21622092c01304ae007409980430c2a03fc00f8bb5024a010c1a3834904ae007413a80a7076104ce009813305b105163f781f28267004c07f804309520b540b88782824b09c43ec827103862a142f880f9023f12a43c0410d80ce2cf207fcb51003d018e13180fd121215c200fc0130086018c30881970af6007c131885d121210440ca40e581aa30ca05cc1f3069a1fba031c013008600c412b801f17b22914131861900c612a448487d90f0203f2001c2630952000a031c61904c610243ca818f06e9007e018801f09c6195200fc0310026018c069801e814f013c63d40778a06029a031c0310026095c129825b003a035c6a887dd08521952018c2d90027010c15082a700ee004c018806301ca02e207dc15702b209247b9839681cb066c0bf832513a6008422284f909ee20bc0f98ce300e6401a05cc03100260a9c056810b095102b60858b390ae5018e018801300ee0a9c15080430216018c2f385dd015a002416784051ec6066c010832301721d54222882e817318dc28d80732019018e2f385dd015a002416785dd0c6a179c0cd85cb0b1208fc1f68567035d00c60098c0b00260a9c0cd8013030a00c400980770086018c038c0330ea9018e139826f0086004c08582a7095200c403b82a104ae094c08481050b120d841e3806900420b942b781eb0f6500c60098031054e066a018c013030a0a840098031054e010c08584a905ae136c28e843f088e33f42228c6b00ee16241b0806280630a9c2c480130216314c59c82a10062159c010827300e100c615382a11511004e15382a1008600c416780130bce177431b8009015a02bc05c80e50f3a0c7428e84a881cb179431a82730aa102e60048f17017200844178ce30f3a0f9c0a240af9e2e0dfc0168bcc815b2d5401683a2811708c4112401384e6004a029c2c10122327a019c4f909ee07ca011c929125a23bc4978c1d1205004e07f8031059e01dc15382a1008609bc0578893024a004c02984a9167215dc12b810d03260bf418f8983021e27f42fc80f901f6047c0e2802311d205ec4dc40238ef2187c3b686d1083e26840bd88dc802700c41678043054e01dc07f826f015e04cc254846316da0a8444981250482) (ReplayFast.packedGroup 6 0x1ea433d878d183a04ca038c0711e962aaa0b8c0c5159505be0b786010006169400b819f171e1e6431085270eda1cdc2a283071036019c42381ad034206c4021857d15e105be00180170afa067c2fd85a50f322e3c2938a6482c30c1c20e41578bf624b446d8c1511dd05560d28202828b2b0c267892a8267156426884d311dd03ae075845e822b12240b04017818a005a086cb89106903f62db838881ab15f44ab40c5915e16dc22d839a80cf03f4525406389a20c1c2e98114802f2f64001857d002d006e08b80c4802f006c30e801d0216005a027cb13066d006e03385fb0352006c0c48489009e1a0c7b2876d0dce259408a8966809f06a4341804f057a25ba00dcf650eda1cdc03381a90c3a006c5f681950de1006e0338f650eda018c00d873701aa27dc3a186e681ab21943bb89c680373d943b6853f0e6e006c3a186e713d5006e432801a80c7019c0d481e7021a018c4fa82bd01a9043603381a903ce043406a812583860af43bb89ca821b3d943b686d1035222240564067803a019c26d851d09ca226c16182d704b602340b781f307ca00242e48c6a80cf007430e80168047019c01140e1898e2a8a04bc0e1012d041e2f585e507590376393888a811b136c36c408b858a2d0a03ac22b00e900ae4bc89b31a4e25aa00bc017035200aa033c5a50b4e2592015c5fb00ce000c7b2876b0d92022c0d7802b058a0e2412f86150686226c0db82830b6e139408881bb08c217ac2ba408b811617ec5658a4b0f8a17ec52584c11eca1db43698737058a407444d84ad10821d3460a859105fa21cc570408b8bf620543dc8acb1495019e3db804f000618b4260878d101a21cc17e87f30f2e1f42027c5fb1eca292c3b68023170a16944b2402b824a06ba00bc1a9002e304c52e810c804725bc2d48994802f06a400b80ff1596008c3af878d0eee1ea2011c5fb0056292a00dc7771389005e07f80170352000c2f78265108a008c00d802b826606ba00dc5fb0035008e02788110bf6013c30f87210eda198c3e0871d01ba2f9a00dc08b1495005e00d81070046005c0158003035202342be8b7b0c3607440a2806708f20e841d281a50395023681c8119207e03045b24023820e06a404685fb004504ce3db81258eee1fea083c1070035008e310876d1596292c42988150f6e14f4011410d835604344ad894d1222250c49785f5058a2d7a086cc35021a17d433386c9024a29342038a56824b097c162838502aa0a12086c12514c62c6c27785cf058a04dc25c401b803603fe2be800280cf26ac4d2846b02ad006e0d480ff00ce066c00d813302e211c4324894303c22932033cacb0116019c2fd81770c3e1dac38a810d032d03fe67a861b035207dc08787f5008203fc1d1878e83ef33fc00141ed853e071a0f5ca0f0b3e2832062c5ff0189022e3f28ba1011606943a641df83c607520ecc0f50b120df41e5419b833626ac23889b883af2b3458d838b1661075632b88628397286c0e089ce838f063c39c415792fe266c4de89ab134a270412f830702ad070e15e8a12832b21945f541899342120c0c441778336187c3b6871d02ee25c44b6896512d60e2c0e1417782ee065460741c59872000a0e1c9691d8225aa06ac0d5175106fe7a58b1881ab035452541b78c02097c5a941af857a21220d5c1ab129a131c49741ab89aa132455f4023857e008a0afc1a50049043608681a502bd06a62c18002834f07440c58cec833b149c5c981aa830b12240c2415196e62bba0a2c15115de26f44ad8b2f1612298c0e0825f071e051438586c9050d061623b893e81bb0374691415182a229343048a6682a3182c3068b0a826704cc58d813712b5019e1a88151030a0694033401b803620440d2848908ee27fa0cdc48908ee269a0afc15f02f623d44758be911e5065e40a8ba11751065626184cd1321054652e87b902a1061652e818512e5064e23489b9135611944d24189936e264c08a89a0830b26d447484c9136a270447489ab12fe12f44cd417182e2284200dc8110912058443187350d36006c23b89ff0d9e2bda0b0c4771609019e565808b00ce29741a8815102e205840c281890e6a218a0c4c6c90312295c58f8aff04be182c11d41898d361c543678a3917d22ad20c2cb0d14d2257c32f8b2082e32c1c58a8b2d12aa1994563406795961f3c0338a5a82db20dc45a4161936a26ac4bf865f11d1022e5d2808b1741057e5d588f682af1834200852707b5055608b8afe81ff1fd444980fe80ef01dc5984151959a2cc44ad8a631636285c25e8b08829b150c3fc85251665051648f8b08827b2bbc23e8b2682672c9c58d8b090dde298a01bc0371a1d047e07888e681ff14dc58140fd8ba20092065c0cb09a613244f840e591420f0206eca51109e291a06ac5fd0c021fda065c8f1098a23d205cc5a50b4e279a056cbf3157102ae2d6831517c9029e183877d0f35022e5c787cc80ef078c50b407195762e3c55c406f922e2bd2031c0630b4a169c4f1406393ea16a4554405f922a2b8c264893a809f169c2d288ef138a279c0f089e4808706fc4224031965613ac58540258bea2dba010c4831005007e25184fb13923a3200dc47709122ac2009c5e30bde40ca001c75d0086004c001801b003e053426d82d905aa0b2c16487a101e2035c27b8754803f010c00d86190006)))) (q (q (q (ReplayFast.packedGroup 6 0x78458f40cd8006057c5858189165e227c579803114ce181c030895d1436097c1628b1f019a04dc5cc812b1695062603081d91435057e50d806112ba00c4533825f058a2dc436586d303e62e62030ca1b057a057c26d85211436057c0e18acf038a2bcc26885a90006118c24980611615057e5958a1b0062299c59981fb02162bca0abc745168500c6018820515e617dc1508bd90312055c0b782d5090e227450d82c302be070c15e87550b3a2b3c2728d44831308145798b2b163e22143858ec509d22f6401881050542233c35f82d5024e0b0c0c481e903950816085803180962f640cf82a100622b3c4ae8a1b19ea02445b590150409012e150868880630a8416a82cb031a2ccc4ae85ad0062286c0f1804b0b960b3c58f81410431012e5998a1b03c6257446787a3198e01cc1f3804b03e6136458f8141165613a46d340318596233c16482c312ba095460f88af00e62bf40f982a1028206cc3118b011b6a02c401841f3826e2c7a0c6c2a117b20634821823705a107664ae81f303b22b3a0f9c9bf034a000c67f84d5163e0e9c4118af30b4e1f7c38886a303e5076629c895d09b216b458081d9163e04dc1f1422788062c7a0e1c14701961d52067c2a30c26000c113857f0386033a113c68b000508962a886350be1088e16f83b30cc21b7c04a420380e6020446641ff858a207a0fcc2c50565048e226812283e71d9c411854483d70d342b586fd08a226220f3c49313b5074e0d2897e83a338541ee8e1c8193021c04287e90192234a0e7cf591ded072e5ec800301ae055c05841c3893a3d1a0ddcf311111065e2018b3f1dc20bf469a417185fa21aa0abc61904c62f64001848709260a6c62983271211035e2be84868163055c34481970006098c30c829705920a6c08d8bd90d7e29140dc88190e8206447a980b105ee0e8c06b80b305b1035e1318765089e114c1c040b180060d541d384e10b5a3cac31d80d707560cb41d28569079a016411180b101f6003a0abc2630c320a6c14b8bd90d7e000c5228909091e102417481570d1219c467a802f02e106663ff822d05fa0e0c31940cf84c6066406781ad0e5506be0d789a1098a26b20d7c4c3133d068e275860507721e2a0d0ca550e69066613181990337098c3958109020a02d424f41999126033e0cc8cd9019e127a0ccc299052e073c02e41978596047414a4195942205ec47f4189913a191a0c0c2cb05a905de2e6816082bf000c629849302bd05c65e6855a82cb133c261846f1279026e2d6809b02c905be26d82d905aa08346a1415f84c6136c08286eb093d028e05183191245055e247840904c609d402682b5102e0cc41a08f0f1dee0e0206ec105054902be06880d30b85028627080a1117d018e001861d000a051c05784db038a30dc2fd87551052187c3b6876b0e6e1b4438a80cb002e067c43180628197000c2838355074e16b4580816501ea15a405880fb03021a5c1fe40af800a042c0658003000a02bc00b819f033216945c7857d0de102be231861d09c216b479b8ee50dd6183c4008389015e16dc00485cb059e09aa065c0050216187429c80050196005c0cf80030bf63d945b3876b1d8a037412b85af02ae169457d810d1589055e29c861d000a032c0018017033e17ec5b380dd04ae16bc7b2876b1d8a1db439b876702dd03767b2876d0e6e17ec5b387750a722b2c3b388a70afa0372065c00309c23cdc06383250b5a0e9c1aa8119021215cc2b480cb09460de425a8431095e0b741e88d651f6e02c438283f680c7055c0318a371566300c55e415794822b646018ae0828b09cc3ee4139814a16d476983331de5037615e8a1881973c5c34e8d08818b023406e8f528173169c0af408b826e21da021c315008501c626c8c7680873b540d14005818a0012015cbe3071100167b2876b1d8a1db436985f50a720014015807117c21c242cf87e303d6022c504402b8086001400185ad1eca1db436985fb0bea3b4415f80b91aaa2f843f6802b027233fc0654139982a33fc57040b98b3e169c3f08a08800b3d943b58ec50eda1b4c00280710dce23dc47a808b11d501c637c80b91a4e01c2002c04300060d542d68f650eda1cdc1d3861d0a7213647688005086a0cb40ab85b70cda172c2be81d9009608bc0a281d304920e942b48f1714f23ecc09c83d50ba9055e7b2876d00860e24213890e828b23d446f8865129101c646084cf00e104ce47084cf175d02e605c84c3099223da05cca03099e23d2038c4c3120d010e00b819f008618bc5c786310a72000c0ab85f51eca1db42be8132808714e400b819f008601c405c806680e3000c2be85390086055c0388f650ed63b140bb859d04ae05140c482571eca1dac762859d02e2043455d4189821a28ba0bbc59d1326095c086899082e31dcc35a852517c62eea0a2ca310eee2b0a05cc017033e22943ea40718a7203fc0ab804300e202e400b819f114e2e3c0a240b982ae010c2d380b902f623ba038c017033e18bc5c7807082af010c0ab416f8afa2c740868b2882af000c2be85a5002e067c7b28b8f0ed63b145ef8951121a022c4a4413397c224aa038c9eb058224aa021c00302de005c0cf8171026606b40d881a1008615f42fd8b8f00e104ce00b8171000605bc0cf815700ce33fc0994157802e067c2fd81571dba0b0429389ec8267) (ReplayFast.packedGroup 6 0x386c289802d01b20fc4339868107f9001e0038e150002030c5e182eb06e207aa003c0ef1a2e002c70d80011c32003470980971c320f440058e1b005a02fc15687050e063edc7ea802f000e0cdc2188437031100be077806d1a2d00360778d17005a386406c83b7007a0ab438287031f6e1b947ea87ad001a02546ad8415028e2072005c0010016385402b8d17005e01747098e19076e03cc704802d013a387c0a787031faa072a04ec05b1c320f441db809d1c2200b406c83ed0a0a141c21883f51dda07ba04ec0f31c1201e40168e1901b2087c0ad800e80bb1e9c017c057001638540178000806f0ebc70b83b7189e384a017cd17191638641e8802d01b200dc01c870500ba384c01783f5012f0e9c1d78c4f1c2d01b606c80bf035e025202ec3d1076e0fda02bc00101de058a01cc44910a1002e00080c31786002a017c5070ced002e2228373145a2022000c0011c32144470e40019c3a000470a800b1a2e01e402d8e19005a03ac0178e1907a600b401c8c8b01e6382410d8dfd01821c143818fb70d0a3f5402b8e1705c20ebc1eb8661087236647b98d5a80af386402b80df17fa371202bc3a7076e354c1768e12807338641e9802d01b2030c01b870507ea0e9c1d783b71c2e1a1c709403780ca00b470c80bf01762f0c7db812f1912021470d80f900ba10c430c84431aca0b6c207872a805f387c02d802d1c3200bc37a87050b7e00b405f8fb7067a328c2188188805f01e470c802d01d5002e0008e151c3a002c70e8e1700fe03c4704805b1c3200b40178dfd043603aa017c0f101de3864017803704161a4201bcc8b0f7e00dc6e2400b801600be3348681005d002e70c83d3005a036400583fa805f00b470c83d300ad002e077805b1c320f4c01680d90e0a1c047db802f0e320a740058c891b320cdc2188100805f03c470480c30442086c70f8dfd00720e7c0178c54807303c4704821b1bfa088470f80ef1916386404e83bf0472384c3df806c8003387400080391e2e385a01cce1907a602fc06687050e063fbc37286851faa00e470480f3191604bc6448e1b089a017201cce19043e088410d8e111c3e00e468b809707220fc425981471856366201cc0ef1916387c0168e1906de384c01c83a900da0b7c1c9830d03b60752066c02d1c3203641fa83af1a2e03c45ae8e088003386470e83d30002345c07780c11916015470c83d301b21c0414e812f191236643d88e1a818300b470c805781b20fea000ce191c3a0f4c01680d900f200046ad805702ce033204bc36f1c25000603c8e191c3a0f4c01680c102b210c40ec871900aa000464580f31c1207ec70b809703e207f40fa8dc50ea237f20fdc05519160ddc31e41d9805a386406c80c30e020fd41db83af1c26385c1b6863d1c360dc40af41599c3a057403c8e1907a600b406c8159019b1a7c38080cd07e90566016805519160ddc421884d089a147a016ce1901862f0c1aa802d1c360da41b1835d1916384c70a80f301de0bac1b78e091a2e0d2c70f8513044207ec70e81d902ba1bf40ac845300ae356a0fdce19005a386c1ae8e1506c6384c1aa827903e704ac6ad41d99c3200b470d83631c260da4645804506ba385417580f303f60b420acce1907a601e406c827f019b0e9c1d7839d1c2d00b60f983551c32030c016836f1a2a159c2268445019a0cec6ad8e1d01e603bc299850f00ae382468b81cb0cd61c6410d824f1bf900b60f983550186387c0168e1d02b2384c1b6844d1ab6015c0b381d9191107ee05f80c1017609a416641d99c320f5406c80f301de382468b822100f2413c0ec4159805a387470c83d501b20d9464580f301de382468b83b7039614441fc402d9c320f540f9835501b2030c05f887b1a0211147098e1706960d9403f83a9005a322c07980ef0f5e382468b8d5b0396088402b8159209d07ce1aa8e19084238541ab82a91c25076602281cb074e0ebc70b82ed0501072e06f90091b89070e1b78e14835f051c0a481411b31062602e8d5a82c7322422480e682bf04bc64540dd825e386a066cc8b1c3210841b287291c2502160a58c8880c313040308bd9019a037444b806301090376153863b0bd209d2066c5ad156d018655b85ad00c202160d4882480c313040308897054e18ec03ac6bf024d01860d780610bf6305441040618ef22adc3da806105421cac52281ad01b901863bc8ab70f6a0184039889700c62092039c587000500fe6af8bfd0b1d00ee31b85b3019a00ec2a7820b079500ee066904500c210d419685e90bca17742f383a70b6607c41128317062200fc1f183a1074a01640398217072a02cc01d90a70e1a15a42de816300e901ce82283a500b202141d38d19013a082400484f30ad210141e780ed043a2e242de83eb00e612d42c582e10cc2058c34c40cd8bca1d6403085b30366085441882e71a320b1c0594061912216140014031835201840668af316662cbc0188a6704be057c36a87910c0e0b1432386450b2a0aec2598b1e80c303345798b2f166601840af874f17c6165a0afc5270bea00c4533825f0c0e089c37940cd966600c4533806104ae16bc58f80cd159e0cd41c5815f16560784085895c82bf1c9400484f31f2a071425840cd819a2cac67f8588819b00c45338061163e07844ae80a50156000a030c0cd165601844ae803114ce)) (q (ReplayFast.packedGroup 6 0x21ba059c07b00fe1c6c39188ac80a30b5c1208bd5102623443f3805100cf06a446240518b4601e403e81a50f121ae4100402f805e01cc0288883021605ec3de4051805e01cc456807b00fe12ec38f870f110900be03988ba800f019c085802f00c63d943b6873700ce01442d381f10a7217cc00b819f171e151417e80030542098c60680b3000e1aca059c7fb125622c44a8402f80c609dc2fd806700a2169c0f8853901662f6400182a1148a098c0cf8c0d03720d541748b8f1dba1acc0008183030a25044a885d70a521dfc275802f04f502ce0858066811f0d0c7654067857a17ec03085a7149501462d38051034a0b044538147026501460a380050582169c0f8853900ce0144267826300060a8460688a300c213040028b8f0ba218843b687370a8a0bf443986b311c901465ec8004809b120c23b899c805b16b42e540098012031c016403b964a05ec4ac402d807606b440b802c8077042c17486951a5600243f987a3115d00b612b84ff04ae21cc31c8bf905d200243f98217023e34aa004c40904c600ec5ec800305d2123c003830f005a0e8c004808f0c323d6c68580510c320132047c0510c32023c026c11b01660a340e7402d97b2098c01d8003000e1864204818f091e07b4047811b061602ec028830f1e161f0c272811d0f2a02e428084d704e61b0430c85650ac60a5c161863b041e226c0644007891e186420483e110e618dc026818f000e071c1a0802d1e1e1b041c04007891e102404787c310ae046c08e8006816702cc1768bcc8167049c7bf80088077098c01d87950b6606cc45c853a8077179431b81b506362a042bb8637063617940da843100760024145828d04ee3d742798397074a02cc03f8fc5080a092407d80e9043a03dc7d3900d079a331a01dc03b0b6606cc59d40b989223d1a053cae308fa2c5204ec06317d9025e07a86c1042d02561628598810b0c1c5ff80848043008404b81a91021008604a802103ee0452010c0950216025c2cf8021114e0afc0c2409783ee025662f88990ec20206293859f00c6228c023c19f17b1008604a8c5d098e008404b80810982118c30e8761073216c418b8579008d025e62f8097082e319204bc09708ee038456940978102118c0bf409583ee020604a808102ca22542398d1b16921be42dc80968103142404a86f9112a17ec23986210dae1dcc3b586b51d8a020404bc57d11c902560858060805f08ac017409384c60a840018bd90c2e2f6c06b849e811306b410b4087898e1c5a042c4d102c1020e77b87a30afa3d72040c603086501b6131826680d72fb409e406989a2029a005c2bd001501966368a5e80bb21943ab813a807b0b0401e4037834e00da02dc6c90e69015e48d8b06807300e44e740558b163cda027c9d90eae21b2023cef301ea0392022c5810f0d00f626a85a90cb100e60e98a6280270d0c30a84610026179c2f58068806f0704000402f8672155c0e486ec805b0bd422b400d805e00b413182a304ea067c006402d947600b4362802f054e00d60d38000801b0034016c57b005d0036006802f054600bc2c3802f0c2618ac804812714fa12842c0802d0cde014413180da805b4024093844d0882041c3b2400d9476062c362802d13e606cc0d8803513422b94000802f14fa3d740358629001a325201ac587005f06a45728aeb00c600b402589f2801714ac2dc800a805b01844d081a915ca169c0d2807315d60af403340298a4a02e2006c46313422ce453e857b15ce3d1c2928a3b0382182c0ee86ad0d561cdc349854106b21572005c5a303c6097c0fc40079e161402000c001000e0464645400780ca04bc6448e1b01f2058c70e800700161134091812102021acc0698d990e2607947098e1709660d9c70c400b80ca32246a8800d00ca04bc70d816303a2001c70e815d191203e407180551786021409086190862110c22780291a2e02040238259010238545e18275031e30c4338820d061637f47048e13037a002c6a74029978603e4090844f088618646cc8e1d01c600d40a4802d0112366413a8109021600bc0a98029010e138470b82230a960cac709402f9786063c207830b05f2384c1118e16805b01944848e1d08560f8424781bd03990036032812f1c36058c0e880071912038c0b5813f1a2e00340a38352801b040422182b101f2019401a84310c32020c70a8bc304ea063c02681e9061619c470981bd03e2024c11e400784c6001a005cfb70479001e0328c89010a1a9415880d11b32384415781871bf9000605f80070002345c0778263010900060058e1d1c3214441e9802d01b200041fa87070cf2216c05f81ae80171414006800b1c2a111422a81f31c35002e0058e1301de345c01e8e19076e10c40f786e91faa00ba006c00b1c26386464580371c2a32242248e1b0ec6003468b4037888a11544ba400b9c32002c1ea83d10386387a005c00b1c361e9c0b1400b8016057c23180070bc617bc05d8045006e117417582691ec500de00385e30bde0a44081845506fd002e708800b1916011401b87a71c3500de0058c8b01e6382410f800d1a2e01e42188007005a386405f80bb0256356c22a814b1c2a09a402d82db009d00360778c8b001700e406e4001800238641d38036800f001c645800b01b9001e05f80ef1a2e06bc0778d171c32001c70983b70016) (ReplayFast.packedGroup 6 0x2f641508bdb00ee13941dc889a8087018c29c8003010201544fc810b008623f45658bdf13d901de150875510f22172035c08b000900be01780048083010431a8257042e03d4020863504ae084482281f1080a0e9402c821d1fe203ec074900d016e01fa020cce11f3618dc16b80f51a8500b626d8003005a148402084931e3a3bdc3aa82d701860bba016c4db04ae12fc16b838d080a026480682030ea9007e00f8005137a000c035895b057e04dc03b8493005a298c30382c504be092c36a86cd03fe0a140be803102222bbc1a1845909ca1262016c0030c32098c1508bd9148a050c6d986bf173a31a4016812d1212352203bc06b12b605ec593406b80d6021c370406b800a000c00f810b15de30dc593806b0152020a00fc4ef011a298c1508a45011e256c03b810b0176007a047c005028e04dc0a18db50a0a039c77b8d49025231a2046c25f058a2c2432e8004810b2f6415082630006035c359403784ee00dc018407b8db602f203bc08509b601ec63586eb00ee0a842f4864d17ad01ee31a8b0100f502160428087800613940f384ee810b071409c808395de00145988acd010e1b8c3c98ccd0096298a03dc0831662285c0f182bd159a304c05f808d000a075c098807a8107231c06280c3107e0a84128406b80d605ec4ad406b8106141c0358aef099621d450b85ad0bb2001437082bd032d020e0428c13159a141c0358aef10ea285c00282bd0105021628386e08107100c265838680f7131c2cd4071858a29a202ac5fb00a33d2c00240458b0e0112027cccd14b101162c180ab01ea0ba403884fb0086137402a89c900c61c82021c04b008602ac45e905f0186042c5dc40438b061d045ec403f84c60a84359402d80121024338402984ae16bc08680058006161c01680050052018c2a98f650eda1cdc5ec819f009601ea002c029005a018c29c8005007e0a845ec816f00862f64150800304ae2d6406b80b080870014014802d00c62f6401f82a102de042c27d84a318ba3a3407f8592807f00a401680630a7200140018a4517b206e40c88043007e26c2021c617148a0a845ec86bb016a066c161808e807f00a401685fb140e305458e402d805a0114002402d805200140508b18805300b40028029021630ba014c04314160af401f8b1b005226d2021c051000a042c00289b5005a2afc01f8b1b0b4a010c0cf87670e6a1b240ff8a570a4a2b8c150816f014e3492021c9b500861cd436481ff17b2295a021c03f163600b455f800502e6042c571403f8f0e0012016c02d14ae0014590803f1416002c028402d800a00b401f8a0a805b00142708b210b5a18ec0f1818d05422f5a002c073000a00b458a817b129900b60028003008600b40d5807100bd010e00281a91636167c590402d800a26d44a681a91636000c0218241009e282c0d28243048a020c55f802d164216dc0ef4083812226d40d2850711520d5467f8ae3060e0ef404285d7171a0f3c0bc80b307f5013e0218241000a26d40d48b1b000616bc2e5857d0b6e00c40278ed301462c840418127033a0302027c005000606a40278b1a808700140d48b1b0006010c056804f957e15f401888af0b6e26d467f868915c60a84183804f14ad03061508a56815b3b4c0518079915e095c0418404808700140d48b1b136a282c0d285f500f23b640f18b20800b000c2c1800504c6000c056804305422f6421780ab0fb1001600280c9035229443bb80c0819300140d489ae815b02b400b819f019606a43dc8b8f000615f406440cb815a01e445340ad8006010c2c180ac81931e7c4a44043809603240d48079000a294400180cd07fe325c06588a70f72010c14940cd87122942065c58d163103260d481f10bf601e4025800514a2251c4d7816d161e097c162877700062e0c57c800915be11ec5d58ec30f823d5c3b6876b09da1b4c3648c970506163409a40c181fe2c5a03cc2bf0352251c03c894d000a3d945ec876d033e1cdc431894a80f3237c0d480cf00f215ec48381c11291028605080810006030450280c900962942064c3890afa2b72060cab90b420af4453810b100d028604085fb0c421db436980030b5a030405085830192078c6938a5118160a840c681cf0755032601f8a048183000c04080c10b46160c502804b115e03f452840c18bf618843b680030b0617cc4a38be102da33fc14940ad815a2fcc2d389e481671a0405940bb8a8e054205cc3070e9502a623e81988113219439a86c903fd003e10f80ed001d00be20184e902e21b7200cc21318aa00640548088801f00bc00740b3805e19fa008c02f002101fe0178f7080fb2b440f189ee80f7218c58e8a0910ca26ca03cc2a70af600d2033c11714d1014607f8030807f095c01f88ae8053000c2be8029006100be0288f65005d01460d4876d0da600bc033806300a220aa033c07b00f201f4150818d1a3e407c6cf405180f601f4398402f80e6019c468802f0f7a1e243a986db00fe0144409407f8f121d4c35e859f0fce01e403e82c102a9014601787bd00f601e403e82bf056e0ae4161825f10720a84395814305a63f341038d06805f02e4028802f09b601fc03c81c50272220c43788d1016613442d086fb07760c1c3aa88c502ea20ec0828f53065902e601788d110261f9c0e2888301661cd40a381a9118a1d540d2884b0196))) (q (q (ReplayFast.packedGroup 6 0x9c00a80c703721caa007c1a9006e003c5ec8c0d0161003e001801304ea00442be8463006a01940368109001d004e0d4803700921afc0938003181615f401b81a9003e004c51f8001010e0194003804d003600ea009c03700520af401740118352007c00182750bd215f401a8065001e302c008809b002d00460188525000e01346928062801f003c003817b0031003e0bd8050800b002c01b80050006124c61b81a90fb2098c00e851e800b002c001800f002200142be8007007a00aa008c00b001e06a400f8037002201c4089805f0fb22d8c12e870b00660262008c00b17b2004403a8b00802300dc0d48bd90e82291440c8f350026002c606800100b2060c5ed807705aa0b0c023800f003e0cac008802d00a6078c1838e408023004c0d4801f0802021420081a9003e004c29388750006141c005803706562f7402a807d1c82390c3028e4506120bfc1e780950e0a0044130807b0bb5003e00181a9006e01740268bd9148a003c40c8bdb00ee01bc7228bd71602019c1958bdd1c820ea4721405d802e000c011c57d000d002e00182a10016005c0d4801f009a00dc021857d011200c2005c09d0016000c2be81a9003e0a8401b803100ba00ec011807110ca1cf4363809716c5017601b80310352007c034802b005a01740094069800a00f623581bb1805002e01b82a10006004c00581a9003e001429384030afa00c42dc8069011e022a005c041007a002c046405b8062010401e806500960b1412f828300b6219200dc2bd0036018a010c0191166008204ec0030afa026e002803109d222143858ec50c86004a04cc5f7080218143284097898a0012043c1a9003e167c00940338a4e004a012c05f0049002600185830afa01cc004810b010201cc085805f003e00c42928045001201fc04b865b00e6042c00482fd07c200cc0d28086806700cc028409780e6042c02f801f00621494022800900fe0092019c17b0095007600e803309f213d423682d6812b0d541f9407780ee000a048c4cb0ee10216268817680bf021402f80450005023e249817e811b15f40184037806e000a017c04b005e005c2d2801a8117018c04a802e806f22bc2be825717aa08fc16c80af2025001e0038036803f001c00f4057800e015a03ec00700f900e6003803880cb001c0324031800e00c2043c0070329021600381aa8107001c464406f800e01ba02fc00700bd02060038a5c80ff001c6094079800e2b6a038c007149901ae0038b0680cf001c5574063800e28e202ac00713dd014e0038ab480a3001c474404f800e2552026c0071485012e00389b88087001c4fd4041800e284201ec00714bd00ee00389ce805f001c4cd402d800e2802015c007135500a600389728047001c4bf4021800e250a00cc0071221005e00389a48027001c00981a9003e005c4af804119f22bd46208ad1060e00b45968005009629a4038847d02ad005e00380130b5e095c0018005028e04dc00b8b2d0b9615f405787a30282006404f8ed2802f001c002801303c2012c53440138352001c009895f1382000c50e801f034a03fc01888650e6a1cfc36486bd03fe29a45ec8a450542063405a8bdb021e10bc35f8001008a2b4404880531a3e0a3c62140138006160c0038013165a287415e801f0bb217d400b8ad10036042c57a401b899a11f405c4017800e2cb400180450b5a00144938bc115ea326c0cb40138352001c62984630eaa13940018c371382287400f81a50bb2071457a801315a2302c04d811919c20e82009c007161a1004302801f060e1064388870b0d461c540a6843d010a019a007c5830e81001e0d480030036005c0078013000e011456587b9114d006e0078013000e205200bc00f0026001c40a8013002e001c14988a6802f003c02a87d2801f004c0078017000e00ea00bc007001e07dc57685fb037d003e2d780171eca1dac76285fb0026001c00284f104ae000c1aa85cb0afa16dc4738b4907362f1400c809709ca05a41d38b0109b2028c28c80790ad2124c447800e802f005c02580070056296200bc17b1eca1dcc35a80130036001c0258003121604ec06a4013802e004c016807e802f00140038013000630dc7b2876d0da21d542728021038a222444d82c51479004e00180130046005c05286948027008c00d804b0086027400280c7000e18943b58ec50d9200a45f38a59009e06dc40f84e5175a044459181ad0362004a011c003004600bc56587e3008a18040028f4b0fa500be01180030036042c03088a70afa001c0924023821618745ec8a450542041460681b903021afc01380b1094604840a2401b8352008c085800711c605ec00d40238036141c0038061007a06a447189a30046006c23d85fb0c3e1db438e86d10b5a00ba011c01b08f617ec30f876b1d8a01345d480290045013600d85fb0c3e1dac7628007057a00a44b7403d803600f423d86250eda1c74035403d800e06a44d1401b800e018c0d485fb0036135c02889a2803706a4003801b11c6000c4dd8f650eda1dbc01e896f0b5e095c45784bf0afa00143d18137012e0f8a01ec5a30079006e00381a9000600b40e28c370eaa01fc02689a3135213944bd84010035018e00180070b0626da01ec0070be60b0401e87ed132a01144d14007800e018a021c04119f1001e02580630a72010c003807f8006) (ReplayFast.packedGroup 3 0x16a003c10b0001001600080090042013a000c087001600140078001000e005c0258193012200aa003c00f0c1e000c01b8bd90b06007c0078c11094635d46f3805700720694459802c8003000c2c1800b000a003c0308037010e21d400080290096005401540018016001416a800d000600dc000802300750006161800d147e000400f800f01fe00c4032800710ca0684038400d801e183c0078061006e00440068041009601ac0d48401003e3034009841a8023003c0308037010e00440218079035221d400ac2bd0345004e38886a310ca00fc0184011801e018401b8087012200b415e80830d19003e01b81a9001e)) (q (ReplayFast.packedGroup 1 0x40048003008a160c00f800517b2042c0cf8037012601fc018852501020092002c0370002000c67f80030002002407f80070b0630d400f800502f6) (ReplayFast.packedGroup 0 0xe6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29142 : (runProg 6 (evenMask 217) (s29142,get4 s29142 0) p29142).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3902 := (m.poolC true [19] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4533 := (m.poolC true [37, 50] [2] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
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
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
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
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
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
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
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
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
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
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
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
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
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
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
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
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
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
  have Z6477 := (m.poolC false [20, 43] [57] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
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
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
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
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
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
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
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
  have u32 := (R u96 Z1606 96)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s29142 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4224 u109 109),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1099,Z5283,Z1099,Z1099⟩,⟨(R u57 Z2086 57),(R Z6548 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3022 57),Z7572,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4582,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1361,(R Z5668 u117 117),Z1361,Z1361⟩,⟨(R u12 Z2257 12),Z6800,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3425,(R Z7750 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z424 65),Z4954,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1723,Z5796,Z1723,Z1723⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6912 u104 104),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3689⟩,⟨⟨(R (R u16 Z782 16) u32 32),(R Z5127 u84 84),(R (R u16 Z782 16) u32 32),(R (R u16 Z782 16) u32 32)⟩,⟨(R Z1866 u104 104),Z6192,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z7267 u104 104),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4338 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1139 7),Z5444,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u74 Z2166 74),Z6632,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7599,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z291,(R Z4631 u109 109),Z291,Z291⟩,⟨(R u96 (R u90 Z1421 90) 96),(R Z5703 u117 117),(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨(R Z2290 u76 76),Z6821,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3500,(R Z7787 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R Z541 u76 76),Z5000,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1758,(R (R Z5833 u109 109) u117 117),Z1758,Z1758⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),Z6974,(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,Z3738⟩,⟨⟨Z871,(R Z5150 u84 84),Z871,Z871⟩,⟨(R (R Z1921 u109 109) u117 117),Z6264,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u62 Z2780 62),Z7334,(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z4052 u84 84)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4476,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1182,(R Z5469 u117 117),Z1182,Z1182⟩,⟨Z2217,Z6720,Z2217,Z2217⟩,⟨(R u63 Z3231 63),(R Z7644 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u71 Z321 71),Z4675,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u62 Z1520 62),Z5732,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2348,(R Z6847 u28 28),Z2348,Z2348⟩,Z3546⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z5024,(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1793,Z5968,Z1793,Z1793⟩,⟨(R Z2584 u52 52),(R Z7017 u104 104),(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3784⟩,⟨⟨Z926,(R (R Z5188 u84 84) u117 117),Z926,Z926⟩,⟨(R Z1971 u104 104),Z6408,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2848 u56 56),Z7385,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4121 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4524 u109 109),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u57 (R u29 Z1254 29) 57),(R Z5495 u117 117),(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨Z2241,Z6760,Z2241,Z2241⟩,⟨Z3339,Z7699,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z338 7),(R Z4914 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u1 Z1672 1),(R (R Z5764 u109 109) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2394 126),Z6868,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3632⟩,⟨⟨(R u7 Z719 7),(R Z5058 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1827,Z6040,Z1827,Z1827⟩,⟨(R u116 Z2642 116),Z7224,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3837⟩,⟨⟨Z1023,Z5256,Z1023,Z1023⟩,⟨(R u7 Z1997 7),(R Z6476 u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2956 121),(R Z7523 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4174 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4235,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1105,(R (R Z5288 u109 109) u117 117),Z1105,Z1105⟩,⟨(R u121 Z2112 121),(R Z6560 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3032 57),(R Z7578 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z247,(R Z4592 u109 109),Z247,Z247⟩,⟨Z1370,Z5674,Z1370,Z1370⟩,⟨(R u12 Z2261 12),Z6806,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3451,(R Z7756 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4959,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨Z1732,Z5805,Z1732,Z1732⟩,⟨Z2455,(R Z6922 u28 28),Z2455,Z2455⟩,Z3696⟩,⟨⟨(R u1 Z823 1),(R Z5132 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1877,Z6208,Z1877,Z1877⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7278 u104 104),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4346,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1146 7),(R Z5450 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u74 Z2175 74),Z6652,(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨(R u116 Z3117 116),Z7608,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z295,(R Z4641 u109 109),Z295,Z295⟩,⟨(R u29 Z1450 29),Z5711,(R u29 Z1450 29),(R u29 Z1450 29)⟩,⟨(R Z2294 u76 76),(R Z6829 u28 28),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3506,Z7804,Z3506,Z3506⟩⟩,⟨⟨(R u16 (R u12 Z551 12) 16),Z5006,(R u16 (R u12 Z551 12) 16),(R u16 (R u12 Z551 12) 16)⟩,⟨Z1762,(R Z5843 u117 117),Z1762,Z1762⟩,⟨(R u57 Z2515 57),Z6986,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3754⟩,⟨⟨(R Z885 u26 26),(R Z5159 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1925,Z6284,Z1925,Z1925⟩,⟨(R u62 Z2792 62),Z7342,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z4074⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4483 u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1205 u56 56),Z5476,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2222,Z6725,Z2222,Z2222⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7654,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4695 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u96 Z1584 96),Z5738,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u62 Z2358 62),(R Z6851 u104 104),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3572⟩,⟨⟨(R u16 Z654 16),(R Z5031 u109 109),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1808,Z5988,Z1808,Z1808⟩,⟨(R u116 Z2589 116),(R Z7178 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3792⟩,⟨⟨Z943,(R Z5214 u109 109),Z943,Z943⟩,⟨Z1975,Z6424,Z1975,Z1975⟩,⟨(R u120 (R u116 Z2917 116) 120),Z7495,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,(R Z4132 u84 84)⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4533,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u121 Z1276 121),(R Z5504 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2245,(R Z6769 u28 28),Z2245,Z2245⟩,⟨Z3359,(R Z7723 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z4919 u84 84),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R u1 Z1678 1),(R Z5770 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u63 Z2404 63),Z6873,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3644⟩,⟨⟨(R u7 Z725 7),(R Z5064 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1836,Z6060,Z1836,Z1836⟩,⟨(R u116 Z2646 116),Z7242,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3854⟩,⟨⟨(R Z1072 u117 117),Z5262,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2021 71),Z6492,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2960 121),(R Z7528 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4184 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4246,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1124 u94 94),Z5296,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2125 121),Z6577,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3047 121),(R Z7588 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z267,Z4602,Z267,Z267⟩,⟨Z1379,(R Z5685 u109 109),Z1379,Z1379⟩,⟨Z2271,Z6812,Z2271,Z2271⟩,⟨Z3470,Z7769,Z3470,Z3470⟩⟩,⟨⟨Z493,Z4964,Z493,Z493⟩,⟨Z1744,(R Z5818 u109 109),Z1744,Z1744⟩,⟨(R u16 Z2463 16),(R Z6954 u104 104),(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3712⟩,⟨⟨(R u65 Z847 65),(R (R Z5140 u84 84) u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1893,Z6232,Z1893,Z1893⟩,⟨Z2726,Z7309,Z2726,Z2726⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4351,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1161 71),Z5457,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2189,(R Z6680 u104 104),Z2189,Z2189⟩,⟨(R u62 Z3193 62),(R Z7618 u104 104),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u7 Z304 7),Z4650,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u29 Z1464 29),Z5718,(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨Z2308,(R Z6834 u104 104),Z2308,Z2308⟩,⟨Z3519,Z7816,Z3519,Z3519⟩⟩,⟨⟨Z599,(R Z5013 u109 109),Z599,Z599⟩,⟨Z1768,(R Z5858 u117 117),Z1768,Z1768⟩,⟨(R u121 Z2542 121),(R (R Z6996 u28 28) u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3762⟩,⟨⟨(R u90 Z907 90),(R (R Z5167 u84 84) u109 109),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1930,Z6360,Z1930,Z1930⟩,⟨(R u126 Z2815 126),(R (R Z7357 u28 28) u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4088⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4488,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u120 Z1212 120),(R Z5482 u109 109),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2226,Z6750,Z2226,Z2226⟩,⟨Z3321,Z7663,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z330 71),(R Z4715 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u96 (R (R Z1653 u80 80) u94 94) 96),(R Z5748 u117 117),(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u96 (R (R Z1653 u80 80) u94 94) 96)⟩,⟨(R u62 Z2365 62),(R Z6858 u104 104),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3589⟩,⟨⟨(R u74 Z696 74),Z5037,(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1816,Z6004,Z1816,Z1816⟩,⟨(R Z2611 u122 122),Z7203,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3806⟩,⟨⟨(R Z967 u84 84),Z5247,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1984 7),Z6440,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2939 57),Z7503,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4154 u84 84)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4548,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u90 (R u74 Z1322 74) 90),Z5656,(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨(R u12 Z2249 12),Z6775,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3378,(R Z7740 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z363 71),Z4927,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u65 Z1695 65),(R Z5779 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u63 Z2415 63),Z6878,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3656⟩,⟨⟨(R u71 Z748 71),(R (R Z5069 u84 84) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1848,Z6080,Z1848,Z1848⟩,⟨Z2655,(R Z7251 u28 28),Z2655,Z2655⟩,Z3861⟩,⟨⟨Z1076,(R Z5269 u109 109),Z1076,Z1076⟩,⟨Z2041,Z6508,Z2041,Z2041⟩,⟨(R (R u121 Z2964 121) u122 122),Z7542,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,Z4208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4328,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1129,(R Z5303 u117 117),Z1129,Z1129⟩,⟨Z2157,Z6592,Z2157,Z2157⟩,⟨(R u121 Z3060 121),(R (R Z7592 u28 28) u104 104),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z287,Z4614,Z287,Z287⟩,⟨Z1390,Z5691,Z1390,Z1390⟩,⟨Z2279,Z6817,Z2279,Z2279⟩,⟨Z3488,(R Z7777 u104 104),Z3488,Z3488⟩⟩,⟨⟨Z519,(R Z4994 u109 109),Z519,Z519⟩,⟨Z1751,(R (R Z5824 u109 109) u117 117),Z1751,Z1751⟩,⟨(R (R Z2501 u104 104) u128 128),Z6965,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3722⟩,⟨⟨(R u65 Z854 65),(R (R Z5144 u84 84) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1898,Z6248,Z1898,Z1898⟩,⟨(R Z2741 u61 61),(R Z7322 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3939⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4363,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1171 71),Z5462,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2207,Z6708,Z2207,Z2207⟩,⟨(R u126 Z3207 126),(R Z7633 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4666,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R u29 Z1472 29) u61 61),(R Z5726 u109 109),(R (R u29 Z1472 29) u61 61),(R (R u29 Z1472 29) u61 61)⟩,⟨(R Z2318 u61 61),(R Z6842 u28 28),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3527,Z7827,Z3527,Z3527⟩⟩,⟨⟨(R u29 Z615 29),(R Z5017 u117 117),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨Z1788,Z5906,Z1788,Z1788⟩,⟨Z2560,Z7005,Z2560,Z2560⟩,Z3778⟩,⟨⟨(R Z913 u84 84),(R Z5176 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1948,(R Z6384 u104 104),Z1948,Z1948⟩,⟨(R u63 Z2836 63),Z7367,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4103⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4498 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u120 Z1224 120),Z5488,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2237,Z6756,Z2237,Z2237⟩,⟨Z3328,Z7675,Z3328,Z3328⟩⟩,⟨⟨Z334,(R Z4909 u84 84),Z334,Z334⟩,⟨(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R Z5757 u117 117),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128)⟩,⟨(R u126 Z2388 126),Z6863,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3595⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z5043 u117 117),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1820,Z6016,Z1820,Z1820⟩,⟨(R Z2634 u52 52),Z7215,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3825⟩,⟨⟨Z976,Z5251,Z976,Z976⟩,⟨(R u7 Z1992 7),Z6460,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2947 57),(R Z7512 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4164 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4564,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1352,Z5663,Z1352,Z1352⟩,⟨Z2253,Z6795,Z2253,Z2253⟩,⟨Z3385,(R Z7744 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4931,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u65 Z1704 65),(R Z5790 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2434,Z6905,Z2434,Z2434⟩,Z3666⟩,⟨⟨(R u16 (R u12 Z759 12) 16),(R (R Z5094 u84 84) u109 109),(R u16 (R u12 Z759 12) 16),(R u16 (R u12 Z759 12) 16)⟩,⟨(R u116 Z1858 116),Z6172,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 Z2695 116),Z7259,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3866⟩,⟨⟨Z1082,(R Z5273 u117 117),Z1082,Z1082⟩,⟨(R Z2054 u56 56),Z6524,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3018,(R Z7557 u104 104),Z3018,Z3018⟩,Z4216⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4226,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1101,(R Z5285 u109 109),Z1101,Z1101⟩,⟨(R u57 Z2089 57),(R (R Z6549 u28 28) u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7573 u104 104),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4583,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1363 u28 28),Z5670,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u12 Z2258 12),(R Z6801 u104 104),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3430,(R Z7751 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z427 65),Z4955,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1724,Z5797,Z1724,Z1724⟩,⟨(R Z2452 u127 127),Z6918,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3690⟩,⟨⟨Z811,(R Z5128 u84 84),Z811,Z811⟩,⟨Z1871,(R Z6196 u28 28),Z1871,Z1871⟩,⟨(R u120 (R u116 Z2704 116) 120),Z7268,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4340 u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1141 7),(R Z5446 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u74 Z2169 74),(R Z6636 u104 104),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7605,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z292,(R Z4632 u109 109),Z292,Z292⟩,⟨(R u90 Z1424 90),Z5708,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2291 u76 76),Z6823,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3501,Z7791,Z3501,Z3501⟩⟩,⟨⟨(R Z543 u76 76),Z5002,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1759,Z5838,Z1759,Z1759⟩,⟨Z2507,Z6976,Z2507,Z2507⟩,Z3739⟩,⟨⟨Z876,(R Z5151 u84 84),Z876,Z876⟩,⟨(R (R Z1922 u109 109) u117 117),Z6268,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u62 Z2781 62),Z7337,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z4056⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4477,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1183,Z5471,Z1183,Z1183⟩,⟨Z2219,(R Z6721 u28 28),Z2219,Z2219⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7646 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4680 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1553,Z5733,Z1553,Z1553⟩,⟨(R u62 Z2351 62),Z6848,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3547⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z5027,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1799,Z5976,Z1799,Z1799⟩,⟨Z2585,Z7023,Z2585,Z2585⟩,Z3786⟩,⟨⟨Z938,Z5210,Z938,Z938⟩,⟨(R Z1972 u104 104),(R Z6412 u28 28),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7489,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4528,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5497,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2242,Z6761,Z2242,Z2242⟩,⟨Z3341,(R Z7707 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z4915 u84 84),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R u1 Z1674 1),(R Z5766 u109 109),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2396 u109 109),(R Z6869 u104 104),(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3633⟩,⟨⟨(R u7 Z720 7),(R Z5061 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1829,Z6048,Z1829,Z1829⟩,⟨(R u116 Z2643 116),Z7227,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3839⟩,⟨⟨(R u29 Z1032 29),Z5258,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R u71 Z2016 71),Z6477,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2957 121),(R Z7525 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4176 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4236,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1108,(R Z5290 u109 109),Z1108,Z1108⟩,⟨(R u121 Z2117 121),(R Z6568 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3033 57),Z7581,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z261,Z4594,Z261,Z261⟩,⟨Z1372,Z5678,Z1372,Z1372⟩,⟨(R u12 Z2262 12),(R Z6808 u28 28),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3456,(R (R Z7759 u28 28) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4960,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨Z1734,Z5809,Z1734,Z1734⟩,⟨(R u16 Z2458 16),Z6923,(R u16 Z2458 16),(R u16 Z2458 16)⟩,Z3707⟩,⟨⟨(R u65 Z840 65),(R (R Z5134 u84 84) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1879,Z6212,Z1879,Z1879⟩,⟨Z2722,(R Z7283 u104 104),Z2722,Z2722⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4347,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1148 7),Z5452,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u74 Z2177 74),(R Z6656 u104 104),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R (R Z3120 u122 122) u128 128),Z7612,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z296,(R Z4642 u109 109),Z296,Z296⟩,⟨(R u29 Z1455 29),Z5712,(R u29 Z1455 29),(R u29 Z1455 29)⟩,⟨Z2297,Z6831,Z2297,Z2297⟩,⟨Z3508,(R Z7808 u104 104),Z3508,Z3508⟩⟩,⟨⟨(R u16 (R u12 Z553 12) 16),Z5007,(R u16 (R u12 Z553 12) 16),(R u16 (R u12 Z553 12) 16)⟩,⟨Z1763,Z5845,Z1763,Z1763⟩,⟨(R u57 Z2518 57),Z6988,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3756⟩,⟨⟨Z887,(R Z5163 u84 84),Z887,Z887⟩,⟨Z1926,Z6292,Z1926,Z1926⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7343 u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z4077⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4484 u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z5477 u117 117),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2223,(R Z6726 u104 104),Z2223,Z2223⟩,⟨Z3318,Z7656,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z327 71),Z4702,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u96 Z1585 96),(R Z5739 u117 117),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u62 Z2360 62),Z6852,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3574⟩,⟨⟨(R u16 Z656 16),(R (R Z5032 u109 109) u117 117),(R u16 Z656 16),(R u16 Z656 16)⟩,⟨Z1813,(R Z5992 u28 28),Z1813,Z1813⟩,⟨(R u116 Z2590 116),Z7179,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3801⟩,⟨⟨Z958,Z5216,Z958,Z958⟩,⟨(R Z1976 u104 104),Z6428,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),Z7497,(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4535,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u121 Z1277 121),Z5653,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u12 Z2246 12),Z6770,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3372,Z7729,Z3372,Z3372⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z4922,(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R u65 Z1689 65),Z5772,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u63 Z2407 63),(R Z6874 u104 104),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3645⟩,⟨⟨(R u71 Z742 71),(R (R Z5065 u84 84) u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1843 u52 52),(R Z6061 u28 28),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 Z2647 116),Z7244,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3858⟩,⟨⟨(R (R Z1073 u93 93) u117 117),Z5263,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u71 Z2022 71),(R Z6496 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2961 121),(R Z7530 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4194⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4247,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1126 u94 94),Z5298,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2131 u109 109),Z6580,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z3048 121),(R Z7589 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z268,Z4603,Z268,Z268⟩,⟨Z1384,Z5687,Z1384,Z1384⟩,⟨Z2273,(R Z6813 u104 104),Z2273,Z2273⟩,⟨Z3472,Z7770,Z3472,Z3472⟩⟩,⟨⟨(R u12 Z496 12),Z4991,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1746,(R (R Z5819 u109 109) u117 117),Z1746,Z1746⟩,⟨(R u16 Z2472 16),Z6955,(R u16 Z2472 16),(R u16 Z2472 16)⟩,Z3713⟩,⟨⟨(R u65 Z849 65),(R Z5141 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1894,Z6240,Z1894,Z1894⟩,⟨Z2731,(R Z7310 u28 28),Z2731,Z2731⟩,Z3885⟩⟩,⟨⟨⟨Z35,(R Z4354 u117 117),Z35,Z35⟩,⟨(R u71 Z1163 71),Z5458,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2194,(R Z6688 u104 104),Z2194,Z2194⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7619,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),Z4654,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R u29 Z1469 29) u61 61),(R Z5721 u117 117),(R (R u29 Z1469 29) u61 61),(R (R u29 Z1469 29) u61 61)⟩,⟨Z2310,Z6835,Z2310,Z2310⟩,⟨Z3521,(R Z7823 u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u29 Z605 29),Z5014,(R u29 Z605 29),(R u29 Z605 29)⟩,⟨Z1773,(R Z5864 u117 117),Z1773,Z1773⟩,⟨(R u121 Z2547 121),(R Z6998 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3763⟩,⟨⟨(R u90 Z908 90),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1931,Z6368,Z1931,Z1931⟩,⟨(R u126 Z2816 126),(R Z7358 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4092 u109 109)⟩⟩,⟨⟨⟨Z88,Z4490,Z88,Z88⟩,⟨(R u120 (R u96 Z1217 96) 120),(R Z5483 u109 109),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2230,Z6752,Z2230,Z2230⟩,⟨Z3322,Z7667,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z331 71),(R Z4716 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z5753 u109 109),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u62 Z2367 62),Z6859,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3591⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5038 u117 117),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1817,Z6008,Z1817,Z1817⟩,⟨Z2613,Z7204,Z2613,Z2613⟩,Z3809⟩,⟨⟨(R Z968 u84 84),Z5248,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1986 7),Z6448,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2940 57),Z7506,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4158 u84 84) u109 109)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4554,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u90 (R u74 Z1328 74) 90),Z5658,(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨Z2250,Z6778,Z2250,Z2250⟩,⟨Z3380,(R Z7741 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z366 71),Z4928,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u65 Z1698 65),Z5781,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u63 Z2417 63),Z6880,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3661⟩,⟨⟨(R u71 Z749 71),(R Z5071 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u116 Z1852 116),(R Z6084 u104 104),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2658,(R (R Z7252 u28 28) u104 104),Z2658,Z2658⟩,Z3862⟩,⟨⟨Z1077,Z5270,Z1077,Z1077⟩,⟨(R Z2051 u56 56),Z6512,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7547 u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4210⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4330,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1132 7),Z5305,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2159 u10 10),Z6600,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R Z3069 u127 127),(R Z7593 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z288,(R Z4624 u109 109),Z288,Z288⟩,⟨Z1391,Z5696,Z1391,Z1391⟩,⟨Z2280,Z6818,Z2280,Z2280⟩,⟨Z3489,(R Z7782 u104 104),Z3489,Z3489⟩⟩,⟨⟨Z535,Z4995,Z535,Z535⟩,⟨Z1752,(R Z5826 u109 109),Z1752,Z1752⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6966 u104 104),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3733⟩,⟨⟨(R u65 Z856 65),(R Z5146 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1918 u109 109) u117 117),Z6252,(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R Z2744 u61 61),Z7326,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3947⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4364,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1172 71),Z5466,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2210,Z6715,Z2210,Z2210⟩,⟨(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),Z7637,(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128)⟩⟩,⟨⟨(R u71 Z318 71),Z4667,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R u29 Z1473 29) u61 61),(R Z5727 u109 109),(R (R u29 Z1473 29) u61 61),(R (R u29 Z1473 29) u61 61)⟩,⟨(R Z2319 u61 61),(R (R Z6843 u28 28) u104 104),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3531,Z7829,Z3531,Z3531⟩⟩,⟨⟨(R u29 Z618 29),Z5019,(R u29 Z618 29),(R u29 Z618 29)⟩,⟨Z1789,Z5918,Z1789,Z1789⟩,⟨Z2566,Z7010,Z2566,Z2566⟩,Z3780⟩,⟨⟨Z917,(R (R Z5179 u84 84) u117 117),Z917,Z917⟩,⟨Z1949,Z6392,Z1949,Z1949⟩,⟨(R u63 Z2839 63),Z7377,(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R Z4108 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4506,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u120 (R u96 Z1228 96) 120),Z5489,(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2238,Z6757,Z2238,Z2238⟩,⟨Z3331,(R Z7691 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R u7 Z335 7),(R Z4910 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1659,Z5759,Z1659,Z1659⟩,⟨(R u126 Z2390 126),(R Z6864 u104 104),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3596⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z5045,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1822,Z6020,Z1822,Z1822⟩,⟨(R Z2635 u52 52),(R Z7217 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3830⟩,⟨⟨Z982,Z5252,Z982,Z982⟩,⟨(R u7 Z1993 7),Z6464,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7515,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R Z4166 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4566,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1355,(R Z5664 u109 109),Z1355,Z1355⟩,⟨Z2254,(R Z6796 u28 28),Z2254,Z2254⟩,⟨Z3386,(R Z7745 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4932,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1706,(R Z5791 u109 109),Z1706,Z1706⟩,⟨(R (R Z2448 u109 109) u127 127),Z6906,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3671⟩,⟨⟨(R u16 (R u12 Z771 12) 16),(R Z5096 u84 84),(R u16 (R u12 Z771 12) 16),(R u16 (R u12 Z771 12) 16)⟩,⟨Z1859,Z6180,Z1859,Z1859⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7262,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3868⟩,⟨⟨Z1086,Z5275,Z1086,Z1086⟩,⟨(R Z2055 u56 56),Z6532,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7567,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,Z4218⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4228,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1102,(R Z5286 u109 109),Z1102,Z1102⟩,⟨(R u57 Z2093 57),(R (R Z6552 u28 28) u104 104),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7574,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4584,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1364 u28 28),(R Z5672 u109 109),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2259,Z6802,Z2259,Z2259⟩,⟨Z3443,(R (R Z7754 u28 28) u104 104),Z3443,Z3443⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4956,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨Z1726,(R Z5798 u117 117),Z1726,Z1726⟩,⟨(R (R Z2453 u109 109) u127 127),Z6919,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3691⟩,⟨⟨(R u1 Z814 1),(R Z5129 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1874,Z6200,Z1874,Z1874⟩,⟨(R u116 Z2706 116),(R Z7273 u104 104),(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4342,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1143 7),Z5447,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u74 Z2171 74),Z6640,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7606,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z293,(R (R Z4633 u109 109) u117 117),Z293,Z293⟩,⟨(R u96 Z1427 96),(R Z5709 u109 109),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2292 u76 76),Z6825,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3503,(R Z7798 u104 104),Z3503,Z3503⟩⟩,⟨⟨(R Z544 u76 76),Z5003,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1760,(R Z5839 u117 117),Z1760,Z1760⟩,⟨(R u57 Z2509 57),(R Z6977 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3741⟩,⟨⟨Z877,(R Z5155 u84 84),Z877,Z877⟩,⟨(R (R Z1923 u109 109) u117 117),Z6272,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u62 Z2789 62),(R Z7338 u104 104),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z4062⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4478,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1194,Z5474,Z1194,Z1194⟩,⟨Z2220,Z6723,Z2220,Z2220⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7647 u28 28) u104 104),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z4687,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5734 u117 117),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u62 Z2354 62),Z6849,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3550⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z5029 u109 109),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1802,Z5980,Z1802,Z1802⟩,⟨(R Z2586 u52 52),Z7174,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3787⟩,⟨⟨Z940,Z5211,Z940,Z940⟩,⟨(R Z1973 u104 104),Z6416,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z7491 u28 28),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨Z141,Z4530,Z141,Z141⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5499 u117 117),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2243,Z6765,Z2243,Z2243⟩,⟨Z3351,Z7708,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z340 7),(R Z4916 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u1 Z1675 1),Z5768,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2401,Z6870,Z2401,Z2401⟩,Z3635⟩,⟨⟨(R u7 Z722 7),(R Z5062 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1831,Z6052,Z1831,Z1831⟩,⟨(R u116 Z2644 116),Z7232,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3840⟩,⟨⟨(R u29 Z1038 29),(R Z5260 u109 109),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R u71 Z2018 71),Z6480,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2958 121),(R (R Z7526 u28 28) u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4238 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1114,Z5292,Z1114,Z1114⟩,⟨(R u121 Z2119 121),Z6572,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3034 57),Z7582,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z263,Z4596,Z263,Z263⟩,⟨Z1373,(R Z5680 u109 109),Z1373,Z1373⟩,⟨Z2269,Z6810,Z2269,Z2269⟩,⟨Z3458,(R Z7763 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z4961,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨Z1735,(R Z5812 u117 117),Z1735,Z1735⟩,⟨Z2459,Z6926,Z2459,Z2459⟩,Z3708⟩,⟨⟨(R u65 Z843 65),(R Z5136 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1885,(R Z6216 u104 104),Z1885,Z1885⟩,⟨Z2723,Z7287,Z2723,Z2723⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4348,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1149 7),Z5454,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u74 Z2180 74),Z6664,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u62 Z3191 62),(R Z7613 u104 104),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z297,(R Z4643 u109 109),Z297,Z297⟩,⟨(R u29 Z1459 29),(R Z5713 u117 117),(R u29 Z1459 29),(R u29 Z1459 29)⟩,⟨Z2299,Z6832,Z2299,Z2299⟩,⟨Z3509,(R Z7811 u104 104),Z3509,Z3509⟩⟩,⟨⟨(R u12 Z555 12),(R Z5008 u117 117),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1764,(R Z5848 u117 117),Z1764,Z1764⟩,⟨(R u121 Z2535 121),(R Z6993 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3757⟩,⟨⟨(R u90 Z895 90),(R (R Z5165 u84 84) u109 109),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1927,Z6352,Z1927,Z1927⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7347,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,Z4080⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4485,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R (R Z1207 u32 32) u56 56),Z5479,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2224,Z6727,Z2224,Z2224⟩,⟨Z3319,Z7659,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z328 71),Z4703,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5741,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u62 Z2362 62),Z6856,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3575⟩,⟨⟨(R Z677 u10 10),(R Z5034 u109 109),(R Z677 u10 10),(R Z677 u10 10)⟩,⟨Z1814,Z5996,Z1814,Z1814⟩,⟨(R u116 Z2598 116),Z7182,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3803⟩,⟨⟨(R Z964 u84 84),(R Z5218 u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1977,(R Z6432 u104 104),Z1977,Z1977⟩,⟨(R u57 Z2935 57),Z7501,(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z4148 u84 84)⟩⟩,⟨⟨⟨Z164,(R Z4540 u117 117),Z164,Z164⟩,⟨(R u90 Z1316 90),Z5654,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2247,Z6773,Z2247,Z2247⟩,⟨Z3373,(R Z7735 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z344 7),Z4925,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u65 Z1692 65),(R Z5775 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 Z2409 63),(R Z6875 u104 104),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3649⟩,⟨⟨(R u71 Z745 71),(R Z5066 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1846,Z6068,Z1846,Z1846⟩,⟨(R u116 Z2648 116),(R Z7249 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3859⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z5264 u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2023 71),Z6500,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2962 121),Z7533,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4248,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1127 u94 94),(R Z5299 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2136,(R Z6584 u104 104),Z2136,Z2136⟩,⟨(R u121 Z3058 121),(R Z7590 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z269,(R Z4606 u117 117),Z269,Z269⟩,⟨Z1388,Z5688,Z1388,Z1388⟩,⟨Z2274,Z6814,Z2274,Z2274⟩,⟨Z3473,(R Z7771 u104 104),Z3473,Z3473⟩⟩,⟨⟨(R u12 Z499 12),Z4992,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1749,(R Z5821 u109 109),Z1749,Z1749⟩,⟨(R Z2475 u64 64),Z6959,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3716⟩,⟨⟨(R u65 Z851 65),(R Z5142 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1895,Z6244,Z1895,Z1895⟩,⟨Z2735,Z7314,Z2735,Z2735⟩,Z3898⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4356 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1167 71),Z5459,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2196,Z6692,Z2196,Z2196⟩,⟨(R u126 Z3197 126),(R Z7623 u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4655,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R u29 Z1470 29) u61 61),Z5723,(R (R u29 Z1470 29) u61 61),(R (R u29 Z1470 29) u61 61)⟩,⟨Z2313,(R Z6840 u28 28),Z2313,Z2313⟩,⟨Z3524,(R Z7824 u104 104),Z3524,Z3524⟩⟩,⟨⟨Z606,Z5015,Z606,Z606⟩,⟨Z1779,Z5886,Z1779,Z1779⟩,⟨(R u121 Z2548 121),Z7003,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3775⟩,⟨⟨Z909,(R (R Z5170 u84 84) u109 109),Z909,Z909⟩,⟨Z1934,Z6376,Z1934,Z1934⟩,⟨(R u126 Z2818 126),(R Z7359 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4096⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4494,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u96 Z1222 96),(R (R Z5484 u109 109) u117 117),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2233,Z6753,Z2233,Z2233⟩,⟨Z3324,(R Z7673 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u71 Z332 71),(R Z4904 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),Z5754,(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,⟨(R u62 Z2368 62),Z6860,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3593⟩,⟨⟨Z705,Z5040,Z705,Z705⟩,⟨Z1818,(R Z6009 u104 104),Z1818,Z1818⟩,⟨Z2629,Z7209,Z2629,Z2629⟩,Z3823⟩,⟨⟨Z971,Z5249,Z971,Z971⟩,⟨(R u7 Z1987 7),Z6452,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2941 57),Z7508,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4160 u84 84) u109 109)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4556,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5659 u117 117),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u12 Z2251 12),Z6793,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3382,(R Z7742 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z387,(R Z4929 u109 109),Z387,Z387⟩,⟨(R u65 Z1700 65),(R Z5784 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2423,Z6901,Z2423,Z2423⟩,Z3663⟩,⟨⟨(R u71 Z751 71),(R Z5090 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1853,Z6092,Z1853,Z1853⟩,⟨Z2665,(R Z7253 u28 28),Z2665,Z2665⟩,Z3863⟩,⟨⟨Z1079,Z5271,Z1079,Z1079⟩,⟨Z2052,(R Z6516 u104 104),Z2052,Z2052⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7548,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4332,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z1135 7),(R Z5308 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2161 u10 10),(R Z6612 u104 104),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨Z3071,(R Z7594 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z289,(R Z4628 u109 109),Z289,Z289⟩,⟨Z1392,(R Z5698 u117 117),Z1392,Z1392⟩,⟨Z2282,(R Z6819 u28 28),Z2282,Z2282⟩,⟨Z3491,Z7783,Z3491,Z3491⟩⟩,⟨⟨Z538,Z4996,Z538,Z538⟩,⟨Z1755,(R (R Z5828 u109 109) u117 117),Z1755,Z1755⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z6967,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,Z3735⟩,⟨⟨Z859,(R Z5148 u84 84),Z859,Z859⟩,⟨(R Z1919 u109 109),(R Z6256 u28 28),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2772,Z7332,Z2772,Z2772⟩,Z3955⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4470,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1174 71),Z5467,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2212,Z6717,Z2212,Z2212⟩,⟨(R u63 Z3228 63),Z7639,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u71 Z319 71),Z4668,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5728 u109 109) u117 117),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R Z2320 u61 61),(R Z6844 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3534,(R Z7836 u104 104),Z3534,Z3534⟩⟩,⟨⟨Z621,(R Z5021 u109 109),Z621,Z621⟩,⟨Z1790,Z5956,Z1790,Z1790⟩,⟨(R Z2581 u52 52),Z7012,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3782⟩,⟨⟨Z919,(R Z5181 u84 84),Z919,Z919⟩,⟨Z1950,Z6400,Z1950,Z1950⟩,⟨(R u63 Z2840 63),(R Z7383 u104 104),(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z4115⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4514,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1235,(R Z5490 u117 117),Z1235,Z1235⟩,⟨Z2239,Z6758,Z2239,Z2239⟩,⟨Z3333,(R Z7693 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z4911 u84 84),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R u1 Z1663 1),(R Z5761 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2391 126),Z6865,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3613⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z5049,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1823,Z6028,Z1823,Z1823⟩,⟨(R Z2637 u52 52),Z7221,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3833⟩,⟨⟨(R (R Z994 u28 28) u52 52),Z5253,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u7 Z1995 7),Z6468,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2954 121),Z7516,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4570,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1358,Z5665,Z1358,Z1358⟩,⟨(R u12 Z2255 12),Z6798,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3388,(R Z7748 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z4933 u117 117),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1712,(R (R Z5792 u109 109) u117 117),Z1712,Z1712⟩,⟨(R Z2449 u109 109),Z6909,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3675⟩,⟨⟨(R u16 Z773 16),(R (R Z5098 u84 84) u117 117),(R u16 Z773 16),(R u16 Z773 16)⟩,⟨(R u116 Z1860 116),Z6184,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z7265,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3873⟩,⟨⟨Z1088,(R Z5277 u109 109),Z1088,Z1088⟩,⟨(R Z2056 u56 56),(R Z6536 u28 28),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z3020 57),(R Z7568 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4220⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4230,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1103,(R Z5287 u109 109),Z1103,Z1103⟩,⟨(R u57 Z2095 57),(R Z6556 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7577,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4590 u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1365 u28 28),Z5673,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u12 Z2260 12),Z6805,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3446,(R Z7755 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R Z4958 u109 109),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨Z1729,Z5800,Z1729,Z1729⟩,⟨Z2454,Z6920,Z2454,Z2454⟩,Z3692⟩,⟨⟨(R u1 Z817 1),(R Z5131 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1876,Z6204,Z1876,Z1876⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7274,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4344,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1145 7),Z5448,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2173,Z6644,Z2173,Z2173⟩,⟨(R u116 Z3105 116),(R Z7607 u104 104),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z294,(R (R Z4636 u109 109) u117 117),Z294,Z294⟩,⟨(R u96 (R u90 Z1433 90) 96),Z5710,(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨(R Z2293 u76 76),Z6828,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3505,Z7799,Z3505,Z3505⟩⟩,⟨⟨Z545,(R Z5004 u109 109),Z545,Z545⟩,⟨Z1761,Z5841,Z1761,Z1761⟩,⟨(R u57 Z2512 57),Z6978,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3752⟩,⟨⟨Z883,(R Z5158 u84 84),Z883,Z883⟩,⟨Z1924,(R Z6276 u104 104),Z1924,Z1924⟩,⟨(R u62 Z2790 62),Z7340,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z4064⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4482 u109 109),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z1203 u32 32),Z5475,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2221,Z6724,Z2221,Z2221⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7649 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z4688,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5736,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u62 Z2356 62),Z6850,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3551⟩,⟨⟨Z652,(R Z5030 u109 109),Z652,Z652⟩,⟨Z1805,Z5984,Z1805,Z1805⟩,⟨(R u116 Z2587 116),Z7176,(R u116 Z2587 116),(R u116 Z2587 116)⟩,Z3789⟩,⟨⟨Z942,Z5212,Z942,Z942⟩,⟨(R Z1974 u104 104),Z6420,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7494,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4532,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5501,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2244,Z6767,Z2244,Z2244⟩,⟨Z3353,(R Z7713 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4917 u84 84) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u1 Z1677 1),Z5769,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2402,Z6871,Z2402,Z2402⟩,Z3642⟩,⟨⟨(R u7 Z723 7),(R Z5063 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1833,Z6056,Z1833,Z1833⟩,⟨(R u116 Z2645 116),Z7234,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3841⟩,⟨⟨Z1046,Z5261,Z1046,Z1046⟩,⟨(R u71 Z2019 71),Z6484,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2959 121),(R Z7527 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4183 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4240 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1115,(R Z5294 u117 117),Z1115,Z1115⟩,⟨(R u121 Z2123 121),Z6576,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3046 121),Z7584,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z266,Z4597,Z266,Z266⟩,⟨Z1375,(R Z5681 u109 109),Z1375,Z1375⟩,⟨Z2270,Z6811,Z2270,Z2270⟩,⟨Z3469,(R Z7767 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R Z4962 u117 117),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨Z1740,(R Z5817 u109 109),Z1740,Z1740⟩,⟨(R u16 Z2461 16),Z6947,(R u16 Z2461 16),(R u16 Z2461 16)⟩,Z3710⟩,⟨⟨(R u65 Z845 65),(R Z5138 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1888,Z6224,Z1888,Z1888⟩,⟨Z2725,Z7308,Z2725,Z2725⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4350,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1158 71),(R Z5456 u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2183 u122 122),Z6672,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u62 Z3192 62),Z7614,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z298,(R Z4644 u109 109),Z298,Z298⟩,⟨(R u29 Z1461 29),Z5715,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2304,Z6833,Z2304,Z2304⟩,⟨Z3512,Z7814,Z3512,Z3512⟩⟩,⟨⟨(R u16 (R u12 Z564 12) 16),Z5010,(R u16 (R u12 Z564 12) 16),(R u16 (R u12 Z564 12) 16)⟩,⟨Z1765,Z5855,Z1765,Z1765⟩,⟨(R u121 Z2541 121),(R Z6995 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3759⟩,⟨⟨(R u90 Z899 90),(R (R Z5166 u84 84) u109 109),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1928,Z6356,Z1928,Z1928⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7356 u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z4084⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4486,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z5481 u109 109),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2225,Z6748,Z2225,Z2225⟩,⟨Z3320,Z7661,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z329 71),Z4704,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u96 Z1637 96),Z5745,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u62 Z2364 62),Z6857,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3579⟩,⟨⟨(R u74 Z683 74),Z5036,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1815,Z6000,Z1815,Z1815⟩,⟨(R u116 Z2602 116),Z7185,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3805⟩,⟨⟨(R Z966 u84 84),Z5220,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1981 7),Z6436,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2936 57),(R Z7502 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4547,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u90 (R u74 Z1317 74) 90),(R Z5655 u109 109),(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨Z2248,(R Z6774 u104 104),Z2248,Z2248⟩,⟨Z3375,(R Z7738 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z361 71),Z4926,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u65 Z1694 65),Z5777,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u63 Z2413 63),(R Z6877 u104 104),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3651⟩,⟨⟨(R u71 Z746 71),(R Z5067 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u116 Z1847 116),Z6076,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2649 116),(R Z7250 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3860⟩,⟨⟨(R (R Z1075 u93 93) u117 117),Z5266,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z2024 u104 104),Z6504,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2963 121),Z7535,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4322,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1128 u94 94),Z5301,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2147,Z6588,Z2147,Z2147⟩,⟨(R u121 Z3059 121),(R Z7591 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z270,(R Z4608 u117 117),Z270,Z270⟩,⟨Z1389,(R Z5689 u117 117),Z1389,Z1389⟩,⟨Z2276,Z6815,Z2276,Z2276⟩,⟨Z3475,Z7776,Z3475,Z3475⟩⟩,⟨⟨(R u12 Z503 12),Z4993,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1750,(R Z5823 u109 109),Z1750,Z1750⟩,⟨Z2481,(R Z6961 u28 28),Z2481,Z2481⟩,Z3719⟩,⟨⟨(R u65 Z853 65),(R Z5143 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1897,Z6245,Z1897,Z1897⟩,⟨(R Z2740 u61 61),Z7320,(R Z2740 u61 61),(R Z2740 u61 61)⟩,(R Z3902 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4362,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1169 71),(R Z5460 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2198,Z6700,Z2198,Z2198⟩,⟨(R u126 Z3198 126),Z7627,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4660 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R u29 Z1471 29) u61 61),(R Z5725 u109 109),(R (R u29 Z1471 29) u61 61),(R (R u29 Z1471 29) u61 61)⟩,⟨(R Z2316 u61 61),(R Z6841 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3525,(R Z7826 u104 104),Z3525,Z3525⟩⟩,⟨⟨(R u29 Z609 29),Z5016,(R u29 Z609 29),(R u29 Z609 29)⟩,⟨Z1787,Z5890,Z1787,Z1787⟩,⟨(R Z2556 u117 117),(R Z7004 u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3776⟩,⟨⟨(R u90 Z910 90),(R Z5172 u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1937,Z6380,Z1937,Z1937⟩,⟨Z2825,Z7364,Z2825,Z2825⟩,Z4100⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4495,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u120 (R u96 Z1223 96) 120),(R Z5486 u109 109),(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨Z2236,(R Z6754 u28 28),Z2236,Z2236⟩,⟨Z3326,Z7674,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z333 71),(R Z4906 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),Z5755,(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128)⟩,⟨(R u126 Z2386 126),Z6862,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3594⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z5042,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1819,(R Z6012 u104 104),Z1819,Z1819⟩,⟨Z2632,Z7211,Z2632,Z2632⟩,Z3824⟩,⟨⟨Z973,(R Z5250 u109 109),Z973,Z973⟩,⟨(R u7 Z1990 7),(R Z6456 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2945 57),Z7511,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨Z194,(R Z4560 u109 109),Z194,Z194⟩,⟨Z1341,Z5661,Z1341,Z1341⟩,⟨(R u12 Z2252 12),Z6794,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3384,(R (R Z7743 u28 28) u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u1 Z398 1),Z4930,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1701 65),(R Z5789 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2432,Z6903,Z2432,Z2432⟩,Z3665⟩,⟨⟨(R Z754 u80 80),(R Z5091 u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u116 Z1854 116),Z6100,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z7254 u28 28),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3864⟩,⟨⟨Z1081,Z5272,Z1081,Z1081⟩,⟨(R Z2053 u56 56),Z6520,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7553,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4214⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4334,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1137 7),Z5443,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2162 u10 10),Z6628,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7596 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z290,(R Z4630 u109 109),Z290,Z290⟩,⟨Z1393,Z5700,Z1393,Z1393⟩,⟨Z2289,Z6820,Z2289,Z2289⟩,⟨Z3498,Z7784,Z3498,Z3498⟩⟩,⟨⟨(R Z540 u76 76),(R Z4998 u117 117),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1757,(R Z5830 u109 109),Z1757,Z1757⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),(R Z6972 u28 28),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,Z3737⟩,⟨⟨Z864,(R (R Z5149 u84 84) u109 109),Z864,Z864⟩,⟨(R Z1920 u117 117),Z6260,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 Z2777 62),(R Z7333 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z4050 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4474,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1175 71),Z5468,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2216,Z6719,Z2216,Z2216⟩,⟨(R u63 Z3229 63),(R Z7643 u28 28),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u71 Z320 71),Z4674,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5730 u109 109),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R Z2321 u61 61),(R Z6845 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3545,Z7839,Z3545,Z3545⟩⟩,⟨⟨(R Z646 u93 93),Z5022,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1791,Z5964,Z1791,Z1791⟩,⟨(R Z2582 u52 52),Z7015,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3783⟩,⟨⟨Z922,(R Z5185 u84 84),Z922,Z922⟩,⟨Z1957,Z6404,Z1957,Z1957⟩,⟨(R u63 Z2843 63),Z7384,(R u63 Z2843 63),(R u63 Z2843 63)⟩,Z4116⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4516,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u57 (R u29 Z1248 29) 57),Z5492,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2240,(R Z6759 u104 104),Z2240,Z2240⟩,⟨Z3337,(R Z7696 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4913 u84 84) u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u1 Z1666 1),(R Z5762 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2393 126),Z6866,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3620⟩,⟨⟨(R u7 Z716 7),(R Z5052 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1825,Z6036,Z1825,Z1825⟩,⟨(R u116 Z2640 116),Z7223,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3835⟩,⟨⟨(R (R Z995 u28 28) u52 52),(R Z5254 u117 117),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u7 Z1996 7),Z6472,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2955 121),Z7518,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4171 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4571,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1359,Z5666,Z1359,Z1359⟩,⟨Z2256,Z6799,Z2256,Z2256⟩,⟨Z3390,(R (R Z7749 u28 28) u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4935,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1720,(R Z5794 u109 109),Z1720,Z1720⟩,⟨(R (R Z2450 u109 109) u127 127),Z6911,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3677⟩,⟨⟨(R u16 (R u12 Z776 12) 16),(R Z5100 u84 84),(R u16 (R u12 Z776 12) 16),(R u16 (R u12 Z776 12) 16)⟩,⟨(R u116 Z1864 116),Z6188,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 Z2700 116),Z7266,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3874⟩,⟨⟨Z1098,Z5278,Z1098,Z1098⟩,⟨Z2083,(R Z6544 u28 28),Z2083,Z2083⟩,⟨(R u57 Z3021 57),Z7569,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4221 u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29142 ok29142)
