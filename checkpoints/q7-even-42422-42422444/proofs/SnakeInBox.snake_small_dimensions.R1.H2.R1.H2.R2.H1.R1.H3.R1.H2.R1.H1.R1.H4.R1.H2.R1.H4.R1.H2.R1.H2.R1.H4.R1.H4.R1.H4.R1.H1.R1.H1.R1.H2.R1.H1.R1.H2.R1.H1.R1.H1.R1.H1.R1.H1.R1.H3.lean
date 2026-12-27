import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s40952 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424613) (lf 747682205236772890) (lf 90117)) (node (lf 123708011454609) (lf 918844280247222296) (lf 123708011454609) (lf 123708011454609)) (node (lf 127556839309448) (lf 112157300195386) (lf 127556839309448) (lf 127556839309448)) (node (lf 66527500738633) (lf 1130511269750145062) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 109960827576454) (lf 9060614168) (lf 127554758180906) (lf 109960827576454)) (node (lf 33538393350181) (lf 8265006121918684200988) (lf 33538393350181) (lf 33538393350181)) (node (lf 16040845519) (lf 109958679838792) (lf 16040845519) (lf 16040845519)) (node (lf 13577312604388730732592) (lf 1130525566220091472) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 9731940489) (lf 94565113888779) (lf 127557308317776) (lf 9731940489)) (node (lf 12416508055) (lf 917562) (lf 12416508055) (lf 12416508055)) (node (lf 52233044189259) (lf 1117019159479009382) (lf 52233044189259) (lf 52233044189259)) (node (lf 17248821441) (lf 82472767504396) (lf 17248821441) (lf 17248821441))) (node (node (lf 711654513434574986) (lf 117656804786262) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 5033746499) (lf 16643981418) (lf 5033746499) (lf 5033746499)) (node (lf 1153045214564843680) (lf 16845537300) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3326247) (lf 104463537258516) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1138823) (lf 3539313) (lf 96767761055776) (lf 1138823)) (node (lf 11476983971) (lf 1035951066443415576) (lf 11476983971) (lf 11476983971)) (node (lf 113263389532298) (lf 126451354222650) (lf 113263389532298) (lf 113263389532298)) (node (lf 61030076801067) (lf 16845717546) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 81000834017453136398098442) (lf 85771236016156) (lf 8781695110963702595632) (lf 81000834017453136398098442)) (node (lf 1062944631225090188) (lf 918820093407363100) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123709085556937) (lf 112157703094348) (lf 123709085556937) (lf 123709085556937)) (node (lf 1859795) (lf 76974940848136) (lf 1859795) (lf 1859795))) (node (node (lf 10134659219) (lf 7114014731) (lf 10134659219) (lf 10134659219)) (node (lf 34638576115755) (lf 123158724870216) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510321741) (lf 1130484879457419272) (lf 6510321741) (lf 6510321741)) (node (lf 3211529) (lf 7453232280287582666764) (lf 3211529) (lf 3211529))) (node (node (lf 88521223397517) (lf 125351439925259) (lf 88521223397517) (lf 88521223397517)) (node (lf 97926681079912863791333380) (lf 8486367059599694495788) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076773038304280612) (lf 1130525562327777302) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244351) (lf 8559982887014198624278) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1409392645) (lf 3473789) (lf 765702101304426532) (lf 1409392645)) (node (lf 15369281669) (lf 125354795368476) (lf 15369281669) (lf 15369281669)) (node (lf 130306155323595) (lf 1035933474257322048) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315693645) (lf 16845832262) (lf 7315693645) (lf 7315693645))) (node (node (lf 647179) (lf 13690830859) (lf 15570763880) (lf 647179)) (node (lf 16040468655) (lf 1116978477548650524) (lf 16040468655) (lf 16040468655)) (node (lf 6107586579) (lf 1035945568885227606) (lf 6107586579) (lf 6107586579)) (node (lf 2023655) (lf 96766150443016) (lf 2023655) (lf 2023655))) (node (node (lf 117108525670533) (lf 105560632983563) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362592287) (lf 14227816532) (lf 4362592287) (lf 4362592287)) (node (lf 6510338135) (lf 1130531058946473992) (lf 6510338135) (lf 6510338135)) (node (lf 3195157) (lf 936849886958714892) (lf 3195157) (lf 3195157))) (node (node (lf 6375596059) (lf 1035913683047514136) (lf 6375596059) (lf 6375596059)) (node (lf 8412670172896167502018) (lf 9150548925446248644652) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1062977070777794724) (lf 1130525562596212762) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3260743) (lf 96767089967126) (lf 3260743) (lf 3260743)))) (node (node (node (lf 73735) (lf 136348502523915) (lf 11140644902) (lf 73735)) (node (lf 58827831894059) (lf 900805692213379100) (lf 58827831894059) (lf 58827831894059)) (node (lf 1695823) (lf 8265096218100487585864) (lf 1695823) (lf 1695823)) (node (lf 16040902862) (lf 1130517868833275972) (lf 16040902862) (lf 16040902862))) (node (node (lf 1695879) (lf 1138794) (lf 114362363281476) (lf 1695879)) (node (lf 106114751766673) (lf 11543461932) (lf 106114751766673) (lf 106114751766673)) (node (lf 120960574963860) (lf 125351842578522) (lf 120960574963860) (lf 120960574963860)) (node (lf 2105595) (lf 1044909887320539144) (lf 2105595) (lf 2105595))) (node (node (lf 18143619751945) (lf 1117004867103031372) (lf 18143619751945) (lf 18143619751945)) (node (lf 141300197744825) (lf 868442) (lf 141300197744825) (lf 141300197744825)) (node (lf 53332689952801) (lf 16845471756) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440925) (lf 82473304375316) (lf 3440925) (lf 3440925))) (node (node (lf 35736342749209) (lf 16643981336) (lf 35736342749209) (lf 35736342749209)) (node (lf 57729259987013) (lf 918839882200645690) (lf 57729259987013) (lf 57729259987013)) (node (lf 135805726941351) (lf 1130534359092019232) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490135) (lf 999881586957139990) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 155659) (lf 3457383) (lf 101165405093914) (lf 155659)) (node (lf 8265006124671624773776) (lf 112157702848536) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 50032947060803) (lf 1117009263874179130) (lf 50032947060803) (lf 50032947060803)) (node (lf 136904835915977) (lf 16845684774) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 221195) (lf 10470121500) (lf 1071957878195994672) (lf 221195)) (node (lf 90673421238057828838834188) (lf 864776897878818844) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 53331750395977) (lf 8265096220299510841420) (lf 53331750395977) (lf 53331750395977)) (node (lf 974947) (lf 16846225512) (lf 974947) (lf 974947))) (node (node (lf 10805715081) (lf 1116987274916986924) (lf 130856782774366) (lf 10805715081)) (node (lf 104465954029718) (lf 116561118134336) (lf 104465954029718) (lf 104465954029718)) (node (lf 50033349713947) (lf 137998105485324) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195139) (lf 693631313126834188) (lf 3195139) (lf 3195139))) (node (node (lf 86871821664394) (lf 125353654517850) (lf 86871821664394) (lf 86871821664394)) (node (lf 13624713411) (lf 918828887084318764) (lf 13624713411) (lf 13624713411)) (node (lf 7181475939) (lf 1130491477466808342) (lf 7181475939) (lf 7181475939)) (node (lf 3309867) (lf 9932685332) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1204363) (lf 3408249) (lf 999900283084193824) (lf 1204363)) (node (lf 1351717) (lf 125351439925272) (lf 1351717) (lf 1351717)) (node (lf 44535388921925) (lf 8265060184905422045248) (lf 44535388921925) (lf 44535388921925)) (node (lf 13355938164705535475754) (lf 101166881873968) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 95118293049477) (lf 11543085067) (lf 13154844740) (lf 95118293049477)) (node (lf 3288719399) (lf 954848890023739420) (lf 3288719399) (lf 3288719399)) (node (lf 1008921229322191048) (lf 9150548947436481200212) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 958549) (lf 675614715594063880) (lf 958549) (lf 958549))) (node (node (lf 14161207443) (lf 918839882200645643) (lf 14161207443) (lf 14161207443)) (node (lf 11584834534455804051498) (lf 13422690376) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 6241755165) (lf 1130493675550572552) (lf 6241755165) (lf 6241755165)) (node (lf 3178765) (lf 7453250294686092181516) (lf 3178765) (lf 3178765))) (node (node (lf 720662262378037388) (lf 125353654616164) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125907571876035) (lf 900814490588217388) (lf 125907571876035) (lf 125907571876035)) (node (lf 128108474425541) (lf 1130493676758532122) (lf 128108474425541) (lf 128108474425541)) (node (lf 3408193) (lf 7674566193072293806102) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630814725) (lf 3383707) (lf 96768029491236) (lf 4630814725)) (node (lf 10847144907794593103878) (lf 136349911810076) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 121510062301381) (lf 8486511185782886891584) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906676909) (lf 138003608961118) (lf 15906676909) (lf 15906676909))) (node (node (lf 647215) (lf 14362402902) (lf 1071984267011932264) (lf 647215)) (node (lf 12819226791) (lf 1008892085954936860) (lf 12819226791) (lf 12819226791)) (node (lf 14430134467) (lf 8486511197877514797142) (lf 14430134467) (lf 14430134467)) (node (lf 1693419988264583272) (lf 936849886690279432) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1237015) (lf 1008916277022687304) (lf 1237015) (lf 1237015)) (node (lf 12953575599) (lf 14227947604) (lf 12953575599) (lf 12953575599)) (node (lf 105784551419033653416149022) (lf 1130488178260787212) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211543) (lf 7674701295563557027852) (lf 3211543) (lf 3211543))) (node (node (lf 10805829787) (lf 475160) (lf 10805829787) (lf 10805829787)) (node (lf 8412670172895966150788) (lf 1116987273641672748) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731273252903) (lf 1130494776672829472) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342667) (lf 12349259798) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1122439) (lf 1138712) (lf 8781695105466144456742) (lf 1122439)) (node (lf 90068884532267569981440010) (lf 85767947239452) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449747535) (lf 963880278936961096) (lf 7449747535) (lf 7449747535)) (node (lf 131407076245678) (lf 138002265882694) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7600842271574581133446) (lf 16643981323) (lf 13556596806) (lf 7600842271574581133446)) (node (lf 864788446912544912) (lf 11543593004) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1761367) (lf 7517061210) (lf 1761367) (lf 1761367)) (node (lf 2105565) (lf 122054918258696) (lf 2105565) (lf 2105565))) (node (node (lf 32437673631771) (lf 1035944471856726100) (lf 32437673631771) (lf 32437673631771)) (node (lf 141300197695665) (lf 126458870415456) (lf 141300197695665) (lf 141300197695665)) (node (lf 1585320401457250336) (lf 1130488178797658132) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3211553) (lf 84672327663636) (lf 3211553) (lf 3211553))) (node (node (lf 53330676293661) (lf 954857684640038936) (lf 53330676293661) (lf 53330676293661)) (node (lf 57729259986953) (lf 1008911876090232890) (lf 57729259986953) (lf 57729259986953)) (node (lf 1108013067185963174) (lf 138001058660388) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3490139) (lf 114359276273686) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548883) (lf 3457387) (lf 8191210137324945391642) (lf 548883)) (node (lf 2617548835) (lf 117654858416152) (lf 2617548835) (lf 2617548835)) (node (lf 99739700883462732043010058) (lf 123151745499194) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 128108541542600) (lf 1130500274902138922) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1269899) (lf 954848888546885643) (lf 111062486171696) (lf 1269899)) (node (lf 130303739125925) (lf 8265042150715703230492) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750363153) (lf 1035940071327088716) (lf 53331750363153) (lf 53331750363153)) (node (lf 811059) (lf 1130534363252768862) (lf 811059) (lf 811059))) (node (node (lf 14027071633) (lf 112155286781963) (lf 14027071633) (lf 14027071633)) (node (lf 135252682260630) (lf 126456722931776) (lf 135252682260630) (lf 135252682260630)) (node (lf 12765561280206010400794) (lf 138000118751274) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3293443) (lf 8781343810401557757964) (lf 3293443) (lf 3293443))) (node (node (lf 51129505521691) (lf 9329000538) (lf 51129505521691) (lf 51129505521691)) (node (lf 15235375299) (lf 94565114003500) (lf 15235375299) (lf 15235375299)) (node (lf 15369789635) (lf 1130500273559961622) (lf 15369789635) (lf 15369789635)) (node (lf 3211569) (lf 122055723565076) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597587) (lf 3506553) (lf 107762877497376) (lf 1597587)) (node (lf 10773348923200854310916) (lf 94568469331996) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 51132458688581) (lf 8265096213702441074752) (lf 51132458688581) (lf 51132458688581)) (node (lf 1941613) (lf 138000521019440) (lf 1941613) (lf 1941613))) (node (node (lf 7526974222789667537028) (lf 1138746) (lf 1507398) (lf 7526974222789667537028)) (node (lf 4228243499) (lf 8265105201110486532124) (lf 4228243499) (lf 4228243499)) (node (lf 1008921229322158224) (lf 116555749474388) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8121147479) (lf 87970057289736) (lf 8121147479) (lf 8121147479))) (node (node (lf 46731190542357) (lf 963875882433953856) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362575931) (lf 13690945612) (lf 4362575931) (lf 4362575931)) (node (lf 14832804045) (lf 138001058430984) (lf 14832804045) (lf 14832804045)) (node (lf 3293453) (lf 8781415867995595816972) (lf 3293453) (lf 3293453))) (node (node (lf 990879889489035404) (lf 136348770959466) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 117111747322053) (lf 918828889500385324) (lf 117111747322053) (lf 117111747322053)) (node (lf 130307766132933) (lf 138001058578458) (lf 130307766132933) (lf 130307766132933)) (node (lf 3522881) (lf 8781370837496880168982) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221568645) (lf 3506559) (lf 114360215797796) (lf 13221568645)) (node (lf 11745419427) (lf 7527046286976412385308) (lf 11745419427) (lf 11745419427)) (node (lf 121509793800333) (lf 9150611986836148224064) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584211051) (lf 138001460543550) (lf 7584211051) (lf 7584211051))) (node (node (lf 1302673) (lf 15301927012) (lf 122058542137406) (lf 1302673)) (node (lf 1450033) (lf 1035913683719208988) (lf 1450033) (lf 1450033)) (node (lf 12544308438262509879364) (lf 1026938370301657174) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1153058410315186360) (lf 104462731952136) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10256777031044749778950) (lf 1117002668079775816) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 35738356162593) (lf 123159664394326) (lf 35738356162593) (lf 35738356162593)) (node (lf 1008928926440472734) (lf 1130496974353940492) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3326231) (lf 111060070252556) (lf 3326231) (lf 3326231))) (node (node (lf 10671579287) (lf 14227767320) (lf 10671579287) (lf 10671579287)) (node (lf 56630687899719) (lf 1026915280557473836) (lf 56630687899719) (lf 56630687899719)) (node (lf 65427854647335) (lf 1130507970812559392) (lf 65427854647335) (lf 65427854647335)) (node (lf 3211601) (lf 104463671476246) (lf 3211601) (lf 3211601)))) (node (node (node (lf 40133852274697) (lf 109960491499544) (lf 101166478835754) (lf 40133852274697)) (node (lf 94569476931722) (lf 85769020981276) (lf 94569476931722) (lf 94569476931722)) (node (lf 6375989319) (lf 1008916275210747976) (lf 6375989319) (lf 6375989319)) (node (lf 62129856913457) (lf 138004279394374) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3288473613) (lf 94567328596012) (lf 14898937926) (lf 3288473613)) (node (lf 1507492) (lf 13422362682) (lf 1507492) (lf 1507492)) (node (lf 12618104422856248672326) (lf 1035951067114553440) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7986864191) (lf 6272559594774731063308) (lf 7986864191) (lf 7986864191))) (node (node (lf 50031738724379) (lf 116555749425163) (lf 50031738724379) (lf 50031738724379)) (node (lf 1153027620231119024) (lf 126459138850916) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 123710025113761) (lf 1130496974890811412) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195173) (lf 87970862596116) (lf 3195173) (lf 3195173))) (node (node (lf 87045020344130017658339344) (lf 6040272920) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 57729796874249) (lf 105560632983610) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129454243941) (lf 1130514568150859812) (lf 62129454243941) (lf 62129454243941)) (node (lf 3318163) (lf 127553416003606) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 3375473) (lf 10335338522) (lf 1138821)) (node (lf 6644129827) (lf 7114276888) (lf 6644129827) (lf 6644129827)) (node (lf 113813212455107) (lf 7516930106) (lf 113813212455107) (lf 113813212455107)) (node (lf 61030211084363) (lf 1130511270018580522) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 42334217805837) (lf 1026906483658555403) (lf 122057602613296) (lf 42334217805837)) (node (lf 130304007577741) (lf 918820091930968092) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553901350691461298454544) (lf 1008918474234003532) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023651) (lf 6051162634893771505672) (lf 2023651) (lf 2023651))) (node (node (lf 1812111379) (lf 6040272907) (lf 1812111379) (lf 1812111379)) (node (lf 16711688377) (lf 112163608428616) (lf 16711688377) (lf 16711688377)) (node (lf 6241869909) (lf 138002668888144) (lf 6241869909) (lf 6241869909)) (node (lf 3482023) (lf 87970325725196) (lf 3482023) (lf 3482023))) (node (node (lf 85837127663781805736280084) (lf 123152416636939) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 55530505183301) (lf 7527136367765052981292) (lf 55530505183301) (lf 55530505183301)) (node (lf 1035953273856082082) (lf 137998776188950) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3391803) (lf 7010456384819777716246) (lf 3391803) (lf 3391803)))) (node (node (node (lf 872488965) (lf 3375485) (lf 122056528871456) (lf 872488965)) (node (lf 15369281699) (lf 112160655638556) (lf 15369281699) (lf 15369281699)) (node (lf 100344827939109294114947140) (lf 963875879414054976) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742765) (lf 1130525564072607792) (lf 7315742765) (lf 7315742765))) (node (node (lf 253969) (lf 13422878792) (lf 1044946176573243466) (lf 253969)) (node (lf 7449600047) (lf 1026906483659063324) (lf 7449600047) (lf 7449600047)) (node (lf 6107603027) (lf 1035944470044786772) (lf 6107603027) (lf 6107603027)) (node (lf 16712130791) (lf 6272640657369000624136) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537312403) (lf 1008911876090232843) (lf 10537312403) (lf 10537312403)) (node (lf 4362575901) (lf 13691076684) (lf 4362575901) (lf 4362575901)) (node (lf 53332690034775) (lf 1130514566271811592) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244303) (lf 8560081960708442816524) (lf 3244303) (lf 3244303))) (node (node (lf 4228128799) (lf 85765799510040) (lf 4228128799) (lf 4228128799)) (node (lf 125907571875973) (lf 954857686519414828) (lf 125907571875973) (lf 125907571875973)) (node (lf 1062977070778040516) (lf 1130514567479771162) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3260741) (lf 93468555034646) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11074183301) (lf 105562176487435) (lf 8781695104366632828964) (lf 11074183301)) (node (lf 1400875) (lf 774704904928591900) (lf 1400875) (lf 1400875)) (node (lf 8707800064226900869260) (lf 1116998268758130752) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449960551) (lf 1130525565012131902) (lf 7449960551) (lf 7449960551))) (node (node (lf 1433739) (lf 15436177510) (lf 936856480001867844) (lf 1433739)) (node (lf 11216124826914795126800) (lf 109962706092076) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12544308438262509764628) (lf 1035951066443415642) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 893021) (lf 107761266884616) (lf 893021) (lf 893021))) (node (node (lf 963857191810515078) (lf 112159514902604) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1441187619047604256) (lf 136353804124246) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 122609909481630) (lf 1130511268005314572) (lf 122609909481630) (lf 122609909481630)) (node (lf 3277083) (lf 8781587004781436207116) (lf 3277083) (lf 3277083))) (node (node (lf 14966579351) (lf 15301640216) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821735768226848774) (lf 94565517049900) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608643239) (lf 1130517866417356832) (lf 128108608643239) (lf 128108608643239)) (node (lf 3391829) (lf 107762206408726) (lf 3391829) (lf 3391829)))) (node (node (node (lf 79174032212100) (lf 123154362794008) (lf 8781505956480817807402) (lf 79174032212100)) (node (lf 33538393350187) (lf 7527136358968959959068) (lf 33538393350187) (lf 33538393350187)) (node (lf 14966989007) (lf 9150611991234194735176) (lf 14966989007) (lf 14966989007)) (node (lf 62129454063665) (lf 1130525565817438282) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5435957257) (lf 963864887317676076) (lf 127556905664586) (lf 5435957257)) (node (lf 12349374612) (lf 15033172026) (lf 12349374612) (lf 12349374612)) (node (lf 1108007568553951382) (lf 125351842627684) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 210014640652350) (lf 828744804203675660) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 85231410240267290920763402) (lf 1008923970718318603) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1597507) (lf 15435907174) (lf 1597507) (lf 1597507)) (node (lf 1153045214564942032) (lf 1130511268542185492) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3211559) (lf 96766955749396) (lf 3211559) (lf 3211559))) (node (node (lf 106113677910173) (lf 1026926274868150296) (lf 106113677910173) (lf 106113677910173)) (node (lf 128107132035209) (lf 109958679560250) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129454243913) (lf 1130496976098770982) (lf 62129454243913) (lf 62129454243913)) (node (lf 3514795) (lf 7010483408616565243930) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155653) (lf 3457381) (lf 93468823470106) (lf 155653)) (node (lf 864779649745649808) (lf 1008916274136809496) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 127557309112456) (lf 1035944469373550650) (lf 127557309112456) (lf 127557309112456)) (node (lf 66528037642313) (lf 137999849930790) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 109960827576452) (lf 7516389387) (lf 936849889374634032) (lf 109960827576452)) (node (lf 26941055082509) (lf 8412580074508629049372) (lf 26941055082509) (lf 26941055082509)) (node (lf 1071978771065200842) (lf 1117002666804592712) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 974965) (lf 1130531063778312272) (lf 974965) (lf 974965))) (node (node (lf 10805715085) (lf 94567328989228) (lf 130855843250256) (lf 10805715085)) (node (lf 16577405095) (lf 16643981370) (lf 16577405095) (lf 16577405095)) (node (lf 51133398212635) (lf 1117019159479058534) (lf 51133398212635) (lf 51133398212635)) (node (lf 141303889002688) (lf 8559964867118130970636) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 711654513434574986) (lf 1117010364392734806) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 5570617411) (lf 16643981424) (lf 5570617411) (lf 5570617411)) (node (lf 1153045214430625952) (lf 1130525562193559572) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3162411) (lf 7674728321559367811092) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1204359) (lf 3359091) (lf 8191147090228696973344) (lf 1204359)) (node (lf 15235080355) (lf 123152416636952) (lf 15235080355) (lf 15235080355)) (node (lf 112163810721930) (lf 7517061178) (lf 112163810721930) (lf 112163810721930)) (node (lf 61030076604459) (lf 1130525563669954602) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 95118293082253) (lf 1116978478823964700) (lf 1044939579503476798) (lf 95118293082253)) (node (lf 1062946280693858444) (lf 9150503880653881835548) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 114912724066449) (lf 1117004865827848268) (lf 114912724066449) (lf 114912724066449)) (node (lf 137455464104146) (lf 81372987424776) (lf 137455464104146) (lf 137455464104146))) (node (node (lf 10403094675) (lf 9329000506) (lf 10403094675) (lf 10403094675)) (node (lf 34638576115739) (lf 125357748158536) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510321693) (lf 1130485978969063432) (lf 6510321693) (lf 6510321693)) (node (lf 3227913) (lf 828755799320117260) (lf 3227913) (lf 3227913))) (node (node (lf 86322065875085) (lf 125353654567012) (lf 86322065875085) (lf 86322065875085)) (node (lf 97926681115941660810297348) (lf 864785693569187884) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 107598678058756990325784612) (lf 1130531059885998102) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3277119) (lf 828750302432985110) (lf 3277119) (lf 3277119)))) (node (node (node (lf 2483134469) (lf 3506557) (lf 93469494558756) (lf 2483134469)) (node (lf 1026915284114751620) (lf 126454307012636) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912724082829) (lf 105560633196608) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315693613) (lf 138002266783818) (lf 7315693613) (lf 7315693613))) (node (node (lf 253959) (lf 13691347020) (lf 15973417070) (lf 253959)) (node (lf 11745452199) (lf 8412724189696705167388) (lf 11745452199) (lf 11745452199)) (node (lf 14430150867) (lf 117654858448982) (lf 14430150867) (lf 14430150867)) (node (lf 2023639) (lf 8560081958509419560968) (lf 2023639) (lf 2023639))) (node (node (lf 14295474325) (lf 918844284475113544) (lf 14295474325) (lf 14295474325)) (node (lf 4228341807) (lf 123159530176596) (lf 4228341807) (lf 4228341807)) (node (lf 6376087639) (lf 1130534357481406472) (lf 6376087639) (lf 6376087639)) (node (lf 3227925) (lf 12349177868) (lf 3227925) (lf 3227925))) (node (node (lf 4228112407) (lf 85769020735512) (lf 4228112407) (lf 4228112407)) (node (lf 7822338331541218279556) (lf 1008900880974168108) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 1130531060154433562) (lf 1892455) (lf 1892455)) (node (lf 3293511) (lf 8191147084731138834454) (lf 3293511) (lf 3293511)))) (node (node (node (lf 188423) (lf 85770966892568) (lf 114360350015526) (lf 188423)) (node (lf 90067113590792198824411146) (lf 918820090991296540) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465227) (lf 9150539933640156676168) (lf 5436465227) (lf 5436465227)) (node (lf 16040902830) (lf 16845930564) (lf 16040902830) (lf 16040902830))) (node (node (lf 1433759) (lf 1106032) (lf 8560226106682844512324) (lf 1433759)) (node (lf 864788446912544912) (lf 123156845821996) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 117112082825364) (lf 1117018059967332442) (lf 117112082825364) (lf 117112082825364)) (node (lf 2056429) (lf 111059801817096) (lf 2056429) (lf 2056429))) (node (node (lf 1261025489527685128) (lf 963886877550231636) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 106115691323553) (lf 917594) (lf 106115691323553) (lf 106115691323553)) (node (lf 1585320401457348688) (lf 1130525561656688652) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3490077) (lf 8559964871516177481748) (lf 3490077) (lf 3490077))) (node (node (lf 35736342732825) (lf 94561892663320) (lf 35736342732825) (lf 35736342732825)) (node (lf 40136939708425) (lf 954868679756480570) (lf 40136939708425) (lf 40136939708425)) (node (lf 1108016365787996386) (lf 1130494776941264932) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3359067) (lf 1044917583901933590) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 286731) (lf 3359083) (lf 909828290133966874) (lf 286731)) (node (lf 1008911880453079184) (lf 116555346771992) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 58829979623499) (lf 117653784674362) (lf 58829979623499) (lf 58829979623499)) (node (lf 136904835899593) (lf 1130525563401519142) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 352267) (lf 864776894657298439) (lf 8191210149419573297200) (lf 352267)) (node (lf 97318390292645) (lf 9150449837458353291292) (lf 97318390292645) (lf 97318390292645)) (node (lf 62127843418185) (lf 954875278302806092) (lf 62127843418185) (lf 62127843418185)) (node (lf 974931) (lf 15972868206) (lf 974931) (lf 974931))) (node (node (lf 11879456905) (lf 105557411708935) (lf 130857453863016) (lf 11879456905)) (node (lf 135252682408102) (lf 12885639232) (lf 135252682408102) (lf 135252682408102)) (node (lf 12765570287955625001034) (lf 137998776573974) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3219847) (lf 7453178237092054122508) (lf 3219847) (lf 3219847))) (node (node (lf 1286173) (lf 126453166162010) (lf 1286173) (lf 1286173)) (node (lf 14161584323) (lf 954857684640153644) (lf 14161584323) (lf 14161584323)) (node (lf 6778806339) (lf 1130493676490096662) (lf 6778806339) (lf 6778806339)) (node (lf 3391789) (lf 111060607123476) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335435) (lf 3424633) (lf 1044936279357980704) (lf 1335435)) (node (lf 1315075282931302404) (lf 125351842578456) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 51132727140427) (lf 918839884616663104) (lf 51132727140427) (lf 51132727140427)) (node (lf 13355938164705535279146) (lf 138001058758704) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 112711552835717) (lf 11543863340) (lf 1044942878038360132) (lf 112711552835717)) (node (lf 4228259887) (lf 954848890426392604) (lf 4228259887) (lf 4228259887)) (node (lf 8265082710607389065360) (lf 1008922871206723668) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023543) (lf 82472499068936) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 918839886428602432) (lf 14161240211) (lf 14161240211)) (node (lf 11584834534455804051482) (lf 136352864600136) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 15101305045) (lf 1130494775062216712) (lf 15101305045) (lf 15101305045)) (node (lf 3195149) (lf 93467883945996) (lf 3195149) (lf 3195149))) (node (node (lf 990879889489084564) (lf 9060614250) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 117111747289283) (lf 900814490990870572) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108474425509) (lf 1130494776270176282) (lf 128108474425509) (lf 128108474425509)) (node (lf 3440961) (lf 87970996813846) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9463472261) (lf 3408255) (lf 8560081973902582349860) (lf 9463472261)) (node (lf 1324114368157466630) (lf 774704901707366428) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 130306155323589) (lf 1008911876761583680) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906480301) (lf 138004280049768) (lf 15906480301) (lf 15906480301))) (node (node (lf 81605370723245044590002182) (lf 1106010) (lf 12751257662) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 9150593952646429409308) (lf 16040452263) (lf 16040452263)) (node (lf 14430134419) (lf 1008923971389489238) (lf 14430134419) (lf 14430134419)) (node (lf 206716307161204) (lf 12349145096) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 47830836387863) (lf 1026930675532202056) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953575583) (lf 14227996756) (lf 12953575583) (lf 12953575583)) (node (lf 123710025162959) (lf 1130491476795719692) (lf 123710025162959) (lf 123710025162959)) (node (lf 3227927) (lf 107761535320076) (lf 3227927) (lf 3227927))) (node (node (lf 10805829783) (lf 12885426200) (lf 10805829783) (lf 10805829783)) (node (lf 8412670172896167501956) (lf 1008900882047959084) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 56631493189671) (lf 1130496975696117792) (lf 56631493189671) (lf 56631493189671)) (node (lf 3375437) (lf 999900282413105174) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1237127) (lf 94567060045848) (lf 828759099868315690) (lf 1237127)) (node (lf 96218878664867) (lf 1008892084880883740) (lf 96218878664867) (lf 96218878664867)) (node (lf 5302214727) (lf 9150548940839411433544) (lf 5302214727) (lf 5302214727)) (node (lf 62129856946281) (lf 138002668585030) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1187857) (lf 16644137080) (lf 1071967769371164742) (lf 1187857)) (node (lf 105564995960976) (lf 11543642156) (lf 105564995960976) (lf 105564995960976)) (node (lf 52232641470535) (lf 136347495776346) (lf 52232641470535) (lf 52232641470535)) (node (lf 1941725) (lf 127552476479496) (lf 1941725) (lf 1941725))) (node (node (lf 50029859676187) (lf 116555346771979) (lf 50029859676187) (lf 50029859676187)) (node (lf 141300197695649) (lf 15033253984) (lf 141300197695649) (lf 141300197695649)) (node (lf 1585320401323032608) (lf 1130491477332590612) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3244321) (lf 6272613642368306118676) (lf 3244321) (lf 3244321))) (node (node (lf 35736342700049) (lf 1008900880973791256) (lf 35736342700049) (lf 35736342700049)) (node (lf 57729796874309) (lf 1026926274868150330) (lf 57729796874309) (lf 57729796874309)) (node (lf 1108016365787996326) (lf 1130507971080994852) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3539291) (lf 8560226081394077073430) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 548899) (lf 3506539) (lf 882790194058133530) (lf 548899)) (node (lf 2885984291) (lf 1117010363385823256) (lf 2885984291) (lf 2885984291)) (node (lf 99740291179273090748661770) (lf 125351037190202) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1117020816129425608) (lf 101166479220778) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1400971) (lf 963856087935844363) (lf 8781560002974881234992) (lf 1400971)) (node (lf 130303739125901) (lf 900805694897848348) (lf 130303739125901) (lf 130303739125901)) (node (lf 101553310987325458780586000) (lf 112157300310092) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 679987) (lf 1130534363923857512) (lf 679987) (lf 679987))) (node (node (lf 14027202705) (lf 112159514787898) (lf 14027202705) (lf 14027202705)) (node (lf 1581241) (lf 12885770304) (lf 1581241) (lf 1581241)) (node (lf 12765570287405265141786) (lf 138001460928574) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3318163) (lf 6272613637970259607564) (lf 3318163) (lf 3318163))) (node (node (lf 15944730714125) (lf 7516930059) (lf 15944730714125) (lf 15944730714125)) (node (lf 1017928978064244931) (lf 94565516656684) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 15369789603) (lf 138001058545686) (lf 15369789603) (lf 15369789603)) (node (lf 3244337) (lf 127553281785876) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597603) (lf 3539321) (lf 10737991712) (lf 1597603)) (node (lf 1315106069726666756) (lf 10469457948) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 42336231399437) (lf 8486457142587358347328) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194667) (lf 1130514568956166192) (lf 7584194667) (lf 7584194667))) (node (node (lf 7527046280383705464964) (lf 12886007872) (lf 127555697705030) (lf 7527046280383705464964)) (node (lf 7449468971) (lf 8486466129995403804700) (lf 7449468971) (lf 7449468971)) (node (lf 1008921229187940496) (lf 1117009263874228308) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 974951) (lf 8560009900915381501960) (lf 974951) (lf 974951))) (node (node (lf 10182728842672787832836) (lf 963875879145439243) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4094124077) (lf 123158993305676) (lf 4094124077) (lf 4094124077)) (node (lf 14832803997) (lf 1130507969201946632) (lf 14832803997) (lf 14832803997)) (node (lf 3326221) (lf 828759097855049740) (lf 3326221) (lf 3326221))) (node (node (lf 1302559) (lf 136348502524016) (lf 1302559) (lf 1302559)) (node (lf 125907840344261) (lf 9150503889449974857772) (lf 125907840344261) (lf 125907840344261)) (node (lf 130307766132901) (lf 1130507970409906202) (lf 130307766132901) (lf 130307766132901)) (node (lf 3547567) (lf 738672806958759958) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 3539327) (lf 122056797306916) (lf 10000375941)) (node (lf 15503515811) (lf 7822194192156302082076) (lf 15503515811) (lf 15503515811)) (node (lf 130305886822541) (lf 1035933474525855808) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211047) (lf 1130514569895690302) (lf 7584211047) (lf 7584211047))) (node (node (lf 1433745) (lf 15301959780) (lf 127556100358206) (lf 1433745)) (node (lf 62126769446957) (lf 85769424027676) (lf 62126769446957) (lf 62126769446957)) (node (lf 12544308438262509879316) (lf 9150611998930776129622) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140754200477880) (lf 8781505937789120135176) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10256777031044682629126) (lf 954875280517398604) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 35738221944865) (lf 125358687682646) (lf 35738221944865) (lf 35738221944865)) (node (lf 123160269340830) (lf 1130500272888872972) (lf 123160269340830) (lf 123160269340830)) (node (lf 3424537) (lf 8191264172823892541452) (lf 3424537) (lf 3424537))) (node (node (lf 12819095707) (lf 14362001432) (lf 12819095707) (lf 12819095707)) (node (lf 56630687883331) (lf 9150611975841031946284) (lf 56630687883331) (lf 56630687883331)) (node (lf 108203214782563847118798918) (lf 1130511269347491872) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244369) (lf 882787995034877974) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9739988966106397196292) (lf 112159246352408) (lf 12349423658) (lf 9739988966106397196292)) (node (lf 95668988559498) (lf 85769423634460) (lf 95668988559498) (lf 95668988559498)) (node (lf 7449731143) (lf 9150593976835685220424) (lf 7449731143) (lf 7449731143)) (node (lf 62129856716849) (lf 138004682096710) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5435957261) (lf 864785695783780396) (lf 15570108486) (lf 5435957261)) (node (lf 1507476) (lf 13690830906) (lf 1507476) (lf 1507476)) (node (lf 12618104422856248672278) (lf 123152819372128) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986733119) (lf 7010429357724455305228) (lf 7986733119) (lf 7986733119))) (node (node (lf 50029859659795) (lf 116557561593940) (lf 50029859659795) (lf 50029859659795)) (node (lf 1153027620231119008) (lf 15301689444) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 141302345490593) (lf 1130500273425743892) (lf 141302345490593) (lf 141302345490593)) (node (lf 3227941) (lf 8560009907512451268628) (lf 3227941) (lf 3227941))) (node (node (lf 87046200935750735069642768) (lf 123151745237016) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 128107132035269) (lf 1116998268757737530) (lf 128107132035269) (lf 128107132035269)) (node (lf 66527500755045) (lf 1130517866685792292) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408225) (lf 130851950936086) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204357) (lf 3408241) (lf 122056126218266) (lf 1204357)) (node (lf 11208532131) (lf 7516930072) (lf 11208532131) (lf 11208532131)) (node (lf 113263389532354) (lf 125351842578490) (lf 113263389532354) (lf 113263389532354)) (node (lf 61030211084331) (lf 138000118366250) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 80999653353768227677749252) (lf 85769020735499) (lf 127555160834096) (lf 80999653353768227677749252)) (node (lf 792728653582860428) (lf 8412634117704157593628) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 101553901350691461164236816) (lf 1026932872340865100) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2023635) (lf 6272523563778688778248) (lf 2023635) (lf 2023635))) (node (node (lf 1812127763) (lf 9328869434) (lf 1812127763) (lf 1812127763)) (node (lf 34638710399019) (lf 116561655005256) (lf 34638710399019) (lf 34638710399019)) (node (lf 6241869901) (lf 138003608412254) (lf 6241869901) (lf 6241869901)) (node (lf 3514795) (lf 90169349013516) (lf 3514795) (lf 3514795))) (node (node (lf 85837127663781805736280076) (lf 123154631311456) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 55531042054213) (lf 7822284272944942678060) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876069) (lf 1130514567211335702) (lf 1876069) (lf 1876069)) (node (lf 3473723) (lf 693636810684973078) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1409359877) (lf 3391869) (lf 127554087092256) (lf 1409359877)) (node (lf 11611185285) (lf 116558702215196) (lf 11611185285) (lf 11611185285)) (node (lf 100344827939109294114947084) (lf 9150548936441364922432) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584194661) (lf 1130531061630828592) (lf 7584194661) (lf 7584194661))) (node (node (lf 385041) (lf 13422911560) (lf 13960151120) (lf 385041)) (node (lf 11879702699) (lf 1035913683048022044) (lf 11879702699) (lf 11879702699)) (node (lf 5704933443) (lf 116555749605460) (lf 5704933443) (lf 5704933443)) (node (lf 16712130775) (lf 91268592222216) (lf 16712130775) (lf 16712130775))) (node (node (lf 117108525670547) (lf 1026926274868150283) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094009373) (lf 13691125836) (lf 4094009373) (lf 4094009373)) (node (lf 53332690034767) (lf 1130517864806744072) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260687) (lf 8781442889593360089100) (lf 3260687) (lf 3260687))) (node (node (lf 6375612447) (lf 864776894657298456) (lf 6375612447) (lf 6375612447)) (node (lf 125908377247941) (lf 9150539918246993887276) (lf 125908377247941) (lf 125908377247941)) (node (lf 1062977070778040484) (lf 1130517866014703642) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3162439) (lf 7231916392896497319958) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221666949) (lf 117656804573195) (lf 12349390886) (lf 13221666949)) (node (lf 58827026571307) (lf 774704905331245084) (lf 58827026571307) (lf 58827026571307)) (node (lf 8707854109071898132620) (lf 7822338331533634011208) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449960527) (lf 1130531062570352702) (lf 7449960527) (lf 7449960527))) (node (node (lf 1695883) (lf 868359) (lf 13153910852) (lf 1695883)) (node (lf 91882494649641645491191824) (lf 112161729380396) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 117112149942421) (lf 123152416637018) (lf 117112149942421) (lf 117112149942421)) (node (lf 892989) (lf 8560172030501967134728) (lf 892989) (lf 892989))) (node (node (lf 18143619768341) (lf 1008918473160097803) (lf 18143619768341) (lf 18143619768341)) (node (lf 1441187618913386528) (lf 15033172058) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1843297) (lf 137998105100300) (lf 1843297) (lf 1843297)) (node (lf 3293467) (lf 122055186694156) (lf 3293467) (lf 3293467))) (node (node (lf 14966841503) (lf 15435874328) (lf 14966841503) (lf 14966841503)) (node (lf 98531217821735768159698950) (lf 1116987273641803820) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407277777063) (lf 10738376736) (lf 131407277777063) (lf 131407277777063)) (node (lf 3424597) (lf 8560172038198548529174) (lf 3424597) (lf 3424597)))) (node (node (node (lf 900799099506311300) (lf 123151744958475) (lf 107763548586026) (lf 900799099506311300)) (node (lf 26941055131661) (lf 7822284264148849655836) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040730831) (lf 1035937872572366920) (lf 16040730831) (lf 16040730831)) (node (lf 13577312605488510992464) (lf 1130534361910591562) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3288604689) (lf 1008900880973791243) (lf 130855440597066) (lf 3288604689)) (node (lf 12819308711) (lf 15301640250) (lf 12819308711) (lf 12819308711)) (node (lf 135254360342678) (lf 1117018059967381604) (lf 135254360342678) (lf 135254360342678)) (node (lf 210014640521278) (lf 7231799293808627335180) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 85232590831888008332066826) (lf 1026938371845161046) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4765294659) (lf 15435956326) (lf 4765294659) (lf 4765294659)) (node (lf 1013431976714698912) (lf 137998641971220) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3227943) (lf 8560081965106489327636) (lf 3227943) (lf 3227943))) (node (node (lf 123708011454623) (lf 1035933474257109016) (lf 123708011454623) (lf 123708011454623)) (node (lf 127557309112516) (lf 1117002666804314170) (lf 127557309112516) (lf 127557309112516)) (node (lf 66527500755017) (lf 1130500274633703462) (lf 66527500755017) (lf 66527500755017)) (node (lf 3539297) (lf 720660607472500762) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 286725) (lf 3506533) (lf 828759098794573850) (lf 286725)) (node (lf 1008894837821505680) (lf 109958679560216) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1044949476249731208) (lf 116555346772026) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 136904835916005) (lf 1130514568285077542) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1138699) (lf 10470088732) (lf 12349472816) (lf 1138699)) (node (lf 90673421238059478307651620) (lf 8486367050803601473564) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1712209) (lf 1117002666804641864) (lf 1712209) (lf 1712209)) (node (lf 958563) (lf 1130534362313244752) (lf 958563) (lf 958563))) (node (node (lf 11879456909) (lf 94565516541963) (lf 8781695128555888640080) (lf 11879456909)) (node (lf 16577405079) (lf 109964048269376) (lf 16577405079) (lf 16577405079)) (node (lf 52232909905995) (lf 136347495825514) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162371) (lf 6272586616372495335436) (lf 3162371) (lf 3162371))) (node (node (lf 86871888846986) (lf 123151745499147) (lf 86871888846986) (lf 86871888846986)) (node (lf 5570650179) (lf 864785690750566444) (lf 5570650179) (lf 5570650179)) (node (lf 1859683) (lf 1130534358286712852) (lf 1859683) (lf 1859683)) (node (lf 3195179) (lf 107762072190996) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335431) (lf 3252619) (lf 8781442900588476366880) (lf 1335431)) (node (lf 15235113123) (lf 123152819290136) (lf 15235113123) (lf 15235113123)) (node (lf 113263322349706) (lf 9150485886046581620800) (lf 113263322349706) (lf 113263322349706)) (node (lf 58830516477995) (lf 1130531061228175402) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 112710479126669) (lf 11543085063) (lf 909834889216999492) (lf 112710479126669)) (node (lf 1433647) (lf 954848888949997596) (lf 1433647) (lf 1433647)) (node (lf 123709085556881) (lf 1117004865827897420) (lf 123709085556881) (lf 123709085556881)) (node (lf 991349) (lf 8559955857719852957704) (lf 991349) (lf 991349))) (node (node (lf 14161191059) (lf 7516667915) (lf 14161191059) (lf 14161191059)) (node (lf 34638576050203) (lf 126457259802696) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241820749) (lf 1130488177992351752) (lf 6241820749) (lf 6241820749)) (node (lf 3260681) (lf 7010528436916257636364) (lf 3260681) (lf 3260681))) (node (node (lf 88521223348365) (lf 125353386180708) (lf 88521223348365) (lf 88521223348365)) (node (lf 112713432342723) (lf 864785693971841068) (lf 112713432342723) (lf 112713432342723)) (node (lf 107598678076771388835266596) (lf 1130534358420930582) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3350935) (lf 7010483406417541988374) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3539325) (lf 8560054952304818077732) (lf 4630618117)) (node (lf 1368103) (lf 10469851164) (lf 1368103) (lf 1368103)) (node (lf 130305886871749) (lf 1116998268757950528) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315497005) (lf 138002669437008) (lf 7315497005) (lf 7315497005))) (node (node (lf 385055) (lf 14228185172) (lf 1044957171689521246) (lf 385055)) (node (lf 12819226795) (lf 8486511165991677591580) (lf 12819226795) (lf 12819226795)) (node (lf 14295916739) (lf 117655261102166) (lf 14295916739) (lf 14295916739)) (node (lf 2039929) (lf 882806691161735176) (lf 2039929) (lf 2039929))) (node (node (lf 14295408773) (lf 954873081494143048) (lf 14295408773) (lf 14295408773)) (node (lf 4228341791) (lf 125358553464916) (lf 4228341791) (lf 4228341791)) (node (lf 6376087631) (lf 1130484879725854732) (lf 6376087631) (lf 6376087631)) (node (lf 3277077) (lf 999900281742016524) (lf 3277077) (lf 3277077))) (node (node (lf 6375596055) (lf 1116978477548142616) (lf 6375596055) (lf 6375596055)) (node (lf 8412634141899923931268) (lf 94565114265644) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61029942616135) (lf 1130534358689366042) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342663) (lf 8560081966206000955414) (lf 3342663) (lf 3342663)))) (node (node (node (lf 319495) (lf 1105944) (lf 122056931524646) (lf 319495)) (node (lf 90068884478223274941366282) (lf 954848888547131420) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465223) (lf 963880277460566088) (lf 5436465223) (lf 5436465223)) (node (lf 16040706222) (lf 1130525565414785092) (lf 16040706222) (lf 16040706222))) (node (node (lf 1695903) (lf 1138800) (lf 122058944790596) (lf 1695903)) (node (lf 105564995961004) (lf 125355869110316) (lf 105564995961004) (lf 105564995961004)) (node (lf 990909030104334484) (lf 126450951569498) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2056413) (lf 114358336749576) (lf 2056413) (lf 2056413))) (node (node (lf 1261025489527668744) (lf 116557561413716) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 141300197744801) (lf 16643981402) (lf 141300197744801) (lf 141300197744801)) (node (lf 1585320401457348640) (lf 1130534357749841932) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3522845) (lf 6272586620770541846548) (lf 3522845) (lf 3522845))) (node (node (lf 53328528777241) (lf 864785690750451736) (lf 53328528777241) (lf 53328528777241)) (node (lf 57729796874311) (lf 963875879145439290) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266394278) (lf 1130496975964553252) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391835) (lf 7674755344256643710998) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548875) (lf 3391851) (lf 999900282681540634) (lf 548875)) (node (lf 1008911880453062800) (lf 117653784674328) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 58829979639883) (lf 1008923970718318650) (lf 58829979639883) (lf 58829979639883)) (node (lf 1117020816129425608) (lf 1130531060959739942) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 614411) (lf 864776899690758172) (lf 107763951239216) (lf 614411)) (node (lf 97318390292621) (lf 7527172387765978988572) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192781) (lf 954875278705459276) (lf 62128917192781) (lf 62128917192781)) (node (lf 974899) (lf 16846274670) (lf 974899) (lf 974899))) (node (node (lf 14026940553) (lf 105562444922938) (lf 14026940553) (lf 14026940553)) (node (lf 135252682408086) (lf 123158187999296) (lf 135252682408086) (lf 135252682408086)) (node (lf 12765570287955625000986) (lf 137999447662624) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3227907) (lf 84671790792716) (lf 3227907) (lf 3227907))) (node (node (lf 18143888236565) (lf 7114276871) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235326147) (lf 94564040261676) (lf 15235326147) (lf 15235326147)) (node (lf 7181492323) (lf 1130494776001740822) (lf 7181492323) (lf 7181492323)) (node (lf 3457325) (lf 114359142055956) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597579) (lf 3449251) (lf 1071957877122252832) (lf 1597579)) (node (lf 10773348923200854310916) (lf 126451354222616) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 59928820162635) (lf 7896161332227578953792) (lf 59928820162635) (lf 59928820162635)) (node (lf 13355929156955920744490) (lf 1130507971886301232) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 112711552966797) (lf 475143) (lf 1071964475802632260) (lf 112711552966797)) (node (lf 7449485359) (lf 9150539909450900865052) (lf 7449485359) (lf 7449485359)) (node (lf 941365585509941392) (lf 1026937269984641108) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 991351) (lf 8559964864919107715080) (lf 991351) (lf 991351))) (node (node (lf 945840594210685075) (lf 954868679756480523) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 11584834534455803985946) (lf 116561923440716) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 15101305037) (lf 1130496974085505032) (lf 15101305037) (lf 15101305037)) (node (lf 3244301) (lf 8191120057635816423436) (lf 3244301) (lf 3244301))) (node (node (lf 990879889489084556) (lf 7517061131) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125907840311491) (lf 918828888023990316) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307497681061) (lf 1130496975293464602) (lf 130307497681061) (lf 130307497681061)) (node (lf 3473729) (lf 8191075027137100775446) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10000343173) (lf 3441023) (lf 855774093852000292) (lf 10000343173)) (node (lf 1324114368627269638) (lf 7084324429206577840156) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 114912724033677) (lf 9150593972437638709312) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 138004682702958) (lf 1957999) (lf 1957999))) (node (node (lf 1187979) (lf 1138778) (lf 1071961172301365310) (lf 1187979)) (node (lf 16040583343) (lf 1026906484464451612) (lf 16040583343) (lf 16040583343)) (node (lf 963886882651390098) (lf 1008923971792142422) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 141303956185273) (lf 999900281473581064) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10256524826167014998022) (lf 109960491778120) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105565935485086) (lf 136353669906516) (lf 105565935485086) (lf 105565935485086)) (node (lf 123710025162911) (lf 1130493675819008012) (lf 123710025162911) (lf 123710025162911)) (node (lf 3277079) (lf 909804095509413900) (lf 3277079) (lf 3277079))) (node (node (lf 12819112095) (lf 13422362648) (lf 12819112095) (lf 12819112095)) (node (lf 47834058006599) (lf 9150593961442522431532) (lf 47834058006599) (lf 47834058006599)) (node (lf 65428391780423) (lf 1130500274231050272) (lf 65428391780423) (lf 65428391780423)) (node (lf 3490125) (lf 1044936278686892054) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1368199) (lf 94567328481304) (lf 96768432144426) (lf 1368199)) (node (lf 783720904639398026) (lf 1026906483658801180) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989323) (lf 1008916274136957000) (lf 6375989323) (lf 6375989323)) (node (lf 62129856946225) (lf 2056262) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1140957193) (lf 94561892663303) (lf 13959299142) (lf 1140957193)) (node (lf 105564995944592) (lf 136350985551916) (lf 105564995944592) (lf 105564995944592)) (node (lf 65427317907527) (lf 136347495825498) (lf 65427317907527) (lf 65427317907527)) (node (lf 140754267504860) (lf 130851011411976) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 32437539397651) (lf 116557561544788) (lf 32437539397651) (lf 32437539397651)) (node (lf 141300197630113) (lf 15033303136) (lf 141300197630113) (lf 141300197630113)) (node (lf 123710025212113) (lf 1130493676355878932) (lf 123710025212113) (lf 123710025212113)) (node (lf 3277089) (lf 7010483405318030360596) (lf 3277089) (lf 3277089))) (node (node (lf 53328528744465) (lf 105557411708952) (lf 53328528744465) (lf 53328528744465)) (node (lf 44535120437257) (lf 1035933474257109050) (lf 44535120437257) (lf 44535120437257)) (node (lf 1108016365720846502) (lf 1130511269615927332) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3277151) (lf 8781587010278994346006) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539307) (lf 909811792090808346) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 123151745499160) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385855918090) (lf 126450683035706) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 136355080093896) (lf 138001058709546) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1663115) (lf 85767946993675) (lf 114361021104176) (lf 1663115)) (node (lf 97318390243469) (lf 7822338307344378200092) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553901283135817486237712) (lf 112157702963276) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13651122103079349665842) (lf 5534653800828964536328) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1204243) (lf 116557561364538) (lf 1204243) (lf 1204243)) (node (lf 2039993) (lf 12885819456) (lf 2039993) (lf 2039993)) (node (lf 1810525) (lf 16845283398) (lf 1810525) (lf 1810525)) (node (lf 3350935) (lf 7010483400919983849484) (lf 3350935) (lf 3350935))) (node (node (lf 51129237069837) (lf 9329049690) (lf 51129237069837) (lf 51129237069837)) (node (lf 1613893) (lf 1116987273641410604) (lf 1613893) (lf 1613893)) (node (lf 15504007363) (lf 1130507970141470742) (lf 15504007363) (lf 15504007363)) (node (lf 3309873) (lf 130851816718356) (lf 3309873) (lf 3309873)))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 114359947362336) (lf 7158066364012550996100)) (node (lf 11611185315) (lf 105563585773596) (lf 11611185315) (lf 11611185315)) (node (lf 59928820162629) (lf 954868681233039424) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742821) (lf 1130517867491098672) (lf 7315742821) (lf 7315742821))) (node (node (lf 7527046286980976582794) (lf 12885426187) (lf 130854232637510) (lf 7527046286980976582794)) (node (lf 4228243495) (lf 963856089681149980) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 1026937270790029396) (lf 1728595) (lf 1728595)) (node (lf 974935) (lf 6272631650169745866760) (lf 974935) (lf 974935))) (node (node (lf 83418980732527781374738436) (lf 105559156588555) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4094124061) (lf 125358016593996) (lf 4094124061) (lf 4094124061)) (node (lf 14832738461) (lf 1130511267736879112) (lf 14832738461) (lf 14832738461)) (node (lf 3162383) (lf 7674638245168773726220) (lf 3162383) (lf 3162383))) (node (node (lf 2214846491) (lf 10469212184) (lf 2214846491) (lf 2214846491)) (node (lf 125908377215173) (lf 8486457131592242069548) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108474179749) (lf 1130511268944838682) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178821) (lf 90170020102166) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074117765) (lf 9059893259) (lf 127554355527716) (lf 11074117765)) (node (lf 15503581351) (lf 8264916049926136627228) (lf 15503581351) (lf 15503581351)) (node (lf 8707854109071898132676) (lf 1035933474928508992) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584211023) (lf 1130517868430622782) (lf 7584211023) (lf 7584211023))) (node (node (lf 1695889) (lf 15436144742) (lf 8560289153779092930622) (lf 1695889)) (node (lf 62126769446929) (lf 11543199788) (lf 62126769446929) (lf 62126769446929)) (node (lf 12544308434414017740820) (lf 1117010363386036310) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 136905708339384) (lf 882780298453483528) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 14429642899) (lf 963882479503720524) (lf 14429642899) (lf 14429642899)) (node (lf 1441187619047702576) (lf 126458199326806) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 123160269275294) (lf 138001058463756) (lf 123160269275294) (lf 123160269275294)) (node (lf 3195163) (lf 8781559983183671934988) (lf 3195163) (lf 3195163))) (node (node (lf 14966579355) (lf 737304) (lf 14966579355) (lf 14966579355)) (node (lf 98530627489893313900199942) (lf 1035922479409578028) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118798886) (lf 137999447277600) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342673) (lf 7453367393773962166294) (lf 3342673) (lf 3342673)))) (node (node (node (lf 79791760533807327459983364) (lf 116557292929048) (lf 1044936280029069354) (lf 79791760533807327459983364)) (node (lf 1417261) (lf 1116978477548388380) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 8486529204579442917448) (lf 7449862223) (lf 7449862223)) (node (lf 62129722695761) (lf 1130517869235929162) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 2214731785) (lf 900814492802809900) (lf 15972810822) (lf 2214731785)) (node (lf 12349374612) (lf 14227767354) (lf 12349374612) (lf 12349374612)) (node (lf 135254830145746) (lf 1035953266137808996) (lf 135254830145746) (lf 135254830145746)) (node (lf 7449862207) (lf 81373255860236) (lf 7449862207) (lf 7449862207))) (node (node (lf 50031738740763) (lf 117656804606038) (lf 50031738740763) (lf 50031738740763)) (node (lf 1153027620231053472) (lf 15301738596) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 123709890896033) (lf 138001058529300) (lf 123709890896033) (lf 123709890896033)) (node (lf 3309861) (lf 91269397528596) (lf 3309861) (lf 3309861))) (node (node (lf 87046201075363972919820304) (lf 7516667928) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 114912455598217) (lf 109957203165242) (lf 114912455598217) (lf 114912455598217)) (node (lf 57731273498697) (lf 1130525563267301412) (lf 57731273498697) (lf 57731273498697)) (node (lf 3440993) (lf 8781695096670051434518) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 127553684439066) (lf 1335429)) (node (lf 11476967587) (lf 136347495645208) (lf 11476967587) (lf 11476967587)) (node (lf 927853687049044106) (lf 1117018059967332410) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 59930564976683) (lf 1130514568553513002) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 81000833945388945089052676) (lf 85771235967004) (lf 130853695766576) (lf 81000833945388945089052676)) (node (lf 1062946280693907620) (lf 8486421093999130017820) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 114912858317001) (lf 1026932872743518284) (lf 114912858317001) (lf 114912858317001)) (node (lf 2056419) (lf 630578719320277000) (lf 2056419) (lf 2056419))) (node (node (lf 3422773267) (lf 123151745236999) (lf 3422773267) (lf 3422773267)) (node (lf 34638710399003) (lf 117661166649416) (lf 34638710399003) (lf 34638710399003)) (node (lf 6241869853) (lf 138004682154094) (lf 6241869853) (lf 6241869853)) (node (lf 3383707) (lf 8560027917512914272268) (lf 3383707) (lf 3383707))) (node (node (lf 85837127663780156267462668) (lf 123152819290123) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 55531042086981) (lf 864785692495446060) (lf 55531042086981) (lf 55531042086981)) (node (lf 59930430971973) (lf 1130517865746268182) (lf 59930430971973) (lf 59930430971973)) (node (lf 3506491) (lf 7674539171474529533974) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483101701) (lf 3416479) (lf 130852622024736) (lf 2483101701)) (node (lf 15369347237) (lf 10469720092) (lf 15369347237) (lf 15369347237)) (node (lf 100344827939107644646129676) (lf 1008911876090445888) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584194637) (lf 1130534360165761072) (lf 7584194637) (lf 7584194637))) (node (node (lf 647185) (lf 13690830855) (lf 1044949475108126800) (lf 647185)) (node (lf 11879702695) (lf 85769021243420) (lf 11879702695) (lf 11879702695)) (node (lf 6107619411) (lf 1117009263874359380) (lf 6107619411) (lf 6107619411)) (node (lf 2040055) (lf 93467615510536) (lf 2040055) (lf 2040055))) (node (node (lf 14295408787) (lf 105560230330379) (lf 14295408787) (lf 14295408787)) (node (lf 1564735) (lf 136353133035596) (lf 1564735) (lf 1564735)) (node (lf 6510338139) (lf 16845438984) (lf 6510338139) (lf 6510338139)) (node (lf 3293455) (lf 882806691430170636) (lf 3293455) (lf 3293455))) (node (node (lf 2080595991) (lf 85767946993688) (lf 2080595991) (lf 2080595991)) (node (lf 125907840311429) (lf 963864884297777196) (lf 125907840311429) (lf 125907840311429)) (node (lf 1044961022799544484) (lf 16845586458) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3211591) (lf 792716002487304214) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221798021) (lf 123154362793995) (lf 1071957877524906022) (lf 13221798021)) (node (lf 58827831877675) (lf 9150359765465805717532) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707854107422429315212) (lf 8265060189303468556360) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449960495) (lf 1130534361105285182) (lf 7449960495) (lf 7449960495))) (node (node (lf 1302663) (lf 1106026) (lf 1044942872669372484) (lf 1302663)) (node (lf 11216124835161333678096) (lf 116559775957036) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 121510330671253) (lf 123152819290202) (lf 121510330671253) (lf 121510330671253)) (node (lf 761917) (lf 936823494653034504) (lf 761917) (lf 761917))) (node (node (lf 13745439023113) (lf 112157300195339) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691389105) (lf 15301640282) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332690051153) (lf 1130514566540247052) (lf 53332690051153) (lf 53332690051153)) (node (lf 3326235) (lf 127552744914956) (lf 3326235) (lf 3326235))) (node (node (lf 8191210140627843104918) (lf 868376) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1646665) (lf 1116987273641852972) (lf 1646665) (lf 1646665)) (node (lf 135805324288167) (lf 16845635616) (lf 135805324288167) (lf 135805324288167)) (node (lf 3490133) (lf 936831191234428950) (lf 3490133) (lf 3490133)))) (node (node (node (lf 900799099506311300) (lf 126452897726488) (lf 11409080362) (lf 900799099506311300)) (node (lf 33538124898341) (lf 7896071240443822080028) (lf 33538124898341) (lf 33538124898341)) (node (lf 14966972619) (lf 1035937872975020104) (lf 14966972619) (lf 14966972619)) (node (lf 13577312605488510992432) (lf 13959602256) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5436088337) (lf 1026915282100977708) (lf 8781695125257353756746) (lf 5436088337)) (node (lf 12819308695) (lf 15435874362) (lf 12819308695) (lf 12819308695)) (node (lf 135254830145686) (lf 1117018059967430756) (lf 135254830145686) (lf 135254830145686)) (node (lf 17249018081) (lf 7453160222693544607756) (lf 17249018081) (lf 17249018081))) (node (node (lf 85232590957989897477251082) (lf 1035945568885194763) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 5033730115) (lf 136354877866086) (lf 5033730115) (lf 5033730115)) (node (lf 1153045214564941984) (lf 1130514567077117972) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3260711) (lf 12349243412) (lf 3260711) (lf 3260711))) (node (node (lf 106113677893777) (lf 105560230330392) (lf 106113677893777) (lf 106113677893777)) (node (lf 114362699776136) (lf 112156226453562) (lf 114362699776136) (lf 114362699776136)) (node (lf 66528037642341) (lf 138001058676774) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375461) (lf 87971265249306) (lf 3375461) (lf 3375461)))))) (node (node (node (node (node (lf 548869) (lf 3359079) (lf 792718201510559770) (lf 548869)) (node (lf 1008911880453079196) (lf 1008918473160097816) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1663051) (lf 116555749425210) (lf 1663051) (lf 1663051)) (node (lf 128108608659657) (lf 1130517866820010022) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 106507) (lf 10469212171) (lf 1044936280431722544) (lf 106507)) (node (lf 90673421238059478307651596) (lf 864776897476165660) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 53331750412361) (lf 954875277229064268) (lf 53331750412361) (lf 53331750412361)) (node (lf 958547) (lf 16846143582) (lf 958547) (lf 958547))) (node (node (lf 14026940557) (lf 94567329038380) (lf 127558247841886) (lf 14026940557)) (node (lf 12819161239) (lf 112163071557696) (lf 12819161239) (lf 12819161239)) (node (lf 52232909840411) (lf 137997837049864) (lf 52232909840411) (lf 52232909840411)) (node (lf 3187075) (lf 7010456379322219577356) (lf 3187075) (lf 3187075))) (node (node (lf 85772310036618) (lf 125351037190155) (lf 85772310036618) (lf 85772310036618)) (node (lf 6644392003) (lf 900814488306401324) (lf 6644392003) (lf 6644392003)) (node (lf 6913040483) (lf 1130488178931875862) (lf 6913040483) (lf 6913040483)) (node (lf 3244331) (lf 936830091722801172) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597575) (lf 3375481) (lf 12349341728) (lf 1597575)) (node (lf 1017906985415508131) (lf 1117015860944044056) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 1679437) (lf 918839883140268096) (lf 1679437) (lf 1679437)) (node (lf 13355938164705535475786) (lf 1130534359763107882) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 112711552868493) (lf 11543830572) (lf 936856486981271620) (lf 112711552868493)) (node (lf 3288719403) (lf 8412670146501176623132) (lf 3288719403) (lf 3288719403)) (node (lf 123709085524113) (lf 963886875604074580) (lf 123709085524113) (lf 123709085524113)) (node (lf 958565) (lf 6124994647185017716744) (lf 958565) (lf 958565))) (node (node (lf 10403111059) (lf 136348770959418) (lf 10403111059) (lf 10403111059)) (node (lf 32439015923739) (lf 13422641224) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241820701) (lf 1130491476527284232) (lf 6241820701) (lf 6241820701)) (node (lf 3293449) (lf 765688907164893196) (lf 3293449) (lf 3293449))) (node (node (lf 121506840682645) (lf 125351842578443) (lf 121506840682645) (lf 121506840682645)) (node (lf 117111478853827) (lf 9150449846254446313516) (lf 117111478853827) (lf 117111478853827)) (node (lf 107598678076773038304034852) (lf 1130491477735243802) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3375425) (lf 720658408449245206) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630683653) (lf 3359103) (lf 828759099465662500) (lf 4630683653)) (node (lf 1324083581831888902) (lf 10469900316) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 112713566560397) (lf 8412724209487914467392) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676941) (lf 2056376) (lf 15906676941) (lf 15906676941))) (node (node (lf 647199) (lf 14227767307) (lf 1071978769453793374) (lf 647199)) (node (lf 16040452267) (lf 1008892085552283676) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 1117010363385856086) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988264583272) (lf 101164197134344) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 954848892909928580) (lf 109960491647048) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11732417495893935505438) (lf 126458065109076) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6376087583) (lf 1130485979237498892) (lf 6376087583) (lf 6376087583)) (node (lf 3162391) (lf 1044936278015803404) (lf 3162391) (lf 3162391))) (node (node (lf 6375858207) (lf 11543085080) (lf 6375858207) (lf 6375858207)) (node (lf 8412670170696942895236) (lf 94565516918828) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61029942616103) (lf 1130493677161185312) (lf 61029942616103) (lf 61029942616103)) (node (lf 3195211) (lf 8781442895090918227990) (lf 3195211) (lf 3195211)))) (node (node (node (lf 581639) (lf 196619) (lf 127554489745446) (lf 581639)) (node (lf 90068884532267570048622602) (lf 963856087936090140) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6376005711) (lf 8265105225299742343240) (lf 6376005711) (lf 6376005711)) (node (lf 131407076245678) (lf 1130534361507938372) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695919) (lf 16644104312) (lf 127556503011396) (lf 1695919)) (node (lf 97318457409680) (lf 126455380754476) (lf 97318457409680) (lf 97318457409680)) (node (lf 120960574849172) (lf 126451354222682) (lf 120960574849172) (lf 120960574849172)) (node (lf 2105581) (lf 8560226073697495678984) (lf 2105581) (lf 2105581))) (node (node (lf 1269787) (lf 1026937272601968724) (lf 1269787) (lf 1269787)) (node (lf 106115288670369) (lf 125359358771296) (lf 106115288670369) (lf 106115288670369)) (node (lf 12986944728738600452128) (lf 1130485979774369812) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3178785) (lf 7010456383720266088468) (lf 3178785) (lf 3178785))) (node (node (lf 53328528777233) (lf 918828887084204056) (lf 53328528777233) (lf 53328528777233)) (node (lf 44535120453641) (lf 105559156588602) (lf 44535120453641) (lf 44535120453641)) (node (lf 1071984270166999206) (lf 1130500274499485732) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3473755) (lf 111060741341206) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 286739) (lf 3441003) (lf 1044936278955327514) (lf 286739)) (node (lf 1335331) (lf 1008923970718318616) (lf 1335331) (lf 1335331)) (node (lf 58829979607107) (lf 117654858416186) (lf 58829979607107) (lf 58829979607107)) (node (lf 136355080093924) (lf 1130534359494672422) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1155211) (lf 900805696709787676) (lf 11811733552) (lf 1155211)) (node (lf 95119232770189) (lf 900805693421453340) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192777) (lf 1008918473160212556) (lf 62128917192777) (lf 62128917192777)) (node (lf 811091) (lf 1071978764957499486) (lf 811091) (lf 811091))) (node (node (lf 11879587985) (lf 109960491499578) (lf 11879587985) (lf 11879587985)) (node (lf 135252279607446) (lf 125357211287616) (lf 135252279607446) (lf 135252279607446)) (node (lf 12765570287955624935450) (lf 137999716098084) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3252619) (lf 8191048000041778364428) (lf 3252619) (lf 3252619))) (node (node (lf 18143888236557) (lf 7114276875) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161633475) (lf 1035922479140782124) (lf 14161633475) (lf 14161633475)) (node (lf 15504023779) (lf 1130496975025029142) (lf 15504023779) (lf 15504023779)) (node (lf 3178801) (lf 8560226080294565445652) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335443) (lf 3473785) (lf 104464342564896) (lf 1335443)) (node (lf 1315106069256880132) (lf 7517061144) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 44535388921869) (lf 954868680159297600) (lf 44535388921869) (lf 44535388921869)) (node (lf 13355938164155175485482) (lf 1130511270421233712) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 6346382602072256233604) (lf 1105978) (lf 114361557975110) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 963856088204754972) (lf 3154468903) (lf 3154468903)) (node (lf 1008921229322190992) (lf 116555346821204) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8121147495) (lf 84671522357256) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220629) (lf 954868683447631936) (lf 1220629) (lf 1220629)) (node (lf 11584825526706189451290) (lf 117661435084876) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15101304989) (lf 1130500272620437512) (lf 15101304989) (lf 15101304989)) (node (lf 3260685) (lf 8560054939110678544396) (lf 3260685) (lf 3260685))) (node (node (lf 990878240020267148) (lf 9329049706) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125908377182403) (lf 918828889097732140) (lf 125908377182403) (lf 125908377182403)) (node (lf 125909316706469) (lf 1130500273828397082) (lf 125909316706469) (lf 125909316706469)) (node (lf 3506497) (lf 8560009908611962896406) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074084997) (lf 3473791) (lf 11006427172) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 7379472334386467536924) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130306155323533) (lf 1026926275673751616) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856929895) (lf 1130511271360757822) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1187975) (lf 15033491552) (lf 114361960628286) (lf 1187975)) (node (lf 8781505959783715651750) (lf 1035913683316555804) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1744981) (lf 9150593984532266614870) (lf 1744981) (lf 1744981)) (node (lf 140754200477928) (lf 1044936277747367944) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 84023517438318590189256710) (lf 109960491827272) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1581121) (lf 14362034262) (lf 1581121) (lf 1581121)) (node (lf 123160269340878) (lf 1130494775330652172) (lf 123160269340878) (lf 123160269340878)) (node (lf 3293463) (lf 9395814412) (lf 3293463) (lf 3293463))) (node (node (lf 14966595743) (lf 13690830872) (lf 14966595743) (lf 14966595743)) (node (lf 56630151028807) (lf 1026915280154820652) (lf 56630151028807) (lf 56630151028807)) (node (lf 61029808136231) (lf 138001058627616) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178833) (lf 7674701301061115166742) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1122313) (lf 105557411430411) (lf 8560081977201117233194) (lf 1122313)) (node (lf 95669055742090) (lf 1035913683047759900) (lf 95669055742090) (lf 95669055742090)) (node (lf 7449731147) (lf 1117002666804461640) (lf 7449731147) (lf 7449731147)) (node (lf 62129856913489) (lf 138003608223814) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2214731789) (lf 94561892663307) (lf 1044949469739221062) (lf 2214731789)) (node (lf 12416491669) (lf 12885426234) (lf 12416491669) (lf 12416491669)) (node (lf 52232641372183) (lf 1026943867859796064) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986864223) (lf 8781695088973470040072) (lf 7986864223) (lf 7986864223))) (node (node (lf 50029725442067) (lf 116557293158484) (lf 50029725442067) (lf 50029725442067)) (node (lf 869299194036617376) (lf 136354475212896) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 141302345490641) (lf 1130494775867523092) (lf 141302345490641) (lf 141302345490641)) (node (lf 3178789) (lf 720657308937617428) (lf 3178789) (lf 3178789))) (node (node (lf 53330676293657) (lf 112155286781976) (lf 53330676293657) (lf 53330676293657)) (node (lf 57729259970569) (lf 105560230330426) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 137999715713060) (lf 1908841) (lf 1908841)) (node (lf 3293535) (lf 122055857782806) (lf 3293535) (lf 3293535))))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 936833390257684506) (lf 1106053)) (node (lf 3422904355) (lf 125351037190168) (lf 3422904355) (lf 3422904355)) (node (lf 99740291233317385788735498) (lf 7114276922) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136355080077512) (lf 1130507971483648042) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1155085) (lf 85771235835932) (lf 8781587024572645507120) (lf 1155085)) (node (lf 130304007577765) (lf 7896125283639350624284) (lf 130304007577765) (lf 130304007577765)) (node (lf 101553901350691461298487312) (lf 1117004865827717196) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2056439) (lf 5903588682303826657288) (lf 2056439) (lf 2056439))) (node (node (lf 1543675923) (lf 117653516009483) (lf 1543675923) (lf 1543675923)) (node (lf 16711688377) (lf 136352327729216) (lf 16711688377) (lf 16711688377)) (node (lf 6510321755) (lf 138002266234954) (lf 6510321755) (lf 6510321755)) (node (lf 3449251) (lf 720652910891106316) (lf 3449251) (lf 3449251))) (node (node (lf 18143888187405) (lf 136348770959450) (lf 18143888187405) (lf 18143888187405)) (node (lf 46734412161093) (lf 7379562415175108132908) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007331) (lf 1130511268676403222) (lf 15504007331) (lf 15504007331)) (node (lf 3359035) (lf 5903651740395191353366) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1089541) (lf 3219847) (lf 8781587015776552484896) (lf 1089541)) (node (lf 125905692565667) (lf 109961632350236) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388872717) (lf 954868681635692608) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742797) (lf 16845766704) (lf 7315742797) (lf 7315742797))) (node (node (lf 7527046286980775231620) (lf 12886040640) (lf 936859785516154954) (lf 7527046286980775231620)) (node (lf 7449468967) (lf 1008892084881145884) (lf 7449468967) (lf 7449468967)) (node (lf 5839167571) (lf 1035944469642133588) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 90169080578056) (lf 7986798679) (lf 7986798679))) (node (node (lf 10182981044251920580612) (lf 105562445135936) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 4362575917) (lf 126457528238156) (lf 4362575917) (lf 4362575917)) (node (lf 1826911) (lf 137997836664840) (lf 1826911) (lf 1826911)) (node (lf 3211535) (lf 96766418878476) (lf 3211535) (lf 3211535))) (node (node (lf 2214846487) (lf 774704900767711256) (lf 2214846487) (lf 2214846487)) (node (lf 117111478853765) (lf 954857686116761644) (lf 117111478853765) (lf 117111478853765)) (node (lf 130307497435301) (lf 137999044624410) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195205) (lf 91269531746326) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221601413) (lf 94567060045835) (lf 130852890460196) (lf 13221601413)) (node (lf 1035923583015338118) (lf 8486276978811053899804) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8117504253868195217548) (lf 105560633327680) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584210991) (lf 16845881406) (lf 7584210991) (lf 7584210991))) (node (node (lf 1302667) (lf 15435874315) (lf 8781695118660283990078) (lf 1302667)) (node (lf 11215908654132681342992) (lf 105564659515436) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 102762974726246480931749908) (lf 1026943867054456922) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140754200363192) (lf 7674728314962298044424) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 14429708439) (lf 112156226453515) (lf 14429708439) (lf 14429708439)) (node (lf 1441187619047702560) (lf 14362214486) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1008928926440472734) (lf 1130507969470382092) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3244315) (lf 114358605185036) (lf 3244315) (lf 3244315))) (node (node (lf 12819095703) (lf 15033171992) (lf 12819095703) (lf 12819095703)) (node (lf 98531217785703672605851654) (lf 1035922479812231212) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777123) (lf 1130514567882424352) (lf 131407277777123) (lf 131407277777123)) (node (lf 3375445) (lf 7674728322658879438870) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9740205138888510980100) (lf 117656804573208) (lf 1071957877793341482) (lf 9740205138888510980100)) (node (lf 26941055131685) (lf 7379562406379015110684) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448523) (lf 1026930673720262728) (lf 14027448523) (lf 14027448523)) (node (lf 62129722695729) (lf 16845979722) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3288473609) (lf 954857688062918700) (lf 1071984262045827142) (lf 3288473609)) (node (lf 1343636) (lf 737338) (lf 1343636) (lf 1343636)) (node (lf 122060220809366) (lf 9150621013826612281444) (lf 122060220809366) (lf 122060220809366)) (node (lf 210014640652382) (lf 6272568601973985820684) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 50031738707987) (lf 1008923973335646294) (lf 50031738707987) (lf 50031738707987)) (node (lf 1153027619828400288) (lf 136354743648356) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 141302345375905) (lf 1130507970007253012) (lf 141302345375905) (lf 141302345375905)) (node (lf 3162407) (lf 93468420816916) (lf 3162407) (lf 3162407))) (node (node (lf 87046201075363972919787536) (lf 105559156588568) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 128106595131529) (lf 1035937872303685690) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642343) (lf 1130534359360454692) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490145) (lf 6272613645666841002010) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 7674638256163890004000) (lf 1597573)) (node (lf 15235063971) (lf 1026943867054456856) (lf 15235063971) (lf 15235063971)) (node (lf 927853687049044106) (lf 126450951569466) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 61030076801099) (lf 1130517867088445482) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 81000834017446539126980612) (lf 85769423388683) (lf 8560289146082511536176) (lf 81000834017446539126980612)) (node (lf 1062946280693907596) (lf 918820093004709916) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 123709085573321) (lf 9150611993433217990732) (lf 123709085573321) (lf 123709085573321)) (node (lf 2056403) (lf 7453115184498247565320) (lf 2056403) (lf 2056403))) (node (node (lf 5570256915) (lf 7114014727) (lf 5570256915) (lf 5570256915)) (node (lf 33539064422427) (lf 13422510152) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510321749) (lf 1130480481410842632) (lf 6510321749) (lf 6510321749)) (node (lf 3178761) (lf 6272640659568023879692) (lf 3178761) (lf 3178761))) (node (node (lf 88521223397525) (lf 123154631360608) (lf 88521223397525) (lf 88521223397525)) (node (lf 97926090784102505085681668) (lf 8265006130714777223212) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076773038304280644) (lf 16845553686) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522875) (lf 84672461881366) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630585349) (lf 3441021) (lf 8560289137286418513952) (lf 4630585349)) (node (lf 125905692565637) (lf 123155772080156) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912724082885) (lf 1026926274868363328) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584194605) (lf 138001461477438) (lf 7584194605) (lf 7584194605))) (node (node (lf 385035) (lf 13691314252) (lf 14899675230) (lf 385035)) (node (lf 12819243183) (lf 85769423896604) (lf 12819243183) (lf 12819243183)) (node (lf 5839151123) (lf 1008923970718351446) (lf 5839151123) (lf 5839151123)) (node (lf 16577781975) (lf 792708305905909768) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537312389) (lf 105562445267008) (lf 10537312389) (lf 10537312389)) (node (lf 4362592315) (lf 117661971955796) (lf 4362592315) (lf 4362592315)) (node (lf 53332690034719) (lf 1130525561388253192) (lf 53332690034719) (lf 53332690034719)) (node (lf 3326223) (lf 909828289194442764) (lf 3326223) (lf 3326223))) (node (node (lf 4228112411) (lf 1026906483658555416) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182341) (lf 8265105209906579554348) (lf 125908377182341) (lf 125908377182341)) (node (lf 1062975421309026468) (lf 999883787524096026) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3227975) (lf 7674638250666331865110) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1105927) (lf 9060614155) (lf 107763280150566) (lf 1105927)) (node (lf 32438747488291) (lf 864776894657544220) (lf 32438747488291) (lf 32438747488291)) (node (lf 8707854109071898083468) (lf 9150503904843137646664) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449927759) (lf 138001863196740) (lf 7449927759) (lf 7449927759))) (node (node (lf 1433735) (lf 868363) (lf 111063828348996) (lf 1433735)) (node (lf 106114751783085) (lf 117659287601196) (lf 106114751783085) (lf 106114751783085)) (node (lf 120960574963908) (lf 1117015860944044122) (lf 120960574963908) (lf 120960574963908)) (node (lf 1711431637323710524) (lf 9127378952) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 18143619768329) (lf 112159246647372) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115691389089) (lf 15435874394) (lf 106115691389089) (lf 106115691389089)) (node (lf 53332690051105) (lf 1130517865075179532) (lf 53332690051105) (lf 53332690051105)) (node (lf 3375389) (lf 130851279847436) (lf 3375389) (lf 3375389))) (node (node (lf 1318945) (lf 917528) (lf 1318945) (lf 1318945)) (node (lf 44535120453701) (lf 900825483422728250) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407143526567) (lf 1130525562998865952) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359063) (lf 10066903062) (lf 3359063) (lf 3359063)))) (node (node (node (lf 109960357789828) (lf 9329000472) (lf 111062083518506) (lf 109960357789828)) (node (lf 24741897609229) (lf 864776896402423836) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714443) (lf 9150620998433449492552) (lf 16040714443) (lf 16040714443)) (node (lf 13577312605488510795824) (lf 16846028880) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5436219409) (lf 1035922481624170540) (lf 122059750096976) (lf 5436219409)) (node (lf 16577454265) (lf 868410) (lf 16577454265) (lf 16577454265)) (node (lf 1108007568553951382) (lf 126451354255462) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17249018049) (lf 7674521151578461880332) (lf 17249018049) (lf 17249018049))) (node (node (lf 85232590957989897410068490) (lf 117654858416139) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5570601027) (lf 917610) (lf 5570601027) (lf 5570601027)) (node (lf 9445746397716005126304) (lf 1130517865612050452) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3309863) (lf 999900282278887444) (lf 3309863) (lf 3309863))) (node (node (lf 123708011454621) (lf 1116998268757737496) (lf 123708011454621) (lf 123708011454621)) (node (lf 1044949476249731208) (lf 1035940071326974010) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 62129454227529) (lf 1130507971215212582) (lf 62129454227529) (lf 62129454227529)) (node (lf 3391845) (lf 8191075029336124031002) (lf 3391845) (lf 3391845)))))))
set_option maxRecDepth 524288 in
private def p40952 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39242778e409797035408882011c8a15543398e49178e14f45e5527b812a240c3118e42a4f336c4908819f05e549de04d927585ae1e4639588370f21498617d8e2aa493013403c523985f648e41648e8d23b649240d981db03ae074c0e69260a4e749940655271a4ba032a934c8250e95315662b865918a9498604792331c5649a4930526f89de364a936cb130ca22c52935c65113bd49a602a926780da01e291dc2ad1b26373c6d88063023603ec0a6923b24cb1d2c931c8250e7149869278d9324bf34c403182ad01ee373c6d8923b02be046c92ec73b249745fc0a652498592476c91c8055011e48cc0368e8d0dc20d34074834f06ee0c1c913924b04ea492292dc2ad249a34ec928c0cb0ce61e5639e82db0e261e52924d251248e492492c914508fa496c0de8d9d1b3619cc3118c2302ea33a292dcdbb1b7219cc3118b7ea4b3495c6e081c51b0d495e0de81c11b4149469288e2aa4ab001c1eb5251a49e118410d806d0d3a1a5c92880ff01ee49546968e1f22b2178c12b525581ee01b403c8d25249a11dc8ae8d3924a7188c5b05251855a47b403180671b31493e044808b1b59493607f80f71a75492e92282f2a49336bc0de8d90a48f36b40de8d8ea48b023c0d291e2a48720d43a3524180c600f407a815f00e648fe06591e9a3d21c7a91ec4ef02a548ee6c98e4900c611d40654759902e1d6291cc2fb05e1476e37080d10206476a6f6cded1a520f8c6f7523784ba196457e523595d219645735233844209ca918c34f03e148be1a79186a45b13d40ac522b85520194914c0cb0e721c3c3bd8246a44f0684908518785ae461c1235225906a1dda911c6e3053e0a8c04982c5243d4886151921f843a09ca8a6c427088e110c7398e671d0a019c232837b07be486c748847d0aaa15642ad84e92299487641a87baa437119403381c101961cd439c87070e1e1f3c3df84930a720f5290cc8370e6d485e0e682bf06c60d328eec6e123b948561a680e9069e11840f89213819647a43b35211812206128f2d1e5031e023c6b2520f8d2e4836035806d061d482e0e6835f069948260e991cca40f205c3be5205829a01cc3a388350e3d480e41b8740a3e7024c8f95201888610828bac09522e947fe389877ea3fb0cc436f51fb809601e28fcc84b23ef20f440651f58efe032c389873ca3e70b1413751ef812247ba061c0c5018647c610a8246a3df049c0c451ed85ae47ae065878f23d320d439a51e781fe0b5c3c787070e6a032c2328e72a3cb062c0c6818f1b0a35948f1c053015d47862388e7280ff01a403f51df80da0b2410d8256903b19f438cc71910394776069810b23b70ddc1a651d98dc61a7402780510b7d475e35686f922321b1a8eac05122814746372869f23a1474e0848078a3a30ed426f51cf890a11528e6c0910311472e072834ca3930ec48e3c53109bd471611186a2898314d426051c38c121b3a8e0c4d30fba1b2c38dc71b106146fe29181e50ac90296052845ea37b05c40cc51bb904e1c7638e884723531ab437d471790561c5c3d583548acf1b7c2b391a9107546e635e83150da546de35e86ff062e1b4a8dac68b0df546ce8bc8034a363159435484b70fea1f6c26951ad898646b28d7c4c30a6646b60a184e0a3571f648d4c83d0fe5469e35286ca8fb720b43ed47e38fc621243af51a580b2090a3cec7e90ff21e728d1c8490fc51f7e42487dea34300bc0188598898307f405281ac86ff1a7489c42d58dbe20e441f871d0e2e1f8c40388010a16167c2d0868b06fe01242ea8211098107ae16a81eb06b5467e161826ca33b1bf436744c1897213041cf80150f6a20d4382519b8dee19ec42388491031466636391978ac612ce415882d0fe912a625480d5096546562dc86eb09bd464e35484b709a1464600d80310785463e162826ca31b01a48c5c10b00f1462677283e51dbd1b5e37e86d6a30f1ddc41a878ea30b034406a8554a30703540728204a3031f048bfc8170e9945f606d80e1006945ee36f8801105a20fa8bcc21f0d4545de04a8d3f22eb11f421251738d76153a8b8c1090396080a8b7c48101d145b609284cca2d714b422d51698d321a8427c51678dfe1b5a8b2c6b90da9458e08481cb04094586084915f80d201e28aed1450aa5456e0908146841b14b422f4207841a0344103515980d20fe403e51578c961bb28aac6170c221ae436986e10d45454e03483f700f94546087914f86ce0baa8a6c3d50926452e3dd84fd906a1f3a27bc4fd0d3613da8a4c5770aea1bb28a3c56f0ada1bb22a9cd390a0e34fa20ec095071210722a7c55301ca153a8a2c1cf0ae2450e23c8554a28301a408683f500f5107621f8477083944fe36f8355107620f43d4513d848208e401a513b8c961a7c89cc5350dd944de28586df0fc644d64248838a2670b1c13751318d4a1b242d0912f90521ffe41e87fe850b146c32282850dbe1e3440f8840a25b1a7c895c64b225314b437651278a8a144c23786f6a24b146c2058510a247145c2865121824a04ac0d5511f893e129c074511d8d4a1ab42f485ed0bde1934364911b8df2446641391179092211a88ac6a50d621b2a0c1c12b03052a265448331067229ca544ca89066a2fc2889c4c5098e00d2887d10f222318e45bf510f847a2baa886c63f05a61a0221cc63d0a4210e2363c6a50d8d) (ReplayFast.packedGroup 6 0x48f298cc38100294c5e2388e02a62b04049585235a46a0b44974931515c20b3490586e50dc211ec240857f05f62b8c29e8e0aa62b48d416892e926270b343325311824648228f1c0d101ae478a6b4d3111ad235140c68d489ad3065c0c78d68a62335ac6d381931a954c3e034807901aa1992978c4610cc948d691a82cd25e24c360728664a5e348d416692f0a6174bb40d852fb9bae06dc6cd52d1a5a2361c0da8d88a49706cc6e581b5036e36b48f78d8ea46b3a34122869d0d2e17b491a465fa496019439d877d0196197c12752f985a21c1a97bc0cb24321e12383ce8d05b61a7434b87070bda4bdc025804f244647cc91a92cfa5f24b3c6a852f78e0e01a403c80d101a64bc6189834ca45713ec2ac486788e611a4230870fa5b24952383c0bd1d1a4ba417e87070e1e11cc69b470f9d1a4ba417e80bd0e0e03ec3878d2d0116497a387c093058a09cc017820f241248ac0448d248e0f03ec3838093058a09bc1399223004a00bc01992090e1e1c2c044886702be361a387c46108d211bc23a84251cea39e408381db01d11c1e07d806525ee1c3c230846908de11cc70d92f10e0e1c7c97d8d9b02be196c4ee52fba5b2366401c815f00e54bde045886702be363a387c0fb00ca0ab406587350e721c1c387871f0ef6497c6c7815f00e6277400286590491497e03282ad26094576387877b23e102f697480651d1a0ab416d869d0d2e4bdc05e92470bda375423985cf11ae2de438586511b9648dc8f5470b81260b14139820f245503061a782dc817b4bdc17e82ad039a482c1af80d301b2039c1628203031602f43859223015a489c21080c125f603dc9268d2d1a4a457492940c19a7203dc97d40bd817a0304234846f08ea11cc92f8d3725e21c1c39493071cea451473c530788424b64213803901391c2e90582c501ce036403282ad0e16109496e80312412493c06587390e1e1dec9835309842a173c127530780ca47c412685cf1c351c2e90582c500ca0ab43858d391c3a03dc045930581964c0e93191f0a5ab20943bd470b8316482c16280e7039a0bf403282ad2606489c385862325f603dc9268d2522ba2d82385cd8f24764b543855303811a062c0e68065055a4bf406587390e1e1d2c3bd93031b1e48ec385819f26014c0e03282ad23e14c066c78d711a5a4bfe0ae814ca5fb03dc0788d1ea5f7493c03280cb0e721c3c3bd91f11b1e48ec3858e1ca5f30a0c13d8de4a5ef01a497b81cd06be042410180792552006c8e652f780d2019415692f700f203440698101021a0d349118d4b1bb20d3c8f9808724a209ec6e552f78dca006c025804f009a48249118d4b035a371c6b58da703260a0c51852f58ed64bce4128722a5e3019415687350eee032c32f9290a59b01949665287810a02240458dab1bf2074c94352ef8c463812976c10100f14bae2398e02a5d30b6c70452e780c6032c9328152a5b7045408d92daa5cb13a427785591c154b8e07f80caa5c321243cb52df8b8e173c73852dd81ee03c492692011a3d4b6e9048daaa5b302542108d5b088639aa96bc5c519fd491e07d80f71a4d314e629865318a91c2e04692471b5a032c39b87390e161c3c3aa874b02f6054c28384e90ab2388a96ad1f301d603ec07f80f701e2372c70f8d2d1aa207341af8069009601ec04780b30942082a969c65305b14b460db81bd1b4d368e34e86970bca368c33885c719fd4b3e13b8d4ca59b00ec03952cb8d2e482c18752c99c0a173c73447918f22027a963c8370e5547ae8f582d8a26b36ac411c5cf1b6d1a5634a86df226a208a962c6fb108f1b7c89a8846a587445c3fe515da2ba349a960c107257f015405752bd84ca4aee3bc88370f09498e931877aa57307fc1bb52b7836a063c95ac0cb013a4ace39a88350e514ac6047804b015d4abe3288c1ea55b339c610817115a14aae035807b25531b94025804d035d4a9e01c871300ee092438f80130e0e1eec1eb520188ee480292ac46f08e639a238ac7c501961c5439f47138eee1dfc38387130e3e1f0c92a52a58e1e4a8e39c80caa5434934156924f1b5a386c70f8d2d08e619cc6738c2102ea4a7e06587350e721c1c387871f0f7e495692a8076a53b032c1eb8739253720943df529980ca019c701529781160ab494b84690ce633fc6738c2104ba0b643c787070e6a1ddc065929102ea36aa94bce071cd64a44239877f0e261f0c1eb83d9070213a473a847d0ab14a561078272a5270bf47245291842a0922947ce31251b173c1c083daa403023c900528b870213bc1ed52898b9e0f5a943d1cd058a4a160178272a507019412391f1041e3844940c2c504e549fe9138dcca4fb11cc71852398c460e042838416945b28b432c8a2e85b748e491191f305f60b6c70a52618e96053292fc46908ea387c8a28e22a477045408d92091b590b6e74682fb059201b4370808b24c20b6c1bb834d060e03440d981db03a6364c6e7923b24be056c03c804d1ae949ee08d927085b74984746923905f6488c16481cd069a0c1c16d8d54a4f32dfc12e8b00a4b701cc001814ca2b3013c8ac525181fe11a492847958f2a032a16dcd9300da49e40de811b05b535b692d84691a752f2e03c804d009e35b216dc06301e209ec1a782b3011649ec5e580e908c2032c39a87390e0e1c3c3c7874b05b6054c3398e4508f2)) (q (ReplayFast.packedGroup 6 0x18472c8ddf1c4603d40af808b05624ee406587350e7220d441287290ece1d2c9cb814d069e0d4408a8003022e38e40c38d8305c6062c99582750136358a9dcc1d501ca038c73784730cca3a429dbc6231cf14ed63328e0ea76711d433291e0a7630ae471353af8c464e826f6c0e501ae01840378df1084a37bc1bc838909de37b41ea53ad87c60f5a9d5c5c304ad4ea62b08498a74f0d3c175529581ca038c2ed8668a4b703d49238dcca40b038c06b91f1048e4a546e5474f80c21d3c3f8877f048e003c00292048e9f0184393874f24b54e9623a91e0a4c7498c12653a38dea389a9d0c6651bc14e5e0d980d700c2057c0a681f1022a4e5a9cfc0d101c60baa3f2d1ef03a6365407187e4a73b0d3c13a82e2a7374e1c6a3539988e236629cbc18b030d4e5623680caa46306cc06880e30dc60a846e3923105c5486600a80cb24321c229c9c12105e54e4639e82630f131fc43c4538f9bce384490fc093243d4e369c68dc4a6f308749bc538d864a389a9c5c4251c654e263d287c4a70f023c146826ea70b11849758e0f27070b0433252b3a566032a9c0c0cb093213f439a537f8076018407a818d00ea1d063a08132a6fb38441928e2ca6f7024c909537981260a2c138535b82ba4d6a9bbd2f503e14dd61928178a6e3018407693709aeb05746ba537381ea03b46e68dc7257e352a9b8c09b00ea4dbe979872ca6db046c0a6536b864a098a9aac10f26a94da60e99367857e0d329aad1ef0d2e485c9aa8310a6cb022c1314ddd9bba032a349c6a50d25061604886e5057a0b8c0688105030a473409181b0a6c70cc419f8354a6c31b8c15182a126bf0aec1394799907a1e62934c06101ea06dc0f8814d24d21daa9aec091030a1b948e681230362025c8f78d451ace4d6e0b08d88a6b301a402691d2a6af043c17547338f4a1cca398c7890fe21cc29aac2bd05d54c2e082829505c54afe0478105052a4afa95ed2171b5d1eae9a987aaa49308a417b521384420b0c13947118f1200543f887108fcb47bc3f251e99b421bd46d246c98d921b7c414883d107547061f391b5819647a403a51278036012c0d88186a247484c0fa4ddd902e1cea6cfcd9f1bba057c69e482b81a2037492447e581ca07546d086f50fb319946d2471b8d4a12e428c91c08d971c6c3ee44b389661592349c6ad0d91151e4258353907a1f9205ec35315fe448c5898331067e151c0a481df0d2e02f4689830d06ae1ea43d5883d105a1e64415832b0d1a1b2c3ec40bd91c20d4c8da81c90312045400d922715fe448c5898331067e151c0a481df16c2237c46e8697242e0d3406982a505920b3418783570f521ec441e87b30f321f94429832b00f21a4c34691270df607142a180bd25ce354c0768d2ea36b2bfc8918b13067e0d4c6d99217039a0d346d782a5058a0b246d592bd05a62dfa891c3532616448c6d9835f1b61448e985835303be2d8447081c9030a07fc5b5853d0a2e159429e87f30fee20f43fc87e510a246d4891530b8a8e052457f8697067a4c2c1865353905a20aa2a3c54723f9368e39e80ca8a8f0d4c57f8b6126164d4490b920b05fa0bec6c882cd1a160c546c68e8d1702368c35685ef0a8d4d466d991ef1b294c2e19f831316251e5e90b922286a72bfc3708353067a0cfc589831306e50d4e47086e506a61e5c6d391ef2622074c90481851b1235ac00d81b111ba2774976815d1a4d1e5e3cb89dca46704bc17947978f2e0d4c46e88e10dca47f4919812f02c20bf46c38d2303a648240c2801b261548ce17e8d872622359a8fecd931b0347bc6d848db8fc21fe4428479786a627740ad87968fb30c545c047979b7a4c446c0466d907a1f621a9cdb31ba247bc6ca835311ba27740af815b1a6635dc085924886a737446d991ef1b2a1b841ba8e2d16260d4c13a93351c2e09ec3cb8d5686a738b41a980fb1b6647bc6ca81b70dc62ba4336829f0f2f4cac6bb815b13b919b66d991ef15fe238434b8259065a19b472e82c724660c42336c79f0f66214c3f58797109220e45b0866d08ea11bc37d868b0a2519b61568ae91a262bfc5b088df11b6032c8f587350cda20d48fe87290a3a146c5228b39014202b46ab534f884a394a9a6c2731c2d4d2e3398c22a6932e4419f8ba2a57b01946d6924f042a4af48f853479b8a4d1637a8dc0a6870d746d8534183fe0dd299fc2690f0e20943bd933da5224cee2e18660a6731ad42a086faa66f4b647295335812209c4137802f01c64732999c1c9244d4cc62f99130a65f49141bb51ef83a247ba995c09126554cb604880390076355c6bb932b8246068c0c35245820649126a2c15f02ba35ac9138d448e3b0b34383c47b0cc9151e168833d0d921c1c41385470e391d063a088370e4122964528e8d15d219445755329a6220bca991cdad0c4636e28eec0d10212477298fc04f261d154e2a98d24a46b12342058e74914b47cc9918697059a48d498f830f23de493c98d834d069e2b5457088a50cca118423f847b09024c9c8f680ff1d0239d42838dbaa64f05d42a38dc0a63f0b3491a8307264a4c7a5e4cbc90a862f02992c4810cc94c7e57086970d3e13fc98f8adea64748d434b869f03ae076c27f8e4915c2150c56f532182364b9a98fc5431c914c7623d80e8a6370a9c1548df8a47b12042aa523b80c6388c70d923b038a) (q (ReplayFast.packedGroup 6 0x1bbe06b80e5070a075c0e584750366018404480cb0e6e20dc3aa87850f8e064421283790e7220943df86ef1b9237646ea83e725111bbe1c281cb01ae03940eb84750366018404480cb0e6e20dc3aa87850f8e064421084270e6a20d43e786f51caa39442b083e709250646044847503661df437a8dff0ed2344c72985070c46305c1328415082e0c7c19386ef03211df63be8dd09a17188c60b47d9870a072c0eb93a10fca038c07a80f701da03e46d38dd11bbe37846e68d4b1bb24e1c9008dcb0efb375c19286230a0e305a1c2d3a10efa1f940d980e300c2361c6c68da101124b6c9cc83851b1e4f246d282b7262e0e1c07b80ed273636421c3d1f504910e163be80e501c61f643be8d8d055e4e846d0939925b61f946c380891a1606cc0718061276a366c2838623182e1bbc37a831f064e36549658d8901ea032c39b88370eaa1e143e38265082a105c0c8c64500220e141c38695032205ea9dad2db0fca361c04481b301ca035c0308421084a36642138031003e0de41c485cf1b2e00fc1f183d70f761ef43df8835106e20943da87090e720e7c00a80cb099e046407a80ed1ace36246a381a5028d4e860ec81db272f1a5c18853178b9e366296dc0e301ae083c10a82731b1d367e2398dd498a7188c70b4793856e018407b80cb0e6a1ce441a88250f1e1dec16e82490c9e170c629477d8f2605243f280e31b3e1df46d992cb1b4d37a60e781db1ba11df66cf8e571bd21e4c0a480e501c64b2c3be82b727411df60308149036601bc3be5207a40e47c26cfc1490d2e0cf4188477d9b3e1df49b65287842a0c94902c27504c51df63a688170efa481292dcdc1039e369a6f4c0e301ca4ed43c98dc9039e382c0718149259635ae37a8dfe8f27496c6b587931bd2076c705931725b64a1c3f28dab02be03d40d980e501c601849b692690e9a063c40b8d4f0e764e1c0658df905664ed292dc7931ad637a407280e30cca4ba26f4c7e503664ef46f48daf1b620d7492d4de983664ef40af80f500c2022408d936d24d21d1c3a6818b031e20d440b925b0e3e1cec3be93c1272e0d746f453c180c24f026f4cd55257e37a23c9ce570f2606cc0af80f5056a1d3a3c9c1df02921f940ee8d6b02be03d40d980e300c236ac6ff811b26da4f0c934874b1a9e062c0c688251ade1e848f187931bf20ac49e5c325068d4f2607280e30cc91e4e13a8061270e0a3c6fd8de3055600f416b807325e61e4a9e1c7e51b5602246b5815f01ea06cc07180d700c2063c0f8934d0eda0c9440b8df90e5e09bc13a803901354d3608d80890eae05e23b4c0e301ae083c10a934c8eaf1d5c3aa8825106e1d2c3b4814f277f07cc9c2c4e90ab6153a6b5c34f02be03d43f281b300c235ac92d8dab01124db43a3874d106a205c38f873b270a032c9df8de3278300f403953bf81ea034406b806100e600dc01c8d4f257e02bc6fd828f26354ece01c93b2a70b4c5c70581db1bfe0d449c28dfaa4b71f940d980d101c64ef492d82eb1b5d496e0d993bd24b6057c07a806126da1d1c41a871f273e354c01c8072a77b057c07a82a90e9d4ee62e18668a767063c04d53af9c4e4de46fb539783660394071938f042a0abc065824f24fa170c9adc6691c7935ae6b586e503be1f940d6925b80c2057c0d9925b26da1d1c41a871f0e9a205c3be815f01ea06cc07280e300c21d3c03982a9055e0adc002803d271e092c9c385c30cd2389a92dc15f01ea1f940d980e30e9e0aa41578daf270e36b26b5c6e503be1f940d6818b02be03d40a481b301ca035c0308dab0112046c9b687470e9620d4412871f0eae05ec6b58e05084248042238e031c0e38041f3803f00e935ae34b85071c16076c18847e58d2e47bc0e983110fca07240ea91ef01ca038c9bd93b924624ecc6b552318dca1a5c370869f0116021c0468dcb1aa2387470d920109de13fc2bf8e1f0ac225e26b5d37b0fca07240e981b300c235ac70b8dcb01ea057c92d80cb0e7248c4412800324c1496e9bd80e501c60ae43328e26a4631f940e4937b1b96057c07a81d31c2e4ee40d980d101c6035c03087350e7220d441287290ece1d2c0a69397022a0d3c1a881871c22062c17193c304ea026a6b5c7e50392074c8f781b301ae018492d923126b6057c6e78dd1277e35ac15880390246032c0c38735031620d4394809b04fe0bbc6e35231a4b61f940e981b300c248c4001932d029a0ac49395231a4b64ee43f281d30366039407180dd01ae01849188187005e00c408a8425029a1d3440b873b0f82032c15882571ca6170c9458e50a4b703b49d75231839201bc918925b03a648c49e3818b27721f940e481b300c2032c39a8739278620d441293bd0ece1d2c13d8151278237329e3c2b1054e38b2918c18b2772074c0d980e501c6018491893af2786032c15882b30cca39729e2c56109de30329e1c7e5039206cc03087350e7220d441287670e9605340a88117277e4f062a081f2a77f352c9958d6aa75f059c05e81c901ca038c07a80f91bb2352c90093af1bad48c60c5937b02ce02f40e481d30366018437286e1012e03b40d893bd04ea096c13f80cb0e6a20d43b3818524620bbc1b953bd81da4ee43f281d30366018404d872d0e56209441b874b0e6e054406584ef27770ac472853b9a6f61f940e481d503a606cc06880e301ae) (ReplayFast.packedGroup 6 0x13bc6cd53d583224dec3f293d3817a4c8c6e253d19aba359428393cf8c46105a9e6c19126f64f0e6e587e51b5a06cc03086f51c4607649cd8d8ea7630ac49d847b5a76a4f243f2819126f6493c0d980e501c6037406b8061080e1084212843f2402109c3da8e271c320ae441180ca8f6b0de400f803100664ed49e487e503224dec92781b301c6037403082b101961ed441186f51ccd208e39c88250f7e0de4019806107c64eac1eb47b58fca06449bd924f276a06cc03082b101961ce441287bf01c603743da81cf2756208a3dac7e503224dec92793b50366018415880cb0e6a20d43da87290dca06b49e18dd31a9600fc1f1839f013a133c0a38d68a7870ac49da87e503224dec9278061278607646e08e65279a358a9e1c2b1276a1f940c8937b249e01849e18d971a8e361c9e6c03f256d4f0e3f2819126f6493c9da81b300c20ac40658739104a1d2c39a88350e3e057c9b68db5007e0f8c03a53b5a79211cc746534d82be4d329d0c4251c394e062b09380a69f37a472c81cd1bbd4a5617d8e489c770bec6c9479583221f940d980e501c601843ca8daf269e38b40e681d703b60b6c6e68d911c7219a494a815f0236170c71d8e3107d211c4277814f23020f629a7c79501ca038c9a7927d0cca38f2530c18f14c14d3e3ca934f1c614e2e19d8694a6b70ac41928011002605fc2078268a69f1f940c8937b249e1e5470882b1036601840658739104a1efc07280d7269e38ec1f4935b07ae0de41c0938aa6b7039407185c30b8a4d6a9a7c739104a1d2c3f287951b5e06440d98061252a38f49a78dcd0dea38e40ec939b1b214d3e0e7929f8dea38e23cac0e501c619943ca527b87d24786030929e8f2b06449bd82db25a61e543f2924f0366039406b806124f64d3c6e28de1271a072c0e78da51d22046c8f080cb0e6e1ce441b88250eaa1efc0bf85071cf610947398379071213bc1ea83e31ccd4d3e03087e503221e5416d937b25a649ec92781b327424ed4311847501961ce441287bf08ea039406b80610dea196441181cf1bae10946ea837907120f5c1f18dd29047039406b80611cf2109473783790712208a23acd9f08ea4d3a9d0c0bd27424ed66e593b3839e4eb637a8e22a7430c9457f534f88e6073c737527ba6f6493c6f48dd11b6639640e58d95023649b60d983851ca2296e27792e68f4306449bd8e170fca493c07280d700c200f4109801504ca0de4311934e8f2b06449bd80e501c6199416d92d30f2a0d4472e8e3f03221f946d9937b249e06cc03083011ca23654239815f24f51e560c880e501c6199416d86e103be0dd43ca8a5b26f64b4c9d0926d03224dec3f2938d1b8a06cc0308e4d06020d1c6d287a102be046c4129260a4db1f940c8937b249e06cc030926ca7431f940c8937b249e06cc0308e5d24db19548f64a5b81ca038c33282d314b649b472e4a5b85a62bbc16980e501c619943f2819126f649b49c647958dc2077c0c880e501c6199416d837526f61f943ca8a5b18862fc462b825d1c4e36b470b86f502ee05c471181d91b1e4cde0af926894b74dec1a892791c2d1e560c8937b01ca038c33282db25a61b840ef83750fca06cc03086e50dc61e541a893371b66025c0c781ad053e296a3cad24f0f2a2fc462b865b271a397299bc0e506a239749d0846908de11cc99b53a18fca06449bd924f036601848f5539b82be4db292ad2551ce611ac73d53999cb207646ca53178e6a032a983d2011ca54b6e1a8832517094b4e9e382ab1c2d064607280e30cca06426b5d24f1b5a1f6610a83868f270c94608438588e239420c8c38503ae06443b7c76f056e0ae46ff476f9c1e0ad472e41918fb20e140e581d727421f940d980e301ae01840c88e0f1b8a378472e8e9123c202240658735106a1dbc3c98e2704e609bc107821d04ea37dc01e822a8f271f946e28089036601848f080cb0e6e20dc3c2875501ca034406b8325042a098c13a91e502f205f400880030a0e39ec21084251ce6109c1c492b71cce35941f1920124363a120c8c7d9070a075c9d087e50322382c72c8dc10f26388c1928d6b08e639ba6b5c7931c4608543f28dc1011206cc07280d700c2032c39b8739106e20943c287bf04d2188c73c84251cde0de41c485cf10474eb473247938fca370404481b301ca038c06b806104e600cc10784251cf211bc1c385cf1cdd06463ec838503ae208c0c887931ad64b4c0eb86f50ed14b4e23a81b300c202240658735106a1e3c0eb83870dea038c06b8e171c5a09bc13a92d28f270e140eb87e50dea36ca0c8c6e1070a075c0e5882306ea11d43f281b3011606446d58db31b4e36bc10a83510f25208e23a87d90fca06cc07280d700c24b6c05e8dab1046493c99180cb084a1ce489a8db706f20e244128db50f7e4eb2411c7e50366038c06b806104e64e1c1078d49010e208c1c352db870a072c0eb92db0dea374296dc4750fb206cc03080890196064439a88350e520e140eb86f50112038c06b8e1704de4e1c13a93b31aad1bbe37a8e16832311d43ec81b300c202240658739104a1dec3df8737106e1f1c3c287550e6a20d439483850396075c07280d703221084212842706f21bbc1c4848524024b6c9cc93171ab6063c9835399811238046a7803f031e027298bc06126114b6e0308dc91baa374c944c5cf2759)))) (q (q (ReplayFast.packedGroup 6 0x38526f4c6f5276d37966f08e5d23ca0c9413a817f001e098a3dad3f51c2d07760b681dd039a073c3da4d978dea39e26b3c51d064a188c283850926b6099c13484131a361bc419d93d88eaf36842838d9a8e1f39cc23ac6f51cdd07760ee847503b2076c0b687e503224dec92781b300c237546cc870f0236057c3ab4795a7764dec70d470f9b32386c728811b26e911d63ca93c90e1e11d46f0470f82da03940c78e7308d21c3a411d3b124091e560ee81db03b2062c0b687950fca06449bd924f036637546cc8e1b1ca2063c1588d5b257e49046f741dd904606443f281dd05f605b4720482382da075c3dad3c91cde394437a8e7282db1f940c8937b249e06cc03093c9276a05b46e28dad1bca0acc06543478c46394a0b6cd6702da0d1c60b93c91d1a1e863288c18868f359c0b691e3068e06cc03087a10f6a076c6f4934d1b291ed66b391e3276a4f243f2819126f6493c0d980611d1a1ed406582b323d2046c6c747b59ace208a3d0cd6723c64ed49e4816f0f42076c8f487b49acf478c1a393c903224dec34b869f03be07340e7934f1c2e39746f68d9509fe13bc72986230a0e330a0b6c16d23c60d1c9da93c90fca06449bd924f036601846cb8e3b019648e434b869f09fe359c7464e3ba3c60d1c3f2819126f6493c0d98737106e1d540bd811b1c7636526cbc16d23c60d1c9da93c90fca06449bd924f036601840bb8d97019647a491cc1db240b385c1598e5ca3d306449bd81b301ca035c0308e8d0566372c6c78e2309de141c9f48e1d0e9a109440b837907121f041ea83e31c31365e1a381b30e6a1ce441a88250ece1d2c411853703b637a49cc815f277e4fa2411c739104a1d2c8f181910fca06cc03081dd05f6373c9cd91e3276a064407280e301ba035c6d085071b36109441183891b2d478e1a393b527921f940c8937b249e06cc030814903ae4e6470b8e5d0566032c39b88370f8e37b491c8e529bdb1f940c8937b249e4ed40d98061068e4f2472e8e170566032c07280e301ba035c6c5c42510460e24727416d868e4f243f2819126f6493c0b8816d1b16077c0e581cd269e365470b8e5d056649b26c5c7a103b64f243d08e8d03ae06449bd86970d3e13fc3da8d678566363c71184ef0cba330a3dac7a103ae064417d93b50fca4dec92781b300c2032c39c88250e96373c6c993e909de39223d0c18b068e4ed49e487950fca06449bd924f0366018470b8e5d1ba20acc0c6818f019635dc6ab8737257e478c41b8deb04ea1c243c287a0868f4ed49e487e503224dec92781b300c20cf49d880cb0e6e20dc3aa87851bca0d1c0e581cf1ab21ed46f6817927ea003c08c811b04c6359c13a93f3248a362c13f8d469bdb06449bd87e5271a0c949d94d59a49e35640bf811b23d135669c6832527591ed60c587e503224dec92793b5036601849e493b1019637941a381cf03961ed439c88250f7e1cdc41b87850eaa1e540b893f51ab248149ed93cd27c209d41318ded0426362a9f0c0e501a2035c37286e3015e02d400f8057084a11529edd2bf279b4f6c37a8d64a40b025c0c993db0dea36126acc0dd01c603440d981910fca4dec9278795276a4f249d88061019637941a381cb039e4fd49ef87b50e7220943df8737106e1e1419e80e501ae1b9437193f327c24f9490293e71bda09d48f18d59279a116a6f6c7e503224dec927826304ce084c6fb8df50c4637b29f0c19127920cf43f2937b249e4ed40d980612762032c6f2834703964fcc371809705424f829fad3ad1c4d4fce34b93c385de0c326f2d3b5279206443f280e501c6037406b93d5084a208c1c48db4868f1f940c8937b249e4ed40d9806127924ec40658739104a1d2c1a393c31c4d0d1e1a387e503224dec92793b5036601849e493b101961cdc41b87850eaa1e5406880e3064a05e4007826304ea0b9a6bcc42708410d1e3f2819126f6493c9da81b300c24f249d880cb0e6e20dc3c287550f2a034407180dd01ae062c1a38de51ad24fc419293df02fe003c08c82631af209d402b80aea7e3372c0c68d709bcb0d1c3f2819126f6493c9da81b300c24f249d880cb0e6e20dc3c287551bca0c940bf800f04c609d49f04de583161ed43f2819126f6493c9da81b300c24f249d880cb0e6a20d43e7871f0f2a034406b8e1f1b960f9c0c78d51257e014c0588de5084e00f424981e500e94fbe1f3815d00e94fb62138492868f06449bd87e5249e4f249d893b50366018406581710f2a1cec40b87a3068d4fae0ae814ea40b363c6a38d8b23c6084c90253e980c2057c0a753e781ca034406b8421016235742838d62a7cb06449bd93c927624ed43ca87e5249e06cc06880e301ba016c0298d5127be35629e6c38908490d1e0c8937b276206cc06880e3068d1ed63f2819126f6493c9da81b300c24f249d880cb0e7220943a587b51c4e4ecc9e653a787c601da3dad3c90f6a4f5419287e503224dec92793b5036601849d880cb0e76205c3d1879501a2038c9bd93b1068f4e9c1a353e381a2038c17353e18fca06449bd924f276a06cc03093c92762032c39d88170f461e5406880e305c60d3c1a353df80c2032c39d88170f461ce441287bf0e6e20dc3c283e306f60f5c2e18257041e4e76131939d068d4f7600e8256a7b736846c18d630236064c0bc53d98432085c3228694a7af) (q (ReplayFast.packedGroup 6 0x39c0308e1d1c66381407b87d8981b09e434a47d9842a19842e18545070d0df605a82cd054a039c06c850706fa39447298e550842109421383791ba50df605a82cb05820a9407380d90a0e0704044837d181a1084212842706f20e2499d87d8a76f0f8c0c8c19101954dd63e784948fb3070404487d91c6a39ac73080f708e24dce1f191e08fb30704044806101f2119c6e987d91c0530360308e751c0a03e423382150e1b4cec1c340b58e0e199412f80b50e1a141c0e080890dca1a5c370869f08c211fc7348e5326ea39d427f875701f2046c277853d25ce3034153857f24db485c719470d8a0e0704332808902ce1b9406d846108fe394c73a8e1d01f2484c702870b1c664e1c90b8d5d1bae06b40c78a32816b1c1c05a4385812609cc0129372816b4ecc1be82b124da141c0e0825f011201843ab8e75023603e423380cb0e6a1cdc39c8835106e20943e787550f0a1efc0bc86651cea119c07c80db01c2035473483e70e1a02d4131437d8a0e0704044838506fa025423f8027084949b6383926ca757357414f93a184f64b6a9b9c6e3012609bc13980e9043a4dca936c06b04be0df415893b30cca02242838e7501f20704030846701961ce441287bf0e6e20dc3c287550e6a20d43e7806b02da036c06a8e6907ce1c3413180b502f204540088d0b87aa1f9627481588e1b01841078013042a0f5c9d58e04816b062c37286e304ea1c3405780b500ae1152386ce7508ce357404c853d09250df628381c101120e149a68e1b0fca0df21c2ce7508ce0d1c734425f82ea05c40bb825f070a342c166870d1cb1342e6d0816d0e1a39641a6834f266e377c9058e48870b05c40ba808900c249b4685848527420a9416082cd058e351c70b83851c5a03b401c827b276b4acc04d5305804e03a2685d26d01121b943719305012a11fc2108425084e0de41c4845f012e4e8415282cd1a8e342c72853a1a7664c1298cc27711494c16936850704be05dc0b8816d0eae394c166834d069e4cdc6eb920b1c8549b6283832524da0094010802701be038413993a084bf05dc0ba825f0e1a4a4c72c51db9d02022423191db1c460abc98251db9d02118c203808902ce1b94371870b1c724e1c90b8d6308b606b42178a388e1b02241928e230126484c163934d04e6382c73c820f043a0ad46fa803d0e1a1c1c740470d80c203e423180cb0e6e20dc38493191cdd097e035926d04be394416693b484bf01ac936850702ee05c40ba808900c211c48ed93b7090a11ec38e8d471ca603b401c8095084210942138379013a1cb43958825106e1c3439b801504be032a9dbc50700d649b437286e326ea025423f8421084a109c1bc838908be025c9da82a5059a374c6a353b58a0e4dd49d9c47f0cc9476e8ed847b23c64c4c70b51db80d605b437286e326ea025423f8421269a109470b8389059a0bf422f80e9020a476a9bace5305fa390a936c507064a49b470d934d1cd14dce08382a2a69b024c1638273006611fc21253078b860e1a936c3250a0e05c40ba808902da0184238837d0fca1214088847b23c638743888095084203b401c80e9084e027415292b28fcb11c4283808902da1b943718347012a11fc2108425084e00cc1bc838908be1f940818dd301d20b1c70f434780c2387473a809324260b1c07c834686fb11c4283808900c20df4242847b23c638746e58711012a108407a8039084e4adc90dc2a50cc9478e23d8e5d858e19921bec4710a0e02240b686e50dc60df404a847f08421094213803306f20e2422f80970fca374c38882c704e5374e0448d0b81f20f9c90d47e5854a0aac0748273020a38421bec0611bae387473a80f50126484c163834784e60f9c702821d056a37c40eec0cb007a064639c92f300ed05b607180e50fca05b407680f9032235246dd92010cca4f520c8c16d01f203b407280e306fa07340e781dd25b2374c3328191068e396473c8e91064a342a1a3c1911ba605b407680f901ca077496c837d039a397460b91e30dea0d1a8f1c0e301ca3a1e3328e8c9cbb06441be81cd23c5064607180e5032219941be81cf039a4dec3da4dd382da03b407c80e503ba4b641be81cf039a038c72886651ce6365c1be81cf0a0e3a1a0eec37d039e07340e5816d01f203b40c8937b0d2e1a7c27f93c903ba1ed472e8325182e302c91c86231ba607e291cce9109de369272ec69f0d2e13fc72c8d951cba39546ab84ef24020d1c66141dda7920df40e781cd02da03e407680f71a8e374c0fc850703ba38e26e9c77d0dea371e6b192011d011df66b292011d0907e66cb8e7a83bb06449bd816d01da03e41be81cf0e2207346a3832503961df408d93c901761f9492780e30702141c7488d630c4607746fa92bf03f24c2a6a3ce591caa355c28393068efb1d5c6a392011b391c467118d511c3e141c9008e1c86fb05b407a819106fa0bec6e7437d82da03d40768d4b01f237649008dd703224dec6e593c91bc2188c6e88711064a0df460b8dd308121134600471182da03d40768d4b01f237649008dd703224dec6e593c91bc2188c07b80bb0fca493c37286971ba21df41928ddf03b2362408d81dd26e6371c9e181aa83bb018401e82130e2209a20b6c7e502da07746db5205864a05fa8f4ce731baa4954234818f25b1478e1928e569c770bec70a4deda6f6) (ReplayFast.packedGroup 6 0x1f3c3df93f305b638b47288c0f1caa4f846a353cd84f64f329f9c0b5274a02240e0849704be12949828e8d056601840658739104a1efc39a88350f9e05b415e8dd327f24fca9dfc09500c20f9c9fb864f277d4fde1f3809500c24fea9f9ce5505f639129dfc499092a14e421383d506f2108a982c1c101124c1415e93f7260a0af49f95305a77e0ac498293f38dea4fca9fdd3bb07b20de429c93eda7da108a9f9d3a5056201840658739104a1efc39a88350f9e1ca47398e3d181e02543be8e8527c309ec23b93cd9af24f92982c6f502da374c9d2806101961ce441287bf0e6a20d43e78e73181e3a12944c0d505d5129612f80b5094a4c1494480f701da03e46a382bf27e54a2605a825f092e12949828e8d012a039c212838906f20a949d281c1011201840658739104a1efc94482bf27f64f342e792e8a51302d474680611ca237fc9448e4ea60b0254073842507120de415293a503820224030930501964efe07680f90dea1df2982c6f50e7220943df93a500c239cc73383e30a860f52252c25f02da4c1425280f501ee03b407c8d4727e64dce6e992171bb1129624b80b51d1a0acc12f93a50382022403080cb0e6a1ce441a88250f9e4f849fd877b0f7e0acc04a816d0a7a303c9b9841d08ee1084212802706f203a49df84a50cb2194c67953fb9d1a380c92f8e30a7c302d49d280890382125c9828e8d056601840658739104a1dec3df8735106a1f3c12f816d1ba64f849fcc16d181e4fa672893e7869a0d7472053e1a6e639aa9dbc16d255b37fc956834c9ba702546e95373856601849848e06a60b02d412f84970382022419286f526094cfe1c4810508bd4c1698280ed01f21df2982ce0f042a0ac404a93a500c2032c39a87370e7220d441b88250e3e1f3c3c287bf04c64c1471e93a704f60e246b2844708454c167398095274a05b46078e851ba711dc08993050849303e03083e7012a150c29e83d509260de42138422892f097c05a93a5038202240b686970d3e4cfc746849726f6386c70b82c9069a0b6c3888307069e485c6c784ff1b96046c277933725ce05c432e8c0e892f02d499f8e8d04be02549d281c10112374c24b80e7054a0b1415d84251ca237fc71683890b9e03dc9b98e4e892f374c05a8e8d04be05b438884970ede0ab415b834d1bf64ab61ae8dfc892f025413980330846109c212847704de09d434b869d0bda4e940e0808900c2032c39a88350e521f3c9f293e1015a14f495292ad092e381c2e78e6aa54b194432992af02e22b3a6e9d33f04be02d49d281c1011201847138df91c2e0adc6e98711254a4f9a6e9c0b51c4e37e415b8e1b04be02540738421084a109c1bc83891ba64eda9f3c74b2476363c17e8e14a67f097c99f80e7054a4f9c15d93e927ef03dc07c93f3a786480471a53e9816a097c04a842507124e940e0808900c2032c39a88350e3e1bd49d3c0611ce6399c01f93a6a7cf02d49d1533f84be02d4388933f26f64e8a388c09502da03ac07b80ed01f21c44139802501d211dc71a93871abd4cfe05a833d0ede097c9d281c1011201840658735106a1ca437a933ea7cb00e404f53e19abe353c6ad83e727b7173c8f0533f812a02240b68e2704de09cc13a8033043a108c6fb8427229a00f404f8d6484bf141c05a93a50382022473d825f267e38749ed8e5305920afc93693e4a7b7141c05a8172a67f097c05a850727c149b607a80f724da375a12fc0b50a0e39ec12f8e1d05664e940e0808900c24cfc06580f501ee375c719921727b54cfe05a85071cf6097c70e82b30382018439c88250e961dec0b98e530322381499f82da84bf02d42838e7b274a0704044825f01ee03b471993871ab94f96702925f1c654f8673d82c527b71bd4729533f860e485c3ab939b1bad097e0308093242609cc702820f056e4b241c3419180c247c20b9c6f51cf502d6044806104be02d40b9809508fe4d342128e6f1c460e24732803f07c6064474092011ac603b49d982a505820b2c71c8e0b04f60854131807725e61e1a0c8c08900c203e42328665054a0b3472c81bf032105ce05a825f0112018473c817308f64f6c15282c105960b341638e391c16396471180f7042a06fc9f0840d267d4f8623d870d80c21c329edc70702e54f6607b846b24f505ce05a8e790112018474080f908c605cc07382a505960b341638e0b1cb2388c10a81bf0e1905ce0b986648e0b118c03083810e094eee030870587ce0f5a0b9c0b51cf23a0406d8e6f07020f9c9ec8e5902e6388c3829293a526495a8edd1f10fb21c4a382c3e7016a39e41c0846300c21c149dd4df586ba3922382ce7908c603e404480610f7e1f0441288170e721d3406582a7055e38e47059217060e377c9cd875682e73a0407c808900c2484c1398e0b041e08746fa803d00ee1c7c41a8705002a05cc0b791daa7b302d473783e70702036c23180f9011201840df837d1c460ac49eac0cb0e7220943df93bb87ae1f662e1866286fb018490982731c16087415a81dd1be902d61be8485016a0b1c16582c1054a039c06c8507038202249dd8421240210fc2128379276e4f0c03086610b864f343ec8e02a79b018423892a5277d4f0e07b80ed1aa54efe03087bf0ef60f5c1f192911c014ede0e0808900c21c4470d8e1901da00e423893b6a7770b1c16582c1054a))) (q (ReplayFast.packedGroup 6 0x20943df8e6d00c20f54a02c3e31cc5174673b80b5049a1744687832508c61034230940327064952a01c33d0dc239ac71891451baa0dd49c2c35117dd343e2358e768ba3093415881bf011201840658737106e1d543c287c71a1e174405a91371d1a4fcc9c253ff857a19929c2c0b5226e09341588089037e382410a870d1ce54c1e0309306a26f120473945d1849a0ac404481bf00c2032c39b88370f8e1e143aa85d11a1f085c73b4d098f0a1d54044801100260e0c0bc826904c6147419d861b226d08662ad8498842f0c9415881bf01121424281935b0c46104c134892304ce109c322800f0426086410b82750de205e40c5833b01321a546848d0f00aa02da94ad2c918434abc61045d1816a174494a8e7b26df12049f95295a70a0b2c74645d1a6de09341588089037e01840658739104a1dec39b88370f0a0c9405a8537252a381410a826904c64a4431c858d0c4e1744406c80d107a4f7642586f6a52b09341588089037e01840658739104a1efc39b88370f0a1d5439a88350f9e0c9412c833d016a05b49ad929505b21e442ac82cf09d24cec1ed536f816a4dbc15e9385264a39ea9c2c06d049a0ac404481bf00c2032c39c88250f7e1cdc41b87850eaa1cd441a87cf064a02d40b6935b0f220f9c38282d707aa170c213840b085e13a49ee892304ce156413a80d5090202cc6b2536f816a4dbc05d8e7aa6df09341588089037e01840658739104a1efc39b88370f0a1d5439a88350f9e0c9405a935b252a1e441608e8ca52b05b403083e705ae0f5420584e904d2156410a84811c1d1e460b6806105b2156427483db0b8619a474642d988f2120474242d780c20f9c1ea9385092509360df80b50112093404a847d08421094213803307120b64700934d04e609c415d8275252a39cc7188e5f08d200fc96c879105ad4a5623984651cce1df49d3803f26de027a700c09508fa10941c4816d0aaa108419e81670dca1b8470d8e1908e611941f18e271c3e48049d99145094235440d682c11b960dd40c78e1106a229da16cc16d08fa15642748095084a0e241bc8033067a01847109213269a09cc3b782bb01961cd439c8835104a1c7c3df93a71c020b647014e0180c20f541ed83e30b9e3802126c0b5252a495412693fba6f6388224bc70507aa13a42a7855b0ca61262126d3fb057206fc05a93ff02de093405a81bf0112382415c806101960b660498739104a1dec39a88350f1e0ae40308e31092e0b5e15c82d705b20d4433994019baa4514735424d857202240df806101961ce4412877b1bde3814964824c9bdf022470484098702024c03080cb0e7220943df816d0b9e0f6c274855901ce09cc107838682df024c044806101960aec9bc930504de09cc13a820f02de10247344d4d821e160a204c737106e1c2439a88350e5202240308def1ab600f4204416f811201840658737106e1c2439a88350e52353401e8dc71c0a353c1c0816e9b8f01846e34d4d8e6e20dc3848735106a1ca404480611be235341c0803902df05bc04d53ff857202240df806101961ce441287bf1c3a37e470d93fd82da01841c085cf07b61c142748e1f08f215629fdc0b5252a3a329d7c739104a1dec71380932426383c19e876f00c24ebc1088246a7e70b2c3325295890239747105293a3c239a470d846323c639aa8f0c46b08ca38748f18e74981f0aac15a8dfa8e2301847018e1b01260b1c1a3c273041e092212fce1d23c60d1a05dc481270502d605a825f017639bc3888c0f0f0e39649498e659d224a5415984730112018410a8dc78b9e0e1a3c3cc0f011206fc1928786981f03b407c8dc68f0f3a4415987871cde11cc04a806101961cd441a8729181e38e48f08d671d02480423b93cd1ac5359e33986591845303e3c38e911cde11cc159806101961cd441a8739104a1efc3bd8c0f00da1cdc41b87850f9e05b415e8dd31d02359c9dd85c304ae083c32c82689acf0acc04a83790026108c13484270ca21252607ce91056639bc03093091c151c4605a825f1d2202ec7378473012a022471192131c160adc2e787111ace39640df8c0e8e23097c71180bb01ee1c4415d8e38981f1e1c8f08e6e8f0f39bc1f183e71cca107474040bb816a097c74880891cf2303c07a80f701da377c71c8d63242e39649828e230c460c9405d82bd22a2392205dc0f71c7203b46b193051c4602ec7488e0b042a09a43c388250ef64fcc9fcc65318454fce05d806125214f867058e910d3a1a5c73793878bda4c9e2e78c1ea60b0aec9c34c0f816a097c7488e7908de303c72c8d671c46188c9829295a52a382a982c0b504be3a446b38e230112059c6fa8e3924be4c9c57f4df582da0afc6fa834c9acf02240b680610126484c16291f31c1609cc1a68275056e083c1a782470efe1ddc3f888350e7a1e3c06582d7036a38e490b8dde981f02d412f8e9108de022403081bf0572032c39b88370eaa1e143e38c0f26f6388c31183251ace09a40078178981f097c70580b51d2201846078e6e9a8f187c34a4c0f88de02240df82b9094b032c39c88250ef6173c126449784ea09c4107824688134f9404d840902df05bc00a425f816a05b412f8497094a4c1460780f501da03e46a382c926e60b6a607c497016a097c25293051d1a0acc04a93a50382022403080cb0e6a1ce441a88250e52) (q (ReplayFast.packedGroup 6 0x95c0158bf90226160a950d37b0ab21a5c34f8e1722970c1c27d4d4d82d60af40b680b502de1554a04937b0ab213a4126808908ca19947468d4d1ca6387490b82b31bae0c1c0da93211b353536030816f016a05b42ac84e90aaa156c0b582bd07ce19947468465090a022437286e107020f543dd87bf106a20943e787390932124c2058657019605d44918d4d17f139862e1914a82d705bc12680b5011205b403093831d1a11cc73092a1229a1efc4128739019606d40b582d51bae37445c3c2bf26e50b568a292171ca905ae0b793831d1a11cc044816d1cc24a8403080b5229a1efc4128739019605ac0ba81b50f7620d439481670dca101c5c38723012e00e404e840b05aa29c48a281aca29b45341bc83811cee4a9604a8424a5430a9415982b70ede0d346fc8e0706ba024c0899297a41e03a28a6c47302da1564274806107b6173c7044e61849a05bc9c18e8d08e602d40b685550ab61564274808900c20f9c8a6841b1cc2173c94b8dff0566485c06581b51b913986030816f016a05b42ac84e90aaa156c12693831d1a0f9c8a6841b08e61a5c34e85ed011239848f45297a592173c04a84251bf200cc9af51e988e64abc8a5c3d92296126220dc4730e6a1ce441a88250f9e1efc24983d507b2109c1bc841b259145361f3824d02de4e0c74684730d2e1a742f680b502da15542ad855909d20224030838107aa1eec3df8835104a1f3c39c849904ce39860ba80cb054a0adc9db42678ca630820b7c24d016a1a7434b84811d1a05bc728877d04ce38c416d8e2f8ce617b42e6cb7b0cb22dfa133c16d01ce09349f4816f849a02d42408e8d08f21a7434b816f1caa099c16d8e070bda173c24bcb790ca22dea133c16d01ce093405a847902de39541a6835d1c8905be12680b509023a3423e84610a6e022403083e702de0acc133849705b6394c6898e2d0a06188c3398c2302ea0c7c06587350e7220d441287cf0f7e1254382842d0b9a4b1224bc0b5090211e41338e8d02de0acc1f3847d08c202240b380610d3a1a5c2f684970c46086406581751cc1125e0b680611c664b2494b42198e7220943df8735106a1f3c1f3806107021c141ea85cf09d237ec2a786730431099e12680b508fa38bc1338e5305f6390a133c497016a1204746816f0566035407380890c46099c730d3f9183d099e2e187050f7a0b9c41b82750f0a099a24bce2f016a11f4073824d02da05c40bb84971ca60d3490b8307069e38ee6eb93371b35125e2308089016a1204746816f056601840ba80cb0e7220943df8735106a1f3c1f38381092d38be12680b502de11f4073816d1c5e38ec729834d06ba390a71dc0b509021a5c34e85ed049a3a34073816d0c46307c2e792ac9c5f093405a84811d1a05bc159846101ce0224030817501961ce4412877b26124eda0b7c0b5090209340b78e2f26f60b6c70b4e2f816a120423c816f07ce3a3423e846101ce036c0b3869d0d2e17b43e8826f04ea2ffc0ba8c211bdf173c6b38dfa97ff2fdc04480611bde38cc33991ea97ef0ab415b8dfa8fa301840378e111bf2173c950416f849a05bc9bd8e3b1c2d05be12680b509023a3423e847908c20224030869d0d2e17b43e8929517ee05bc9828e171bf2485c15b93fd24961c520b7c24d1aae05bc90b81b51a952fde37286e3012e10bc22d8c010cb22ffa3e8c24d016a1184073808902da05d40b887d1074205bc9828e17069a0d7470a416f816a1204746847d08c235440b78d4e8fa302d42408e8d08fa118470e8e0502df0adc0b743a180720e04217809d0e5a1cac41288370f7e1f4416b424d816a093407a80f9074250023bec4791cd50e8605a824d01ea03b407c8bdf011e03dc3c18723064a03ac0b6806f0d3a1a5c1d08bf927062e1c3be85ed2402108470384470b9e50141fe8bf697f301b415e80e8874302d423e83a097bf357c8a28d4a970f1a7434b93830bda1edc8a28dd71bc2372431193268f6f39d4742862305a91e0e6e691451c691c8e2e891451b964c146a545d19abe4c1470f449b9c4e4c146b243a1849a03e407680f7016a11e416c8e751c6a357c9828e1f073f0c943118afe842f1d543c287c7042d0b5634e8697270e381a126c0b502da093415883250ba211f42aa9407170e0b54a04839f27e6500c32d8e72873f11a49f98e7285ab025405a847d084a0e2472f8d1502da15542ad83790842109c20382590a6e02240b386e50dc6380c5ef864d270638c416a92d91cd6025c13d9145053e37540d6818f14950b5610a803f00c20fb403b871f0e421c8c41a8837104a1ddc3c187b70fa609241348263073e0e8424d858d0c7209e428c85f105a92f7e23e81670dca1a7434b8e730bda11a496c8e6b012e45148f481ad254a29ca5c3d407016a174423e824d064a0ac42398465229a4fcc530c09508fa10941c4816d0aaa10841928259067a1b8437193831cc248048a284a1053e0dd4530940517f22e1c1698bde94c31b940b381ad1c5e354c6e683e314c1398615880611c0e398401f83e300ee1c7c41a877723e1453604a80b508fa10941c4816d0aaa108404481670dca399c8a6877d1d0a0f8c8a284a11bc206b45305409812a10941c4802708421b8c15e8dd301d2041410654078ba2025405a847d084a0e240b683790ab213a412682b1011206fc03080cb0e72) (ReplayFast.packedGroup 6 0x1a5c2f6870f032a105e2e78ce50ca2339a0cac737106e1e143aa81bf016a02247488d1d1d0a4ebc0898325042a305c0be817f04c630543798de50232047c08e8275067618e42e586951b0a06549228d64868f093420b876f068e1c3a399ce810dea3a121a3c69d0d2e17b494381bf011201840658739104a1dec07380db016a1ccc2e78c15064a1bd41a38e228e6706fc044806101961cdc41b87c70f0a1d5405a8e911a3a3a149d7847702e60c9410a935b182e05f40bf82630822187431286f30a52047c08e938a882f039c0df824d016a02240b680610d2e11fc23d8e751d02381c7358381056a032c39b8739106e20943aa87bf0fb24a2c1ed8d9d09d22f7c8a8830a849b093472b42d7906e1f1a126c24d08c2119423493831ce5093612682d727061dbc0b6855909d24e0c04481bf00c2032c39c88250f7e0f4c7364415812a10821e9c06107ce1cca16bc1bf049a02d40448061090211f43b780cb0e6a1cdc39c8835106e20943e787c70f7e0f4c7018e051c1e0e0499082d687a702240df806101961cdc41b87c70f0a1cd441a872908fa039c06d80b507a60f9c89b8e69082e10542088623000e1f521e9c089037e01840658737106e1f1c3c28735106a1c7c34b84810d3a17b423e80e1016a3564734841707a610426acc089037e01840658739104a1efc39b88370eaa02d40b68d59064a05fc60a81150022046c2e783d50fca36926acc089037e018406593db275d09361268d591ca14e1e2338e6e9ab3356412693830e1d0e1e03080cb0e6a20d438f8077000a0e1a6acc24d1ab239429b9d3cf0822385c21793051aad35661268061016a356438752879c16397e37a8e0e9ab306fc23080e701b6022423f8e691c060ad406587350e6e20d441b87290eaa1e143e384170822001c9ad87d59c364c141378d5b04ea027a20bc2b501aa036c0448427085210bc72f8d5b260a015c70d928701650f4e03087d4849b02d404480610d3a1a5c23283e7049a4e0c3b785ed07a639646ff8e8d0382173c0658ce50e6a1ce43288835104a1f3c3df84990a821cca1e9c24d27061dbc1f38465016a02240b3816d00c206fc06587370e7220dc41287550f7e1ccc27483d3021e105c04a8425004e00c407482bb02b2356220bc739104a1efc39b88370f8e119405a8089082e4eec74692c90b9e1044990d3cf085e4ab66fc93051a9d105e1c081f887a7018423283e727061ce441287bf0e661cdc41b87c70eaa1cd441a87cf0e3e06fc34b869d0bda1e4c1e98095084210942138379092a194c9dd43d3890a1b84372857f07ce119405a808907a64eec96485cf082e382c6e4864f27511e4e24286e10dca15fc05a8e911bc24ebc2b0879287a702d40448061000e00441c083d300ea05ec6eb81e519b11cce1ea83d906f20e0495292c91cf509361f38465016a0224030869d0d2e093472c8dff03821ccc746876f0bda173c0658ce50e6a1ce43288835104a1f3c3df84990a820f62399c0e708ca02d4044806108fe394c1c0873323d31f6438247338f7a1efc41b88250f8e1ce420880cb085e0abc1becd57260a385a126c3e708ca1214044816d00c206fc399876f0906032c39a8737106a20dc3e7875523d213a41be824d01c2036c0ac92ad0062156c9f6424d81c202d40b6824c86fb02240df806101961cdc41b875501ce036c05a81671ab248e41be827309de083c6e38d8ca3d31ce441287bf0e6e20dc3aa8735106a1f3c38f81bf01aa036c1f38465016a02240b6806107aa0f641bc80070022108c03a817f02f6109c192818b09264ebc2ad81e50b9e08146e44733837e039c07080db08ca02240b680610e6613a48f480cb05620ad47058df909de09cc6c6802f02b14ab606a869704161f161b3830a8e6711fc0df80e701b60f9c232808900c24ab406582b1056a097c6fc8381260a09bc1ea8d4f04ea1f14217873327c94ab603087370e7220dc41287550f7e05ac1ea51e988fe039c23287370e7220dc41287550f7e05ac3ec93ba97bf0384126c159037e039c06d8089005e0454090827302fe05ec19293f082d706fc05a808900220e040bf832504bd02d60b680b5049a05ac07580f501ee03b407c873f0f062f7c15f9217069a023c6ec835d08f24a5a0b5c16b1cd9452e9898e8c9c5f05d45804d678d3a1a5c7178e308837155437286e1242e160a0b7c0cb24ca053a0b5c16f049a05ac20d93f305b6395a20dc41b02d605bc05a808900c21a7434b8d671d1a17b4239914d17ee1efc4128739019606d40ba914b228a37bc6e4514b8d2e1a742f68e071bdf173c6104d6782de09349898e568fab001c03b473f9caa45146e8441b82d602d40b6816f0aaa156c2ac84e9049a0224030846507ce106c9bd93f31d1a0b6c70b8e2d056619cc24c87d30faa20943d287bf0e7e0f6406581751acd106e1f3846502d602d40b6816f0aaa156c2ac84e9049a02240308d4d1d1a2fdc6f781750196086420d4def8d2e1a742f68def23d135361f3846500c2199415282cd058e385c6ff82151a9a0f541bc8381254a394a6a6c7c30fe21dfc99d824882d702d40b6816f0aaa1564126808900c21a5c34f816b2812353416a93ff1d1a495495082b3255e032c956914b1ca54abe0b381b525a20c1c6e852ad87020af403684e902da018437286e10e7220943df83db0b86))))) (q (q (q (ReplayFast.packedGroup 6 0x120423d8e808f2705a40ca82bd26f602d4044816d00c21e4c41180cb0e6e20dc3e38bf518a7385c72a8e8d1ba649bc7294bf5811201840658737106e1f1c3c2875501aa05a40ca82bd00da02d48a68325182e4f7c0bf817d0dea1bcc7338011001e047c08e8d1d1d0a10741318173067618e43128c5308211e4e044847f08f639d472a8d191c3e0e0415883250196305c39b861d0c4a1bcc41b87550f0a1f1c0bf8e4502f905a60ca82bd00da02d4044816d17ea1e4c0df92af242e043c6fe80e9011e025448d8e511aae394c0b483a08f271e4c0ca82bd060e0bec90b8bf526f6364c743479397ea06546c5879327e637b472847d58faa394a6f6d37b016a05b473785551d1a50247108325182e1e563118e688f27022403081951b161e540658e150f2639426c5cbf5032a4dec05a808902da01841f38d8b1bda208c0658737106e1f1c9028e171d1a396493785552812394a902c739104a1efc39b88370f8e1d540ca937b016a02240b680610f0e156427483d527f600449024787816a02247488e230f0e49bc73c4d8b97ea065415e937b00da02d404480611c2a208c0658737106e1f1c3c98e171d1a49bc72980951b151e4e5fa8195057a4dec03680b502ce05b43c9810f01d2246c37a938c8f2714dc37a87929c2b2fd46f6d3ff032932fe29b8df527012fd60ca8bf505f632fc7204dcf9b324e6c6ea4d938112018470a82b301961ce4412874b1b264db40af8dce997f2fd40ca816d057a0c1c1a6834f067a485c95782fb26f602d4044806107ce498c7468cbf1cca11f46f682b301961cd439b8739106a20dc41287670f8e1efc3a5920f09d2153c2ad926f1bae366c0af81f6a4df0e049e7520f87aa00441c081531b3537b60ca82fb1bd939967328e22997f0f9c05a808900c21a5c34f8537197e13fc15980cb0e7220943df926f241d498e5fa819505f61204724869f17ea06541838697090213fc24292170dc21b942bf833d255e4dec05a808900c232fc93180cb250e0984990ccdb0a82330a943cc110a82302a931c47f17ea0654183833d242e4abc0308739104a1d2c9318dd71b36057c08d84ef029d498e39c88250f7e065415e91e8997f1a7c34b84ff090a1b84372857f1b96363c2b084ef197d35560df8e5097eb2fd4728819526f635545fa80b51ce6386c1928e3f8f42305a5fac19517ea06fc0de8e3f1b292fd60ca937b1aaa208c05a808900c2032c5fa8737106e1f1c9318e591d1a11f4729838126e5498e0ca937b1aaa208c044806101961cec40b87a30e6e20dc3c2875501aa0af405a93fb064a05fc007939c97eb0f9c6aa8195016a022403080cb0e7220943df8bf51d1a498c71fc3011c7d498e29b86970d3e13fc6ca84ef241f330c32c83d897eb022403080cb0e6e20dc3aa84850a6e120c1f380d501b6065415e806d016a453419293df17ea05f40bf86f51cce062c08a811907123614211805b0762051a8a6c6f5275d35560ca937b016a0224030848108fe37f46aa8e511a2a386c7378e69064a0ac460b80cb0c3a18943798737106e1d543c287c702fa05fc9ad8e45882214a4007811f023a4e2c1314dfd837e070472c4d55811201846aa80cb1bfa39141588e3e9c8b06549bd8dfd1c2937d624286e50dc2077c2b0857f1be9355623f8d549bfb11fc24080d5032a0af49bd808900c237f46aa80cb229e37441588dca9bfb12140ca937b016a022403086e50dc2077c2bf8d55019637d42b08e590562388a6facc1119b609841a18e169aab065415e841b8fb2093639c88250f7e1cdc41b87550e0a4eec0b58e52832b05b40ca824d08c2106c9c182bf1d1a11cc7358dd324a9106e230848508ca106c9c3424d832a0afc0b6834d06ba483c05a824d1aaa37d470381131ba64e0c0748e051d1a024c4c886231bf137d60ca82bf02da0d341ae8e411aaa09340ca82bf02da0d341ae920f016a1a7434b93831d1a17b42e78e451316044c0744d55849a065415f816d242e02d437286e1090a106c2bf8d551b92382c2b08cdb0cca33743288e8c9aab485c6aa82bf1bea3a1a126c24d032a0afc0b693e69beb390c24292170dca1b842bf8dfd1be9390e0b682bf069a0d7490b8dce9bfb022403082b7016a158466d86591ab109360ca816d057e0d341ae9217049a06d46e7424d849a065474682bf02da0d341ae8dfd0112018415b84a4849b05b40ca82bf069a0d7423d824d1c89356693180ca849b065490b84811aaa0afc0b6834d06ba09347204d55838206d46ef424d832a0afc0b6834d06ba37f40ca847f057e05b41a6835d0112093415787d91c860e0438282bf02da0d341ae80b501121ef441b87c7082210bc70a93051aa9093603080cb0e7220943df877b049a4eec009824e849b0afc3ec4195832a02d412693830b963942629c5290d291f560498c531321172e7468dff068f1a7434b8346849b09340ca8e551bfe02d434e869708f639442f684171d190656126819508c2172c9c18e6d08c205b42aa80b502ce11cc92a8e85012a10846e9841d09420aeca02938d17e9172e2e593a51d2211cc38745cb88c24e0a0cac195049a172c0df808900c24e0c3b780cb0e7220943df8e8d229a39b22e5c0b50d3a1a5c23c848105b21df470383478bda105a0cac34727064a1c0df808900c20d1c9c1876f01961dbc12680b50d3a) (q (ReplayFast.packedGroup 6 0x12046fe8e031ca20ad40658739104a1dec3ec8e0300c24a4438843d382d238c20eec2150e1906460b480b50d3a1a5c0ee819105b63a342f6861b17ee37ec2e7865119c906460b481dd03220f9c05a816d00c20f4c9bd841b07b237f474685590aaa19cc30d84e90ab639821ecc1dd07a64dec41180b502d2106c0c883e70112018406587350e6e20d441b87cf0f8e0f647468e170ce649bc4ca84951af2394a1ecc1dd07a64dec411808900c2032c39b88370eaa1cd441a87cf0e3e02d40b4841b03220f9c0b683d9064a1d421ecce270ce6126437a855b0aaa388a1e9c16903ba064405a808900c21a7434b876f0bda0f4c06581bf1d1a186c71643d38d2e1a742f6876f07ce05b439a8739106a209438f87bf0ef60f4c274855907060f6430dc67317ed0f660308e0f00ee001412343839c5a093694f8e3c83bb0644989819127e605b40ee81bf1bfa15642748d4c83bb0f9c0b4808900c207749e380cb0e6a1cdc39c8835106e209438f87550ef61d4419291f11bfd07760b481dd049a303c1548dfe849b06441f3808900c2032c10c934d058e4ee41264219811237e499d838683bb05a47168e11269a0b1c68c419182d202d40c8937b03ba0b6c20d8219037e37f47468e1708fa19cc729862319d1086605a816903224dec0ee82db0836208c1f3808900c2032c39a87370e7220d441b88250e3e1f3c3aa87bf04321d441928327063e3a34689867319d2126424a86210c36196429093bb07b21ad41c186948ea302d4044806102fe000c03b441ba6fa38fc71e42199c2e3844713867319d21bd432c8e230e0a11f470e41dd832212040ee8dfd060e495a0eec47f090206449bd80e707ce05a405a80610d2e1a7c0ee82fb060e13fc10c8751054e106c661826118151d461f3808900c2032c39c88250f7e1d2c9078e491b164f5a20dce3909de364210cce231c3a363c1c0923b09de1d449c483d483bb11fc07381690112018444b847f03224dec07381690112018470b8e110556106a0c8c3e702d202d434e8697032217b43e881dd037e3a345fb8673043238b25fbcce90cb2339a10cc0611bf6314c2e7871283bb05a40c887d10112018406581dd0e7220943bd82191d1a4c24974421982d206443e881dd0112018406586970d3a17b41f38bff17ee382c6ff8e0f08fa0c9410c929497ff05a43e88bf71cbe37fa5fbc089070e173c74647d197ee3a320eec6e302d2039c06d8167090a0f9c0c887d104de09cc10e82a304ea00cc044806101961cd441a871f0f9e077468e848317fe3a3268ec3e70846109c22384950ce64e9a3e8c6970d3a17b43e88e2683bb37ec9c78e3d0422371a0c8c0e707ce05a40b680610902064406281c11bfa382c71c834d069e06548ed8e22832b039c06d827304de083c13a9186832312040b4808900c207740c88e0b1c720aa406593031a3906460b4819504b206446c9d31b055e37ea0c8c19501ce11fc044806101961ce4412877b1b1606447024d8b811201840658739104a1efc8f4419581ce077423f80db07ce05a40448061032a09cc017821d1a3a362c1548e051bc600f403b871f106a1eec8f44d8b81ce03840b4816d00c238cc9c78381007a01dc38f88350f760f5427484ef02b2364268ec0e701b60f9c0b6834d069e0654137827500c2032c39c88250ef647b4629c0db250637ea0cace111bf20aa40ca47d5864a2bda0eec47f01ce036c1f381690112018462987d504e6087468c8dff1c5a37ac15481dc9a3305a40448061181e106a629c47f01ce05a40448061112f4f1c20dc41b01951f5607381690112384470b8df9055606563ec838682d302d40b6819500da0af40b4846105aa19949d28e8d08de197408980e90cb6264232ece811cea50242aa42d588c2119423193870aaa50247344169832a05a432e81bf255e485c16a8dfc8cbb05a40ca82bd26f601b405a808902ce05b403086e50cba1f5490b834d069e0c1c68c86651d1a347415980cb0e7220943a58c530226374c074808f132206b431188971bae063c6ae4d1d82da387c6e58d8f0226057c08d80e924d2023c0c78d509a3302240308e1b0f260acc0658739104a1d2c6e74c5380c237649cd8d9c8fab19740b48195057a4dec03680b502da1df433287d51bda346462947d59caa3a340898dd30faa03a2629c6ef1c4d1df63be879308ea39423c9ce730f2311ec735465d832a4dec05a808902da1e4419e83070f264e0c7468d1d023619747328559254213a415992e68f271e440ca8307242e05a49bd80b5011201843c98e8d1a3a1974732847908fa387c73a82b318a50b5e16b80ca8cbb1a5c34f853709fe197268ec791032a05b415e830702d24dec05a808900c236746c78dd30566366c629c0cb24de0b5e16b87368cbb022408d84ef19861974973479381121b9434b86e10d3e120423d8bf50afe13fc70f8d9d250e046c2778cc304c24b9a3c8c169032a0af49bd80b5011205b403087930cca208c06587370e7220dc41287c70f7e314c68e87870aaa50249fd8e77070249bc3c84d1d811201840ca937b057a05a43c986651046032c03680b502da453468cc32512361bd407481131d091e4e0b4819526f60224030879317ea208c0658d191caa11e472c4d198e6e20dc3e3816917ea06549bd80b501124fec3c3847908fa0b649378e7497eb) (ReplayFast.packedGroup 6 0x1b942e8849b26f6387c6d682d5012248440c481230e462fe439ec105021e06c2391c0111b5a47bc6c7809102da06240918d7102ba00ec05e806108fe12041c18e230c42103e207871187ce13bc03a870f87aa1c3690e871e8cbb11ec9c14347802205b46d98e1701220d1a24dd3830ba20b0400880db08fe120424d86210706064415a865c8ba303b407c85d08cbb023423082c1002201840658739104a1efc0b48dbb17ea1f648f7928b1b391886008816d1b6e0d1c70d449b802205b46d583471bf10e0e008816d1b7238741a3d285031106460e181c71b4247bc6e041698fb202d6030808d0e2a1c12008c16d016a004407580f501ee03e40b481912786373471a808f03ba0d1c71841dd859a11ec9059296832305a400880f51c8505a60ee816d016a004407b80ed01f205a40c883831aae3a3490092531ca5105e6ff8e8d0d3a1a5c2f68e510b9e33921e9c8210f661ec41ad4383816a1f540eec01101ee03e40b480f503ba1e0c1c141dd802203b407c816901ea126c391837d03ba4dec9d641dd802203b495680f501f21c8c0b4849b016a05a434e86970bda105c38741918d3a1a5c71a8e551d0a174419286f5182e3a0431186591cea305423e865d0bd905a60b4847b2706004407b816d016a03e40ee87d51c5905a600880f901da03dc05a8e351caa1f542e84011816a05a40c880111d1a0b6c1e9401183220044230931288370d445f3419180221884008819105964bc20c8c1911ca2106c19280b515ed0646388870d083600442308191016a059c0b686e508d611c439e8e591ca6155439f9145012a480420e8421094206b46ab9405031e2a3a39ec01108e211ac0c88169016a0c9439e8a611a1d1cf612c86e31cf2480414f8d630e3b09ec5c647118836064472a8e6b002211849f9819108d611c473a8a611d011c36008846127e605a4716841b1c6200440c8816908d611c47198a611c71106e008841b0c433a342398e6c8c3749f471e441b80220f6470b8e1b08e247847008e2287b3118472e41dd9c6a38441638384802305a400881dd05b63a3405a83d38d3a1a5c5b086590bda2d7a0cac061032905ae70f82c502d5077600882cd03220f640ee82a707a61c1c0448e07060e4fcc6ce879117ea046c0de8a5a87a70f640ee82a700220b340c8808900c247c43bf87f10e7a032c0e08bf50cc907761ec819100220b3438e816b82da0d341a780611c3e024c90991f304e6381c13a820f0552461a008c3d9032205a405a808900c208640b5937b25a6032c39b88370eaa1e141e9841b002239443be92d3043202241928c17123605fc0be861b001e04640c5826304ea09ec13b92d90f2a0772008c41b07a6064410c808900c20f640b4816b26f64b4c0658737106e1f1c39a88350e5202d40088e551d1a49bc7298095240211dc9e68d568023106c1e981910432022403083d902d205ac9bd92d301961ce441287bf0e6e20dc3e387850eaa02d40b68325182e246c0bf817d0022003c08c818b04c609d413d82770c3618840ee86f50cb21e1c1ed84e90ab107766c28d651bee01640ee4621816a0c9448d808901aa11e423b878727a21bd40578d8500b237da30dcc170f423a1220dd3fb02d50f4e0c88219011201841ec816902d64dec96980cb0e6e20dc3c2875505960f4c20d8e5508f619a42e185db1ca249ec72d441b8596064405a8089064a246c0bf817d001e04640c5826304ea09ec13b87071afe357c6f993f300b2035405743d385964dec70f847b0cd2170c2ed8e1b24f6389212fd2ef1c1d05ae72b8e0903220864044806102d61dbc0658735106a1e3c1ec80b51ab23a3432c86530c42305a0eec107015d05ae0c8821902d202240b5879104be4f1c20d83d303ba37fa1e9c08900c2032c39b88370f0a1d540c8879107b202d4192891b02fe05f4007818b04c609d413d82770e1a0f4a20dc191043202240b4825f278e05ac3c881dd1c0d097e0c8821902d61e4472e8e1a843306fc0da873f1bf905ae0b5821902d24f1c1ec80b5011201840658737106e1d543c2825f1bfe0c9448d817f02fa003c0c5826304ea09ec13b83d39a9e4b046f1425f8e7220943bd847b00c24cf210cc191016a1f5472a416b816a022403083d308f6478c90d8e17037e032c10c873707ba0f8c41b8e190eaa1f1c20e816b0cca097c0698411084e12b21e9c1911c0e387c72a82b501260b1c13981bf041e186a1a3c2db1bf60d1c71e41918322118423284691ce64c4c234846508c639cc9c380b51ca239a49a687d51c0106460c8816907a6106c16d8d671d19188619f82dc88370f640c8841b1ca24dec1e98191016a39cc70d8673064a306220dc3d907a6064405a841a8c370224030922888371a7434b8e730bda186a1ecc1691c6d0f4e0c883d307b20bec72043d982d238c4989808900c212047018e6f0552070438580cb2606386a1e9c19102d202d4044806107a60f649bd93f325a6120423f8dfd1a2a39a47378e511c36032c1928737182e20dc30e86250de61d543c287c726b605fc208800f023e04742158c0d04c50f660c88d5503220f4c1ec8089083637fc72e82a903ba385a20dc08900c206441e982ab01961cdc41b875507b202d4330841b064a05fc00793071c05106e0c883d90cc2170c044806101961ce4412877b0e210f66044806101ce))) (q (ReplayFast.packedGroup 6 0xb543b78343002202f40b6849b012247bc0c48751022a048c15d87110e9a188c73b474da3de38746c781c317fd1c460308da51c4e383c0e18711240e1d325ffc09102da0624091811523de004405e8061011a11bc3118d711b1e05740a6874d102e1cec06580f501da372c9138d5094c30b543b78343002205b40308a610ab213a45ff8095084a00cc0188379239a37146d5913508e60f6c3e187f10efe4d7c0088061252236b25ffc34302da29842ac84e905aa1dbc34b869f17fe47bc27d4bffa4aa00440308dc51b5636e431085cf07024de41ed8da90f8608443f8877f0491298616a8343002205b45308095084a00c48e6934694c30b543b78343002202f40b69255081e1d4415d93f5011637a43c9c09102da062408a91ef002206446d2923925ce03d407687868ea31b943a8462180224f4a1a1c2d5002202f40b680e706861e540c8862126f64ec45ff8a610f252ffe07382d526f62a3c8f780db02da062408a921103161e542308697061a2ffc6e985d11d02367470f84ef01164b9a5ffc0d501ce004405e915105d60d3c5fb8bff0c4638ea5ffcda5266e37825fbcd8f266e372a547c011017a05b46dd8dc51ba64c8a310c01106861e5407380db017a05b431087931b6e0624017827314c3386c3118e691ba639aa3cac0e701b6004405e816d08f20b6423e8dbb1cea0624311802f04e6387a310c2d50686039c0b686211ba61cca310c01103220b543b780e701b602f40b6862123de06240178115024609cc44b80f501da4fd43c386231bae489c6ae462188c2039c06d8011017a37146d58db92646023498282731a92083c0768dc68687118406d82d5002205b403080f9068618840c8879526f64ec424d91ef031204540918a608f2b00441a1862103220b543b78a8e8c43039c06d8011017a44dc23e87950c412a3e07c846101ce036c0b68061093647bc0c4802f022a048c1398a619c3636646bd808b14b70574938489788c2004405e80611042022c0658739104a1d2c38886231b364bfc6be471180c21c42410c46101ce036c030806f0706023406592652601126e0088db68687039c07080db05aa004405e816d093647bc0c4802f024609cc9d8825f04ae170c1a1847d0e7a02d61f380f908c2039c06d8061016a0e0c6cd8d7d011600ec0ae91b486871a5c16a849b23de097c07080db02da062401780e704ae0c342e1827327620f9c07c8461002201840c887b50116032c39a8739106a209438f87bf07ae001c8a8935d00e9097e07380db02da06240178273024604548f78011017a0d0c23e825f0e7b070c6d28d9b0cbf188c6c7425fa76203e42308011017a018432f84ed0116032c39c88250e96097c03085cf0e23369497f8d848cbf03e423080e701b6018405a8e7b1c0a0e0c6cd865f1af90d0e8f786970d3a17b407380db02da062401782732762048c08a80312422062c1f380f9090a118400880bd00c21a7c0c8848309fe108c213871106861ed404580cb0e6a20d439487cf092a124c2ad8561250e0974050873d0c9e1e1e6f092271ac91cf62a08cc08e2300440c893b100c23a447118e0b1b42360c32fc08b042a057432f4343a7620f9c07c8011017a01841a184ed0116032c39a8739106a20943e787bf09264efc29c92e71b4913b671385cf1bf10d0e9d880f900c24e8c04583428937004405e8dc509364dec38844eb89da13ac34a449b8022371415c83e701f2118405e8dab0b9e126c388d32308fa4d1224dc01100c24c149538d48881f00449a3434381961cd439c8835104a1f3c3df93f685ab00440b686e5058219742e882d51b66395404892110312008c091873d00224d446d9809102da06240918d7702ba4cb4030846108fe12047298e591ca20e0438842d58582199416a865d0ba200440b686970d3e036c230847f0902064424d840f1b762fd473a91ef031202346ce84ff022a13bc605834325cd126e00884810322118406d865d0ba20b040b680610c4236dc04582b123de06240658d99022a048c39c8d7b104a0574930440f802212040c8847f08c2036c32e85d1058205b420783831b7239e404582b10935103e207937b002212040c8846101c2036c32e85d1058205b4030878723de062401781150246095c2e18705016a1f0415888171c46363c6b8874d0f4313bc9f54787881e4dec00884810322118432e85d1058236b41588168881f0044240819108fe118406d865d0ba20b040b6840f1c0a0e0c6dc8e79056a022c24d440f802212040c8846101b60b040b6840f031200bc139878705621e4615a8df88f0f19742e882c102d1103e00884810322118432e85d1058236ac15a816885ab19742e882c1002205b437282d51b66395404892110312008c091873d00224d446d9809102da06240918d7702ba4cb405e806108c211fc2408e531cb2103c7284751812248440c4802302461cf639e80e885ab0b0432e85d105aa19922e8c01102da03d407680f91bb2357c9138dba85ab0044240819108fe118406d82d50562022c32e82c102da01840658739104a1d2c3a885d11b762fd48f781891b3a0454091878389de4fac6bf4751802205b40308db723de06246cc811502464bfc6bd45d1802205b403081691b7239e48f781891b36045409184ef27d635f224dd1ef0312366c08a8a5a85ab1974160801102da) (q (ReplayFast.packedGroup 6 0x2c0b682a5069a00446d582a9268636ba16ac2d5002202f41d0865b1d190e8616a84612626002a16ac2d500160d1c16283a10116023470e43a1802202f405a800b05aa0d1c16282cd068a3a3403080cb0e6a20d438f83430c46497c7024347812205b40c48115005e48440c591ef001601841a692cb04e60d3c9ae8bf70116032c39a8739106a20943b3874b03e205346c442d5816a002c0088daf1b7236ac16a846108de452a16ac0111b720234005806101961c2c39c915d1b5902d6005801102da1a5c15f834d06ba3604187400b802205b403082d5001636cc7169351012247bc0c48a5b005e00c408a8123016a394c21284231ca2039c230847f08ee11f4213834704e6208c7468e590116071420780ca816b004400593511b6602440b68189024635dc0ae811505aa296c05e808d016a37fc9bd8e171042188c7468387074207149b78e58874301840b780ca870f11ac728416f80c2497205ac08d0022002c9a88db3012205b40c481231aee0574908818b05aa296c99692cd0e4220dc39580b5038a06dc72c8dd10e7e489c6ab842f013902d616a800b1c5a00449a88db3012205b40c481231aee057452d92cd0e3e20d43a387350552023408a80610196053c230846d09d2156472c400b85aa00440b68061016a0254005806d26f6208412f816f0172031c0dc819108fa15642aa92a50842298427483790712109c8f78daf1b6e37146d394050ae20f546dd87bb09fa10220b7c095002205b40b78e731b6e0624018842508fa11d20b7c09502da01841c3816f0312296c018811502461094211846108ee11f4213824d0742103c065808b010e363c7118d51244e48c2207c0610e6a1ce441a88250f9e1d2c2048d9d0f063a02204c3e70ce612521d0c0611c4e36946c28e85011600ec0ae91c082df00440b680611b5e361c9278dc501ee11cc0658739104a1efc0b792a506f20e246da83e307aa13a427785591b810e1e008816d00c247bc6d7924f1b8a03dc23980cb0e7220943df816f254a00c41bc83891b6a0f8c685425f88fe4fca005c0b5002205b4030800b0172031c0c8847d0ab24a9453084e906f20e248f78db51b6e501401f870f00ed002e16a8c0f016a0254008816d001638c46db8e0301ee47bc0c481230a09002e16a80b5181e05a404a816d00160624018842504be11dc23e87328017303c0b4801100c237146d78dab226a11cc07b816f254a0e246da83e3070e1c4c005824882df11f42074169802205b4030847f269a4a940188389239a36d46d78db71b5636b401f83e301ee01dc38f88350eee4cf205ac011017a02d41d0937b0c4247bc39e81691cd202d41d0937b0c4202440b6818902460b5452d91ef002202f41a293b102d20184370808d081205bc065846d08de10342318d851d223a140ae914506ea37841a889f682df004405e937b081205bc3118e1a82df1cd441a871f00c2361401d816e874305a4547849a82df05740394169816a0b5400880bd02d24dec31091ef14b60d1439e8621276249540b78e7702da47bc34b869f24564ec4030808d01961cd441a87670e3e004405e91ef081202440b68189024648440c584790f2a1d341d086231a8a1e1c1a881f082df1884048816d0312048c08a91ef24aa004405e806102de02340658739104a1d2c20484a50c4648e49f58d84894b01846b887a11c45102632f8da482df018470e8d9b1afa39e4045815d09de05ba1a2ce331c22188c71e4169816a0b54008876f02d247bc1a2819114c2097c3ca434585aa02d43b78169012205b40c48123022a00bc34b91ef14b61a7c1a2922b016a1dbc16a8169012247bc52d816d031200bc08a8123068a495403084a501961ce4412874b0e2202d416a876f02d247bc2528a5b24aa1022252c69f0d2e13fc34e85ed011a39ec6cd8e79259213bc4be440980c212943c9434581ce09cc44b41698d2e1a742f69255002237143108db91b56173c0b48345184105a604680111b5e03dc2049344816b02d49f9816897f32b5c19f8ad482d305a4547d1ef272d14166cc8a8f1af5140628285010d292a3e0ae874e94c300440b686970d3e48ac0c84a5b82da03d407b927f27851c466c68d6f25ca4faa1a1c09102da062409191ef1ae2363c3888df882d300446de40b585aa00440b6806101b6039c230847b090217440c8834323de06240178115024609cc41080b51cd236646bd808d14b502d616a80e701b605b41a18189005e09cc410812323de0044240819108f603840b482570b86176c05a4821a78e4b4c70840b5816a3a0c70f8e751c6a022c9ec474d8ba201846b88d8f1c3e00ec9f7416981ce036c0b682d5068606240178273024604548f780110902064423d85d108c2018460788210116032c39a88350e3e1d340b48e051b361c446be474d8ba2381c6ce8d7f0e230574966416988c20b5460780110902064423d85d101ce05a21a1c0110902064423d85d108c2039c6d78db91b7636dc155816885ab004405e816d00c20b541a18db326a23a340488189265a00c40918d7702ba1c4404582b30c46394c2128e5108c211dc23e85d11caa39641f381c523691c461a183470576385a1a1c2d502da1b9437183430e224dec15e8751151e188424280950842109499f8bf88e230d0c008816d14c21c4404a84251b6e00c40c4471194c2) (ReplayFast.packedGroup 6 0x2e40ca8dff1ca2031474683810b9e032c3118739082e307c41281710f7e2b3c1eb83dd2555065694c846101aa0c940ee8195182e188c6f080fd01961cdc41b87550f0a37940be41dd8f6e39aa0cac3250d2e1a742f6929908c206543118217183e20dc39b80cb01fa37242e78dd4832b118406a806b1c1e378410a80fd01961cdc41b87550f0a098c1348275081647940bc800302324adc6c28d6500a64bb20b7c3250dea30442b08de08193035434e86970bda120c242816b019207e472940c98192396474883250c464f82064c6970d3a17b4283877d02da032420b416d864a1bd460a8e0f0b923a4a0b5c3f90c22476403e40bd80161a7434b8d2b1a6634e46a183250c4617b49938d36802302f40084169a2c6047e95491d2823b01ac0ac801b23a502f608782c10d2e453c18540118cba02e405e8dbb1b4e03f40089382817b4e0c32e80830172493c23084810022031406380bd1bbe03f45fa40c79cea03f46eb40bd864a4a6437086e50afe141c05e8c11106e15043de89f103da37546ec838109220f52062ce5501fa374205ec7c70f0a1d54283832526b602f41318c1104d205fc0be84110de618e4312811f023a14a419d81e71a1a1a5205fc00b1a4e03f469d4083a49e02fc041800b1a5a3874713846f1bf2019403580b9018e032c3da9145018a387a063c00b1a5a389c2378df900ca042c0358739104a1efc70d838109da0f5c1ed83dd09d201ec00d81588107387405f8e2708de37e4032800b1a5a042c03580b9249e372c04180c7019603bc8fd8d50818f389c2378df900ca1ce441287bf0f6a156470d84e9070213b41ed40839b963874713846f1bf2019405c8083019603f470f84790dde388a041ce2708de37e4032800b1a5a042c39c88250f7e1bbc7118e1b08f20e042768e1f07ae0f741ef8e1900a2020a05fc06b2706387432e8e1f08c637e4032800b1a5a02e49278481017e032c062c0f31aa2030e02592ec817f387470d83811b5a388c2838463001634b49278737106e1f1c2088429085e38646a8805125d902e605c82b1055e37fa05cc7911c2d004694c848108c2197492780cb0e721cec41288170ef61e8c00880b901aa0b0417540bd801e08540bf8e050a0e382a05cc34f253202f49e580b91b5502f694c8dff01730b0410a87d9049d02d61ee808080231cec40b87ed0e6e20dc3aa84611c2e38746d68e1f1c46372c28385610a9213a45ef400b82da002c05f801105920d341a78307016a02e490b92d102d211f43a840b9816a00440ee800a816b002c00882fb2652002c008830726f602fc92c936f0c410046005816d0186025400891ef031200c421280e708fa0d34965834f02d100460618095016a02fc05c80c5001600440b68dab1b5e02f46d682c5069a09cc1a78033032a109205ec0b5002236ac0618db7017e031c05c80c5001602f4030869d0d2e05ac74685ed226a48dc573929124461c4c90083e71b7505ae00582cd2765030e005816d018602440c4802f2502030c0b691ef016a002c00880bd02d63a341a2816f244e488c45282610c4609ec6ae4261812205b40c481152422062c005931123de02fc05c8d710686363c01d815d0e81096e40b874482df02fc00880bd2496188c97d416b801605b48f782cd069a4b2c1a7932502d302440b68189022a48440c591ef017e05a499b81c51bbd05a66c481bb1b41030e05a80bf01720314005801102da01846d58daf0186024c8f982c504e609d41a6820f245d030e0088db9017e002c3108dad059a030c3bf86650cc61fc423d85c30f8636ec3828db6817f002c05f816b02d205bc0eec25f05b505be00580bf02d605a40b682c9060e0d341a7937b012a485c0ee9211031205bc3a8818b022a11fc5fb82b31d19077605f800b02d60e840b4416b801605b407a80f905aa2e1c52d4169817e02540b680b502d20624018842501ce118423f87d1068d05a605f80b500160044030869d0d2e36ac6db8daf055205a474685ed08e6173c6b588d70e1502fe0058011017a05b4152937b05920d341a78307017e174493682d5012248440c48a5b0316045490b865d17ee03263118e8c817f002c152816d05920c1c17d834d26f601b437083830192102404892112622062c13082db06ee489c0fe80e903ba103c05f82a71ae205ac391815d13a902fe05f8011017a35cc7088d531c6238d401d815d04b60f9c9b8440f9b220a9c6c74261881202440b68189022a48440c5800b26220d341a78011017a1b9437092170ea24d745fb81b10566098412d8e8d13e2278c32e8481015a15fc4f789f5246a27ca204c00b002202f43108dad054e09846d792170cba19946dd8da71b0e1b9434b86e10d3e12046e084ff0afe4f146db438380160a940b682c905f60d3403680610dc21024048921103124c4408a816f06ee07f40748461081e032c045808d0705103e00582fb00c21ce4412874b081e35d40a6440f80160bec00891fc82df02440b68189022a48440c5800b05920c1c1a6834f26f601b403092170ea24d745fb80d508c2022c90a80cb02de3622204c00b054a0e8617d80111b610a960058697054a0b548f78a5b26d20d7418742d581ee03d40058011257a369a152c00b02da1a5c16a82a5069a0d3c1d0809123de48440c492cb061e062c017811506ba09cc6c98bf68743)))) (q (q (ReplayFast.packedGroup 6 0xc940088c0f037e0224371829f09060a9413d80f1171a23b45c88507081a382c06582152721120e00585530e3a347a23ac16d08f6004460781bf0112002c370837508ea34ac6fc8dfb1b9201a4086832506a203ec4858bef17ce102c206850717c2032c70587350aaa20d42ad84a10ece07d40c6818f1ade353c029807a88eb1b84008837502da11ec607831d0aaa156c20b832108411096250807c8843002c69e441b80160c84697441780ca06fc04486e50dc60a7c0d6840f064a085420b837d0836352c13d80f11722098c20692f68837106c192837d0dca1b8c1a892db17de4b3c205804f17c2450422e441b8016349c9d08d1e882f0c940328089001634bc6e68d5300d20434077818f149629c4534827f0816103495b80411795103e0df80891c2235446e5818f01e20d44204c1f5150e29fc3b6840d1bb90c76370801106ea06cc190824f8dca1b8c14f81ad049e0c9418e837d0a0e377c9d08d6286fb2f9c5c6835104f6352a18ecdcd1aa638e40c7850714d1093e7088d511b96388c0c783510a0e29fa0d9c00b1a5a34bc6938553064a106a0b6c011049e05b46fc832503660d0c6fd8df91c0e1b94371829f08b6353c217827b171106ce0b68df9064a00446fd86e50dc20dd46e4835117ce141c0d98e0a82db0044127816d063a0d0c1be43a188c64b8a1c1c5e90cc10df624085550ab6303c37286e3053e116c710832506fa38d46af827b17222e342058b8886fb358423183250212019403481bf011203cc21780cb17121cd413d827f106a379c3e7804f09260d1e1ee807a863b0c741a1c04b22c10c86025806925d90c7637286e3053e116c18e8325054a0c8471a8e8104f6141c5c642a58dc60a7c6a98d630a0e0a945c64321885e2e245fe827b0a0e38e218ec6e3053e38446a88e231c3e141c2178bad054b4b3c0bec04f22c105b6008824f181e1b94370837502da06cc0808065037e02241308325042a0c6c39b88370eaa1e14131827525620a940c5817d02f2046c3ab431b85aa38d46ec8e8101f64e5216ac463019603fc07e8dcc854b040403486e50d2e1a7c95881ab024248b2130c6e10dca15fc7088dcb1c46387c1a885070ac230f20b6c6e100220dd437286e308b606b40d986e3053e1b94370857f04c20c940b6850714d22ff46088be7171a02640f48d4a84c31b84372857f1c2235446e58e231c3e10bc1a885611851093e60781bf0112002c6958d3b1a5a34bc03280ff08c60c9410a80cb0e6e20dc3aa878504c609d413d82771a3e34a40478055049e49140818d21015e04640c58178849f0c9437286e102d206ce24080bb8b061552008c01101ae038c0d980bb1b6636e46d5808d00ca0ad49e493d31b8a4de4982826f04e611bc6d48d4904ea0074021824f023e03bc37a925a849f002c6928433085e36d48a08dba83db395472986e50dc6355c22d81ad085e063c54f41e7809e463205cc5070dea02e20b6cd631bbe3a040c7842f14c505a637086e50afe002c2a98d3f1a76349c2b08c108177022400881b301ca4a649c192550ede02ec7298dff1d1a39443b483810b9e05a46ca811b02da188c70b837d26f237ac02180150e1220dc39b87bd01964a2c077934e82db1a5c6ff80e527063a3472885cf001634cc34e85ed0dca105c60f850702e2396456781cf105606aa0b4cdff01ca4e0c7468e510b9e1a5c34e85ed0dca05240e593991ba2141c20b86231c2e0df4982818f035a2aea05dc697002203949c180bb018f39ec18881d91b2d02ee34b8311002203949c180e301ba035c0e581d90322031c0b487b4802302ec00580111a4902ee05d800b1a6600460088093057605a60b682728177004404982bb04e600949bc930504de09d405d8089037e05a4085816a82d3495494c800b1a7205a40c88195822611e4074416d821605b20c8c00b1a8605be37a8d3e8177004404982bb04e6002c0b780d5017605b469240bb802205bc06a8093057609cc00580bb02da34ca0b7c2bb0cc902ee04480bb0cba004404982bb04de09d4982937904b24a64949816f2706035404982bb02da09ca0b7c00b02d234e20b6c02502d7007403c4169801634ac69d8d291a3e0ad4021842f01e6047e959809e80231a7434b801101764f4c0df8e531bfe385c74686230bda394420b85cf02ea307a05dc11f1b6602ec0c8411f817637f208ec11d040502f634b869f245502d6191831d0a12140c378861f0c321a52008c69700220c42041c6f306360c842804011810600449e980b50179032672c8dd10dca1b842bf8e550ac2336a05cce910dca1b8405c40bd817a01ac0648169023e45c20b4c6970f89032634b869d0bda02f4085806b0192394c6ff8e511d1a172c2e78623183e05c4567811da55201e2064c6970d3a17b419280c91c0a39a46f78e7a81930c9434b869d0bda042c03586e50dc2031c2aa858302d63a343118c1f25be380c2e28e0c818f0c9406386230dea4f82063c6970d3a17b408586e50dc239cc748850702da05ac05cc57f02de3a1205ac011010602d405e811d00d603242a58168816b020c00880bd08c2035403580b9249e1a7434b80c90a6e11e494c85ed032a394c68b8e051cd2031c73d83250b9e032c60a87370e7220dc4128d090f7e02d41eb41958d2e004434e924f00d6020c05e80c90bda4a6423c846101aa) (q (ReplayFast.packedGroup 6 0x1ee034804f00f900460448011001606fc607816d018e05cc0e79145023a34e47028e331cf639d4032846901fe19cc0658735106a1e3c3e780c1021201a4101820b2552156c03d40c1818238ca08ec01102da031c0b9816b039e10840848069023901ee03d83dd093105ae8a28c0f037e02241a781dd08de07e4134826300d2030c0be810900d2024c371816a84c7002c695924d1a76019406586730e6a20d43c782dc83f302240df8c0f03ba1b8c8a281f9049a05f414e82631bf2378c703832504ee19cc5c94263a28a09340be806908de0d3c0df80890186019496792511abe0c8c6f9424d801634b469d83250c464d2a0fcc69d0d2e0d149be8c230bda099a0eec34f228a073c0058d431c7a383c742810902fa118c07f8df705aa098c6b2827504ee4ac471381ff059e15520b9c16d03f20774063816d0022002c12681730dea34fc0848069012605f41528078849b303c0df808900161a5c6a18e0f1d2201a40848065274a141c0be83111bee072c8b882110416062c123855b0efe1fc43ad87ef02f6152408a87e483bb031c0b68011181e06fc044800b069e077469c8e051c6639e4034817d00ca4e946f88323018635720eec011018e05b40b982d9049a024c37181dd01be034c18e817d02d70a8c0b5827086470a0c07891ec863b002c0b742d984d20d3c60781bf0112002c6a18e9100d205f49d282d50186359216acdf701e20a0c13142698126002c697810902fa09a4152c01d00964d8413842698016457c697417382da031c0b9824d868606420b9c011018e38dc0b682a50f69031e0b6869702e6031c0b98697049a076418842639c1e01948f6424d802205b4131824c82ff2f9c5f785070c463a420b9c6e100220dd40b68c0f037e022400586e502fe34e47028e331cf6375c032835101f609a404981731cf20b5404b82d90aaa160c0fa876d102e1cec43380ca85b3118418e42d59c66375c07d80890dca35740d681dd031e039c54385550cb6156c89142699c66375c1a88e7b0dc20dd470e832517de085e3288bf082ff1b84008837502da05fc10b826304d20b5400583211a4d0b560498c0f037e022400586e50dc20d4407d82d51c1e34ac97582d90aaa160c0fa876d102e1cec94c80ca85b3383c34e869708f2381c2f6832285ab03ec1a88093037e022437286e100ca0b5423780cb0e6a20d43b382d9063a15540fa8582863b019404980e704de09d48f642d9837e022407d806508de032c39c88250f7e0d4400582d90ab213a49468d3685b3024c00580e708f209bc13a8d6c85ab019407d8351012606fc044800b0dca1b846a182cf0aaa160c0fa876d102e1cec065846b1ce507d62ad8101009601a40fa818b084a02c2167c0650126039c16c826f04ea479a134cc0f037e022437281ad03ba039c2aa85590ab613a41348dc91bc2367c6a5806501e2032c39c88250f7e4a346ea4269837e02241a880fb04d2353c0c7888b081109a60df808900ca10240c78d6508de032c39c8d5b104a0e042e787bf07b5098e008816d04c60c840c842638dc20dd437281ad04c6378437a8dde84c70d4413186f51a36358c0c78a7f14be02d454342639d223594283818f14fd085e6078dfb1b9a186c71e86f51c72106c03281bf0112354c07780cb0e7220943df81dd01ce1564274928e83bb024c371922104dd05fe370801106ea05b460781bf01121a7434b82cf09360c74252806905aa023c08080e908c211e494c85ed06fa0c940ee83a10e6e20dc3aa878504c6003c10a817f042e383a131c1010096023c37286e304c609a413a86230166378422a835122a62fc433c8e9286fb389c6e58e1f06a20c8e3398c5485ab00440b686e106ea126c37286e3053e06b41918383063a1b840088375181e0b5423c85550ab6105a16ac01102da1b841ba849b0dca06b419183250dc60a7c1be831d017608540328325181e06fc044846109da20dc39b82d503b913b619280890f0a085c131827b1ac90c8e371829f181e389c6888df91b9635440328351031e103c53f8a4d14be2a1c28b85090c720ccc19186f11a8d12960058d431a5a349c31183252709126e60783451bf638449be861b1c7a247c60b8217106e1de49848e3082db126c0b682c72619126e371801102da024c163826f04e60874151849b0206009400e8c0f037e02241ec80e908f64a6425292ed058e002c695924d0fb23562252c00b25da34ba24dc16d058e024c13782750022303c0df8089093638147198dd700ca0d4407d83d923d9126e008816d058e4c343718093058e09bc139821d0546009400e8275181e06fc044800b07b2129424080e90202126c69744a58dc20dd460781bf01121034976849b801634ac693924700ca0d448f6440d80161b943708d2f1b9a38e4080850701d211ec2bf8e350ac230f419f8c1082db4f240b643839b924e846a7416d8022303c0df8089001605b469c8e051c3a019410a832507060d0c70e8e330dc60a7c6ae827b01e22e341318785106e1cdc06585451cf2451473a84651cd10e0e70e8325001634e40348e330dca1b841ba8dd706a21034080804b08ea12042aa8583070601f2241c5f923350e0e34e869707f20e0a23acbe70dca1b8473c853d0afa2fa2206ce1d1c661b8c9d5416d802205b423a91451c4238dc1528343228a002c2a987d4854b) (ReplayFast.packedGroup 6 0x2c69a4269801634ba133c00b1a59098e0058d2a84c3002c694424f8016349a126c00b1a45085e0058d2083f3002c68f41f5801634920f8c00b1a8107b63b581f083bb4ddc03941b3889a12b20c8c81f0f19062607b92cc830b113c8a4416f8e0244a20b6c64b053905a635d86ce81971c0489540c981a6199a05ac64b08a9020e374837080f315045de40378f4a1f22009c0c500220afc1ae834d01a20baa008c01300220244005803703920624011801b23a634e4699808d039248440cf818b244e47bc0058d2f1a464bf468f8d210556018c0e1804100f2026c39588370e6e0e840658d3b08da451469f4079801609d413d93351a5900de008800b016a00440058079002603249bd88210dc20dd40088037011a47bc0058d2f248e348c693806303860d440418d21022e056c0b481d51a7e11b49384169801647bc6918063011a48440c581f10ed61db441288170e961cec0a780cb09d2118423685591a7d020e0058d2d1a5e341c371932b0246347c14f91cd04f64d245ce81d5170a187431280831a7d02d601b8d3280f334e401bc169016a01a4372807925da034401b4169824620ac8e6411d822e056c0a64013802247bc34b8013061a0d9c9aa401381920044009800b1a6602d4036918a802700448f78697061a0324009810b002202d493340b980620f22009c0c9057a01b4008800b1a7202e46a1801302de02440ea81948027002c9bd8d2d0c4611bc15891ef1a46018c69381b9011a0af469d80bf01961cdc41b87850f8e0c4c0c2827504ca004c10984131a5210bc9858d1e8173002c69381b9011a0af49bd806d0122197405c811d0b8619a412b80e5005e0622064ca8f002103160058d30816b013404886e5224d00de0d89210802300449bd80b51b724f4c6db806708d603140648daf1b6636c40058d2502124dec6d682b1249e01b40be80791b5200dc025805104ee0c046a48db51b0e03c421981c3023d03266d98da71b5e0d4437083750596002c692931f1b5e4dec6d686e31b520a7413b8ad6818b02d46dc801126f64f4c6db838108d60b2c6d98dad0562002c692924f00da042c32e80b91b76370c1f280c50192369a062c067037203f49ea40b582d2004405a80c51c5a002c699810926f6385c729806d0dca1b8c0be80791bd60a74026804b2552014413b8d771aae05b472740c5801634cc084937b00da1b8c0624169816a05a4084801100da05f403c817f809a0bda0b4c17f064a05a405a801126f6064457b800b26de154a0c8c00b1a5e34e46a1831d228a09320bfc0b500224dec0b4806d001634b40848e1d1c221b94371817d00f20a74026804b255201446b88d51259e38640b6c45d032610cc5284169816a00449bd806d0dc6043c0b680c5818a05a40b9c10f057a0b9a0b6c10f057a030c175416b89c20f22064d1fb021e0af49bd86e302e60316036804f23a5030e00583671a6102e615e85db0cc502d6008937b249e01b400586e3018a02d46998e531c5a385c05c8e8d0c46030c08680c900fa0134027804b25520a749678d6914b103267468e2d001634cc34e869707f2396c2f18e510ce24b5a061c0b51ca600449bd8e17249e031405c8e8d0c4637440058d3300da030c0f640b985961c1c1c38dd1036a38b407d937b1042394403380cb0e76205c3f68737106e1f1c1c08e171a261b843728e5527e612042bf8e590a0e158406484111822152430e862508560c7c19384ea816b1b84062837500224dec05a8e331bae38741a8832517de11d49b782171cf502d600880c50dc20dd40b5816d016a02e419281b300da064205dc21b048502e6370837526f62084713937b1c22372c1a886f51c4611e407d846f037e493c34b869f1c36019c0658735106a1d9c05c808f03ea153c2aa81d909f502e6237924f037e38446e580fb00ce032c39c88250f7e0e041a886f51c461b940d68d51081e063c2ad8a870a9e196427483da816b004406286e106ea05ac9bd816d016a0c940d980b900da01e437286e101a2035405d40b59c22389c6888dcb1c3e0d443398c57188602d45f840b984c202e41928e391bbe0d440bf416d80220b2c383816c83671b94371804d00964aa40288d6908ba29a4538840b14c50646086807882db004416580c50dc20dd40b581bf26f62084927806d27e6036c06a80e50902093c130816d081a012c18d87370e7220dc41287550f0a1efc9ad866326f605b40df806d0b86176c1a3819107ae39bc7358dd51ce2141c07f8679197d05ae9bd800b1a5e06cc9b784a4818b0314008800b02d634ca062c0c5001634e40b58010818b0044062816b0016350c005937b073e34b2062c0c500220af4992419188d6118c735411d801634b405f8d3b1a6e3504158846300ce0e041f2929c818b00449bd924f00da002c6fe811d1a66394c70b8dd11cb2042c2368507018a3a344118623131a394493787c7106e1cdc06580ef23f6355a062ce5908da002c699810b1ba24dec036865d1caa03147288df500ce0e040658737106e1f1c20884291c9e014403c411d802204740b5819082e70a84173411d80224dec32e816b023905b637086e50afe019c70d8e6f1cd637541928561123905ae0f3810b057a4dec03686e305ce05a68fd82a0823b002c696832502d100460088dbc818f09dc5fc40c1812644ca008c0111cad))) (q (ReplayFast.packedGroup 6 0x95a62bc2bd18a50e665a28b2d07322c6a62ac63904ba0e1c9708328844b08943514c538436095a614c08d08da140a0e3c2b5038e4a8a611c0f101f63a5a115c2110455308635986f8982f07340744c158a5a11143764c11a1520fb485d4c0f806229948898146981b18042fe8c7c981718ec4f74bff8bee17ec2f98c7697ef442c83385cf21e52fd689786c697d301ac27b4be78a5e46b22d2c5890b492f7e02e873c97970cdc169913e977b19f45cec719105d1c463888b9d02ba3fcc3118fb8973b3ddc3118f948a8f151c2864b8d8a0e1042398c27b0e612e1e15382a91e3d1cc604d873126c91d2e27583a0841303b401c82090ae212ac0c5874a951f017401a4a658b2a298636086a294b70b8432580a7053d29662df86470c9202da2e2c4730b8a0f5a0a8c1b724e605423fac51f0ac61fcc3fa866d26a6136426983e10d161b1a176c4a510a21f9c21286510c4e1a2437b42e585da034c17249f584ba194483c49f18a6a02b40d84195832a0dda3ebc7d7222e1bda485c6dd0a82242c4f887a3867a1e8a0cac1950b0527ce532833917c527c636e91b093df161c2d049e3896e134a4c6c6530df125f62ea84170ff9242e25b890a923f159448ec4eb10a1242e99c84d30fb62132476c52b0f29225e29584de91171ab438d48678ca21be2424c4df108b1a842dc48238662208a421c59f10831524407483f907213621e5c7e508790f061e0801f079520f608380b29077015c2238389078520e624c83a0906f1bf437648358a7a20b628b85648f3f18d43cf48258cda1ffc2cf868f09a1144e2a185128fdf18cc3f74823867e0cb2410c23d05ed18ae31c8387083618aa40fc6c309fd205e361830c90230ed4405c4c309c520261da84e6900f1c042bc48038706109431648018d4216ec2dc805d07160f0a3fcc4c309c11fde29b91a88fe30eec2df47ef8ca218aa3f6c70103fe0dca3f4c46f07411f9620d87ca8fc30ed48ca47dd8b2600d23ecc53d0a1d1f5641891a68fa31f6c26947cd8d5a469a3e4c2c506991f1e9a984d30d16469a3e2c1ef0ad51efe246843b8c7a10ea3ddc5930b2200d23d2c5230f491ede20d83868f2714643c947b58f560d5a3d9c14305ed0a1e16982868f3f0234045879e8f634d4c40747a58112021c19c81e903351e8e0ef83728f434d4c8d3479f8b1218b23cac7010dd91e4e25c8510898314d426080e9011e06b23c8c05701611e3e20a92a507120832104c1110411186e03184ef0c3646040a947298082018c077878f023a490c394478f832e026a386c0f10866011408f40758a5e06c201fc03f07c60f5c38680748f1b423c3c5c3e321191e1e7aa85cf1e991e160e8812703011e0e325845c8eff035406986648b031604374857a8efb042c02891528ef7070c0a6477781e6011421b809e8eeb0b9c07384ac8ee7044c17347718b321a8a3b6c08f035d0afe15f82e88ed3452410347678cd20f0a3b2c4c309bd1d8e1b486ec8eaf12e4285475582260baa3a9c10505d51d4600c915e8e9b038c101474b884e02723a3c10f09591d168a484aa841315c410447438a621bb23a0c2bf05d5065615f81db03291ce60ed87388e7f130c8e4473d8cd20f1a39dc52508111ce6166916e8e6f4bd40f9473583b61562399c53109c1061608181848e57034c068834c8e4700cc1e2471da2f2090a389c50326e91c467c5815d1fcd1c3e027915e8e170dec1eb4709839a080a382c63b073d1bce166834c86ff0ecc323837f0b711bc62da83c68ddf041c22680b28dbf04441024695881214041ab4669871a0e2c351465f809a457a32ec3a109d6158a312c2a901e2010c14186248cb7196c0ac418589620614256465b8d860c2a312c08724ed047e043811e8c4306dc920461f81164daa30ec5372461186e236928a823304649bf461980d22f2a08ec1b7023917460db93bc8aa7002c2a9407780c201da039c06100e501d603080748b471a9c2d145a58d4e16920bcc08902f1091e0328246813f021c04f4265811609920bdc08902f50f5e03383d68137021c04d43d580ce0f521edc06707b5092e032824a84930194124415380c6054a0a7c063029d05460318150829b018c0a64411811a104204ec0870139028604380a08873123421c44d58d52135226cc6a909b1135e35484d689a71aa426944d18d5213422d3c6a70b4d167e353859e8b431a9c2d045cb905a1d4a2a4c82d10010e7e41e839e8a8b20f43c54509904a1dca282c8250e85140e41a93168a031ecc3d844fd8f661e7a276c7b30ec913ae3fc87f6894b1fe43f4449b8ff21f8224cc7f90fb911d63fc87cc88df1fe43b14425903e2042211c81f1011107e40f88028837212440544179092201a209c7f10ee9103e40b876c802b20dc00a440d906e1dc2204c8450dbd0e8642186de873f20ec36f438790721b7a1c1c8410dbd0df641f86de802b1c2400a41dd81ea01840ee43478d761b4a1a2c093233d0d0e049918e816f023c05b40b3811e02ca193c095083d0c8e04a842284af01b412b4273812609ca136c09304d909be049826e84e3024c138408180d20202058c08f016102be04780ae82b301ac0ac407d80d201f20c1c091030506060488180830f02440c3431f81264d7a18ec10d22b10c6e0058d4285bb002c69f42d9801634ea16ac00b1a710b3e0058d36854b) (q (ReplayFast.packedGroup 6 0x3ac475b8ed9036e01243768db50c96113c77182e704da3a842358ec1054e03bc6e7811e817b038406e806b0179215e225844d087e109c6d38d851b0215c41778dcb10ae451c5c3c0691b8209a242bc34f05a20a8c6e880691846037c012826d10ae2e1c1538eb7008649d404f42a780da01a415482a71d712e1e0348c2300da01ac02f8e9d1d2e3a7c74a8b87036e11ac8f64dd181be01a4012827504da373c74c82771d35372e225843f1b4e36046e591469b9f09ec1418eb49b9b260449882d311f135fe4d98d7f0c19372e06f80dd069a00426e4c44b0959371e13d811e9b874c641334dc181c201a401392a5002536ee28c8d1e9b6b03840678441095936ce0138017078e191c1e147f5878e0f0c32387f49b6312b432386168c4b037406782050416062c0d2834f0c4a3d3a6d7c06d20c136a687683f121e5369e0ee88ce9b0b3e240ee88cf1b4a0f9c7c88f8d00d615c47b08d851ee136960348ea29b470f7404d41dd8ab607726d0c3e11dad17ae2c486350b4107760ee83dd01c2033c25885ea9b3b163c2dd4d918a621fd26c4c6a10d3213ea3fac023002e44e40a345eb87b601a477245698c2e18542c785be89770aa402f922883bb17ac2f784bb0fea0f6c1ee8d890d2620c427585690ac6148c17780e101be033c03584b11fd241440af81b7007a07741a78d9105d642526c8c06d20c601ac6c6c5d11fd136266bd88e693671afc6c445eb87b60f7407080cf0bd612c487645eb87d20f6c1ee80e1019e12c488044bb87b60f7407080cf097617ac1f484b11f1d17ae1ed83dd01c2033c4d945e78bd61a642f344bb87b60f7407080cf097626ce2588f8689770f6c1ee8d7b07c6026c7c184bb1366185a6b6c0dd019e082a4d9c5ef1af60eec47388bf0d2614848cb44bb9af612ea3fac3db07ba038406787f492df3f240af90268feb12c485d46f1804e005c37844bb91ce1fd446243db87b612ec858495f92be3fec0c98f1692bf065c0c68f08897712ec1f683f10912123c6c689b31b2236746bd80dd019e081410581a706d6257c4b786ec92bf1bb4323895e9367363425d83db00d626cc0ae8fde93670f6c7c449ab82be3d824d2c06b1f4e05747b7496f8c6226ac4d989a50b1235b434948818d5a1bda0a8c2b502a112ee1ed849180d23b7a243c64b015a117a1edc4870922123c6bd83e507ce0f7c4d986931052209c418866d222e13ac6d0896f0a3e464c26c84d10aca1a2c25d83db02b622021edc85f00da01ac034805f1d4e1bec37b81b9056a173c38a83da9b4336846bd848f0912257c1ef83e707ba01a476c83bb0c2d36861f283e700d23baa6cfc33f2351367607080dd00d2155416e4d9b8cda1fcc6ccc51f0ac9365e1f68fd29a971af418b8d4a9b2b192437648799b2221e26c9c0691dd20f9c8784d9180d60f9c7ef815f206521e643c8d8d891e22026c5c6bd062a483201fc37b007d35fe35d8d889af735ec6bf4d8980d6361e26184fa9aff35fc18c806b1fde360406e80cf041640e46c2c15f10c9360e3aa90989b0301a47744d7d80d635f26bfcd7b217d35f627b88c89af7038406e85548f13057c814475b86aa140442947318dda14cc29a83c28c3f037c06782ea82f308f417841018c921702064c58f0bd1026e07080cf0961012e0258100801f039406a820a800b03540644003864a09ec00281790006003c39840058eb61d643c4872f0c3e001404d4731854e1cc20a9c1bd0236054a6bcc063038a368a1c8c3910d4535de15782488203040403e47b58f6a1a4a6bac1ad00ea048c8e64d73870610943134d71884a1f9a6b7c06b02b200a40744d6d90521ffc2cf4d6b8fc6066a6b4c4c31acf1b0c3514d65809a01fa6b1c4c5078935861cd8d598b12167a2bfc52f0afd2036319853d1ab21a3c345880d0c4d356629e863305da35626a2c58f1a89357e36184f4908718ec32885891086189a6adc13d05ed356628b853d0a151ff632885a50b121ff420d86269aaf193c2c686269aab192c056829e9aa70ea41dc80348173006c05c4d4f86e20b4433e48d98bee23626a6c6b91a971bfc3684d49a0ea3d1c13d90869a8f149c09889e29a8b181c2dc4991933614f44c84d43891619ea6a0cd411dfe10a477d4d41885e10cc7eb4d3f81b603342584d3d8e96159269dc4a10b0534e688b86f89a6f12642684d358a6a116a699c39f1a6320a43494d0d811e024c3248d0c9a5f1bac14f4d2d811e02442998143035d348e04780911a4534ae35f84fa9a5314ac3fc4751819a1d42693c7a106f934962c485a09a2b09740498d151a4a063c0c98f6a9a4b345404780931de206347894d238a5e07fc0d647c78a3e1f1a690c37d26a61f323e3c6a507420df424c87c69a3f12e42694d1d805200640a34d1b8dd606b268cc3830e3219ea3cdc4250f35207640e83829a2f0e0c20f859e9a2b023c04980911e0a3fdc0cb8f649a2710943144d11853e343e06c80cd05d5343611e82a08f6f1edc3144d07908e1be262ac33318a919fe1c187190cfd240e68389af0c7e240a683c6330c72241a4d4c5fd11c9268e4d1863b0c6a26ba4d1c9a30c6626a265fcd07197e3db40c98f149a0f341c7fc4d0b8962116a684c0d9019a0b9a3e8c7d106f920e641c84d08d931a943644d079ece065c7834cbf831a063c7794c7783263c62161c2c30442) (ReplayFast.packedGroup 6 0x602228c18d0316058407a8069059e033c036806b00be005c4af900120123e6c80980b1036e11442238453202a0e140468463200e0624154923e83e71ac4278849b0fa906ee0f981b700d606ec7f08491017a058403482cf025e0f746d191470ada1fd431281b110c507ce1ee80e1019e12c424880bd03e61dac42b92f300da41843c58161025e0f7407080cf0312218c25680df019e27c422682e70f19215e24880bd02c204bc03a87f510c507ce2ad8491017a058407a81f30feb02f43c5c18d03160374011818120310f6e2b083da8e9f065c3a740158116085400a474f81de02723a3c6c306211cde01380170a56373a392c5b90e1b1a84272462581c2033c22784ac8c4301b435f85e88ba70f946d0457b8a6e038406e806b00d2009c011869f0d2e093495291cd09fe13bc2a9897489771a4c5ce867a80e71cdc039447181c2033c6d8440f8506027a1c2c7630c3d069e1ae861e830b194c2e941518d961a4a05ec15107ba009c0118017017a14b4297852b0786051c0d340bd817a05441ee80e1019e12ac2248185034f01a47518f8907c63e120c2c1510dca1bac1ee80bd01c2033c25586e91b2102f60a880bd0f1606140d3838521da40cc2b088ce870b06140d3853717d201ac20783e70e8e3fa20d3c0dd019e069c10241858046005c297852b028d054605e853717d201b4035806902a20614392878b070a12442388ec11dca3aac75d80ff055213bc42d82ef1af23adc8ff82478422091a1c2c725070a36bc29b806b21da423c7ef80f908ce0aa40e282ef209e00f425d86252066158442e862089770374067805f0af215ec3808203031606947a7808705064ed21c2c7250a6e2fa4036806b08e20f9c8318fe9212a0bbc0e284ef01ee414442d8211097506160a880bd07ba0384067806b00be215c00588591b4606141f183e9070a1c347b08fc11fb203dc6e382ef22923ed42568fab007a109c22681bb1b963c02386c0bd0fea06121c2c53717d20384067806d00d63dd47db905f20ce13bc1c2418580da41840358fdf02a206148474385895a0e144c04185817a071442b8da300160f7407080df019e017c01282a90e9e057c81991491b8e436c0c28db5095a1e0c7a790e908da09b4386885f84f641f23a7c2a910ae03dc05e81c50e9d216605e853717d201ac85887471f91215e05e80691dbe01ac75587f589de14dc6be4385890a038406f80dd00d2371c177844d054623e43fa86ed070a4b3c13447f58bde1b343808983126244345ce86928f1736947c483e71f191d1e27788c882a302f403481511d961c946e083dd01c2033c25890b10e4a14dc5f483dd00d60f8c7e490a909de371c8a4896f10ed1c9642b90b107ce42ea153c1f7054d054605e815106d2187a174d0db07de43ca0eec3e307d2439a0a8c53707ba07742be861f07ba026c1ae82e902a2103e29b8be900d601a47588ee51d561584277897682a311c429b8be900da01ac02f83e7206a418c7f490cf01ea057c277885b02a10ba61ee809b092221e487642a780d2462477541f787ce0fa488041dd9b821bb407080df01ba033c1b3820b0af21d1c32582e8817b0f7406f8d851b4e02f415381dd07ce0f8c20781f70e4a42ec8a885828e4b0f741f383e3081e0a9c00580e101be033c6c684ac881f3744872856d21c107de05e81dd1b0a369c15381f707c6002c1ee80e101be033c036806b00be00943768dc721ca3f6482f878b0ae236d407b82a9206212b486f81b7084e192c227846b04da3d2c6c1907a83ef0fa41f183e700160f74036806b00be009c00b910120c6438485d8fe9212a1bb417780f70b6236cc82883c51afe00f4213864b08a63d5c141885f1b9507766c28da7017a0a9c0ee8daf1b52002c1ee80df00d6017c013801721623f7c87683ed01f2436c6e882ef0b06413c01e87f50dda16c48a883c51afe423c2138c150c96114c15490e91e9e118c42c41dd817a01ac7ef8da71b0a43c42b8903302be03d485881dd03ee4f0461141f780d63f7c2b89033036e057c07a806d20c2037c392840f03ee0d3c3aa85d1211d371e07080cf1b9136368ab82e69b0700e46e34d8191c60b4c45942a78e020a9c6c0861f211d360638080df07ce36042b7861f212936066c190fe854f0f7407080cf00da01ac02f80f7054e0f9c1f18d811b1a42fc87290ff1fde0bbc2bb84ad20a640e4213844d007a06dc6e58f5a9b1b01ac2b9856f1b1a40d26c0d0650ade418a153c2a71b5d308e177904e90d7070c3a7486180d63f7a153c2a721e215cc81942a780d617447ef40bd9b4e361403482a7017a3b7a42cc28310be047a05ec85700d246246c080bd07ba037c036806b00be009c00b8eab1d763b9477583df08ca3b646e882ef1d6e084442c85830fea1bb42d89151078a35fc760842708a6192c07f82a91d42010c1418c2310bf21ac0a588f890b301b40348ebb042201ac755805f0e021bf42b9861f1d623b040db80fd0552216412392d52546218442f867323ad216615481b700be0d44123885923e9374e8dd86928feb009c00b87f49ba3009c00b84dd1b9f14b41e1485780d23b2a153c0691d960f7407080cf095a369c6c28d8110ae0a9a6e5c2a904220a0c611c11f013e0f3c39692d504910a9e17784270ae215bc2b680bd07ba037c067806b00d2017c0128edf1d56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18d43fe41c780ca071a2e9c1c50c35126e31a849a879f12141e74209866a0822207c043081d0ba61f485d283bb0774174474f8ca220323a5c6351ac10bb631982ec845700f411547498be63032289c4bd0a251d1628b87d88c3b052430e411982c20462243c535090d072e0e581588e6f18cc6ab47318be2302a378c51f13c5002e00591768af702240468db91b6e022c6d6937b1b564d346e2869d0d2e1bc208dc1870062484407292a503a60042013c02501be09cc01180dd239a493c0358069049a07d408d82cf004e038495282d508d62e1c0368263055215ec16e855909d206f400892cb248e4b9a390c1d5034d1c7e37e83468e2f1a3c28846f18b9e17b446b466385a20dd2330c1ff0afd189637586e709be1a6c36945a58c76167a2bac7b1234d15ce240857183b61552284c2151aed13c64f98331066a29ea266c331066a29f2221c5190885126e1ce85a48923124424d863d0c76326a24dc49119f2190465044918c6618dc31a8c9c88e32edc31f8cba8887149c2928a988083010463b8ffc881b14ac27042a78bfe0a9a1edc5ff0bf2180c67b43cf87ce11421e6c6530ca231ea1cdc6c10b1e178a1c2cb2b0bee2c920fbc1f723110d1677581f783ee36a21a1cb23054f180c5bb426d873a0e6c58c422f8be217fc2fe8c7e845b31e45ff8c7484430874121421181e611a408f42098a3a46f20ddc597006906ce1108344834f04ac8e641a188fa15520cbc66101ce198a0c6c5871816194c4be414b857a095a05ec40d0ef1027e1bd8465086e01143bb811f0e5a052c94d83d4807719042cf401581c2033c03583dd007600540c683e71fd212c400a803b017a0f74035818d07c63f641f38fe9013e3c0409781a11f56065c0b0807510c506861ee818d00d60f9c7f483e31fb2371c034824d2291063603580691d55062639685090459053e2da82f6829b14c42724135834202c208ec5190972134207dc63b0cf503d637b9119234d03be38b869280e71d2c2b5405f899a1a8a00ac0150c4a02f2020c197031a3c3200ac0bd022e00ec034804100e63ac40db801508ca0f3c1e6846b1dca21f443b814f1dc626cc3a4841d10ea4b1c76c8397008e21cc3a784431d4100560208069017a01cc75880f5007621540db806900da3aec08b83dd01be033c02f811d0e9204d493880fd01de03ec7728ea11d82027c76c837b008e005475e828d05cd04d603680691d760aa415a8ec1034e3b42039c04101ea00ec05e83dd00d201cc77283df08ca3b6410881b30312045c034805f029a49c43a48087011a00049018ea11dc6111c09a41b380d2037c07f820883130f74034803b00e63b941ef8ed903761cdc05e812f01c203740e28d93036606220ddc0f5007601cc0348ee5017a045c0208465037635b2108c06d00d23aec06f82a90413454476041bb80da01a475d805f06ce0d7c7608ed1055203fc0e1885524e101ce020803b07ba038406780730961026e1ad856b09d61eba039c0690ae22fa40398ee8808301a421080f5007602f409783dd01ba033c0ad8eb100823b641ef83e11dca3bac04d820b040615dc2ba857109ce2fa477484ef12c60e5c1cd895512f6191c89c409b813611c48a4404180d202f40ad8eb1084203d409783dd01ba033c013801700820814105836b06be1cc41ee806d00d61bac6d984e103031a6c188404187ba02f409780f500d2056c75881810842038406e873700820dac2bc86ed036736cc3fc855880830f7439b803b00d202f409780f502b63ac40c08ee508ca0a9c0368ebb01be0374067805f004e005c101818b03121b9c8a88db30b623b0427087f9078a0aa407f913b084e114c6e68ea10296021c02092b4831300ec0348ee508ca01b475d8421017a045c07a86ed070a15cc7608be91dd20aa407f81c509de216c973418180d210846e3818081eb02f4034886501ea057476540f580d63f2204fc0e1019e06ca039c4ef10ed00ee85880730376423c1ee826d00e602f4248803b004e005c430815d022e027c07a8daf0552062438f8721244a480c20686f1209e084412485c304120f1c2cd822e841304d41dd8610826b033c013801701620f0c0c5813481eb01a416783dd01c2033c07a8da907b61d1204fc86107ba027c6d48f4f083a057407b80e101ba033c036805f20c213c487482a903120d7c38f8721258e08243b590f0813f218408b815d01ee00ec1ee8daf03121c7c3909243258e480c20686f1209e3d3c1088027002e027c1418427045a166c1e2409f804a027c207827504f6126c1a190408ed7071461446f18de2133c09b449b80d63ecc82681170ef509b624880bd00e609b424d862582ba21922b6c2d3066e0d6a24dc06b1b2e3f72136c1bb025e0f7407080df019e00943c68da30aea139c24d8625095a191c325826d0ada23f447b839b21b515b642f8f4e88e30c6423844f181ee01b40358fdf20c2432c154886a89370f7407080cf096201a4167914888a311441f683ef21dd114686c83f121b90f6e1ee8da91b8e0ba20ddc0df22a1060607080cf229212c207acda9089a0ba2039c0bd092201cc09789a510c901ce03581bb030201cc0db8fde80e743b424880bd02c203d401d83db00e504d6267813487b7156c1ed4181837602f406e8023031606342288181202d114605e818b09220fb422880dd0046) (q (ReplayFast.packedGroup 6 0x444c01a813b09c115ce2b985550a9e07643a34e83847a0a8a507c0ad1a6928365068a150a86283a740c05b0ecd20de29788369cf704943514e79839a0d3273bc5350f050e161c28b289ceb0cfc42a4e7380d603741a683089ce314bc3ca4e6f8d5a2fd220cc41922d539ae37e91b888331e3c20c91749cd312e428c8de498ef100c63b915e9ccf185c860462d84b218b2732c44b0b0518b6203862c9cc316243134e5f8bea340a72ec6010bfa2ca272dc4b7169d39662fe866390ba37a419e86629caf1b042f24e55897212dc61c497b8ffe25ea729c70103fe14bc2c14de59bca0e1a728c5370af9393e35a88db0ded392635c86fd2385151e35a8543097a151c37b4e458dfa34ea721c0d50ab1390641e80749c7f14cc2704d719ae2449271ec58d0c5138ee35f86a3037716540dd4e399b3600d271bd23d0bc52efe2a18bbe9c6b01741e28e338066090a46dc8db09e521ae356886a9c63147c5a04d398c6a34e2692c05d0e3931d61ce8c9d093509f62648a6484f3190c3538279073e0e1c63a881b083619f413b8e1484f309e440d87ff23ee349413e8e149c5b03fc33982ad23d534e6363912f1a49200e401849a903334e440c4e27862a1ff2712c3150c124592710c6b5097a150c2a386fa9c3f15243984e1b82ce06aa70cc60902d12f4637f8319068d247e48f86fa8ffb050c179428184520bc213cc5890cfa09e414087fd1c292f3e5e786330c7218d45e84e178a7a150466240798a7a01e2506c53d0a82283242dc85b1c2b162431446818a3e145c65843d387a61a02708ce0306a9344e1c185891a25383e23f8391254938366b886269c1719a41e24e098d4e31d2703c0d50aad381688d91a68933126441887cc9c071c643d64e01899244f26ffc111041637ee07284ae9bf30b4c5844df7880e473a6fac15b0ac919fe16983370cfd37ce1698b0a9be31aec6f7c3150da937b623e84149bd71324351447788ee10526f4c6511b692076169881c9bcf0c541794de5a34614326ccc1ef1b31378e09f824105ed37866558057035d20e61cb88389bbf0b4c33e4ddd877216f26eccae305a62c326ebc6e706ed37561cf93dc9ba319441698db498fb163c63e4c8f8b1e16f2630cc8f18c1373e8cb91a6995706ac0d781030165322600e80330785318663085210a2e321a630cc890a3632aa62dc58f14c12ee662d852118c111c623886330c722ee20a8c15109a9342e0478095019a036c6854dcd8a3e13626e5c58d0c9e18a2693c6a51a4d37260a18dc78a66139a6e2d02f219e1584868476d81221db26e0c20b0359220632888809763102c3a74baf975e18dc31c863317612f165e28ce90c722f1a5e2c6330c7e2f126d4cda90c7218cc5ee4bdb97b618dc31c8bb297b72f6c3228ca29b73181436a475b8eb61be26dbc543110136d65de86929b67194c2fb867a9b63094c2f449a58c8e26926d7c1670a2136b632886270d121be26d5d31507fd36a6682863f17b5369e2a091be975f2ebc650864517b136961c48322975f18f431f8bae9b47130c4b74bcf9b4618fc31d8bce9b4733e43218bd89b43014c0574abd8a46145c55e4d9b8d82165c3514ccf8a8614f46674d979b2e337c28e8aca9b2f145c2918ac09b231a8434d8d909b27145c51e4a8194fe145c5404d9184a617b26c6c4b3234d36161ca84e49b07016c1e24d218d4a34826bfc6bf0d4535f62948a3e9af3017402c84e499ef196467b91f918412fd631a8bf51ab135de321839e9a6f34dc40240a58a6a02926bac4b9107135ce1ce8824991f1464292851f191d327664e88049adb150437b4d618a4a0e0a20bc417104d1f762c386af26610ef62e085bb077a1f726abc6c1061d20e635488389a7b1afc27a4c9b8d5e326a05bc055016d0e461c7839099ef163432c862699e312d42694ccb88fe17b2664c055016132e608380b0996f00ec8978692993b126426c4c9b8be61b1a63fc5411b361bc263ec6bf0bc531ee2a08d3c98f319646104c7787f601442014c758b1218d4614d17b0b41308e2c486351ae530561b3915f018927ce06980d513e5287e0f481e3143d304635f85ec981b24742b1478b8f162a0a605c5431995270e0f489c297ff00c49524bb78d62349a5cec02f006209cc07392a4970f038c07289f294fb132401a49f9890a19ea401c49910091c5e38b86850d0e18b46b885108e2f0e1c40191a30e2d27ce139885780664a922bac6af0aea1cda426c5f712ee215c42649a5876635124c1c111096126062c385f10c76345a4bed1f712f7206c33d49778d66194c37b497580ce047a4b1c963197525be35d84f492c7194c65b495f8ca2196463e49558ca2196467849318ca2196465c434589961a8a0fbc1f7068923f688b933891f3150c664481f8996055440f48f781fe1c4a43ecc111d9521e631a8c4690ef04c438d487585c20a8a439c0e3041521ae8dd91a68c5f163432c862e90c70cfc60e4861894215e242fc3b30b7d217632891d690b7109442786f890b30ef411fc23f0b7d215e9a9869290ab194c610407383d201ca406c63b08111ff642085a08feb18cc67e47d98d5a44c23eac2bb05d51ebe41486c68f1707944fc477b8f621fba3bcc6a70ef11d2e2ff874a8ef318d42c488028ed7341431d8cfa855714bc6ba40038556000a0c6c5f10319061635981848c37) (ReplayFast.packedGroup 6 0x23c016864722d60d3477d914892a718ac06b80cd0416080c297876d025e050c4668d0d03be264448183310d4a102448ac5011d712336466899091b325644b2851b12a5233648a888b123518ae7fd802b22960064121914b1ff60a1611489910d4a233447088e5116222ac12e88d90c060ccc45d89a51186102c142851b0ce218aa8a5cd0d1353234c4d489909c1b102c31b8e0d0a15451e18a916498471a9c61151438c9644e25e5c63f179511462f783e908a126464c888ea8da31af406c80cd011e024c18a82eb22861b424c8d147228a451c35e85ef062a1b4406d80d901ae033404780930dce1bf4332855505d60a7c06680d905d622dc45888ab132223928a3c5ef1a95451606c80d70699422e25e850c93eb191c68583b31d6901ce291807293230cfc04982d313ea264484551438dce0a7a1dec6470779450632385b88e1b14c41dd870d0fe1210e22f845b072a101c4214a819502148c28e8c3c847f19241df823e99b70a8408280b0957b2af4563851d19b544ee19d8523073d44de1ce8d58a26b07fc2be5133889a1e42897c63b0b0e345a893c6c10621449643392c30bd5107e168841ea2470e3c952511b9cf600d288cc30b061e075c7508d6902b11c8e00e8722a1d30cdc1aa50e78c9208f46ce50e38c9216ea86fc5310776137a86ec34500693aa60308ea8a1b31b8c14e8f649d53018c0338ea891b71ac429c91988df71ad446d86faa1ab3bec1c48010a1a334a429590cf80b6137a865c4812625427e32385c09b5b14cc272484f8be2194c359919a908f1a6c185407781da01da163c2c704e51a16319884f084a189c6d68685108d213e42783830d061be27b8c53109cd3da62bc81110af93bd63548527073d063e77a8f69031e3dc2207c40f16ee2e0c2f88b7c881f103c5ba85f716e1103e2f985fd16f5062602182830312103a846cecb02be3f227e0cfc102be3b02843c2570606471283ec02d078941ee380852b0af941e636286169d5f3abc0af8f9e9f3306e47cc5073823607d2836c113095941961c0846b07ad418e06880e509592a1600d8a84a0c3022c0448f04950b00c41e249c1958a27040f78a84a0bf07648a15053809e4146069915e83a3049c0e8504f81764136189805905e520b629c882c892b118c24a41698dfa05a236ac6bb0da941262fe863b20871a9c36486891851410632989ef10aa1ffc6a7c33d1036353a81fd1d71b6a3f8619e8fe0848b0cf4122830aa05f132c27d485590aa4b0c398502986260bca80cc335073d34ce35283350a5234ca7fdc31305e1107e2c4841f084a3fec2d0497d92fa189a80bd17509e9405602e8eaa8def1fcc42585630cde1bda689c6a71a253fde7fb87cca0272c94593864f1651171e2e785c721654026049808f053622aa1eac46b07020f521b2c3650dd93eae0358fab09de40ca7e5c3b50c923512124d1ff04913b36290839e897f045c25f84f28f133f2c3c48ecca00f0f8c8714d8d8a3e3632759c15d02b63aca800c06d00d63ff634c830e9ff73854114825905393fde414866d23253f8616883709fb30ed46a248618a5a21820c6c6b3031939de0568e769c8b14b47224e618c6a398270ac6351c291986380866090b3192c42c4d598c6a35623f8c6470fe1103e078840e9edf19247b741cb8242072a607c033181d027e031809e88b3018c938445788b21bac22b4d778d4e35da7e9c2e105be03a27dcc51b06f93ede02d9191028d3ed6026807c9f671ac43634fa780b60f0a7cdc2290b4d328e7cd8d050c7a328a7cdc6330c6e32927becf7d1d9605747e4487585460a8416f82728147028c43a4dc18122023c6e0475b867e1d6a75ac08f012a11720eec1dd1db23ad47754f8f82aa13ea7c5c155061d3e1e88390f107d23ba27c1c591075e16e24acc5190a4a2562001c0f1000535d628c8d749eef1a6418645e18bc21a8a0edc1db06992ee65dc851f0a4a31727bac6c10bd13dbe2c982370b7521ce06988729d2307248e64cdf999e3a4466f4deb8d8637aa7b3c1b1035a04e47b34f6d860a1a8a452c269114a07e27b5c3af098a13927b3c09100693cae839908504f63d0a6e0c0cd01ae3702755c0951d553c6e78d906d1e6e09fc8244f1b9e3609dc1418f2a9e373c6c13d90429ecb09a40088dc304c13d86579852515e93d6e28f856a85c7033406c82e29eab043c1054f4d80a201fa7a5c2ef218107460e88158857f1cac15f48a5a3e6229413d82669e3f08741384f179356283278ad1a30e893c4e01381ad0362024478481232622016c0088eab871200d2751c3230b220e242df49ab9d563dc44d58ea29d573c4c75581611f553c4e0ad815d1d610b1616282729b8747cc6e14f09806600bc8e6920901ca3bee95280109de70e3c1934ef1861e0c2c0eb815899ef18dc67b4e019ace0d147004ee38c9a475a76bc2ef0189390e0688e429da31cac0594ebd8592095a2e8d03b1dd6426c7f885d120cd3aee3528d329d730cc419f83568cb7196c1844eb7a07243441a890989d6b0f8476f4ea7a27a04e41794ea1861e3a7e09486a29d3b0f941f88ec69d3716ec2c8859305ee3a6609c80349ce701b406f8e728ddf015c3774e97a216434c37a91069d2b005445c4e938596095a702c6ad1c0903d635680f49d23150466343458d860d12743d09f21aa0d4481f4e858a66))) (q (ReplayFast.packedGroup 6 0x213e31d884e800706fc00150618e0244d2452c04f017501de91188a4807300e403b48618dfa2182716c1a52299363604390609a77130c8684c858d2e1a742f48196820f041c8994c0f805a303a5dbc6a9176d027e1ef809e90b718d442d4573890215ca63ac4691c5919fe31f867e98db149463a4c658a5a34ea3dfc5210f7d270e632854118d9040e0818790826b040c09a444780b246ca1f0c0570712111c1e2437b87c20dea483c69b061d1f7e4838c8521b5050637e85788277050409d81ba8f5714b432384a107661152282cecb063a42ea279c4f303ca07bc54344f3938627f225fceb90f561f3204dc1e9013512ce259911483db087416341338c9a0e6a023c4b70d62147c8d38d8d1052209c418866d0fbe13ac4f1919309e612fc2b18047036e056c09980fd0a0a07b26bac1cf1ae9432e31e90ca9c37163c064936f0bc51fb612982268fa31aa43e841958e0214bc0ca87ec9bcb14740b88de4977b2ef43634d1f8972347c286812f1c35465e0f18eb89ae714946b94ee58d523b928c7c6bf098613d289ac52f2269462e19c837ca313150c07a50ed83c644543d58eb8990b32148764d059ed212b42bc4d038c6637a2680cd011a0619646824d018ca2194c680498b8b2e09ca4bdc63b0ca225ec6ac42ed8a360bb2164c30d061e0b244c54d71862a0bc22d8c5b10c21245618c82f090d7102c6b8862682c7018c03081628abf0cfc69087cd10d620cc2af89149c7b196471e5187867e4ce28c0c2ef061d45ee1d9909ea2ef45dc5268331149545de19b833314bd45c619d833517293cbe23e8f2e907f1aa441f43999a823f52136c26d07322cd28b7c01d005e051a3a6c0d30e99458e017803319120ef41e34399873209b41cb8b22a2c304fc09c81baa2bb016c39e426d84da0e628acd2a508ad2e363288e1488db11b45c6405580b201540d7515384ba267a8a8c51d0c761fa253ec12514f91e6e314879b065138e65328e38a29f1eec11e875c8fd30cd43f482089973014c65c514d820602c602980b09cbf081c8134cf59df61a8a2fac5f50be217e459145f5964a17fc5b843db8bea2dd2116c22d07b6397c30085fb19e9397e1ed8cfd0b360f6c72f514b806609c238ac37b08e61c52891c02f0036090a874c04f00fd438619a8d26a197123433d4d138c6a344a01dc39d007537762c786071bb941be374845ea09b41347fd504b847604fc17b504585e2205c11d815500693e6e0f187b49edb1a2c29387d09e73094c17d90d5068a24da192d0a320ea0c948074e119c2219f20b9c31306e20dcc0b9830a9e5f0e249524f1d86720cc453448398c7a20e2772c5271dc93c1616990e89dcb04c43e84bdd97ba2f342468bb284f709ec79c8f1d04ee3cba76dc6e706e139a6250820c998333042a08cd89b97385c66e4d9183aa47326bad1830aad346e34d830c9a2b038c12b4c85920e0fb476f450f8c9612b2176c40b05da143a60bd0cb1d192a3e0368994949f42348134a0f8986437a4d4c1391041267e3198dca8fc30ec47b8475d8c9216fa3acc6990d361f823a4c395080e39da397c33315f1141e17b83951f35119e19b8d76882308ec0a282f6815f1ba4373845508ba041c05742cd8d5239a20bdc64b141d03ce34c830a813b0b3460b4037888e3692003c46701e610bc283817b0eba1d6401b872f0822001c04e427b84f641bc13f904a84f70a0c13d9044845f1ba40d8422d845a1d241178c84932b086c49b4991895a25cc258864b0f291c9e20987269317471412b405180a2457a385c46507be1c2a4b9c4ad0a5a12c24acc11312b117862ef85e092d336446cd496788e6173c1eb496582523db24acc2c12639254e086808091ef19cc47b42b181160ac495149378cd22a3a497c1d902b124ae23e9122920f241c76c83e721c1241e1ef83e31dc923fe10d82f091e70bc417988c380b2051a431c33f15e917164318c5086f70dec2e248ab80ba0f2224ac42909291c4e158871281370ce4291809a80e70ce4039488d911a228645081ef03ca28d2450cb0d03c628fa446c9d7139607a44da4889a6c62bc23e3c3370672293a315c3e707be3b6a237c4c31afd0a1644688f2804300844d4862b1322023c0148019012217bc2378285132a180c2fb8947131636746478d1b076a051a237c9a91a1a22c431583a0804322c43158021135234341d0c08f012206a444488ab1a2a2382010c9a90c562644010808f005a0064015812f074211bc4508d0d1ece050c48189070a5e25cc19987c7133d11be1d089a90c5626440478029003202442f785f708de051c68d8d0d12060a146ce85c112d223fc1ca83331ae90a164d48d0d050911be0a18888874304bc4d489910d4a00a400c818b0a3a0cd40b881471a1a240c1d0846f033a23644958099118524ae68688aa91b3191c46c490d874211bc0cc488d911a24fc49b892b121a246e12e818f812a023c049809101323ca4782840b02e2248a020c041031d244e1da8845112d236629883bb1d6923361da8764901314ac404476d9236244c20589228b3b1674693462b8c56035c066820b040614bc3b6812f0286264446688d90bfa2654445897291b326244458966919b035c066862b0406082c297876d0286256446c8d0d120604bc46689910d4a254c49b892f11e612e419987d092b3036c06c80d7012a) (q (ReplayFast.packedGroup 6 0x86c03483f90c0e17642ed80bb04ea079c8af8321019a034406a80eb022a045c04f8f571f1a1ca481a41179bd6437204fc55905b6027c81e8f950e523d7a04fc58108d219cc1568345022e40e481990311e32027c50643459f021bd47c84117836e045c0ad888308b10b6e79b90210e523de212fc06708e64a7205cc4bd185d0286027821b03ce457c19080cd01a6314c36080a1060202e430385d901760bcc08a8f9704fa243205cc301009e457c0698c530d82033410d806905e604847cb8035017209f20dec38f14c90286027915f014205ae086800707f5028605082fb009e457c0698c53021a0354068832103ce05f410d86070bb602ec0de86e70dd6160c0b5855509ed05ae2ab816a837b09cc14f416b9fe63fbc37a8fd0822b1b8c67740a1809e457c0698c530d820284179931106190286027915f01a6314c08680070142176c1fd40a1822a013c8af80d318a61b042e1810d01d60c840f3800707ba01a45e980bb04ea0bcc18682db02d60de45328c0f071e062c77c80a11a820e6421b8fe4814302847f48f390e5a4a6c1eb8fde82d7013c8af80d318a61b0408680eb01aa033419081e702fa086c48685d91fb63fac7e28f031f5e3e847fa8fe3037a01140da8469055a25d208ac04f22be034c62986c1021a03ac06a80cd0642079c0be800707ba01a42f785e3022a0bcc2ca81bb037a04e40b541bd884e35041938fd5086e3bf20b5c5ef009e457c0698c530d82043407580d50642079c0be800707ba2f4c2f180bb0b2a04540de91591f460c9c0b5855b111906f619081e702fa35f208aceff010e04520b5cfa31e72124c3e9929b02d619e458a8a0903c62a820b5cfc71f7a0dec7dd41159f523fb47df8fdd1f3a3f5c1568067036a1c52031c64b1cd1001e027806907ee05ac010915f01a6314c36080b9132a018c003812105de3f22003c2f307ee05ac010804f22be034c6298f99114a018c360806903ce02e44ca80d501a20c840be82fb1e6a04542ac8006822b0fdc0b58021009e457c0698c531f321b04034821b03ce02e4190825f04e62a5a003c2fb1fa20bec08a83450bc204ac0de80411f3e3c047f380071fdd0d1681483451f621bd47d64345868a3f1c37a8fc2868b19e41a88b1480c7013c8af80d318a61b041fb816b004201a40f380b906420f740a48063068a177c17982fb13162a5a1a2c3f7009e457c0698c5307ba05ac03480210d8202e403188a5176e265408a817d0bc61a8c1a2825f02561fec027915f1c860c842e181e700822ad484790910ba6426255ac3f722ca0c840d4864d23aa160455a8e0515952ad633c832103522ad455f8539217d1fee1ee83f702d6013c8af80d300d2008462986c1017226545db8063068a1a8c09591d5009e457c17d817d064232fc0d48e430b02371451f40b9a2be034c34e930f0bc5018e027915f01a6314c360832103ce05f401091d500d2265473d858f0bbe0bbc09e80b9084e409c03181b7218642147a190bb055a021c3fd4bb7a6f6013c8af80d5067a43540698c5307ee05ac010806903ce0c840a4931f152f1b041cd85e3061a265405d86a105de34bc270829f0c9602e254aca9515462a5c2218bb69e731194234846321d53cd63608d2b1b123ce468d48a5a3aa22947c64f27809e3c9a452c8a523aa05f481a4ac797062bb41698b16914b2b1c452804f22be034c6298f4b07352b1e13a8f9923aa2b1c0f383211f7e1ca479a4ac79f323d2c13a91d5158e3fb439483211eb12b1e8ea816b0ce209d4814832105e60bec5638b149f330c041794f4b85964c7a793d05104ad05ae8298c53263e1b047a5804f07363c9c2f180bb0dd6192c350859502d53e5e090882b02b13c9e1cd804f0176079c1908cee9afb0ddc3738cefa6f60a7a64ec583039e15e260bcc170021326626d916c977b146c2c6864f1c1909de363882923ee2ef413b862888631ffc8fb839f1ab210c439b42af8a4235f2132ccef0a82334210ac215055e09920decc99037a06dc0e18ff8993332640da81bf1f4932667cc8f9697ff182c36a4ac995922a842918c9897a7181c1cd4bb381a203942584435886a10a4313490d80d2013488d48f7845a183486047fb88d223da3f4d1030ce242523ced20903511d8608984b08e27022c0438f268ceb14941ce8c9d0075172e19c890c88fb075423e856b97fe473229fc53f193e19145e9453f8c8619045d9453b8c86190456d442da1be1a843f8432f8d4e18ec80c432d84b20cb2195c79d0e89059631d918a82c740dc41440f983ca1a940b882090fd21d843af84ed26a6172c8d192e10ff6469c349816302ca46fc2b5868b0d1a19d41f880f90a7e14ec288832b065e02342168712a0fb006483e51338c0e36723dac33f0f69436e24780729de7095c16182bd0535064e77984fa8007064c00150d18986225a7b4cf69040615f281bc66d1b7540962918d26959314842948ac88cbb1bd432e501f85d60a6a7e7c1e91d713dce7b98eb31f5d3d267a4901f0ce240da7a4c6790cde4092625c33f15fd047e59a863b167503c6078811e958f0d447a487291f9d21e643c8c4a945307bc0f18a6a9447288c5158635145d288e31d8633145113ce2798c4b158e078c5114dcd8ad646ac6e64ddf8c7e377a6b9c6411ae535b60f784be87b717e41ed462b8d6a35b21f2c3e50c55) (ReplayFast.packedGroup 6 0x345a46ec5230d91236e02e866691ab35ac288488589862212468c66709c1233e46785290a463172467ca910a422a322edc4e505ee175e26384c5047608d401a44378bb6175c88c443381aa03941014429886610dc21784291e7910de85284371e7d10ce7a090b70866429a067c0cf035d232e41e85829193050c3d98dc7081a01746b148c58a2e236a45fc617117305ac860438fa2de0bda00ac015071d0b6e00a82da87af00541eb4117802a045a223c015088d04ee00a813a832b00540ca48b3802a453a457c01522c5229e00a9044914b005453e41bb802a06ea442c0151c75220e00a916090cb005471c4849802a24da420c015202920ae00a8958813b005404e47bb802a1eea3fdc0151fa51f5600a8e9a8f8f005475547bd802a3d9a3d7c0151d4d1ce600a8e008e2b005474243bd802a0ef2365c0151aa51aae00a8c0e89830054260468b802a1ce233cc015227903a600a80e88ceb005488f4035802a00d2333c015222514e619c81e306b512ce29c84b28c431ac43d0461f8f8e29dc19d8b968b4b17f436e839d0b961a243458d370b49172e6b987ae8aaf02b473b81af080e36ba20fc64b015a0a82156c7190c76107c33e417788160ab20bac17502ee4862087cd731a6103860f185ca81bf0b4c56c40dd8ada380c6ef40cf9d2206c2036c3ab238d01ae00a813f1d3101a608787d4804f094c72b402582420562011ce9f02b100566c58014802f17c48204015804a0054036806b0046005c4678865002a038406e806b00d20c4c30f8557119215043c44017804a0054036806b002e008e1b383630611005e00b88c50a560054380886511ce009401380df019e01ac0348a4f11c60b9c3b18d950c62234472c88dc802f005418980150046188400b84cf028e07fc33c88648c432194012801500d601a47be83671355009674a80150626009447386210cce233c24280dd019e01ac03488650802293c7be908d072a08140978143118a147c6e64667890a17bc33386ab10ca233c06e80cf00d601a4527908d0d8e081441887fd09d63d6c462466786260052310c8e7002a00943108e9507e62194189806d00d601a47be8675120e225a310ce9500d6238c33388c917d2362429b8621109a2352333c8e300d2445441487ff0cda10041ca8667110a1c5446283b511a217f46ac88dc8ccf0054218c3130ccd00960348e9508061b2c4738e9507ba009446884310f7a22fc46588e311ba102c2ba47bd802a009c396c64702dd009674a88e70d9600543808027002e00942cd872d0a5a1bb432582431ff51cb64718015117e0c4c00a86670d562214396852910520cbc45746ab8d564832365c8cf1d2a239c03483fd080617bc3fd88c50a3e0e543de88c923261b2c7d947fb872a0ed41d888d1117e19043fd89b311aa161c65b47fb802a23247d988290ffe169c3e9c2291ff51ef607080dd0aaa2fa23bbc6411f711cb603486c70d9b17bc201461fa002187a33ac0150046005c0a386678e024ae2285c4290a1503e619a80f88c3f0054013806d00d60c4c4838d6686c30d8437645f38d6a44922f0c1310ce9160617789aa8857467434d840c87a714dc07a4015885617bc00a83d311c623542f08581067a217446e45e191ce182445c443191aa181c45c442b8856037c03685e701c21992215c8d507a7187c46883d301be170c07086670bc217c447143d38be6239c74a85ef0c3e39cc459802701ba033c366886511a2161c1e988a70856450c10188851c8a078c6bd853717d23eac46443d391c618ec06f80cf05d62194459806b00d20cdc6c0872d1f820f4c3d484850ffe0ff41ca85a488573a5445f861f11a2238c45985ef11ba10ac19888ae885718ec35380690c9e10c440d867b090a0ff41ca912f08560ab230fc5f3002a187c45c860b11cd187e2f988e71d2a01a420083b30806033c07084af0d7a46722f9c8650c3e1abc47185f70d8e20cc280882923ee1cb42f988a7047a192414e8259133e23722f9c5f311a11cb6459806b00d20b4c7e0856c8be7238c00a88b9193620a43ff85870be616941ca859b0d8a170c03487298c1e1002392c0ad0c960a8a38ac52723251a1628c8d1e8cf301ac0348a4e8cdf1ae436945e180da2fda2efc52b0af1174e319864f0cf5167e28e90188b0301b403591268aa3161c2f8859e8a0b1a9c4c043e586660cd452e43cf879e3b9c80390ee879f0f3c1f28ee089ef191c1dd85310e49125630583b50d9e1b9c374884888b3193c21ac4350cf50fe631e8d42871f39ec26d84468687164c10d85ba855b35644208e6085232adc2a18ab0838b19bc33c909c82d705ac72e834316e905ae5c182a7165504561e383c30c8e3672075c00721d10286043808d1e15027e0b88e2080df19443424007813e0bbc027915f01a6314c360810d01d60354066809f10560c840f393590142052400383dd043601bc034816b0c0e17641eb80bb022a1a8c486838f06f2071412fce430b01071613a85db0b861544677829106f6141484281c521e24424872867307f107160e290c321620ab412f416b809e05ac8af43f98e161ef494d92c70fa61ddc24a8f5287af1b0c27d8d890d3e045a04fc21b013e3c9a1cccc3b0a8631121bdc08b010e023479443458a56139a16dd11309c9027e027915f021a001c1fd82f305f605f40508007009e)))) (q (q (ReplayFast.packedGroup 6 0x3ac3bf85e4823f163c36080210bde032412980070d96386c40f4007800e16f208cc323105901062f780f921ce03e40108041145643a411c82410842199c62d4041823e1b1468b80f90d8200842f78d3721d208e4120842118b6153c02085b70cd221243b38c99025204ac81487032272081c4d9901b20723e4477490ff07e20462020c11f0d8203e42c785ef1a6e09042a790e90842316c68b85b922821bac67780e701aa039417380b30046311418982ef001e06c44d58183141a01041a68eb71469311621085ef05e645b40de81f708522c62515c58f0d8200842f785bb191e1b8c1df8db11455047e07c858f004217bc622846f0dc61b942dc8c5d023e3e0c1dd8cb506460b940088ed100ed31162c780210bde34dc8748c449a6f163c36085bb191e1b8c3238e8105ed33be3608cee9a63163c1df8a2a99df0e6c67780c89a2f345c07c4d2f8efe0e6a68fc47b0735345e36085ef0736032423d8cef84aa1992633c6fb1041047e00d83bf023e319a648c51d0a523242670c6fb09c9047e2f78f83004216e4350869d0d32047a558cab10021334601085ef0d961eec2dc4cbf8b26095c0794cb781d60322510c6c31f1d1bce4e081e303d228820e9c1d30de532d67fd9029027a19e264dc6c309862ad2633c0210bde17042dd83bf0f7531768748f4d0b8121161dd884521bd313e33c85910e7131162108738985f164c37d4c1b861e0c341a18ebc981f05641864c0ba34239ea5f6c0eb08012e865d0833317d92fde19c902497d3190476644b3a2ee12cc19a833b17092f4e26184fe976f072c1844b9786263fec827830a923f247c1874b8d8a362a92566c0d11c0d2ad635186e509c1299e19c8a669563004c03b4a9198164c82515c66714c1001e00383fe936745b478b46ab803e1aaa48fc2fd27260562452c6a10b2a1bec270482d80220bec06246fb828a1bea2cec52b0d42165414a83c5112d12ce19c9176852b433c27042658d5a145c29e8dce830f34ec1e290d0823f111c27240f98d8a103c08f86c301f217f436280210bde061c0b5826515222d2a132c0f90bfa17bc0c386c502d62ac45b14187823e1b0c07c85fd0d8a1a940b58b6d13be061c5a584c30e7e26cc5648b3b09ea291c3208537237e1fcc80c8b00830f03e42fe8b6d023e061c4ef8021099e147c1328a4703ca0c4c7fd902911e645bc35680312246207c4538537123d099607c85fd0bde047c0c386c502d61b0c0108ffb2052229444181391eea178c9e48b6304aa001c99293b3239a154a0c3c0f90bfa2db458a80f90bfa05264ef8d6d1601047e362840f01f217f458080f90bfa0994259859d169614ac5ab87010d821a9414a83131ff640a45238187066a2d8c25e8543029205c46f2904f1b7a19048ab811e8b3b03e42fe8b0101f217f45ab84b704ca12cc4ef8295148e0cd4772863516fd12ce07c85fd16ae1b140b58b1513be12cc5a58b01222a4d4c35283310b3a43b4523459d82862d8c3f08777167512ce07c85fd162a2d5c3568b010bfa4454414866d16c60cc428c859d0239061e09181868557150c6cf426581f217f41328b6d16ae277c0f2852309662d8a132c0f90bfa2db45238b5704ca0aac5a5871586261ff2155c34f0a82011a132c0f90bfa2db44ef8b15222a07bc41884eb027720b45b140f98d8a103c362816b04ca0aac36180f9004217bc5158ce10d5a04ec5208877152232d209dc26501f20aac67085ef004214bc5588cb50eca34ec09d83a704a61c52558c88b0f9a04bc414866d05ee04741ca83fb0802129c38742658d8a103c362816b01f20aac36180210bde1ab41328a918a561d9469d8d87074e055401a81bb152d09965ae89d904ca21dc5a2454791e645bc286c15507ad0996362840f0d8a09940b5413b8bde1b0c01084c31a5204ec5308c850bc9099615580f9004217bc1328a410e0207fc29790610b06153433a834904aa239c16085e68557151c66882ab159a338428e84bd0a86445441483530a1a05c460d46fb827a00d2335c4b71dc9151e5a982ab0d4a29045ae851d097a150c57d8171066a379433585468293150c25e830b061e0cf40a486fa8def149c28c8ab885571b14155840e8c3318f47dc42ab96ea03e4132829583fe1c0436083131ff640a41b9837702720d2c0ac830f209e0a541554265961e099457d44bf90ce2dca132c331067e12fa07ccb670d8a103c37b80f9004217bc36082651522313c1898ffb205208a40978883114a178c062877f0c312a465488a2a914b00842f7813f1106229454bc2531ee92a466b68c1a84cb1bdc07c818b19a2445460d8827222e461c627831304ca1ff40238cb493671b0401085ef0a66130c3fc8d2b1a7a04ec0ab8e368def03e44d98b0f062640a43fe812f0d5a2d1428f8b5d0a7a36ec33686f6936727646b68afa8ce30cfc70244bf8f9a20cc2808e050ce20d5207ccb67148226cc60d84bf0a4640a40978a2b01f233824d9ca410a461a944d98afb203220a43e64a8d82420c3a53ecea11de1247e19e891e94ef0d2c07449c38a8203d225fcc1b189e07a425f49b38c662dca4cac3391de922964528d7e9303199c03649758ca2432a4acc9c30a7a150c6334937815a14d40d6490d84ba2e32483c7032271239e3809340855b1944156419583fe348c0ca90608aaf14d42ab48e38d4e) (q (ReplayFast.packedGroup 6 0x7143f44bd795560ce461b4557872a155a536cbd714da0ce45f54bf199e21a8a5ebc331066a2a0a5eac58f08ee1054003847f0bcd2eae328862a97532d9c2918a40974300841da8809112e35045c9c13d098a19e25c7c3b10bb523fe0a187b31b5a090447f4b8d935a1e7c4d342cb98fa0b2c3bf8c7696ab0ecc8a0852d0c8e1a743764b3f84823772422c64710892a562218a950a5214746434b37966e28e428d8a3c966f14a428e8b3096672ccc5548525153d2cce293852919152a5636e8443171a2a52165cc7d13660b2c3834ac9948214a459a4aa197420cdc1988b8e91f3330429e88f894af2a8452b8335171d2a8619d833314dd290e51c8637148928ae03582f693d301ac17942af855e2ccc2918a3891870bc41799123118504b6221812c93671afc0644913967214a4522483f9922290a1cbc397107d23fe11c8666914314cc0a18f6b0f6613842638678907b0cec69047c58c961d0a3d0c7a11542146c55f47a18a52147464a44518a523482174c45105d23b541f58edc8e4f3a7476483e9215d1c4685883e91d951b363668331066e2e4a366cba506662fc2310c51916c516b6523833b15d5132e2658c810c722eaa265c6330c7e2ea2253c335066628c224cc44b07810f4e11e85c086a3048449742e7875a4502141c2a1053a0414058423385861f120c1ce7b028d04ce01a87bb1bd5010602086cc823f132c51040f98cce137a07acc2b0c8a2e92020c6330c7e2f5201cc0f90bde010401c852b01ea0b9c4898809076a1b9c2008119a6b2160c253865e81eb03e401c802101ea1b8c62d84c5098e19e451540f581f2163c36080210bde3f647c185b918ba17a41dd8253023234c201cc0f500721ab407c811f0c92191c31886a5107a04cc2fb8ae7166e14943d0837d06662bf201cc0f9023e008401c86e30b5a1ce201cc0f501f2047c4f481970c92191c0c1859b1ff60bdc82b8ac905ca42745eb8351207a38b49ac8f5f1dda010c14180390e4e08ca08fc0f5023e27a41e985f716be46245aa43d396ae46245b1411f81ea0b9c36180f90bde34bc08f8239048233444d98031099605541618e9301d6357c47f89e918363bb48ba82ef0e21047e07a80f90bde16ec4f486a107a6357a07ac0f501f2010437386eb023d04ce3528aeb16962d5c59d85250c420df41998b00823f17bc3608cef1a3e386c2bc40f581f201042f788a1023e126459f8b410a8604cc07a449981f2010445085ef023e26942c785b9072a1264622c11d169e2cc42929192914303e42f78d9d0042163c2dc839521ce31744508739196a180c58d8b1f188a2c7265acb6316962d5c622c5191fed228678f82671142180c56c8b2704ba2bc2450d27915d5047e36085ef023e0e6c064849f27e520f65a385f716951be643385cd0df113de36080c8825b2cb42948a3a808303e402082e709ee0ed46a08241004208e4333812d0d030bbc271412d80820b9c07c84f7076a35041208d2f025a457c086817d03ce065c3fe8681114240b47a485cc8d0300842f78cb506ee1b9c7c144f789ee20f4020868119fd20f602084f7004203e4173812d009e03ac11e823922be043441e83a90f5e1b2c1d986811a8520f62f783fa89ef010409682e701f231141dc8ffb0642457c08585ef05ce45ec3408bd71a2e12be3248e82825b010417380f9004217bc09683b51a8208f411c82410cce12bc18982ef09ee0b6c6d68515107912be17980f9025a010417383b51a8208f42f78239004209046a98cbf0ffa04f466886e71ac601040cb86a51a5e34dc2574ac99a7a2c52257cbaf0612196c0e580d101ca4f8c1b984af114212cc7a48b6d16ae2b2463d4d6381f204b402082e7076a350411c80211aa617bc65f8257080a0ffa6a9c81123a204f46274d41804217bc2de82f7185f16446174cbfa28213dc0ebc6990d3a1a84164812102b2038c0eb8cbe9a5f276c2fb89de93670b9c07c8d371a8104b60208d2f01f208e411e812d0d020b9c0108cff13660ea41d986cb0f5e350e6a18d370611350e0909029107933fe02088ff01f208f41898bd717f218e467f4d41848208e401086c30622055462786e319a134f62fb8b1091ff23fc5bf4d2f808234bc69bc33d17ad34be07c804105ce31141dc812d1ff617bc8bd86811a5e345c5eb4d2f8bde19247b790e31042334434c81210621345e5d78bf919ff3484630c33706662bba622c0f900820b9c7fd85ef22f61a0401085bd0b820bdc2c885930c9201ac41e4bd79c0a27a62e6865111ff17dc5bc412d80820b9c2f7812d080520f65d785fa8f23034c3c847c584ae0af414e45fb89663482096c04105ce03e436280210bde23fc18085fb18a6038c20283b30c8e4504350869d0b2219e418982ef0e0604b489c92108bf70bec020848505860b9c07c85ef22f617ec20e8c61080a0e541dc801104ae421c7b784b5107a311478d83130f9a20a4418866d09d613445a189e90f8a2e6a47fc04105ce03e45eb83b3080a23fc12b4c45857a1dca5ebc04105ce26ce2f784008d031a042fb8b690a3e2d1a340c68116d920b68888aea8d9b33fc31c8bd68bf745ec2de859304ae101606980e7095d0b9e0c186c50709060e30185fb16f5010602080f90bde060c1dc82e71a5e457a173cd170d9a01020c1c0f91a2e01042c786c10bde16f4202804f22be) (ReplayFast.packedGroup 6 0xdde36282a7069e0f34613408386ee020c11e86110dae23da1bbc083046a08f415386111a96040c116848903ee12a432583768913065c1e7d0132215040e6a5822d02050dde2988c8a820707744ac854f220d020e1538083020608ec11a809517c20e2433388968207020c1538103054e08d411d809517c20e2433384df238e1054374918306ed040e16f8235047602543338d8b047a4ecc8aa86c10bc5020e438823b046a08f4153808302061b8c325907d150a199c43243ab8912123c5044103846a0a9c1e7870111da0ddc1b8879705e6023c08183ab0df50f3e11e82a70cde185c0b5902903e208d411e8ced039b13741d58d0b0df5020e438823b046a08f415380830dce1bac3258edb06ee07341e782f3027a189444b859d0c2e10a634d84c50cce45f406c86650bc50f3e11d8235040a033407c4083854e020c476869f112d020e438823b046a0a9c63882f30106023c33384df238e1ba46774083847a19bc30b816b047608d41148c73053e024c33384df01060cf421483eb079d31c615384a90a623ad407c4871847608d411e82a7052e0b7c17092bf18e235340b581f111da21c46569029052e08f426e845b19db1b046604cad89521124645c3ab1a162f82438c2a71a9a05ac0f892bf18e612a415390290d5604f437d917d01ae1f7c6b78205149e21c2639c53108b931c611e86170cdf1bfc3374c6b8c7e4382634d03b1dd6057c7f84a1980b6060a48dc05b078d1b7e8a486de921f01648bc86a3088e1644121488f929a250c48788f5111e246c4a34a119422150c50c442988522ce2631ce33078d0a9e153831305f1247e25481f68c47188c885401f8062007c0a342a78626247c1538bf18072430248fc313123d11c636c84d908e12a4e0978bf092bf383c2f6491f854e41e436286150b1e10846d847d1895234fc6a94773894e1b223b0c6c106160d2c360891e8be731ac63187d118e50fc630b823d0ee60fc4073876108421cb21e7cb29163a17cc59142e985d20f3a3bac07706e10fc6089877487df08e41208c8a87cf0f9c88243eb87de257c1f883eb1d89257e76783ed215521f6669854319c51c9e66a854319d916c63938dbc85f3359487482f8838b0714885909b0ce644021e6c6ff063216c443e86d30d72065c86183cd18e228145498c6903ca257c65645b18632391c2d8487d8dfe0c6448a86d322ce1a6c34c887d22a936f676790bd07ce42ca666ce171999362e2ca859717c31bec17942a7a36e2cac1898d8b236e391c5f082a70b1e36c681488f30d8239ea6d7cb3d08162d92153c2a71ccd36b62fc8b7c9217242c8544d8ba36e2e0a6c2c22d0c1a43226c0c25d177535ee29385191581333666685431b95309e6138b129aeb0bc4179805922b50b6e1da8607167e3f6464786eb05de0b6a656c541205a35d48634c27a36e2e022e4d0b520ba17248644be19a022f82485cecb07c642c23e8c4b712161f4243ec5b521be43a443e43efa17a3b241f790a68b630c6437f86d30d721a6c8b3852b112e16c43764aab996214745554bfd8f7635a220bc4170d8d298e53185290a3629a2531cbfd0a3a298a53ccd7b184e147453c4aa7947a146451d46f78dee32b428e8aa6908328fc28e8b5a890f1c946aa848702f608745ce884094cf299c36442db84720b6a688c093011e34422abcdbb023a04bc2ab4d7f8126023c1504d5b8a4e356a50fc58917ea287c2f54d7d8c723aea6bdc5290a3629fa54ac6d9152935ae06982729ac7012c3be82a29ab7146453f40b99caa02e26a9c2e70cf20ef26a1c34517d6350611a82f69a7b191c2b4909e9a6f14ac46649e78c7218dc4f34b9391b210b486f83bb17263dc2697c23d076a22ca68bcb730c762dfa5cfc1e5173d0d662c7846e83c307841ac4c99a1d231e66b282f680d31c94034841e98cf0cc44e44c47867e31e261bc25d0cb23852619c13115a5302e605814697372e6c61b8c3322a62f8a5f0c19721852e2619883371711294e5cc833317c11f5668686490fa9287e11483950c59104e20987c292070ce419b8a528fab378c3ea47f18c7244ea386c903175e1fc4617870c9167356c20888b2937f34343248f831ede319a3c5c9bf143e1e2c62348af805622ba1dec2e7077923fe69688fe98fb181c63e49b38c0e26ca450cd2d1141009e2cb80268aa318ec2a847598c161d625f7c38b19312f963728f1285cf164417340a1811202825d1c6e315870a8c541c31f0541299e3418f6c8da3352c368497d8c6625f2435c63710d522be00e88ae93db146c70648b39a1a22ca3d7c7af05e118b620f862d1ced21e62798635137e287c3c58878937f2a0c4df81ef158513362668a67174526ee4dd8b9b06662f8a4ddc33706622e2a4dcc9bb06720cc44dc49bb93760cd44f64ba3899a2f925c8cb9117460ccc5f74b91866e0cc45c84cff8c8e16ea53dcb9b067629ea678ccf117c20cd453c4a7194e22fbc19a8a8694e30ce41988a7099e30ce41988a6290fb12a443e4cef9c5a0dda1e4c05b0791334634982ad105d33062088e0a997f1a8c33484db1f4d32d65f5889699170bbc16d4c8182ba3fc2616c22905de36142d34c2b80223cbc27f4c1b85a64d8a42ec33f10b902e605c8c2c97d70edc1d386fb0cce1032273c4df09ce131437d47e9938e0ccc4e444a7894e28cc19d8ad4838b))) (q (ReplayFast.packedGroup 6 0x1fee0a289810df51e5e19f8a78848b190c52840f9827a051401a866901f1063642a8245031916e60f785b88ba7209c88b8845104e445c41787190f3a149c3fd87968aeb174c6fb85748ff7217473a8ace8f2f1e5c3fd8a6f0ca6377a422c6710a4e2b4c5398c4715a119c62d28671180d20765cd8c348f3b16946ef879d17151fee5f1852714bd1e7673a8bb48f2f292c2938b8a8eeb2aac2938519157d01ce24680728167015c05945b983c629521e7c3cf0eea07bc565446f88de2e9c23785b88eeb27fc1e78a8a8c3f187c4678d268ddf320c62f840b18dd1b4e77a87a88b3f0cdc40e40758dde452403a437386e627121b2c3650b3e3a921f6d031206a0fb475846238da6188a3b0c01f12351cb664e82030b051c8e0a283768ddb0e4401a40b3819e02cc06891cc8da70ccc19b8bf28c472e541988ba687d3435c86683e91da517ce65e8d81181116964988962879b0f342d28cfc8bbb2e2452945b9867229722d2c63b0c8232922a5ccdb0539151e6bd8cb30a3a2ab2265c90904ba249a260c90314f511be19d833715150f3e0f281e318990f3631e863b193d0dde3338cb486e7289c0f489fe86df1bf4369436d8d4e30a213fc6f313f509f668090c6839b2edc1b741c58cd22fb42f441738dd20db40d6415f9d9e40ac0af8fcc803732641898173032a10847fd822900361b0c0b983130ffa41340e2823d0e7a073404a80cd01b639dc4c8827f0c2e0ba41bb41cda09a006c361817306261ff47fd81c5047a1cf41b1827d0c22352c1b941c582e640a409c801b06263fec0e68c4f01b2036c33280cd01b612c404a8d09038a16d43ef808f01263cac47a437792a2253c4a1894b128a2ee42d2904886e7065c30b822d03ba0f3a1b1c2f1046a27a20e6c313003609fc45f41738626006c0e6871f02e60bc41b1831302e60bc41798059039a1c0400d871f06ee1dd40fe82391a120f3434b869f22b613ea1b1c23d03f905ce0e687010626006c7fd81730d8644ac11e836311e635d48174363998243420b9c1cd0e020c4c0b9837100361b0c82690291ff60d8c187821b06e63af42c7846f03050dce7fd801b0d860c4c0e68363209e0c3a1b1c01b1ff61b0c8268d75098643446b491790b5e090a0b9c01b0d863fec0e6870106260dcc1b181fb099605cc868912b047a33021b9c1cd0e020c4c00d837306961304265c6c3209a40a47fd88f3030635d4014830f18ae163c8b488c30a961fea260c52b21a2130473286ec879b0f3486844c18a5613020e6c313018a07320fec61703f907367fd85dd047a132c325801b0d8641348148313039a1cf42a3808f0b72342a0e6cffb0bba08d4265864b003640a426181cd238d177600d904d20523fec26583130d8617746ba8d8903051776261813d22f2243c46c82428b73025406680db12e6115a0e2c021012607141c589ae87cb0f948b88a7489c316d430943e7a1ee0f9c77744cb8626006c13f84a9099618540fb8b1f16522c645908bb1164d132e00d904d20520c4c26584a91ad20d646c5861703ee251c4a6894f12862ec44a444cb828e00a42a3427f8dfe0d1a0dbc27f17b906d60da81b703ea47bc12644c18b0615f408983f188f212b21e1cf9319023baa1c5d0f90c4642021c2c05d18c50d967b9816102be3d8a0fec16b03e1000e84d901d2102434c7c980031eb9075e6d68b8281070bbc40540478c6a18cc5ba403f89be1bac2df401b807e020c6b2807f0102012c00d81fd021608bc3ce8374807f46dc041803f008e14d4189819503ae0eb44fa87ae83af020c01f83130ffa10847fd805d078e00b4018838b10ca23da023c047007e020c0eb88a1232210847fd805d0b6e0f0c4008e71005a247c43280831ce2153c4ac8385220d075e2ee83c120fa1c8c0a187b311b61382023c03f0c2e16d47fd403f81063724396803f20520c4c09c81950fa20ba40eb85b922821b9c5dc804683af163c0eb40478e5a3fec11e803f010637241898195205204e43e882e9099604bc5f885f2807f020c6e4803f1ca6062c1a7836512b2011a1b2c7df007f020c01f80f78626065201fc083084212a429a872d0c8e27d45d98ffb20524134189813907e218540ac88650b861d8412a8d1b0a9e0d949048a4f0982283423090991dd243c487280f7007d1cb630b831311711896189904f0ec1177629985350781011e5958b1d1642011c58d459f9d663ab22cec039165512267b7826e81070c4c04143ab940a28042468a02854f291c3528b630b3e2c0207cc14501f1020e17c808282070eac512848b140d020e7fd859d054e040c2959029027a020c2da85b7075e19e43ca802103e1020e15380830206167438091b90c2e14ac71a904f02d61d840f881970f2a112c0fb84888b3b0a9c08180830e02225c34d84c50d421a7c29582f3027a051453e817304360d2c8be85591a0a1cb41214489a0263612214ca130a8628721bbd2bf265d040e17882a706ee108421480830c2a040c47b8239108a0ebc254859c82070bcc08181450472075c8ca869b0cce446406c8c5288530a9c0418429091216dc11c85b5075e0eec656859d97c207dc4474429854e0bcc0a2813d091208e42c7859d085246522cec083091208e415382f3028a16cc63887610b1e17743ef84210d46199c46c888e891319bc45f43cd875e2f82041c08305e1) (q (ReplayFast.packedGroup 6 0x135a30fc61f1472187c7fd8039160e2bcc3da81e3139d187e30f851b0a5228f230fc6411a41135626a801a8bc3165c3f645dd847a1f52036c4c500d912563ac84948ba71b84372854f0b06128423b8011093e1cd20bac08902e909de31c82768b53181c5ea44378d8210da2afc6330cc5005e31d80168abb147446a44d98662157a26ac70116a90fde1fb8cb689830d3c37944718b2e229222cc8a1119110d60d693110361104e25e89ec87f304e417b43f18ca210d21f6c03d09210f5632983f8877f0e742d342c982aa0b220e5c1cb125e15f21dec63f0c7a2e621c5c3d11e9d02c63228c9480a7014c058435d81ce472a1acc25306210c7e2618a21077e2ff215fc01106ba0312060c271018225a2141cea3002108ce1da82318c0e323a108c10b0545062632482a282a3157433d412d856e0842077c529087903460ea80e8807b3fec01e40c78d861a8c27d804185fa004201ec04105e201dc6f18d0d03061d7436289a90faa1ecc063803d0c0e1b0464487670f8e004419e82fb223900f63628077008234340c189a90eba1f5430a86cb032e083c1fb83dd018e00e43498827222e20a433682f7025e0e543d9864904ea166c75180d1096a2fbc0a884e90b4a415c87d90f51dda00f4118841307a9034621082f7025e359c09640c79bc634340c1875d135214d4056872510be107c0348be5035a0aec175886501a2069a058c9810a9501de020807711661d7434c858f0b261a747fd864904660bdc14180b1062204840a38053150612ba03bc04100ee006c697838f0c920ee41d9854b10ea1e4413940778d8a010417b805b0c9201dc34e86990b1e21142c98949024208cc141831101631cac162874102d901de02082f721c6031c3038d6501de10b426d8da518b60044009872b016201da077c2f71aca0e3c7db86c112e62e8c41d8011058a004c0b640c780821b1417b805b025e0e54686803910be25241c7814702420f5c35686c71052209c33691170259010602087b3007203bc2c78ffb0d820bdc06385bf0c621b8c3238693105219b40c4831f152506265a48b4b1612374456e40c7872a010417b8139025e03bc7fd82e51bc61ecc01c859b018e12d462d86e32266359415f826904c23a8c01b87c7084e07e41078188818f05444dd80c681df1b1407780410f6600e47fd82f7025e0d6429a864710be3ad40c1435986b20c7c5d78693105e1c6441491f70cda13642698ebb0d1e2e442ee8aa108b21b3218fcf610a4a2ce4583885d1675060e2c88593145503be0208de305ee04e47fd82e5063e060c1d980ef0dc616ec6d283f7057d0d663498827222e20bc38c882923ee20743ce867081df060c1d9839500820bdc09787b300723fec34988290cda11c417281391bc603bc18fc5a911621eea077c693104e445c414866d025e03bc3618d67135e12d436e80c681df1ab462280ee83073fec172804105ee04e43628615077a01043d986c50c2a22bc13882f70272378c3e380391aca07c40cb8ffb05e23a0417f90d30716312c589412d8d5a03bc26c84d50a4a12dc59740ef96122d1c431898d1695031e0a88b0915ba218c5a58df901dd0106020858f0d82031c0968183226504b60638ffb00721b1418f8d3d02590c7e1ca8ffb018e00e41ac8693105219b417b812f0fea1362096c4b3025a0c7c75d4041818e3fec01c8040877b22c41de404189661a943498829104e445c020839f0ba62c2477a8a34808320b44b180411cea18cc57f43599612218c26040c79ff610b435680c705ee05142f0858f191e181c2df870d00fe1b8c37386eb06b20fc410384a90c3e22341f645e18e1a3fec216803909661ab47fd86931d76209c48991170f2e1be2063c3b51e9a10b47fd80c70d82163c6d282bf0bc1031e1da80c6863f12cc4b18a4313ea3e6c18f40c780721a4c4139117105247dc7fd84b3085a1b14172870d0c2a065c75d883f1226163432c8c210c52416406390a08f2f1e5c53149f597f21914579833f160d178665f82f6857f004415f8f648b97178434485ca83072cfc371818305ed279e5d78eba8ee704b43b949c5827208d40358849037a39da4dfc0d11bf526be54989bb1d75258e56b8639162525463348770808f011c68b48b1812625421d0c3a111612546010808f12a10c7e4f389dc850719248b78963063e0a0a4b1d16f095e258c4c0cd6b016125ce323858f143216fa4b1c29d053619240298c0a92b3024c04780cd01b2407a4a8c27b2011217e323885f0b75253e19081e7053d0f2633483c8842b4aec10a409994922cf404c8aec929b277c24689ce9297327c671840b19f5217e42f8614898328ec26089d11f362c223b8d1790ee1015602a8caa9157350401a43c9879222ac17b49499a5e18544df4947928e2b0428d8aa2928f14a428e8c96928b181c87349438c7e18ec572493184ba344a487c4b91cb5240e16f83670cea160a47ac641191923b6178823517c1236e2958f6a8feb2a9c28e852716811dae0a288848167033c0598de087570eac545833517e5167e31f859e8ddb1dac31a87f488bb0e4422e40af8dce02bc75a86ec919f387c1be48bf819a01f245cc15b2075223e1ca8896908b34343dd472d9c5a32e42c143ab86720cc453a410382060eaa1f8c8451c860fc43964871875e1bea02fc66900bd211668280e51ed1) (ReplayFast.packedGroup 6 0xa4017850c863b416c2e385c885af194c3288b7885ab34045639088858333a429e8cf284b7271c4e58bcb13bd04de3dc825b026d0aee22484ab0a560f02147c6a70c760e1a145c589015a210c242874884ff194436c86dd06521e6c27e868910a6219a11bc6ff0c160dfa0a8c6d90ca205444404219863219ba0fcc6930f6a0cfc414883303be1e64280893706aa0b440b3832d1aa907b632589068383162436c86dd10b61a343cd41b5836a0b0433841b58e4a07b46aa412d8d2e0c546b8898d018903c6168816c814f19e403b40458d7a0c541a3888e80871ae43674013898209fa005c69d001608f4871400b8dca01a4213864904ea06d49bd800b046e0a2c2da828f058a0b1c22f876f090a0c741679299054a41cc13481f9063611cc022821901e1002e0da937b00d2046c2bd869d0d2e1a7c213864904ea28ac1d983ad1ac641cc130826300ca029c15181f90026010c21f934d00160b6418d81c10259029e9bd826300ca024c2138275006e029c226828d00220b5416c826908c603fc15482bb06361a2c16782dd070211b40e082d6857719cc63a8e2f16c506d634e885900d2192411e82a114b205b401b877d0025060e0da824e80d301a449b8091030501a615d823d00d10bae5c391cc8577060c04a80cd01b6348c0bd8e77076612c20c1c0ad0c9208f4257841f030616fc15d83b300361d5417589f31a69159e37a856686db103c1b640738c7a01ca37cc5330286176a037c40b00dd08769bd902906263fec10e93790df20b1436181cc945716fc37186a294531504606862a944f3b7c81981611f112896250840294431cc466640af806a19a40574a1d8d7236e2504c01b0e05281e11e803c914b22941794a0580721f6245fc633007237a21acc69b06b1006600c88be9407309419f8bfa94032c5c19f8b0293ff0aa412349c18dce41ba260c9c10982079462449fb87ee351202bc05d00ae2b0a059c5331c7e371c26380b288b7023c04a845a919f00e482148518c76233a2c8c945003512de25b85908a3f150428f84b70c56393c42588510cda13ac6fa89e293eb1aa46b049ed876a23fa40ec81d13bd26e64dc8d65084126e617b90e908410a5e14b82e4935f113c2c1474183c62732082cac3053a04143a048b19a1e22c2089c2e50eaa044c4d749b181ce4a220e4d03120660f8c75841b1836207240d749af81ce143a4c1c6fd22550e461c883268beb26d429389d087b70f6c2fa8b7a801f003c4c149a98c8e44a206ecb29160a037456c406180c2019c763427d832e153c66f827c8997132c4d8498da2be03ac8ee830a92f70bcc02c823905921ce2003c707000d104e5be8b810b1a104a2e2c9df138e0b4c4e5438b96562df45ac80990715027e2e2809f183925d635e888f05e604f40ac82f0907325ec4ba88968b23149441c42c98d421a742c882c887e314f41f849818c16352a164c6c3059200d24bdc6490b2608dc2df49758d4208fc333483592ea20d20e4c1c91ea925d68d58dba877b1b0c7c540f5877a03d2209cb59167a2d942098b8092e7130c6af436f8d7a0dba4b1c4a10c8e0ecc6d5820c87ab17e41ea49498b1a1eda48ec5410ac7158c48e89768907194c241467b8cf60982416c82d0c7e18cc574492f881e183c56382e511911dae09e876a9193065c464479d8d821e72464cd01214122ce3538be88eb31af41b780db01ae1d642aa8da28eb300ac45986bd0eb122ce4649028911f22cc179888f125708d417848d591aa2d0c28c8b5a91ab145c718474992f61d244be48c98d7a1bfc6a5801b068e182444747a38a821ad463d87a3258922ce45388a505ea22be89181599de2477c629830d01c60562453c2f105e604fc09c80bb1de122968b7888f911e3af45468ef0911f0c341858d15004921d631d864315d5217e42a8b4690bb273c1ce89d0908b17c440e484187220c8a40cc33f103120fe32c8dd49007200c314483b8ca63752415c6a70c761ada271c733078a138a40cc8191bbd20763298d188d6f1adc32985411ba91fb6112854a8fab26d428e89d48f3b355c0908ef08f2f34e455e47918126023c14f475d821a117a3acc02901ae451460747358d860bc411a82f3003e35d445391df061d03ce8a285d901e51c361298ef08df30b149bd830a805b006401683c71d690fce1f990c08b03160452746f3815a192c00d8701225607fc5f28e688d9b14d46968143171d1b2e38081ff18c9029625180a48cf7370c1344671a79220ac9d9817a8cc71b9c1ba461f8d26209c88b86ad10ce3f8468144f1876213c22e5c4a10a5a0ec42ef8897068a160c495924508ad13c6380912d112d133642085231b250fc62a08aae87db0fb47fd803d07e229b21f6c03d07e22b2401c83ed1d750fc61f8861f1ff633c21f8c61f09e21b6c01c8ffb099a3ecc3588829105e47dc38c8a710b122fd41f88a8889e3187c01c8ffb0b9613c42618339066226e453886ad0d262fd4418888f09d629ac51488351e39172e2e58ffb0c3e0bdc0a284c30d8600e42598a710d2620a43ff8d59072a1d9437586e50a960894029c0531585172e331861f00723fec3498829105e172c6b98719186225d45eb46638c3e00e47fd84f121a20e547378a7089e3187c01c8ffb09e1172e61a8a870b9627f2278c10f09e1104e2a1841282c7058c3494629873a))))) (q (q (q (ReplayFast.packedGroup 6 0x52458a91af169640a401c812f02c62d8a0a4c0a702922db2156c9a50b510a9e4fd9132850f0f741ed426d876a20e20e5c5250c5103ee2fe80fa81bf0cdc06f41c58a321d5a0aec597152d04c61b48902824f16540e2410f899213ea06fc63f050d029e0538e6b00ef01dc4ef40a7814e037c1b78b8281bf029c06f8b4b2466222c5b140df8ffa029e08780df16960c545c186210072029c58a8aeb066e20b475d410f862a2e0c5038315170600e406f8b4b16ea049c0878b3a824f2dd418a8b8300721ab43e688290ffe47dc5bf8047143d037e06f852f11ca050c20887b301ef08d446840df8a5e029c58a88e515d60b9418a8be702862e0c4ef87b316ae00e488a88290ffe037c4f68241047223fc46d8c99006a0ca42da8de1024e0c740ae40df8452050c5ba88750b4e0e541a240a781ee277c8db80779706291c03b8b4b02621f3441487ff01be2dd401c8b7f008e17ac4ca82291ff62c5203bcb83148e09b401c87cd106213ac03b8b571b4e2db405381ca80ef2e0c03b8b750f9a20a43ff80390d5a291c5bf80470bd62fd411483951ff6434458a8bf716d901de5c187cd00ee20a488782a684db291c01c902903972c540f183390f6a2c0206fca470a4e281c01c85ad105a299a053c0a71706291c35680df169621dc5b140df8036291c472852b0e7e1c8c4668b3b1ff612445ba8529045208d42d688ce814f40a45c18b570e02291c472801b0f9a20a43368d47169614ac0a2813d0e46072c01980a700720c4c7fd90c102ce02ec6ab860e81bb2ca4156822901be2c8c06e826d11761af471383151bce43a458d818d025e04fc09c80c5164a219425a82e7114e271458c852510062c9a173c26d062a03746f3812f1c4e2c6c4e6801b160a1c7c5908b1f03de20d206fc26d1ae209b406e8e2700362c14196823d15b20d0c17385ef0b66181459480df05ca38ac41b88d52026167a173c8bb047203741a189e900362c1411e8ad9066e09b47138b1b065a0b9c58c85250c8a102428080df11110d0e18a826c865b037413686a91c4e2c6a06ec0dd055b35c4136410b83d2376c03940dd81ba17bc085826c81bb006c5828a370e82006c5828a37067208a406e823d16462c9c1a18e0881bb2ca419680dc84db2cac0fc8b1900362c14593863704da28dc19c845084db07e458c8b270c6e2cac01c801b04da08a43e688290ffe17ac5918a0701be37a4594426d83f22c9c5958039007a2c8c3568bf50f6609b20fcc01b165607e42ce8ad91652037c1c041f9960a0ab451b83391656281c0fc8b22855b2cac1d6864b00d22c8c01c87cd105e2ca41568b26875b2b6459580df00722ca41c0c63f1bd22c9a1bfc635143d07e600d859b02d62cac594863b1d7607e451b83438a3a2c7a0fccaf1160a1a4c419850103f2037c9b1432d8ca22c9a084c66d06a60422194c3bb0a62199c670425f87621cfc25085cb13823684922825e863b09d4563869326a60b4c19b86a5175e2cec7dc8b6282bb3f14761815d1ef508ae864831d092d037e59480df160902f60cb892f1a02232413a90591dde41a44ff80bd04550c5e4d8906c8103012c0408f4d0eb9070619d81c0860f181487342d58ca617dc6da42cb867e3162164c65114510ac64258baa8517247436c848284ff182c6f840438c0a010a106c4a1041a0c841fe42499906317c3778cf684631a6c2638158838314a4322837c837f0eec1d88612836f354c1e341a98ca214d4325828a8313097413f8c5482cf350c495872282a718cc32884ba829709740e0410d9426078c61d410b8d7a37ba084c4b90aad040635784170ba903b64b385cf04921f0a04bcb83148e1c7c0f48b6c80c30b5c2e64051862e1af400d8ffb04322f444c088ae809b01444d9804d000a03144bd80212181014600284e907ba01442e18061012e0244049808f012a00847a38ecf20ea42e4859900f01da419423587c1253645fc0a98fcd060e428c0df82b0812f01442c7804d000a031439c4051809a001462980d9018a25ea026d17b007a37c4651804d17022e0c59e8aed05962df402885c10dd623345a68daf0e6e1094581833313e901466f8917b007a0b2c5be804d076a2d3459e8525072a2e045c1864f0b1a2bb45b281091b5e12e45de886b012e026439b853702ce203c40a88130fb6140423a84d7087204bc5b781a920c2077c2b68b16809b37c48bd803d0202438c324839507720ed42c78b7d009a01442ee854a8213328c5c08b83167a36bc32783cb0c4d014604b8ca304b22e045c18b3d169a267c292881308ea36bc21e404d8c923dbc56140059be2043401e80050126023c026864905410136010808f0126342413d8908800b0434190800500a2042c0c483a922f6035419383f5007a37c43bf8c7d009a3fec563404d9a023cec84b9093085e2cf2002c005021a16f411886a10d3a1a642c9810905ee013432f813302aa034c843872b062104260868ffa800b043401e8df1000a04242de85c1046204042c98e9302963af476d82d482130014190810d22f600f46f883f5077201440858109031206cc16486e70dd6375c2c18ac72106411c83581b71e650b262dd8d9d06860b22002c10d007a37c44d9800502fe457a002c00516f90436027915f065204341fd43298652013c8af80cd075219e2194c04f06510016002831c8653) (q (ReplayFast.packedGroup 6 0x544ec85fd13c217fc06e85ef002e275c053863b00fe01cc35389dd24d6026c36688d5073e212c3158df113a5026e4ee926b00ee00544ec85fd13c217c44ed8219139618ec35389c713920cfc0a5809a802f01dc00a89d90282005c2f881530d72276a00bc0770282005c4e580a7002a276403f89c913ba49ac0d4833f138e052c13c4141802a27644ee8589014e01dc31d807f13c217f493586ad0352281413b89c6814f01dc03f801513b2273c0a489dd02d2275c0a081770286029c21584590c12276a0bbc073002a276431d86a706fa15244e8885d0e96141406e8e4913b505a64e78149062a01cc00a89d900ee18ec35389cf13ba14841be8549029201fc0b489d3235e274489b85ef0da905a6039801513b201dc4e789dd11660ac20a4c01513b201dc31d80730d4e27842fe869326a63ee44ea41418a36275203fc07f0bea01cc00a89d90d4e01dc31d81410292275c0b4831917a21bfc3d189d282d301dc0a489d7002a276431d89b500e601fc4e88ef50f52272c7e789c8828300544ec863b00fe17d4039814113c1005e380801513b20c6410c89db122a08a400b414980ee01fc2fa81491cd627820a9c5ef2339052600a89d90c7601cc0a0c5fd1d7501fe4da801513b21a9c03f80dd0036272c0a086010d264d4c03b863b0faa462a0a0c07f0036272c4da89e1062a0dbc4eb888d0a460374039801513b21a9c03b863b0bfe123c34a85671a3101fe03f8141062a27820a0c7d5021701cc00a89d900723aec040c63b00ed01fe3ea808113c200e403f408182160a04040410b80e600544ec86d50dae45944e989d700ee20ac4ed408180e600544ec86a70c1201dc42889da80ff1f5434988290d5a01cc00a89d910d21b246bb8641138e273c03688ec80e700544ec86db00fe274403989e102161a4c41487ff010204ee6e481430a0d02064da8335139101fe040801513b201fc4ed85f100ed01fe040810b13c2086403f410b802a2764081c5fd00ed020626786dd0db600544ec807313c2020442e8693104a20a2040c7e900e62784325801513b201dc66889dc80e746dc03f401580e6005400d807f98ce272a039c01500e601dc03f89e1140e271c19d8337136a272c0ff870113ba00e42af407f8c1600546a589cb06720cdc4da85dd138d005600a89d300fe278435880770d4a469c9a98081139e18644ea408180e6020432383b30419020603f89e100ee281c00d85c5117e277203fc07f139e191c039852d0206020406e801513a61ad403b86fd021617bc30289db07a2194c16780730c8e01dc895816f138e272c40c89c8821701cc08186fd0086274c06e807713b60f442fc8653032e43da081c60b1c8a45ec0be8a2480ff01cc03b86fd002a274c03f89d1096e037430586bd0d9d01fe03980770c7a1ad424a80dd091601fc24189db0d7218148ce407f8a86275200ac07300ee040c69b8a0f01ba273c245863d002a27840b485ef0c0a276c32986b3233614dc4b9401580e643441d78a0f139e34ec69b807f01ba34a403b8869007a180c2da85af0d2607c441780150e321afc1ea89da8207040c4e8810b0276273c2928d2113c104ee4ee810313c200e4039810b00ee49ac75d88bf1c0a17d4168833d00d2239c2e2410b93c201dc31f81528207274435480770216040c31989dc8217274428c89d4820701cc0b4860513b609fc06e80770206121424589cf0a5a050429b86b31075040e03981690c0a276c2f7881c8137271c4ee89c90666097462a86910f6d01ce03b81490136274c08581770206276c03489c70276275c03989d10d5223540a4828b0d6e037419b8237139505de085813b13ae01cc4e886a911aa05244a682c90d72181436786ff0bba05da085c9d7029226d412d89cf05921ae430286cf0dfe272c103810a8593275c4a680730136274c46a891d13b5096e4eb809b13a6052408189db04b6037430583b322f601840cb8541080244240278acd22bd096e14589d682070c5450e409b93ae052413f80dd091e01cc4e886bb0d52235408186050d9e1b9c37f8c5d1396026c4da813b02ee01a448f41779396271c12d83370cba19fa09dc63d0c7e273c03489c68137123c0c581e921b6026c10386772075040e06e848f13b604ec2b140738292275c24a82c913a6283c4e784a9020601dc73e8e27136a01cc0bb42c993ae0b9c4da852300ee052424a80dd13ae123c16489dc85cf389c0a4428b891e1ad42a0828a82ef2f444e5414993c2275c0a4894d04ca27520a9ca07138d05264f089d700ee054c06e89a50292276a0a9c603091e054c4ee4149909a04ee29e89d4814f277405389d300ee17c421385870c9e04ec4eb894d12fa102c4ea413ba1a20e540bb89d4814f01dc4ea851b097a150c427897710961ffc1a9850b0aa1025e18a897480ef01dc5c191b700ee2e0c18a80a7162a04ec5ab81491c4e025c72f414980ee2e0c18a814905e5058e4bd858f0e7105265a5812f162a029c5b689df03de20d45b140f9898645e407c413b814e2db409d8a4703d20ce40a4835711fa1e9a0a4c33f160104ee0538b6d00ee2e0c18a8e2705e62d2c46a89df025e07bc4f1866d0fe604ea03bc0a716da05245ab85410f9a209c88b8077162a367c58040778d8a1f34414866d02922d5c0538b6d205204bc3788b4b0e2a01da0a4c6c500ee) (ReplayFast.packedGroup 6 0x46dc474410f811a021c04587bf0fca1fba076c54f11f24312014c029006223b489140bd8032025a041c33115e901ee04180bd0e2a03b405e87cd10521ffc01c808300f6190c13a859b0d4a0fb411487dd0b4e0e5400d90290626413c08780530f39043e52b8a9d1d9a2b12076c0bd00721ab4041807b0c8609d42cd810f1ff6006c8148313209a08a4827824307ba1cfc3ee91310f3a416c1078ab3158a1a3c2c589c30a8203b40f9410f817a1c5404140bd8106190c05e80390f9a20a43ff813a817b01ec51a807b0c8628fc26c8a32810702f413a859b1ff640a41898229209e04bc01c808311aa190c35687cd1d7644c43ee882906661a3c33684d30f3a300a041c8d50c8609d42cd80390d8602f47fd9029209a2e5c114904f025e090c19e821f01061f7419986930fb220a4347866d09a6447460140bd98c2020e01c88d500fb190c75d407b8c8601ec19d803904523aec0c585231ff6223458687cd106614042b6807680f700e419d86432086148c34988290ffe17ac5b5405783321f8c845404b869229da00cc4c30d86084402580190e7e014c1d380570d3a2ad4191801100fa1b0c8ef918100ba1b0c03d407d80ba1b0c695807b85220bf44c640578096084400c80530d86130c8bc89511a5605544248021019a01741d3917d231e14dc0ab8d6900ae155469482ef0e1e0fcc01086c308061764185833d1ba623aa029c6c3098643443b2880b0dca01648bc80530ee213d4087918520be1c3c1fe4053898634ac8c78a6502aa055c8be855480330064025821100ae1b0c261805300822542029c1410032012c10880570d86130c00d80411ad225442c290d100a6081c114822d0c2602f4815405389861b0c108804b0032015c020895101050106116861321d207c200cc04b047601ec03e8019077a0bbc025401980821b0c00c87c500fa01ec0aa83110c9614c41de836100a501f602080190c9614c42618a650d86012c8bc888522fa033422d89911a210066261804114ca1b0c02591790422015c0c383c500fa139409e844722fa0334255844700320bbc30b8276817b09243c58879140901f6261804114ca01ec02586c30dd601f409e844705de035c3c8801b26ce0c2a03ec0410986299410883c5101501ee26186c30422012c0208a651ad2176403d85310a6601f429580570bb203ac179801b0602081c0b58365002901f68bc82ef17c2006c8a281ca80f701046b485d90096130c00d807b09ca1dac177808f012a45143c181ca80f7010402584c3042235e400d8a65078a192c8ab80531a221daa029c0571a521c0a020c04b0422015c26186e521d20314020807b05de1392020c04b09861b9487480c500820bbc17d90d509c9010602584c30dca015c108805321d20314019869d0dc61b0c2f69383058e0bbc14f8d2909ca0f842b9804117a5014e26186e51af21a74029807b1df64a9403e407b8d3a1b0c06a807b018a02f417d8301185502f630b85e880a71b9426190d109ca014c06a8fb51dad014e3618efb254a15c45e990e90081012e8d7804b017a3fec39f84c307da06fc26f8295072a0bc4029822512b207e2029c6c30dc6014c2a58da504d600440ed82fd09f1089602b873f04221b0c6b48585032e3404307840f079a21044a390fd0756238c4a541bf809602f439f86c309861bac372823e817b1cfc10886c309861fe413c880b193638fc37586e5076e047c6bf88850515012e17b821100ae1b0c261804b0dc6192c6b480bd238a06fc30685990cd243442548d65044906fe00d804b0dc625643b540bd8096192c3718211098602f45328d83030e12a40df85e70efe3ed4112c2e901b906fe10880570c2d02f6108804b00ae192c05e4153832e08aa05ec22d0c1a050c00d8d65032e0fb405e8b7d1a02044c1f38152809710440df804b1b1235a2025c04b0422015c0fe41f98986047c43241bf9afe084402b86c309860554140805b00960a443348865078a00d4112841f0542041c0df81f703f10a460208389202d0a0626182810dca137a140c14121a2015c36184c3047e28243e2423f8502014a020c0410189084641082111ad2192411e8d7f185d084637288cd0d3a08fc00584c309be3694108407d818e01f2108c0110986084403ec0c523ba01f2108c69d018d015e261821100ae0eec14886e10d3a0d1c6d280c68523015c32482111ad216bc6bf831e80af015c3fc84c3052a1b0c09683151ae21d6407c405784221b0c26186eb0dd21b94298853309ba35a4334828b1b36386402b84e2851716643b88281803a1fb2108c7650dd246e2025c04b042201f213cc3a7101509de1f580dc84b731a400a4249879e0dca11bc0eb01890866010808f012602441928d4911e1072e010809501260244192876d217100ee01d868f039508362da8bde82ef341c1cf8d4e813f334c04f8ce282d332bc28e8aa880f3133401c86a50d2620a403c829102d20cec75d8639152105a65df8bc280f30fc42a0853d00f21fc46614153940609220a5ce29227d03b615b80ec829305244db89e503d227aa0a4c5b9173e29320a0cd2d0df1042e0488093011e45141718002814f1a9c382409b84d2002c172407f8a562fac2734073847a35c200bca4f002b026c4f08d71002e01fc00a89d900e608a470489dc8137042c00bc01713ae145c4ea407f80ee))) (q (ReplayFast.packedGroup 6 0x2643a6809f040e39e46a19011059604bc8a8409982e20c4c806408982e2403400c803f1ffe0c4c00a81e302e20cd428e8c51021a422c8d1828f18b100fe69789ed007e236448488a3132e2584265818e807f022409e803f098a130c33c8b9304663404209408990220ed417b8d2f13da0d1466f854f01120c4c045c249040e2b1c1729022811327b469783b5068a20442a78cdf04720904333814d016e02647a2403f876a225c01f8b650a7a2dba01fc13d028a1eec01f91d11ad100fe1da81450f76022433c803e81130ed444b854f13da365c697808b16fa0224359842d17b6065c6808e8f07ca3752045c3b5055a0e4a044c3b5112e0bbc13e40878d521cea042c6970d3a07c464280390bca340418d400d8c7238f2000c0a10002021400080870112022c3e688290f320032050c001010e0d3c05089a10f9a20a42a280e5140e2402050c0a10002021c1a787cd10521e64077408d8c660e7a043c001010e02343638039000102363568000810f22d441491f7011a2e34492800110521514043808b140e3fec114890506660a2431c89ac811b20a48fb808d01161fbc46f40a180020234045877b0f9902163e687b10f3d00060c388b5000202844748315010a0dbc47d408580020284042808901161e943af92e1104623ba050c0850672000447480a1030e0224043808b0d7a01dc16980df05ca06443d68355067a0c54802878506190216050888680870c544614001823202240468137000226140428b4300861d7c8d18513003225e2021c119000204dc4c2851d030e24e419c8089010e010c0cd4085930a061c49c83390112023404384b90aba010e0f1887a8013078c00a4001826e0224046808b0246205440984fd094a067400080090a3a1e4c289804306721c5c3bc8633134d010e0c3892d003224ca004c1870112022c0f94001826e23a437e8123102612940ce8475102a13b421280a10332061c0048935132600044d48956801304dc47486fd0246204c252819d23ee206c40a84fd083604640c380850112023428e87930a261444343819304da00640218b1d01de00241ea88d6832724b44b883390c660e1a091c8e90dfa02340458123033a18bc0c9804311ad0676044808d131e1e4c289896b003225fa0c9c08d01160672091c08d0116468c0918193033b1fbc5c64193830e24f44c789a10672147414789ac82471fac27e81870112022c0cf88e9011a022c3178122826f0284046808b026e1f9c212889b0fde227a09bc0a1112a022404687930a26224400c889282330284044808d023222543a287e7084a23a4050807311321e7c44d4119830e02240468119067224d43a287e7084a24f44748187011a022c3cf862f1276048e18388d68233148c0c38089011a021c08c89350e8a1fac276819b03ca21ba08cc52311d20224046808b0f4a1d7c8d1874500e6261c3bc898e821f1a9c40640ef8112022c49288231281003641189208013002447480a10332061c494898312710026046808b0fde205427e88e901420664044882315f2260c48840018c660034004800101120234043808b067214a407789f508761de40ce819b0916078c09b83a2814323a40c38119062a0284044808d010e3cfc091900a81cb021c04589ad01be24f2050c0e50142043c091c1a31bcd043e043808b062a3c8a072c1bf014302840ed826f04e2039c42b40a1821e021c0468f510142039c072847f069a064c0e540a18142043c0d081cb1b1a073c043808b03a63c940d28d55273e048a0d2c08b010e36348f78ef71e5a35440d2871309de069a091d1cd0062048c9ab89f1064d073e071856a8397043c6c68087011635440e593691aaa1af442041cb821e02840fc41a1a69a2e1c3e48193837e02840878089010e3c3c1088f108143043c8b981a101ca07540e781d9014224dc0c9854e8343043c0d09173011a021c6ae80a1239a1c8401786a30aaa021c046808b1e52039c240898b0396235a108c6f51e0d07e6043808b1e623cb437a8f2483971e1c12b8f20834f24cc19f8916821f07e40568089011a022c08789851332072c3f78543034e204a087c08d021e255c3a7895c83f32674044808d0116250449289930656208a0f9c93510462462087c089011a021c3df810f0f963c544c741cb8112256c4cc899d05da26120d3c4a512f21e4c8d78b42834b47bc35d84ff072203940d3419f9242208c49e4119811a022c08c819f106e072c149907f033e1bf48a1852f0349076e044808b2005072e37e819f228614bc0e5837b0dfa06920e5c1cb0112021c0df8f0c834b37b423b8578833f0234043808b0af6067c6a881bf1ab9067e2bd8f09015a4ccc0cf82c504e600440738414833f15ec8f7808d0116363c70e861d08fa388a08cc6fd011a021c04581190af64cd46a88e1d2666480423e857e8233061c6f388370dfa04640ed81f3034a3194222819f0141076e08c8143027e20dc04680870116076c1e083c7088a114c8a58f2883b716dc6b84119828604bc41b86310232076c06e88a91182231c45a83370a4a0e5a0edc8370dfa14bc0468087034a076c0cf858308823d420d2c52f034a26ba08cc52f0dfa04640f984a107f907ce37e852f027e04e40f981db033e36442be41f39c5a232a0edc089010e3c320e5c08d010e3d420dfcb9d05d5066608d857a830f) (q (ReplayFast.packedGroup 6 0x136c35180f310c900be017801680831a7486a8ccb002100a6014802f862a185a014c05d0d823d340628669041a10dc0148969023200d200bc003228e05743608f4d001605ac0fe90c106023dd42f3877f03ee11ec38382bb01b2024c238801717be026200bc6a1001d000e00b861100060c5436a8974800700bc17b80170c223d3414381f100160104182866905fa00bc02e8bdf02320f1429880f700ba18447a6828700360b9411091ef03ee1134001404185e600be00b8611050e002c0178301218100be00b8611050e002c01782fd02a500be00b88f70016005c3088f4d050e07c400d83050cd245746c181f708961d0c381856f032e3a5a00bcf4d0016006c00b802f00820bf403a82ef010901d67a68017001600bc02082fd0036026c03a81f6813716bc042c03d032e340450083e880eb005c02082f71e9a002c0178301010a25943e8801b10420c1411c85b7109201d43b483a080833d3400b800b005e03bc860402f862a1b5c2d887d10242379a00bc6150b6a35c2007cd2505ed002e00b8315005e1854017800f002e0c54360804105ee026c89382530bb2002a049c6690125002e02d801b0c2e2564438800b1cf604cc02f409b862a006c36082fb0c2e0d742c793130bd9024e37d915c8083006c1728041002e003c017809302721ecc02d86c10bde0c547a6801b013619a48ae8c5b007a23ac311806b12d20d64326833d158e01dc58b8da91c21026e34f867b013a449a049c05b0d820c547a6801b0126027c3b08fb7028e00f42c78e7b158e026a04fc05b0d8204f426d809d0622451433d8864813b1b0412981b30bb21f1c86c86a28127006c17240718492052403d878a805f003c7a6802f0d82057403881f10cd2026417b8f4d0036016c08a87b30df6024c04780cd01ae0b8c101827b18d221b204cc66921ce0bdc8ae8d830df6192c6bf4071805e057400780171e9a008403890e705ee016c04c876103ee04f426d81071746219204cc2f700b6439c0ae86c10f660fe4441873d0f8e3dd417d801080e300e401786c1001e005c18a8f4d003601040b582e5158e36742c782690c8e32fa017c00f002e0c547a681f7005e0bfc03880e51e9a1084116801522ba0f0a038c0991b0e01c204cc7b30036451417b805b027a1eec1c6869d013901c63d981071e9a107455886a317de0bda017cf4d03ee003c00b83150082026418887470d2e1a64038802b005e00cc074809f0f66034c073810d013901c60008f4d03ee3aa400d80e11162038c035838901ca08b483390d321e63bac7f8905521f20ad400a80710386091c23591f481cb00f45be81971a02039488540e38ec233fc7db40e180361ecc45881071e9a006c43887fb045a0fb400a8c6902221da4219850f0715027e015803301d2089c3d98489013b3d3400d822d1b06112c3b4825a813301047a681f7002e0c0c04c8257005600cc11180e909b61a8c20e801081330b0c00b80410606016c7a681f7001e0c5406c80e301ce0af412890d507ae19a403586fb020e246c779803d1e3615645e48f8680830bdc007c017062a3d3417780410d361a5c36084e1013208b40fb825b0036003c8a4840d0931026611e85b7002e0c5402086c109c21a5c1778f4d003607dc04c8075120e12a204cc01b03ee1da40704041802e0c547a6809d09c201042d7810f05f6026402082390036043c8a28f4d002e027418a84e1013e16dc177869f1002212409581f7089211340d787690b020052087c01b1e9a005c04e831509c2010404f82390b5e0174177831118a6036407390d50d4621243b3812b03ee112422681af002a1d344d5409f847216bc02e83af013e0c4462980d901ce199c67a409f84720c548a282fb0cce026604286a28083027400b831500822f7c02e8669078a14c411684e105de3d3400d809f017607dc22587430e0602642bb85d0813f01045ef805d0cd20f14298811901ed027602e8017062a3d34087809d03fa1cf204ec10f002e01741778119024608d404f809d0712138a091c05d062a090c30b815c813b005c087811900ba0bbc7a6801b046a048c542884903761b940088ab105f64824395835d199217b404e81aa8247027c399411980ba006c015907d0486192c688410f8b5e16d42f185af0b6a3dd412a8f4d03ee347c33240178036005c3608d57061a451417882530d823d340628a8f021e083438890c0821f34c401440179e9a006c08c830d06121af4178805d09c2314c10d85b101b2034c073810f0176043401889e90e9a005a08cc1190246185208cc11902471af418791df1ae104661788f4d0b62006c8a2872b06ba043c00a81190472043401889e90e12293a08cc01b045a0e140af87fd0e11043e0bc822d218104366a984ac81df00e40eb40e9805e00740db8c8881cb17e403b40e19356005206fc4c912dd002e324800b0505034606881e503c630f2068c9f703d2285205bcb31073a2d02050cdf315c1027e208866681331d8c172408988f2034202bc51d03160064475803f02e2015c29b887d19be1a9c0b3852b1a8601fc393812f05de18ec00a80e1073241ec1b5836709e2201c0fd82010e5a0a6c24f826b01d1015e0b883350a3a0064475803f002a02242a78e431a86197c09783511d5e015c1048cd319aa13b4087408982e214740c5801911d600fc6df808903be) (ReplayFast.packedGroup 6 0x1cd466240af831a2d7a050cc43031a310204dc00116b902360008b5d011a0abc043809b00ee18ec3538b5b16622d7c2468844811b39ac04f408780f2027a028c0a116c5000602880011a5e000a000c07700a208f4000809b010e000c4a2917b0bde182c2a38cb316fa340467586a9011a18cc4a4881b04b203c433e4087810e000a04fc00116c9021e000808704fe2d92043c09f010e2d0204fc6330c7a324a043c051128a027c000809b0d520e7c1be884b0fb6021c3058ac116fa331c4bb866b0851021e324882107a604bc1ca890f09ad01460008b650006026c305849504fe01444d28963178a235404380af0d522d02057cb4f073e212c0578cd917563392057c6b716b5021e46a8cb1198a33a46738ccd0d521ad441f4051800609fc24a809b00a2021c55f80af196233143358a1a810f000c24a827f0136021c07a8a7f161230e433589f6810f028400184950136021c5d68a99190e18fc36980b0810f0284001809b147a18f424a8b41010e1404058c60b0a720d6c0f483150dae285204fc443190e14a45524001813e000404d807715c218fc690409f8162000426687f5013e000a058cb370162026c69040b180022eba057c0b1178d000600080c10c761f344198501183202bc55f91971435000604d8d210182000c05c8a070d8a02d406884a100021dd41d880c8800300045af40d18f4200046488aba816b026c69080c10f9a20a43ff8039016a03361f682290bd6244a05ac09b1a42145405c87f500061284325845b0d8201fc23891c90762094c34f895f0169030600180b9140e1b1404d89890182348428a8ac90dee12841d8807f09be02d4064847104a61a6c34f895e8193183c1fd40c1940e2ae460987cd106614040298c3f232e285a05cca070d4a1f3441488330a0202e46098ab91752335c80c8fcf00a630fa05cc0b9069e1f3441985010192034475c80c115f103265348ab71ada26f2060c7cd106614047e78af6817300e4356809b015e34845408ffb04521e5a057c63b00a6310a04fc25f0fc1026e51e833515ed01d601c83331af9014e7fd823d13463fec11e8235062640a4826809b006a01d434c81bb071a000c0a3805302b101d67fd8235209a026c01a863100ea087418990291ff61aac4a780c480eb3fec11a823d092246dc7fd82290626413431886ed032e103c30787cd2192392c414816f022e1ffc2a780ed218a288403a409b9ff608f48db8313205218c409281210922087452d894f018a05bc3768a230072026c530809d8c1e430204dd1a11eee3ff41a585d9040a057a04cc2451535024e35386a916ee2d34042c03f000501e6712800280eb19643298cf880d71bcc056864b094205ec3c789b1090d017e169875a80bb2c246ad80b909a100b6296802d0942116a02dc51d073d0156334845c8083085428440018ca617c42c3863b0f9a040442682d50fba381441789ff08461c6496a81851b66119407f8000800f00e4003803d00063f2c4d2860700423f64450831305b60bbc14b80cd01ae036c1429145101201e410585591d0d001e003858f0d8200e401e8003140e08e459f860700420c4c1778f9302163a24093854f006a441c4b28a0d07863fc40be88b8800f001c19e858f0d8200e4001860700420bec77185e4800f1b0401c80030c0e001c37182a703e1001e503803d0082000c01089a5000e0c4c3628a950bf5010600189a5175d001e62d800300420bbc4d2858f0d8214bc02a812b03a2017c0038180800b181c00240018002071a017c0010a0500a600091ec80430084014800784aa181c2c78007073500a630384f680431b0417883f7018a0ea4011802118b6163c33c81291cf63df400a40238c0e430200bc0790a9e40e2005c13902b1000e06e8c990006005c76c800303ba1f7c4dc800b062a006c01182ef0ad21b9c37581130f1a185c01e8d95158d008e17b800303ba002c18a8617002e000c0ee87df137200a400d88210b660b948a4878d0b8a00bc0b08f84802f000c0ee87df137200a400583150036008c00b82f70c2e20842d982e52292010451385c4802f07743ef801b05de005c2b48617062e192401e8ac700831e3475f4023800607743ef800b062a0f8c01182ef002e006c2b48617062e192401e8ac71d81008e1f1800303ba1f7c4dc802900160c5400d82f7004614b430b86151042090411c85b30b5626a436082e522923ad476085c50b0247bc4b281ab015d008e005800303ba1f7c4dc8029062a008c29786170c2a418c41082410b66316c655914922424732011c00b000607743ef89b9062a006c30b8615062e418c4108241047216cc2d586c11d821b7c2e285810602008c2f6811701b21c1a014c003005239b42108e6307be254c73f4029803600a4103888d005d00a6001800b005243a43ef83150952077400d86170b66241a017c003039240c4819895307be40d2014c003005231e43ef402980160c54001895303ba12a400bcd3d0c2d002e00182f91215000e005801b1e9a000c36080170b1e00a418a82fd0602032402085b518b619a401e802f197e136c50c806911d601ac06085e0805f005c00186c10016006c7a680290602053c06440298b1e1b040628c5b05e619a40bc84db14320bc43d785b5228a0b8c10c401780061b047a6800b0036005c014802f018a0bd402d812122ba)))) (q (q (ReplayFast.packedGroup 6 0xc016805b0006005c46a87cd106213ac020882880cf008c00180170d8a1f34414802d00b6015441884eb0c962b0c0298e6911aa01060208a7109e6029c67982c10ac9010600088d50f9a20a4020902880a7008c11487cd10661404414866d0ffe00e41ca85a30b4e1a3c36c805309a22aa45058c05232e30d202dc36300d60c4c82580ad00b6107c392918d03da02845588b871ea9016e0568535046a0bbc3de81b110e6487c6aa402d8006005c01187cd10521ffc01c864b0b36024404780951afe1e44016875104522ac42f5887f1246266c6b6893f205234740b99138809320a433680011b76010e0b48036808304bc3368dbb006f3014554832f197500be08f8147115500ae28b8108804700bc3e688290ffe00e401180370c7600ac01787cd10521ffc01c859b0d8a3fec814904d062608a4827824304421cc42d3905b041e087c02090750c1e1b040458b970696010c3c0938900921934608802480931f34417871901f61c2c83840438f9a20a43ff8731049500de015802f0f9a20a43ff80390fa617ac5ec402b80f600bc3e68827222e166c0018ffb209a00dc8918243067a0d2c1a4802b0cea1fdc18987010cc2177c47940378e023fec1898371209e448c9f1865a805f012403381030f9a20bc38c802f1bbe01da017c7cd106614044178719009201ec2ad805b084e000c1ee810300ce00dc04f801500ee443416986570caa07ac24980430f9e22b4017406780921f3441491f7162601dc4868aee809300dc2cd86a5000601242ad87cd105222cc56d801711aa01f2024c05b006e000c00b8add01020124000405b80b601943e688330a0220bc38c88290206019c5848d73160d019e081807700060f740338adb1bbe4434782856d08d203f424982b903721f3c45e802e80cf35cc56e88631e090196696807080b700dc0018067002e019429d87cd10521a9402d800080cb000c03380170b360194320809880cb1a9401b87cd26a6019c001801700ca28e2033c067146a019c518809f1465019e3e6882900ce026c233852715ea027e3e688330a020cfc78280768137026c2938adc81371f3441480370b361a9403ecbcf073d019e3e688291612149c0338b85065e2e92033c039006e01f2032cfb90001012628c8d20806f00dc4dd87cd105200e435687ff00920bdc097871b0001012611485eb172100de35681030db61b1c41487ff027612ca014c641077d00765038ae68023027c371801d05460c8404f86e3003a0a749bd82a301521c943708275069e09a4062826300ca0aa4008818306ea491c97c83d9005100461a7835f026a00440fa84151bda4b746fe846100510076371809f014600dc56180a1003a305201bc2df013e02240568321051a099c061832101360b7413086970d3e093c01b932b23de085c126815b09fe283201bc24f05ba084c00081f50aa61054900803727660c8c167846105b202fc152831b06f2019c2b08049056605d457c40a18dca1b8c5618f090359027e04f81e70dca1b840be8375064210d204fc3130189023617780ce811310c400d808d0111026e6f682be811b348c0ff852f032a4184098854d0ba5022616f82e11a4607fc2978795053206b4729808920c101c60a187b31c7e175c059406d8d4e059202ac235071d005e04d873f002e012e03c8096802f1cfc03684a1011a012c04f8055013601c4103801680ab153c02a409b876214c446c809b07de10b204fc9ed0096023403684a1076214c40a18e270f66139438191230d3e1d0c22780ce813726941d885310e7e137c118842c80970234036849d09461cfc8148145027a3fec1898b930486413c015804b0cb64f8c0e6408d80da128425183b10a62192c75a81410bb605148af809b011a3fec11a84e6813734bc03c80bc811b081c38187c5111a093a036c06d07620ff2045d04d1ff60c4c05d8d5680db022c1d8832108ae01b4952408b81aa457c387817e810f0c4c3ce405599be022a028c6a1022d003631d88f48003003400091b7161500060068315000600045ff8050800300040068de702720c540018d710d7a0564010805196ba2d84000800d0d7a166c0288d71047604b4713834f00060c5402a83c91bce04bc5a08b3104520c5435e859b0a4a0e7424d8803100a12d4275807906de25d43b8819701be42b429b8651145a36644aa4051800200342cd834f0d7a389c6b88de7062a04fc453812d011a0b94028871d01761c7c42388d5067a052c19b8ae080ab14d432580ad010e01546e08362811b190c31d8bc6810f02b432588610942106203ac12f249100365b2800d140e2d7403a8b6116ca1f3441487ff007217ac1148d5900021ecc05b407596ca1ab400687cd105247dc3ff803900020dfc5b0400d96ca01dc006803900a2340c5b0404386820782006cb65001a2d843e688290ffe00e4011c7d30bd500365ae8af700ea2d9401c8693105247dc0218039178e33a412e801b001a008c673407596ca00e4000808716c22d9401c8693104e445c417871900862d6c570815100e9008e1898022810f1c040ff855f16c1010e5038b648003027c8db8087013e000418a86bd05ca0144715807900861d646b891b912ea1ba407c87f8810f026c046864b013e00048db83150d7a35c46f38d11045204bc04380bd1682011437e80a1015e2afc66e81e918fe) (q (ReplayFast.packedGroup 6 0x1f6002808480af001402b403f800a00fa03dc00516f901d60028a0080e30014265406d800a251a035c0050755019e002846e80c300141e6405d800a17ca02dc0050a8d0156002862280a700141f24049800a14fa023c0051a01010e0028cce80830014451403d800a32a201dc005149100e60028b6e806f00144754035800a2eea019c005179900b60028926805700145814029800a2cf2011c0051781007e0028b58803b00145764013800a2c5a006c0051699001e5c08005801a001c50388a1094e000c00b80050ab622841578039140e279a006c007001a2bec009800d148200140018017166a1484356849121c1004e0018017001a234c0384007800a0034003801d14822bec5a286ad234e20a400f801306662b940158000802700142ad88d50025007e006802d1669007600f87cd105e1c64003801d0006008c3238535134a0ecc57e803900ee15d457f4023800a2bcc0148076803f001c00e8a07003e0ccc0118adb005b01dc0028029891a099400040238f9a20bc38c8a070006191c29a89a507662b9c01c80770aea2ba200fc6ad140e00142ad88d5007220b4364401d940e00142ad88d5094e28c400e8d20800f00340c58007094e0cd45038afa800f00142ad88d5001a001c57d8a071a422b5400ec63f00ed001e03b80050ab623540038013808e3482003c005000e156c46a8d210c7a004c4d28002800f00142ad88d5001a001c5b8801d0d5a31aa003c0050d5e17dc00388dc8027003459a8a07175d001e0238a07105900160068013000a2d9c50380771bb222fc5b540058006007c03b803d0472090450386a50f9a20a48fb8005116e2b5c57783770c7e0ccc584839f0a4a2c1c3d589a51626101c39b8b10800b1f344198501105e1c6401c800300ee281c0118029134a001c3038c7d000a2ebc32689f9080500a600e8c1b15f9008e3e68827222e20bc38c80391cea194c6ef8ad4803f1f3403b800d0d5a2c3c413911715f60cfc25f40138006003403b801316ce281c3568ae30c7e008c00f8a3f055e0cec693401f80ee004c0068b67140e2b8c31f88a1003d008e571863f002e007e46a872f1a41004e00a8003001a004c503808911a6290400f8b53222a20a43368d47168a059c6a182ef1ff5007e0068a070d5a02245208019168a011c29390e115f5004e0098039000601dc006801f15ca250c349882926a619b41a9802314822f9c0ff852f20c22d1400085370d09008e00686a50676070477a8b35002e2d1200fc03d0482000c011801f032a07fc72982ef1c81008e38089a918ca26940cb806102fa0c6a00fc6ad000634dc5d7877280271c0400180770026005c38a8baf1ff6007c11c8ba1101201fc177861f11c1007e0068ae514822b2441e4013807201dc380800d00262d4c56f863f003d004e03b8693105219b43808015001a004c5a28d47148207fc2af8b72802701dc380801309aa2ebc00fc077000e0c4c16b903e80271a4c41391170006181c00082d71b6d003600680390f9a20a43ff801f005a0fb411485eb26a6000401486a514e21dda006c0290c8200e43e688290ffe007c01683ed045217ac0068013098a008c017889d1a66248a017c31311d9004e0148641001a007c011859b0d8a00e43e6801910521ffc019803507da08a42d089ef0b4e16141ca8897006e0bcc00986c1005e1e72009c2070026183c8154037801a00a432080390f9a20a43ff8035003e0fb411485a7072a1a0201ac5330f6630b43fe4033801a1c54014864100721f3441487ff1ff608a400685eb004600642d0858513de00e40188acf1a66307a018c31320521b04043802f846e1a8a014c00d00621c5401485fd0f9a20a43ff801f07da08a42f5802f153e0cbc600402f803e00a42fe87cd005e20a2018c0290c7617f400f802d07da33c43e682291052410c017c7ff019900b600f8065001900a6081869310521ffc00f800d004632846ac85eb072a08a40a083ec801b007c01c859b09221f3441487ff001a00a42d082290cda0bdc097802c805300a400f8589167100a63e688290cda1ffc01c803b00ea00a2016cdbb00010036006801f16590036016801f005e008c825800d0f9a20a43ff8039006202240088ffb168608a411a85eb0b4216144b68cbb022e123465388c5000100c60418b08805f1f349a986a50eee0002016c01f001a1f3441487ff00721a941f682290bd600b4599839e805b007c1f680390f9a20a43ff82290bd61b7401b401f805a000c00b86c50b36008c01c80330062007c81487cd10521ffc8fb83a5005e4d4c0008041148900c61d280310c9614d40568e77014a1c3c04680c5037a0272019c033002e192c17b801f015a2b0a017c6350b1217ac11482f70c5a007a016c02d0006005c01187cd105247dc33687ff0072192c2cd86c5005e18d42c48d590bd60e54114862d05ee0e3c0978ac3015600d40908001008609649bd82c51c2a449c6dd85a480870bdc090864b15860c847fd816d020a1d4c15e91270e51010628e86ad008221dc5a4404193fa01b4517402f80060104250852d0046005c36287cd105200b402d805500ce02ac01a83530c9600040178455080e45d440f8049025e40a453880430a3207140538c33142100be00087cd104e445c414866d00460e5401780531ff6047402e8ca705563012020c6c50046) (ReplayFast.packedGroup 5 0x5c024805b1ff608a41b640098626001c00d803f001e0024262800d081e0272006cffb0b2a00c2004c313000e1ff400d802f0002024401680570081001e03f800d00ee002400d8313003a008403d86530d6641348148011000e014c00c80371a0e37540bb833d0e02456c40b8022801b002400d8313003a00440038053006e17bc006804d0051007600483130022230c003c01f005601dc00c8011000e1944019801d000900ce004821d06263fec00d80110042065c83b8e4d00e2058a00ec03d0039007e00f80068047010c000401f8072007c03b865100560064004801b006e0054011833304ba00f400289a5032e3a2c0234023802200cc01a851f004500f619989308073007c004801100ee194401e801b0072065c3bf8c770c0e009a01ec4050e0e00e600483132185007e00487010a5e07fc0038e5100ee002404280190ca200f401c801e807b01dc328802b003200440048037006a017401e83330d6a3754189821d1c2500e635a87d713c500a600f806d0075006600488d500ce006c365805a80230034008802900123fec11e8005205204bc1148c6d000d0046043800100ee001c3288019080e00443258009003600e406584a10236305c2a9832122d500e60088037005600ec0068171066a00e429e82cc803301dc008805b001200dc00c80070ca200ac19a83831846109400287370105006601d80118c96002400d8077011200448a180ad0a6a006402a836300020e9473b8407000e1d3c01c4055812205cc3c8401980220d841b58369045e0bbc00c40278c4a3fea004c00d004e00ec0098037132a1ea403a833900120d5a013c013004e0cc40154027804e01dc0148075000201bc0034027805601dc003802700aa01a4002840f0351009e0038003134a001402f864b015a19440d48d110bde06d40138e8d1586241c11484a100c605ec1ca84070c35017e003805580aa004c00e865100bd019e01485250019013e8cb8014806f01dc31980068033198c151400f801e006424a8002803301f4007c6c30032130c00781450116013c7fd8005003246bc26186c3001e0514045806709860064361800f0006051409e804f0116005c0248007006e02348c781bb1bda031c178408d80f61a9c8d7805b070e106c00e8c370055013e38e82ef009e0312045c12d0e3a35c2007c6c30032130c3fc880b0dca003a023c07b008e001a043c6a90019011e0238948810b04bc814404f8d2e013a028c0511abd01be28d806e80a31a7c028403f892a00fa027c04f1319017e02f833f0d061a340c440838b2201ea036c66b0029016e036805b0103005c0014005800a2dda03fc0050125))) (q (ReplayFast.packedGroup 3 0x12540254017800a01dc004801716ce002c6b8822910aa01e45b44017800a00240088b0d00ee000c0058073092a0b945718dd911aa38a45e5401396222154587400b800a46dc0028079000a0cf435e830d061600140058009012e003c1a3815502ae35c437488f30436314c6e08de701ce01642aa80508017001400186bd00422ffc24a82f11bce002c6ba4011a36e0012004ce6b0009001e2a1853d16a10016003807d001200140048065000d00260408006800b004401d802b001201ac03080050d4e016c2048501009d00460048012801b3dfc01287888013001c00d803f000a003c004802700f6161c18987fd00a6) (q (ReplayFast.packedGroup 2 0x2d12003c005003235c41798059025a04e409780150022000c35e800902b21c3477880210c12469407586d1138a212400083ff0a9e001c6ff89bf001900660028079003200140088179001e01143738d110e6a025a00cc005001e000c35e801900362ffc452401b801e230a00cc0790009003e0028003001e) (ReplayFast.packedGroup 1 0xa0c540028003000e1b543048d710016005400b800f00ee08a413f800900220bcc097801303de20d4000400990be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40952 : (runProg 6 (evenMask 217) (s40952,get4 s40952 0) p40952).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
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
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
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
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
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
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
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
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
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
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 27] [57] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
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
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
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
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h44 h63 h64 h76 h84 h90 h91 h93 h94 h99 h108 h109 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s40952 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3778,(R Z7325 u99 99),(R u1 Z4 1)⟩,⟨Z804,(R Z4838 u76 76),Z804,Z804⟩,⟨(R (R Z1868 u99 99) u108 108),(R (R Z5538 u93 93) u117 117),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2680,Z6420,Z2680,Z2680⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4038 u76 76) u120 120),(R (R Z7683 u44 44) u108 108),(R (R Z192 u76 76) u84 84)⟩,⟨Z1087,Z4984,Z1087,Z1087⟩,⟨(R u71 Z2023 71),(R (R Z5702 u117 117) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2904 u64 64),Z6680,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4239 u117 117),(R (R Z7844 u44 44) u108 108),(R u71 Z361 71)⟩,⟨(R u91 Z1375 91),(R (R (R (R Z5112 u20 20) u84 84) u93 93) u120 120),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2297,(R Z5864 u117 117),Z2297,Z2297⟩,⟨(R u126 Z3306 126),(R (R Z6913 u44 44) u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4610 u120 120),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u1 Z1672 1),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2505 u108 108),(R (R Z6156 u44 44) u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3506,(R (R Z7141 u44 44) u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3832,(R (R Z7440 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R u65 Z849 65),(R Z4884 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R Z5578 u93 93) u120 120),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2732,(R (R Z6480 u44 44) u108 108),Z2732,Z2732⟩⟩,⟨⟨Z271,(R Z4112 u120 120),Z7732,Z271⟩,⟨(R Z1127 u94 94),(R Z5009 u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2067,(R (R Z5747 u117 117) u120 120),Z2067,Z2067⟩,⟨(R u121 Z2961 121),(R (R Z6727 u44 44) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4407 u93 93) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1458,(R (R Z5131 u20 20) u84 84),Z1458,Z1458⟩,⟨(R u62 Z2362 62),Z5960,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3352,Z6965,Z3352,Z3352⟩⟩,⟨⟨Z680,(R Z4679 u117 117),Z680,Z680⟩,⟨Z1735,Z5242,Z1735,Z1735⟩,⟨Z2582,Z6224,Z2582,Z2582⟩,⟨Z3609,Z7186,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3877,(R Z7505 u99 99),(R u1 Z40 1)⟩,⟨(R u90 Z910 90),(R (R Z4915 u20 20) u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1953,(R Z5627 u109 109),Z1953,Z1953⟩,⟨(R u62 Z2789 62),(R (R Z6544 u28 28) u99 99),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4147 u20 20) u84 84),(R (R (R Z7764 u28 28) u44 44) u108 108),(R u7 Z310 7)⟩,⟨(R u71 Z1165 71),(R Z5034 u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2102 57),(R Z5791 u109 109),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R (R Z6835 u44 44) u108 108),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z484,(R Z4459 u120 120),Z484,Z484⟩,⟨(R u63 Z1563 63),(R (R (R Z5149 u20 20) u84 84) u109 109),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u63 Z2407 63),Z6024,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3413,(R Z6996 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z720 7),(R Z4746 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1759,Z5283,Z1759,Z1759⟩,⟨(R Z2612 u122 122),Z6284,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3647,(R (R Z7244 u44 44) u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3967,(R (R (R Z7614 u44 44) u99 99) u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1038,(R Z4967 u93 93),Z1038,Z1038⟩,⟨Z1977,Z5665,Z1977,Z1977⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6612,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4176 u20 20) u84 84) u117 117),(R (R Z7808 u44 44) u108 108),(R u71 Z329 71)⟩,⟨Z1222,(R (R (R Z5065 u20 20) u84 84) u109 109),Z1222,Z1222⟩,⟨(R (R Z2185 u108 108) u122 122),(R (R Z5825 u109 109) u120 120),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u126 Z3195 126),(R Z6867 u99 99),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z557,Z4548,Z557,Z557⟩,⟨Z1639,(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),Z1639,Z1639⟩,⟨Z2463,(R (R Z6088 u44 44) u108 108),Z2463,Z2463⟩,⟨Z3454,(R (R Z7049 u44 44) u108 108),Z3454,Z3454⟩⟩,⟨⟨Z764,(R (R (R Z4766 u20 20) u76 76) u84 84),Z764,Z764⟩,⟨Z1821,(R Z5510 u93 93),Z1821,Z1821⟩,⟨Z2657,Z6348,Z2657,Z2657⟩,⟨Z3722,(R Z7275 u99 99),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3789,(R (R Z7355 u28 28) u99 99),(R u1 Z12 1)⟩,⟨Z808,(R (R Z4856 u76 76) u120 120),Z808,Z808⟩,⟨Z1876,(R Z5549 u93 93),Z1876,Z1876⟩,⟨Z2700,(R (R Z6436 u44 44) u108 108),Z2700,Z2700⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4052 u20 20) u84 84),(R Z7696 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1101,(R Z4988 u120 120),Z1101,Z1101⟩,⟨Z2041,Z5710,Z2041,Z2041⟩,⟨(R u57 Z2939 57),(R (R Z6696 u44 44) u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4248,(R (R Z7850 u44 44) u108 108),(R u71 Z365 71)⟩,⟨(R u91 (R Z1388 u89 89) 91),(R (R Z5117 u20 20) u84 84),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨Z2313,Z5878,Z2313,Z2313⟩,⟨Z3319,(R Z6925 u99 99),Z3319,Z3319⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4628 u109 109),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u65 Z1692 65),(R Z5224 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2512 57),Z6176,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3524,(R (R (R Z7154 u44 44) u99 99) u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3859,(R Z7450 u28 28),(R u65 Z28 65)⟩,⟨Z864,(R (R Z4890 u76 76) u117 117),Z864,Z864⟩,⟨Z1925,Z5601,Z1925,Z1925⟩,⟨(R Z2741 u61 61),(R Z6493 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z290,(R (R Z4123 u20 20) u84 84),(R (R (R Z7744 u28 28) u44 44) u108 108),Z290⟩,⟨(R u7 Z1135 7),(R Z5017 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2077 u120 120),Z5759,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6757 u99 99),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),Z4427,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1469 u61 61),(R (R (R Z5135 u20 20) u84 84) u120 120),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u62 Z2368 62),Z5976,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3372,Z6976,Z3372,Z3372⟩⟩,⟨⟨(R Z699 u94 94),(R Z4684 u120 120),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1741,(R Z5254 u117 117),Z1741,Z1741⟩,⟨Z2589,Z6240,Z2589,Z2589⟩,⟨Z3615,Z7197,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3881,(R (R Z7518 u44 44) u108 108),(R u1 Z45 1)⟩,⟨(R Z940 u20 20),(R (R Z4919 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1961,Z5633,Z1961,Z1961⟩,⟨(R u126 Z2816 126),(R Z6560 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4154 u20 20) u84 84),(R Z7768 u28 28),(R u7 Z316 7)⟩,⟨(R u71 Z1172 71),(R Z5039 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2123 121),Z5797,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6843 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z493,Z4488,Z493,Z493⟩,⟨(R u91 Z1584 91),(R (R (R Z5153 u20 20) u84 84) u117 117),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2423,Z6040,Z2423,Z2423⟩,⟨Z3424,Z7004,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1763,(R Z5290 u109 109),Z1763,Z1763⟩,⟨Z2623,Z6300,Z2623,Z2623⟩,⟨Z3670,(R (R (R Z7253 u28 28) u44 44) u108 108),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z3980 u20 20) u76 76) u84 84),Z7632,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1049,(R (R Z4971 u93 93) u109 109),Z1049,Z1049⟩,⟨(R u7 Z1987 7),(R Z5677 u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6632 u99 99),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4183 u20 20) u84 84),(R (R (R Z7819 u44 44) u99 99) u108 108),(R u71 Z333 71)⟩,⟨(R Z1232 u120 120),(R (R (R Z5069 u20 20) u84 84) u117 117),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2189,(R (R (R Z5832 u109 109) u117 117) u120 120),Z2189,Z2189⟩,⟨(R u126 Z3202 126),(R (R Z6878 u44 44) u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z602,Z4572,Z602,Z602⟩,⟨Z1650,(R (R Z5173 u20 20) u84 84),Z1650,Z1650⟩,⟨(R (R Z2479 u44 44) u64 64),Z6108,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3470,(R (R Z7064 u44 44) u108 108),Z3470,Z3470⟩⟩,⟨⟨Z774,(R Z4774 u76 76),Z774,Z774⟩,⟨Z1828,(R Z5514 u93 93),Z1828,Z1828⟩,⟨(R Z2663 u99 99),(R Z6364 u28 28),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3739,(R (R Z7283 u44 44) u108 108),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3806,Z7367,(R u1 Z16 1)⟩,⟨(R u1 Z814 1),(R (R Z4872 u76 76) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1893,(R (R Z5559 u93 93) u109 109),Z1893,Z1893⟩,⟨(R (R Z2715 u84 84) u120 120),Z6452,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4083,(R (R Z7719 u44 44) u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1109,Z4995,Z1109,Z1109⟩,⟨Z2048,(R Z5727 u109 109),Z2048,Z2048⟩,⟨(R u57 Z2946 57),Z6708,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4379 u93 93),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u91 (R Z1393 u89 89) 91),(R (R Z5122 u20 20) u84 84),(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨(R Z2320 u61 61),Z5906,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3325,Z6931,Z3325,Z3325⟩⟩,⟨⟨Z656,(R (R Z4636 u109 109) u117 117),Z656,Z656⟩,⟨(R u65 Z1704 65),(R (R Z5231 u93 93) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2541 121),Z6192,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3546,(R (R Z7167 u44 44) u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3863,(R (R Z7464 u44 44) u108 108),(R u65 Z32 65)⟩,⟨(R Z889 u26 26),(R (R Z4904 u20 20) u84 84),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1929,Z5610,Z1929,Z1929⟩,⟨Z2772,(R Z6508 u99 99),Z2772,Z2772⟩⟩,⟨⟨Z295,(R (R (R Z4136 u20 20) u84 84) u93 93),(R (R (R (R Z7750 u28 28) u44 44) u99 99) u108 108),Z295⟩,⟨(R u7 Z1143 7),Z5022,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2081 u120 120),(R (R Z5765 u109 109) u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3021 57),(R (R Z6789 u44 44) u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z453,Z4434,Z453,Z453⟩,⟨(R u62 Z1504 62),(R (R (R Z5140 u20 20) u84 84) u109 109),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 Z2391 126),(R Z5992 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3378,Z6981,Z3378,Z3378⟩⟩,⟨⟨(R Z704 u94 94),(R Z4716 u117 117),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1749,(R Z5265 u120 120),Z1749,Z1749⟩,⟨Z2598,(R Z6256 u28 28),Z2598,Z2598⟩,⟨Z3619,Z7201,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3885,(R (R Z7557 u44 44) u108 108),(R u65 Z65 65)⟩,⟨(R u91 Z954 91),Z4926,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1968,Z5641,Z1968,Z1968⟩,⟨(R u63 Z2827 63),(R Z6576 u99 99),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4166 u20 20) u84 84),(R (R Z7791 u44 44) u108 108),(R u71 Z320 71)⟩,⟨Z1182,(R Z5048 u120 120),Z1182,Z1182⟩,⟨(R Z2157 u44 44),(R Z5804 u120 120),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z3119 u122 122),(R (R Z6852 u44 44) u108 108),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R Z518 u27 27),Z4508,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1614,(R (R Z5158 u20 20) u84 84),Z1614,Z1614⟩,⟨(R Z2449 u109 109),Z6056,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3430,(R (R Z7023 u44 44) u108 108),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4758 u20 20) u76 76) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1773,(R Z5300 u120 120),Z1773,Z1773⟩,⟨Z2633,Z6316,Z2633,Z2633⟩,⟨Z3690,(R (R Z7261 u44 44) u108 108),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z159,(R Z4004 u76 76),(R (R Z7645 u28 28) u99 99),Z159⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z4975 u93 93) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1995 7),(R Z5690 u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2885,(R Z6648 u99 99),Z2885,Z2885⟩⟩,⟨⟨(R u7 Z337 7),(R Z4200 u93 93),(R (R (R Z7827 u44 44) u99 99) u108 108),(R u7 Z337 7)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R Z5103 u20 20) u84 84) u93 93),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨(R Z2210 u44 44),(R Z5844 u120 120),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3229 63),Z6889,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z609,(R Z4579 u120 120),Z609,Z609⟩,⟨(R Z1654 u94 94),(R (R Z5178 u20 20) u84 84),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2489,Z6124,Z2489,Z2489⟩,⟨Z3489,(R (R Z7078 u44 44) u108 108),Z3489,Z3489⟩⟩,⟨⟨Z779,(R (R (R Z4818 u76 76) u93 93) u109 109),Z779,Z779⟩,⟨Z1837,(R (R Z5518 u93 93) u120 120),Z1837,Z1837⟩,⟨Z2667,Z6380,Z2667,Z2667⟩,⟨Z3756,(R (R Z7288 u44 44) u108 108),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3826,(R (R (R Z7379 u44 44) u99 99) u108 108),(R u65 Z20 65)⟩,⟨(R u1 Z830 1),(R (R (R Z4879 u76 76) u109 109) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1898,(R (R (R Z5563 u93 93) u109 109) u120 120),Z1898,Z1898⟩,⟨Z2722,Z6464,Z2722,Z2722⟩⟩,⟨⟨Z267,Z4099,(R (R Z7727 u44 44) u108 108),Z267⟩,⟨Z1118,(R Z5004 u109 109),Z1118,Z1118⟩,⟨Z2055,(R Z5735 u120 120),Z2055,Z2055⟩,⟨(R u121 Z2955 121),Z6717,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4391 u93 93) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u90 Z1433 90),(R (R Z5127 u20 20) u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u62 Z2354 62),Z5934,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3335,(R (R Z6942 u44 44) u108 108),Z3335,Z3335⟩⟩,⟨⟨Z675,(R Z4659 u117 117),Z675,Z675⟩,⟨Z1724,Z5236,Z1724,Z1724⟩,⟨(R Z2556 u117 117),(R Z6208 u99 99),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3591,Z7179,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3873,(R (R Z7483 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R u90 Z899 90),(R (R Z4910 u20 20) u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1945,(R Z5617 u109 109),Z1945,Z1945⟩,⟨(R u62 Z2781 62),Z6524,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4142 u20 20) u84 84),(R Z7757 u28 28),(R u7 Z304 7)⟩,⟨(R u7 Z1149 7),(R Z5030 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2089 57),(R Z5780 u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3046 121),Z6806,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u90 Z472 90),Z4443,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u62 Z1516 62),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2402,Z6008,Z2402,Z2402⟩,⟨Z3385,Z6990,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4737 u76 76) u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1754,(R Z5274 u120 120),Z1754,Z1754⟩,⟨(R Z2607 u122 122),Z6272,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3637,(R (R Z7234 u44 44) u108 108),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3923,Z7566,(R u65 Z69 65)⟩,⟨Z1023,(R Z4933 u117 117),Z1023,Z1023⟩,⟨Z1973,(R Z5650 u120 120),Z1973,Z1973⟩,⟨(R u63 Z2836 63),Z6592,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4172 u20 20) u84 84),(R Z7798 u99 99),(R u71 Z325 71)⟩,⟨(R Z1205 u20 20),(R (R Z5061 u20 20) u84 84),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2162 u44 44),(R Z5818 u109 109),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u62 Z3191 62),(R (R Z6859 u44 44) u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4524 u109 109),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5163 u20 20) u84 84),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6072,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3446,Z7030,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1790,(R (R Z5307 u117 117) u120 120),Z1790,Z1790⟩,⟨Z2643,Z6332,Z2643,Z2643⟩,⟨Z3708,(R (R Z7268 u44 44) u108 108),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4022 u76 76),Z7659,(R (R Z188 u76 76) u84 84)⟩,⟨Z1078,Z4980,Z1078,Z1078⟩,⟨(R u71 Z2012 71),Z5696,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2897,Z6664,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z341 7),Z4218,(R (R Z7838 u44 44) u108 108),(R u7 Z341 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R Z5108 u20 20) u84 84) u93 93),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R Z2238 u108 108),(R (R Z5857 u117 117) u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6907 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z620,Z4595,Z620,Z620⟩,⟨Z1659,(R (R (R Z5183 u20 20) u84 84) u117 117),Z1659,Z1659⟩,⟨(R Z2501 u108 108),Z6140,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3500,(R (R Z7124 u44 44) u108 108),Z3500,Z3500⟩⟩,⟨⟨Z787,(R Z4832 u76 76),Z787,Z787⟩,⟨Z1863,(R (R Z5529 u93 93) u120 120),Z1863,Z1863⟩,⟨Z2672,Z6404,Z2672,Z2672⟩,⟨Z3763,Z7298,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3780,(R (R Z7339 u44 44) u108 108),(R u1 Z5 1)⟩,⟨(R Z805 u76 76),(R Z4842 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R Z1869 u99 99) u108 108),(R Z5546 u93 93),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2683,(R Z6424 u99 99),Z2683,Z2683⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4039 u76 76) u120 120),(R Z7692 u28 28),(R (R Z193 u76 76) u84 84)⟩,⟨Z1088,Z4985,Z1088,Z1088⟩,⟨(R Z2024 u99 99),(R Z5703 u117 117),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u57 Z2933 57),Z6684,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4240 u117 117),(R (R Z7845 u44 44) u108 108),(R u71 Z362 71)⟩,⟨(R u91 Z1376 91),(R (R (R Z5113 u20 20) u84 84) u93 93),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2304,(R Z5866 u120 120),Z2304,Z2304⟩,⟨(R (R Z3315 u120 120) u127 127),Z6915,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R Z647 u109 109),Z4614,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u1 Z1674 1),(R (R (R Z5190 u20 20) u84 84) u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2506 u108 108),Z6160,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3517,Z7147,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3833,Z7441,(R u65 Z25 65)⟩,⟨(R u65 Z853 65),(R (R Z4885 u76 76) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R (R Z5581 u93 93) u117 117) u120 120),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2735,Z6484,Z2735,Z2735⟩⟩,⟨⟨Z287,Z4116,(R Z7739 u28 28),Z287⟩,⟨(R Z1128 u94 94),Z5010,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2069,(R Z5748 u117 117),Z2069,Z2069⟩,⟨(R (R u121 (R Z2964 u89 89) 121) u122 122),(R (R Z6744 u44 44) u108 108),(R (R u121 (R Z2964 u89 89) 121) u122 122),(R (R u121 (R Z2964 u89 89) 121) u122 122)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4408 u93 93) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1459,(R (R Z5132 u20 20) u84 84),Z1459,Z1459⟩,⟨(R u62 Z2364 62),Z5964,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3353,(R Z6972 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z683,(R Z4680 u117 117),Z683,Z683⟩,⟨Z1736,(R Z5243 u117 117),Z1736,Z1736⟩,⟨Z2584,Z6228,Z2584,Z2584⟩,⟨Z3610,(R Z7192 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3878,(R (R Z7508 u44 44) u108 108),(R u1 Z41 1)⟩,⟨(R Z913 u84 84),(R (R Z4916 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1954,(R (R Z5629 u109 109) u120 120),Z1954,Z1954⟩,⟨(R u62 Z2790 62),(R Z6548 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4148 u20 20) u84 84),(R (R (R Z7765 u28 28) u44 44) u108 108),(R u7 Z311 7)⟩,⟨(R u71 Z1167 71),Z5036,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2112 121),(R (R Z5792 u109 109) u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 (R u91 Z3060 91) 121),Z6837,(R u121 (R u91 Z3060 91) 121),(R u121 (R u91 Z3060 91) 121)⟩⟩,⟨⟨(R u90 Z485 90),Z4472,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u63 Z1568 63),(R (R Z5150 u20 20) u84 84),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u63 Z2413 63),Z6028,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3415,(R (R (R Z6997 u28 28) u44 44) u108 108),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4747 u76 76) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1760,(R Z5285 u109 109),Z1760,Z1760⟩,⟨Z2613,Z6288,Z2613,Z2613⟩,⟨Z3649,Z7245,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3974 u76 76),(R (R Z7623 u44 44) u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1044,(R Z4968 u93 93),Z1044,Z1044⟩,⟨(R u7 Z1981 7),Z5670,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z6616 u44 44) u108 108),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4178 u20 20) u84 84) u120 120),Z7810,(R u71 Z330 71)⟩,⟨(R Z1229 u84 84),(R (R Z5066 u20 20) u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z5826 u109 109),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u126 Z3197 126),(R (R Z6870 u44 44) u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4554,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1640,(R (R (R (R Z5169 u20 20) u84 84) u109 109) u120 120),Z1640,Z1640⟩,⟨(R (R Z2475 u44 44) u64 64),Z6092,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3456,Z7051,Z3456,Z3456⟩⟩,⟨⟨Z770,(R (R Z4770 u76 76) u93 93),Z770,Z770⟩,⟨Z1822,(R Z5511 u93 93),Z1822,Z1822⟩,⟨(R Z2660 u99 99),Z6352,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3733,(R Z7276 u99 99),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3801,(R Z7356 u28 28),(R u1 Z13 1)⟩,⟨(R Z809 u76 76),(R (R Z4864 u76 76) u117 117),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1879,(R (R Z5551 u93 93) u109 109),Z1879,Z1879⟩,⟨Z2706,Z6440,Z2706,Z2706⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4069,Z7702,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,Z4989,Z1103,Z1103⟩,⟨Z2042,(R Z5713 u117 117),Z2042,Z2042⟩,⟨(R u57 Z2940 57),(R (R Z6697 u44 44) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4369 u93 93),(R (R Z7851 u44 44) u108 108),(R u71 Z366 71)⟩,⟨(R u91 (R Z1389 u89 89) 91),(R (R (R Z5119 u20 20) u84 84) u109 109),(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨(R Z2316 u61 61),Z5886,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3320,Z6926,Z3320,Z3320⟩⟩,⟨⟨Z652,(R Z4632 u109 109),Z652,Z652⟩,⟨(R u65 Z1694 65),(R Z5225 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2515 57),Z6180,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3528,(R (R Z7159 u44 44) u108 108),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3860,(R Z7451 u28 28),(R u65 Z29 65)⟩,⟨(R (R Z885 u20 20) u26 26),(R (R Z4891 u76 76) u120 120),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1926,(R Z5605 u120 120),Z1926,Z1926⟩,⟨(R Z2743 u61 61),(R Z6496 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨Z292,(R (R Z4124 u20 20) u84 84),(R Z7746 u28 28),Z292⟩,⟨(R u7 Z1137 7),(R Z5018 u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2078,(R Z5761 u109 109),Z2078,Z2078⟩,⟨Z3018,(R (R Z6760 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z431 65),Z4428,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1470 u61 61),(R (R Z5136 u20 20) u84 84),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u126 Z2386 126),Z5980,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3373,(R (R Z6978 u44 44) u108 108),Z3373,Z3373⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4710 u117 117) u120 120),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1743,(R Z5255 u120 120),Z1743,Z1743⟩,⟨Z2590,Z6244,Z2590,Z2590⟩,⟨Z3616,(R (R Z7198 u44 44) u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3882,Z7520,(R u65 Z62 65)⟩,⟨(R (R Z941 u20 20) u27 27),(R Z4923 u93 93),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1962,(R Z5634 u117 117),Z1962,Z1962⟩,⟨(R u126 Z2818 126),(R Z6564 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4158 u20 20) u84 84) u109 109),(R (R (R Z7778 u44 44) u99 99) u108 108),(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),Z5040,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2125 121),(R Z5798 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z6844 u28 28) u44 44) u108 108),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z500,Z4492,Z500,Z500⟩,⟨(R u91 Z1585 91),(R (R (R Z5154 u20 20) u84 84) u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2432,Z6044,Z2432,Z2432⟩,⟨Z3425,(R (R Z7012 u44 44) u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4755 u20 20) u76 76) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1764,(R Z5295 u120 120),Z1764,Z1764⟩,⟨Z2629,Z6304,Z2629,Z2629⟩,⟨Z3671,(R Z7254 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3982 u76 76),(R Z7633 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1050,(R Z4972 u93 93),Z1050,Z1050⟩,⟨(R u7 Z1990 7),Z5678,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2879,(R Z6636 u99 99),Z2879,Z2879⟩⟩,⟨⟨Z334,(R (R Z4184 u20 20) u84 84),(R Z7822 u99 99),Z334⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5070 u20 20) u84 84) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2200,(R (R Z5833 u109 109) u117 117),Z2200,Z2200⟩,⟨(R u126 Z3207 126),(R (R Z6879 u44 44) u108 108),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z603,(R Z4575 u117 117),Z603,Z603⟩,⟨Z1651,(R (R (R Z5174 u20 20) u84 84) u117 117),Z1651,Z1651⟩,⟨(R (R Z2480 u44 44) u64 64),Z6112,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3471,Z7070,Z3471,Z3471⟩⟩,⟨⟨Z775,(R Z4777 u76 76),Z775,Z775⟩,⟨Z1830,(R Z5515 u93 93),Z1830,Z1830⟩,⟨(R Z2664 u99 99),Z6368,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3741,Z7285,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3808,(R Z7370 u99 99),(R u1 Z17 1)⟩,⟨(R u1 Z817 1),(R Z4874 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1894,(R (R Z5560 u93 93) u109 109),Z1894,Z1894⟩,⟨(R Z2716 u84 84),(R Z6453 u28 28),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4087,Z7722,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1112,(R Z4999 u120 120),Z1112,Z1112⟩,⟨Z2052,(R (R Z5728 u109 109) u117 117),Z2052,Z2052⟩,⟨(R u57 Z2947 57),Z6712,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4380 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 (R u90 Z1421 90) 91),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u91 (R u90 Z1421 90) 91),(R u91 (R u90 Z1421 90) 91)⟩,⟨(R Z2321 u61 61),Z5918,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3326,Z6934,Z3326,Z3326⟩⟩,⟨⟨Z657,(R (R Z4639 u109 109) u120 120),Z657,Z657⟩,⟨(R Z1706 u99 99),(R (R Z5232 u93 93) u120 120),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u121 Z2542 121),(R Z6196 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3547,(R (R Z7168 u44 44) u108 108),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3864,(R (R (R Z7470 u44 44) u99 99) u108 108),(R u65 Z33 65)⟩,⟨(R (R Z890 u20 20) u26 26),(R (R (R Z4907 u20 20) u84 84) u93 93),(R (R Z890 u20 20) u26 26),(R (R Z890 u20 20) u26 26)⟩,⟨Z1931,Z5612,Z1931,Z1931⟩,⟨(R u62 Z2774 62),Z6512,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z296,(R (R Z4138 u20 20) u84 84),(R (R Z7752 u28 28) u99 99),Z296⟩,⟨(R u7 Z1145 7),Z5024,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2082 u120 120),(R Z5766 u109 109),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6791,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R Z461 u26 26),Z4435,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u62 Z1509 62),(R (R Z5141 u20 20) u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2393 126),Z5996,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3380,(R Z6982 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z705,(R Z4722 u120 120),Z705,Z705⟩,⟨Z1750,Z5266,Z1750,Z1750⟩,⟨Z2599,Z6260,Z2599,Z2599⟩,⟨Z3620,(R Z7208 u99 99),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3886,(R (R Z7561 u44 44) u108 108),(R u65 Z66 65)⟩,⟨(R u91 Z958 91),Z4927,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1969,(R Z5643 u117 117),Z1969,Z1969⟩,⟨(R u63 Z2830 63),Z6580,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4168 u20 20) u84 84),(R (R Z7792 u44 44) u108 108),(R u71 Z321 71)⟩,⟨Z1197,(R (R Z5051 u117 117) u120 120),Z1197,Z1197⟩,⟨(R Z2159 u44 44),Z5805,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R Z3120 u108 108) u122 122),Z6855,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R Z519 u27 27),Z4516,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1620,(R (R Z5159 u20 20) u84 84),Z1620,Z1620⟩,⟨(R (R Z2450 u109 109) u127 127),Z6060,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3434,Z7024,Z3434,Z3434⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4759 u20 20) u76 76) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1779,Z5301,Z1779,Z1779⟩,⟨Z2634,Z6320,Z2634,Z2634⟩,⟨Z3691,(R Z7265 u99 99),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4006 u76 76),(R (R (R Z7648 u28 28) u44 44) u108 108),(R Z162 u20 20)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z4976 u93 93) u120 120),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1996 7),Z5691,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2888,(R Z6652 u99 99),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z338 7),Z4204,(R (R (R Z7828 u44 44) u99 99) u108 108),(R u7 Z338 7)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R Z5104 u20 20) u84 84) u93 93),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨(R Z2212 u44 44),(R (R Z5847 u117 117) u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3230 63),Z6892,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z612,(R Z4580 u120 120),Z612,Z612⟩,⟨(R Z1655 u94 94),(R (R (R Z5179 u20 20) u84 84) u117 117),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2490,Z6128,Z2490,Z2490⟩,⟨Z3491,Z7080,Z3491,Z3491⟩⟩,⟨⟨Z780,(R (R Z4819 u76 76) u93 93),Z780,Z780⟩,⟨Z1856,(R Z5519 u93 93),Z1856,Z1856⟩,⟨Z2668,Z6384,Z2668,Z2668⟩,⟨Z3759,(R (R Z7289 u44 44) u108 108),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3827,(R (R Z7392 u44 44) u108 108),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),(R (R (R Z4880 u76 76) u109 109) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1918 u109 109) u117 117),(R (R Z5574 u93 93) u120 120),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨Z2723,(R Z6468 u99 99),Z2723,Z2723⟩⟩,⟨⟨Z268,(R Z4107 u117 117),(R (R Z7728 u44 44) u108 108),Z268⟩,⟨(R Z1123 u94 94),Z5006,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2056,(R Z5739 u117 117),Z2056,Z2056⟩,⟨(R u121 Z2956 121),Z6719,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4392 u93 93) u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1449,(R (R Z5128 u20 20) u84 84),Z1449,Z1449⟩,⟨(R u62 Z2356 62),Z5942,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3337,(R (R Z6955 u44 44) u108 108),Z3337,Z3337⟩⟩,⟨⟨Z676,(R Z4660 u117 117),Z676,Z676⟩,⟨Z1726,Z5237,Z1726,Z1726⟩,⟨Z2560,Z6212,Z2560,Z2560⟩,⟨Z3594,(R Z7181 u99 99),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,(R (R Z7484 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R u90 Z907 90),(R (R Z4911 u20 20) u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1948,Z5623,Z1948,Z1948⟩,⟨(R u62 Z2783 62),Z6528,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4144 u20 20) u84 84),(R (R (R Z7759 u28 28) u44 44) u108 108),(R u7 Z305 7)⟩,⟨(R u71 Z1158 71),(R Z5031 u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2091 57),(R (R Z5783 u117 117) u120 120),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3047 121),(R (R Z6814 u44 44) u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z473,Z4447,Z473,Z473⟩,⟨(R u62 Z1520 62),(R (R (R Z5145 u20 20) u84 84) u120 120),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2403,Z6012,Z2403,Z2403⟩,⟨Z3386,Z6991,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z714 7),(R Z4738 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1755,Z5275,Z1755,Z1755⟩,⟨(R Z2608 u122 122),Z6276,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3642,Z7240,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3939,(R (R (R Z7593 u28 28) u44 44) u108 108),(R u65 Z70 65)⟩,⟨Z1027,(R Z4934 u120 120),Z1027,Z1027⟩,⟨Z1974,Z5653,Z1974,Z1974⟩,⟨(R u63 Z2839 63),Z6596,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4173 u20 20) u84 84) u117 117),(R (R (R Z7799 u44 44) u99 99) u108 108),(R u71 Z326 71)⟩,⟨Z1206,(R (R Z5062 u20 20) u84 84),Z1206,Z1206⟩,⟨Z2171,(R (R Z5819 u109 109) u117 117),Z2171,Z2171⟩,⟨(R u62 Z3192 62),Z6861,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z547,Z4527,Z547,Z547⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R (R Z5165 u20 20) u84 84) u109 109),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2454,(R Z6076 u99 99),Z2454,Z2454⟩,⟨Z3447,(R (R Z7031 u44 44) u108 108),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1791,(R Z5308 u117 117),Z1791,Z1791⟩,⟨Z2646,(R (R Z6333 u44 44) u108 108),Z2646,Z2646⟩,⟨Z3710,Z7270,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4023 u76 76),(R (R Z7663 u44 44) u108 108),(R Z189 u76 76)⟩,⟨Z1079,Z4981,Z1079,Z1079⟩,⟨(R u71 Z2013 71),(R Z5698 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2899 u64 64),Z6672,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u7 Z342 7),Z4227,(R (R Z7839 u44 44) u108 108),(R u7 Z342 7)⟩,⟨(R u91 Z1372 91),(R (R (R Z5109 u20 20) u84 84) u93 93),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z5858 u117 117),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6909,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z621,Z4598,Z621,Z621⟩,⟨(R u1 Z1663 1),(R (R (R Z5184 u20 20) u84 84) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2502 u108 108),(R Z6144 u99 99),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3501,Z7126,Z3501,Z3501⟩⟩,⟨⟨Z794,(R Z4833 u76 76),Z794,Z794⟩,⟨(R (R Z1865 u99 99) u108 108),(R Z5530 u93 93),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨Z2674,Z6408,Z2674,Z2674⟩,⟨Z3764,(R Z7300 u99 99),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3782,(R Z7343 u28 28),(R u1 Z6 1)⟩,⟨(R Z806 u76 76),(R (R Z4846 u76 76) u120 120),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1870 u108 108),(R (R Z5547 u93 93) u117 117),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2694,Z6428,Z2694,Z2694⟩⟩,⟨⟨Z194,(R (R Z4050 u20 20) u84 84),(R (R (R Z7693 u28 28) u44 44) u108 108),Z194⟩,⟨Z1098,Z4986,Z1098,Z1098⟩,⟨Z2030,(R Z5705 u120 120),Z2030,Z2030⟩,⟨(R u57 Z2935 57),Z6688,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4243 u120 120),Z7848,(R u71 Z363 71)⟩,⟨(R u91 Z1377 91),(R (R Z5115 u20 20) u84 84),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2306,(R (R Z5869 u117 117) u120 120),Z2306,Z2306⟩,⟨Z3317,Z6920,Z3317,Z3317⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z4623 u109 109),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u1 Z1677 1),(R Z5222 u93 93),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2507,Z6168,Z2507,Z2507⟩,⟨Z3519,(R (R Z7148 u44 44) u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3854,Z7443,(R u65 Z26 65)⟩,⟨(R u65 Z856 65),(R (R Z4886 u76 76) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1923 u109 109) u117 117),Z5596,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2738,Z6488,Z2738,Z2738⟩⟩,⟨⟨Z288,(R (R Z4121 u20 20) u84 84),(R Z7742 u28 28),Z288⟩,⟨Z1129,(R Z5013 u109 109),Z1129,Z1129⟩,⟨Z2071,(R Z5750 u120 120),Z2071,Z2071⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6746,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4411 u93 93) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1461,(R (R Z5133 u20 20) u84 84),Z1461,Z1461⟩,⟨(R u62 Z2365 62),Z5968,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3355,Z6973,Z3355,Z3355⟩⟩,⟨⟨Z689,(R Z4682 u120 120),Z689,Z689⟩,⟨Z1739,(R Z5244 u120 120),Z1739,Z1739⟩,⟨Z2585,Z6232,Z2585,Z2585⟩,⟨Z3613,Z7193,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,Z7510,(R u1 Z42 1)⟩,⟨Z917,(R (R (R Z4917 u20 20) u84 84) u117 117),Z917,Z917⟩,⟨Z1956,(R Z5630 u109 109),Z1956,Z1956⟩,⟨(R u62 Z2792 62),(R Z6552 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4150 u20 20) u84 84),(R Z7766 u28 28),(R u7 Z314 7)⟩,⟨(R u71 Z1169 71),Z5037,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2117 121),(R (R Z5793 u109 109) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3071,(R Z6840 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u90 Z486 90),Z4476,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u63 Z1569 63),(R (R Z5151 u20 20) u84 84),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u63 Z2415 63),Z6032,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3417,(R Z6998 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z723 7),(R Z4749 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1761,(R (R Z5288 u109 109) u117 117),Z1761,Z1761⟩,⟨Z2619,Z6292,Z2619,Z2619⟩,⟨Z3651,Z7246,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z3978 u20 20) u76 76) u84 84),(R (R Z7627 u44 44) u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1046,(R Z4969 u93 93),Z1046,Z1046⟩,⟨(R u7 Z1984 7),(R Z5672 u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6620,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4180 u20 20) u84 84) u120 120),(R (R Z7812 u44 44) u108 108),(R u71 Z331 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5067 u20 20) u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2187 u122 122),(R (R Z5828 u109 109) u117 117),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u126 Z3198 126),(R (R Z6874 u44 44) u108 108),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4560 u109 109),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1642,(R (R (R Z5170 u20 20) u84 84) u109 109),Z1642,Z1642⟩,⟨(R (R Z2477 u44 44) u64 64),Z6100,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3458,Z7056,Z3458,Z3458⟩⟩,⟨⟨Z771,(R Z4771 u76 76),Z771,Z771⟩,⟨Z1824,(R Z5512 u93 93),Z1824,Z1824⟩,⟨Z2661,Z6356,Z2661,Z2661⟩,⟨Z3735,Z7278,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3803,(R Z7359 u28 28),(R u1 Z14 1)⟩,⟨(R Z810 u76 76),(R (R Z4868 u76 76) u109 109),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1885,(R Z5552 u93 93),Z1885,Z1885⟩,⟨(R Z2713 u120 120),Z6444,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4072,(R (R Z7708 u44 44) u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,Z4991,Z1105,Z1105⟩,⟨Z2044,(R Z5714 u120 120),Z2044,Z2044⟩,⟨(R u57 Z2941 57),(R (R Z6700 u44 44) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4372 u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u91 (R Z1390 u89 89) 91),(R (R Z5120 u20 20) u84 84),(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨(R Z2318 u61 61),Z5894,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3321,(R (R Z6928 u44 44) u108 108),Z3321,Z3321⟩⟩,⟨⟨Z653,(R (R Z4633 u109 109) u117 117),Z653,Z653⟩,⟨(R u65 Z1695 65),(R (R Z5227 u93 93) u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2518 57),Z6184,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3531,(R (R Z7163 u44 44) u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R Z7452 u28 28),(R u65 Z30 65)⟩,⟨(R Z887 u20 20),(R (R Z4895 u76 76) u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1927,Z5608,Z1927,Z1927⟩,⟨(R Z2744 u61 61),Z6500,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z293,(R (R (R Z4133 u20 20) u84 84) u93 93),(R Z7747 u28 28),Z293⟩,⟨(R u7 Z1139 7),Z5019,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2079 u120 120),(R Z5762 u109 109),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6762,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z436 u89 89),Z4431,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R Z1471 u61 61),(R (R Z5138 u20 20) u84 84),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u126 Z2388 126),Z5984,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3375,Z6979,Z3375,Z3375⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4711 u117 117) u120 120),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1744,(R Z5260 u109 109),Z1744,Z1744⟩,⟨Z2593,Z6248,Z2593,Z2593⟩,⟨Z3617,Z7199,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3883,(R Z7532 u99 99),(R u65 Z63 65)⟩,⟨(R (R Z942 u20 20) u27 27),Z4924,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1963,Z5636,Z1963,Z1963⟩,⟨Z2825,(R Z6568 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4160 u20 20) u84 84) u109 109),(R Z7781 u99 99),(R u71 Z318 71)⟩,⟨(R u71 Z1175 71),(R Z5044 u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2131 u109 109),(R Z5799 u120 120),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3115,(R Z6845 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R Z514 u27 27),(R Z4500 u117 117),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5155 u20 20) u84 84),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2434,Z6048,Z2434,Z2434⟩,⟨Z3427,(R Z7016 u99 99),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4756 u20 20) u76 76) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1770,Z5296,Z1770,Z1770⟩,⟨Z2630,Z6308,Z2630,Z2630⟩,⟨Z3677,(R Z7255 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3984 u76 76),(R (R Z7639 u44 44) u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1072 u117 117),(R Z4973 u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1992 7),(R Z5680 u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2882,(R (R (R Z6640 u44 44) u99 99) u108 108),Z2882,Z2882⟩⟩,⟨⟨(R u7 Z335 7),(R Z4197 u93 93),(R (R (R Z7823 u44 44) u99 99) u108 108),(R u7 Z335 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5071 u20 20) u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2206,(R (R Z5835 u109 109) u120 120),Z2206,Z2206⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R (R Z6880 u44 44) u108 108),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z605,(R Z4576 u117 117),Z605,Z605⟩,⟨Z1652,(R (R (R Z5175 u20 20) u84 84) u120 120),Z1652,Z1652⟩,⟨Z2482,Z6116,Z2482,Z2482⟩,⟨Z3472,Z7073,Z3472,Z3472⟩⟩,⟨⟨Z776,(R (R Z4813 u76 76) u93 93),Z776,Z776⟩,⟨Z1831,(R Z5516 u93 93),Z1831,Z1831⟩,⟨(R Z2665 u99 99),Z6372,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3754,Z7286,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3809,(R Z7377 u99 99),(R u1 Z18 1)⟩,⟨(R u1 Z823 1),(R (R Z4876 u76 76) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1895,(R (R Z5561 u93 93) u109 109),Z1895,Z1895⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6456 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4091 u109 109),(R (R Z7723 u44 44) u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,Z5002,Z1114,Z1114⟩,⟨Z2053,(R (R Z5729 u109 109) u120 120),Z2053,Z2053⟩,⟨(R (R u57 Z2948 57) u61 61),Z6714,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z387,(R Z4384 u93 93),Z387,Z387⟩,⟨(R u91 (R u90 Z1424 90) 91),(R (R (R Z5124 u20 20) u84 84) u120 120),(R u91 (R u90 Z1424 90) 91),(R u91 (R u90 Z1424 90) 91)⟩,⟨Z2348,(R Z5926 u99 99),Z2348,Z2348⟩,⟨Z3328,Z6937,Z3328,Z3328⟩⟩,⟨⟨Z661,(R (R Z4640 u109 109) u120 120),Z661,Z661⟩,⟨Z1712,(R Z5233 u93 93),Z1712,Z1712⟩,⟨(R u121 Z2547 121),Z6200,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3550,(R (R Z7169 u44 44) u108 108),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R (R Z7479 u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R u90 Z895 90),(R (R Z4908 u20 20) u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1936,(R Z5613 u117 117),Z1936,Z1936⟩,⟨(R u62 Z2777 62),Z6516,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z297,(R (R Z4139 u20 20) u84 84),(R (R Z7753 u28 28) u99 99),Z297⟩,⟨(R u7 Z1146 7),(R Z5026 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,(R Z5776 u120 120),Z2083,Z2083⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6794,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z462,(R Z4439 u109 109),Z462,Z462⟩,⟨(R u62 Z1510 62),(R (R Z5142 u20 20) u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2394 126),Z6000,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3382,Z6987,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4733 u20 20) u76 76) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1752,Z5272,Z1752,Z1752⟩,⟨Z2602,Z6264,Z2602,Z2602⟩,⟨Z3632,(R (R Z7211 u44 44) u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3895 u76 76),(R (R Z7562 u44 44) u108 108),(R u65 Z67 65)⟩,⟨(R u91 Z961 91),Z4930,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1971,(R Z5644 u120 120),Z1971,Z1971⟩,⟨(R u63 Z2833 63),Z6584,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4170 u20 20) u84 84),Z7794,(R u71 Z322 71)⟩,⟨Z1202,(R (R (R Z5059 u20 20) u84 84) u93 93),Z1202,Z1202⟩,⟨(R Z2160 u44 44),(R Z5814 u120 120),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z6856 u99 99),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u91 Z535 91),Z4518,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5160 u20 20) u84 84),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6064 u28 28),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3443,Z7026,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R (R Z4760 u20 20) u76 76) u84 84) u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1787,(R Z5303 u117 117),Z1787,Z1787⟩,⟨Z2635,(R Z6324 u99 99),Z2635,Z2635⟩,⟨Z3696,Z7266,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z163,(R Z4010 u76 76),(R Z7650 u28 28),Z163⟩,⟨Z1076,(R Z4977 u93 93),Z1076,Z1076⟩,⟨(R u7 Z1997 7),Z5693,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2890,Z6656,Z2890,Z2890⟩⟩,⟨⟨(R u7 Z339 7),Z4208,(R (R (R Z7829 u44 44) u99 99) u108 108),(R u7 Z339 7)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R (R Z5105 u20 20) u84 84) u93 93),(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z5854 u120 120),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨(R u63 Z3231 63),(R (R Z6897 u44 44) u108 108),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z615,(R Z4590 u109 109),Z615,Z615⟩,⟨(R Z1656 u94 94),(R (R (R Z5180 u20 20) u84 84) u120 120),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2495,(R Z6132 u28 28),Z2495,Z2495⟩,⟨Z3495,(R (R Z7103 u44 44) u108 108),Z3495,Z3495⟩⟩,⟨⟨Z782,(R (R (R Z4823 u76 76) u93 93) u120 120),Z782,Z782⟩,⟨Z1857,(R (R Z5524 u93 93) u109 109),Z1857,Z1857⟩,⟨Z2669,Z6392,Z2669,Z2669⟩,⟨Z3760,Z7292,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,(R (R Z7393 u44 44) u108 108),(R u65 Z22 65)⟩,⟨(R u65 Z843 65),(R (R Z4881 u76 76) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1919 u109 109),(R Z5575 u93 93),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2729,Z6472,Z2729,Z2729⟩⟩,⟨⟨Z269,(R Z4108 u117 117),(R (R Z7729 u44 44) u108 108),Z269⟩,⟨(R Z1124 u94 94),Z5007,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2057,(R Z5740 u120 120),Z2057,Z2057⟩,⟨(R u121 Z2958 121),(R Z6724 u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4393 u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1450,(R (R Z5129 u20 20) u84 84),Z1450,Z1450⟩,⟨(R u62 Z2358 62),Z5950,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3341,Z6957,Z3341,Z3341⟩⟩,⟨⟨Z677,(R Z4663 u120 120),Z677,Z677⟩,⟨Z1729,(R Z5239 u109 109),Z1729,Z1729⟩,⟨Z2572,Z6216,Z2572,Z2572⟩,⟨Z3595,Z7183,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R (R Z7485 u44 44) u108 108),(R u1 Z38 1)⟩,⟨(R u90 Z908 90),(R (R (R Z4913 u20 20) u84 84) u109 109),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1949,(R Z5625 u109 109),Z1949,Z1949⟩,⟨(R u62 Z2786 62),Z6532,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4145 u20 20) u84 84),(R Z7761 u28 28),(R u7 Z306 7)⟩,⟨(R u71 Z1161 71),(R (R Z5032 u109 109) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2095 57),(R Z5784 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R (R Z6825 u44 44) u108 108),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4455 u117 117),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1553,(R (R Z5146 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u63 Z2404 63),(R (R Z6016 u44 44) u108 108),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3388,(R Z6993 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4743 u76 76) u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1757,(R Z5277 u109 109),Z1757,Z1757⟩,⟨(R Z2610 u122 122),(R (R Z6280 u44 44) u108 108),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3644,(R Z7241 u99 99),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3947,(R Z7596 u28 28),(R u65 Z71 65)⟩,⟨Z1032,Z4935,Z1032,Z1032⟩,⟨Z1975,Z5656,Z1975,Z1975⟩,⟨(R u63 Z2840 63),Z6600,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4174 u20 20) u84 84) u117 117),(R Z7801 u99 99),(R u71 Z327 71)⟩,⟨(R Z1207 u20 20),(R (R Z5063 u20 20) u84 84),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2180,(R (R Z5820 u109 109) u120 120),Z2180,Z2180⟩,⟨(R u62 Z3193 62),(R Z6864 u99 99),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z548,(R Z4539 u117 117),Z548,Z548⟩,⟨Z1637,(R (R (R Z5166 u20 20) u84 84) u109 109),Z1637,Z1637⟩,⟨Z2456,Z6080,Z2456,Z2456⟩,⟨Z3449,(R (R Z7032 u44 44) u108 108),Z3449,Z3449⟩⟩,⟨⟨Z754,(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),Z754,Z754⟩,⟨Z1818,(R Z5310 u120 120),Z1818,Z1818⟩,⟨Z2648,(R (R Z6336 u44 44) u108 108),Z2648,Z2648⟩,⟨Z3713,(R Z7273 u99 99),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4030 u76 76),(R (R (R Z7669 u44 44) u99 99) u108 108),(R Z190 u84 84)⟩,⟨Z1081,Z4982,Z1081,Z1081⟩,⟨(R u71 Z2018 71),(R Z5699 u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2900 u64 64),(R (R Z6673 u44 44) u108 108),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z4230,Z7842,(R u7 Z343 7)⟩,⟨(R u91 Z1373 91),(R (R (R Z5110 u20 20) u84 84) u93 93),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z5860 u120 120),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨(R u126 Z3302 126),Z6911,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z623,Z4603,Z623,Z623⟩,⟨(R u1 Z1666 1),(R (R Z5185 u20 20) u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2503 u108 108),Z6148,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3503,(R (R (R Z7133 u28 28) u44 44) u108 108),Z3503,Z3503⟩⟩,⟨⟨Z798,(R (R Z4834 u76 76) u117 117),Z798,Z798⟩,⟨(R (R Z1866 u99 99) u108 108),(R (R Z5534 u93 93) u109 109),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2677,(R Z6412 u28 28),Z2677,Z2677⟩,⟨Z3775,(R (R Z7303 u44 44) u108 108),Z3775,Z3775⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3784,(R Z7346 u99 99),(R u1 Z7 1)⟩,⟨(R Z807 u76 76),(R Z4852 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1871,(R (R Z5548 u93 93) u120 120),Z1871,Z1871⟩,⟨Z2695,Z6432,Z2695,Z2695⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4051 u20 20) u84 84),(R Z7695 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1100,(R Z4987 u117 117),Z1100,Z1100⟩,⟨Z2035,(R Z5709 u109 109),Z2035,Z2035⟩,⟨(R u57 Z2936 57),(R (R Z6692 u44 44) u108 108),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4244 u120 120),(R (R Z7849 u44 44) u108 108),(R u71 Z364 71)⟩,⟨(R u91 Z1384 91),(R (R Z5116 u20 20) u84 84),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2310,Z5874,Z2310,Z2310⟩,⟨Z3318,Z6923,Z3318,Z3318⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4627 u109 109),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u1 Z1678 1),(R Z5223 u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z2509 57),Z6172,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3521,(R Z7153 u99 99),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3858,(R (R (R Z7449 u28 28) u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R Z859 u89 89),(R Z4887 u76 76),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1924,(R Z5600 u109 109),Z1924,Z1924⟩,⟨(R Z2740 u61 61),Z6492,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨Z289,(R (R Z4122 u20 20) u84 84),(R Z7743 u28 28),Z289⟩,⟨(R u7 Z1132 7),Z5015,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2074,(R Z5757 u117 117),Z2074,Z2074⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6751,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4416 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1464,(R (R (R Z5134 u20 20) u84 84) u117 117),Z1464,Z1464⟩,⟨(R u62 Z2367 62),Z5972,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3357,(R Z6975 u99 99),Z3357,Z3357⟩⟩,⟨⟨Z691,(R Z4683 u120 120),Z691,Z691⟩,⟨Z1740,Z5245,Z1740,Z1740⟩,⟨Z2586,Z6236,Z2586,Z2586⟩,⟨Z3614,(R Z7195 u99 99),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3880,(R Z7512 u28 28),(R u1 Z44 1)⟩,⟨(R (R Z938 u20 20) u27 27),(R (R (R Z4918 u20 20) u84 84) u120 120),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1957,Z5632,Z1957,Z1957⟩,⟨(R u126 Z2815 126),(R (R (R Z6556 u28 28) u44 44) u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4151 u20 20) u84 84),(R Z7767 u28 28),(R u7 Z315 7)⟩,⟨(R u71 Z1171 71),(R Z5038 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),(R Z5794 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3092 u44 44) u64 64),(R (R Z6841 u28 28) u99 99),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4484 u109 109),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1574 u27 27),(R (R Z5152 u20 20) u84 84),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u63 Z2417 63),Z6036,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3422,(R Z6999 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1762,(R (R Z5289 u109 109) u120 120),Z1762,Z1762⟩,⟨Z2620,Z6296,Z2620,Z2620⟩,⟨Z3663,Z7247,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z3979 u20 20) u76 76) u84 84),(R (R Z7628 u44 44) u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1047,(R Z4970 u93 93),Z1047,Z1047⟩,⟨(R u7 Z1986 7),Z5673,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6628,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4182 u20 20) u84 84),(R (R Z7813 u44 44) u108 108),(R u71 Z332 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5068 u20 20) u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z2188 u108 108) u122 122),(R (R Z5829 u109 109) u120 120),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u126 Z3201 126),Z6876,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z599,Z4568,Z599,Z599⟩,⟨Z1649,(R (R Z5172 u20 20) u84 84),Z1649,Z1649⟩,⟨(R Z2478 u64 64),Z6104,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3469,Z7059,Z3469,Z3469⟩⟩,⟨⟨Z773,(R Z4773 u76 76),Z773,Z773⟩,⟨Z1825,(R (R Z5513 u93 93) u109 109),Z1825,Z1825⟩,⟨(R Z2662 u99 99),Z6360,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3738,(R (R Z7279 u44 44) u108 108),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3805,(R Z7360 u28 28),(R u1 Z15 1)⟩,⟨Z811,(R Z4869 u76 76),Z811,Z811⟩,⟨Z1888,(R (R Z5555 u93 93) u117 117),Z1888,Z1888⟩,⟨(R (R Z2714 u84 84) u120 120),Z6448,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4076,(R (R (R Z7714 u44 44) u99 99) u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1108,(R Z4994 u109 109),Z1108,Z1108⟩,⟨Z2047,(R Z5725 u109 109),Z2047,Z2047⟩,⟨(R u57 Z2945 57),Z6705,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4376 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u91 (R Z1391 u89 89) 91),(R (R Z5121 u20 20) u84 84),(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨(R Z2319 u61 61),Z5898,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3322,Z6929,Z3322,Z3322⟩⟩,⟨⟨Z654,(R (R Z4635 u109 109) u117 117),Z654,Z654⟩,⟨(R u65 Z1703 65),(R Z5230 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2535 121),Z6188,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3545,Z7165,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3862,(R (R Z7457 u44 44) u108 108),(R u65 Z31 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R (R Z4898 u76 76) u117 117) u120 120),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1928,(R Z5609 u109 109),Z1928,Z1928⟩,⟨(R Z2745 u61 61),Z6504,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z294,(R (R (R Z4134 u20 20) u84 84) u93 93),(R (R Z7749 u28 28) u99 99),Z294⟩,⟨(R u7 Z1141 7),(R Z5021 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2080 u120 120),(R (R Z5764 u109 109) u117 117),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3020 57),(R (R Z6775 u44 44) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z440,Z4432,Z440,Z440⟩,⟨(R Z1472 u61 61),(R (R Z5139 u20 20) u84 84),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u126 Z2390 126),Z5988,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3376,Z6980,Z3376,Z3376⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4712 u117 117) u120 120),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1746,(R Z5264 u117 117),Z1746,Z1746⟩,⟨Z2596,Z6252,Z2596,Z2596⟩,⟨Z3618,Z7200,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3884,(R (R (R Z7548 u44 44) u99 99) u108 108),(R u65 Z64 65)⟩,⟨(R Z943 u27 27),Z4925,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1966,(R Z5640 u120 120),Z1966,Z1966⟩,⟨Z2826,Z6572,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4162 u20 20) u84 84),(R (R Z7787 u44 44) u108 108),(R u71 Z319 71)⟩,⟨Z1177,(R Z5047 u117 117),Z1177,Z1177⟩,⟨Z2136,Z5800,Z2136,Z2136⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z6846 u28 28),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨Z515,(R Z4504 u120 120),Z515,Z515⟩,⟨Z1606,(R (R (R Z5157 u20 20) u84 84) u109 109),Z1606,Z1606⟩,⟨(R (R Z2448 u109 109) u127 127),Z6052,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3428,(R (R (R Z7018 u44 44) u99 99) u108 108),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4757 u20 20) u76 76) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1771,(R Z5299 u117 117),Z1771,Z1771⟩,⟨Z2632,(R Z6312 u28 28),Z2632,Z2632⟩,⟨Z3689,Z7260,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z141,(R Z3999 u76 76),Z7641,Z141⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z4974 u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1993 7),(R Z5685 u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2884,(R Z6644 u99 99),Z2884,Z2884⟩⟩,⟨⟨(R u7 Z336 7),(R Z4199 u93 93),(R Z7825 u99 99),(R u7 Z336 7)⟩,⟨(R u90 Z1328 90),(R (R (R Z5102 u20 20) u84 84) u93 93),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2207,(R Z5840 u120 120),Z2207,Z2207⟩,⟨(R u63 Z3228 63),Z6883,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z606,(R Z4578 u120 120),Z606,Z606⟩,⟨(R Z1653 u94 94),(R (R Z5176 u20 20) u84 84),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2488,Z6120,Z2488,Z2488⟩,⟨Z3488,(R Z7075 u99 99),Z3488,Z3488⟩⟩,⟨⟨Z777,(R (R Z4815 u76 76) u93 93),Z777,Z777⟩,⟨Z1834,(R (R Z5517 u93 93) u117 117),Z1834,Z1834⟩,⟨Z2666,(R Z6376 u99 99),Z2666,Z2666⟩,⟨Z3755,(R (R Z7287 u44 44) u108 108),Z3755,Z3755⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R Z7378 u99 99),(R u65 Z19 65)⟩,⟨(R u1 Z828 1),(R (R Z4877 u76 76) u109 109),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1897,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1897,Z1897⟩,⟨(R (R Z2718 u84 84) u120 120),Z6460,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z247,(R Z4092 u109 109),Z7726,Z247⟩,⟨Z1115,Z5003,Z1115,Z1115⟩,⟨Z2054,(R Z5730 u109 109),Z2054,Z2054⟩,⟨(R u121 Z2954 121),Z6716,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4387 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1427 91),(R (R Z5125 u20 20) u84 84),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u62 Z2351 62),Z5930,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3333,(R Z6939 u99 99),Z3333,Z3333⟩⟩,⟨⟨Z663,(R Z4644 u109 109),Z663,Z663⟩,⟨Z1723,Z5235,Z1723,Z1723⟩,⟨(R u121 Z2548 121),Z6204,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3589,Z7173,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z35,Z3868,Z7482,Z35⟩,⟨Z897,(R (R Z4909 u20 20) u84 84),Z897,Z897⟩,⟨Z1937,(R Z5614 u120 120),Z1937,Z1937⟩,⟨(R u62 Z2780 62),(R (R Z6520 u44 44) u108 108),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z298,(R (R Z4140 u20 20) u84 84),(R Z7754 u28 28),Z298⟩,⟨(R u7 Z1148 7),(R Z5029 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2086 57),(R Z5779 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3032 57),(R (R Z6802 u44 44) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4440 u109 109),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u62 Z1515 62),(R (R Z5143 u20 20) u84 84),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2401,(R Z6004 u99 99),Z2401,Z2401⟩,⟨Z3384,(R (R Z6988 u44 44) u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z710 7),(R Z4734 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1753,(R Z5273 u117 117),Z1753,Z1753⟩,⟨Z2605,(R Z6268 u99 99),Z2605,Z2605⟩,⟨Z3633,(R (R Z7223 u44 44) u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3907,(R (R Z7563 u44 44) u108 108),(R u65 Z68 65)⟩,⟨(R Z966 u84 84),Z4932,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1972,(R (R Z5647 u117 117) u120 120),Z1972,Z1972⟩,⟨(R u63 Z2834 63),(R (R Z6588 u44 44) u108 108),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4171 u20 20) u84 84),Z7796,(R u71 Z324 71)⟩,⟨(R Z1203 u20 20),(R (R Z5060 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2161,(R Z5817 u109 109),Z2161,Z2161⟩,⟨(R (R Z3123 u108 108) u122 122),Z6858,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u91 Z538 91),(R Z4523 u109 109),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R (R Z5162 u20 20) u84 84) u120 120),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R Z2452 u127 127),Z6068,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3445,(R (R Z7027 u44 44) u108 108),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1788,(R Z5304 u120 120),Z1788,Z1788⟩,⟨Z2640,Z6328,Z2640,Z2640⟩,⟨Z3707,Z7267,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4014 u76 76),(R Z7651 u28 28),(R Z164 u20 20)⟩,⟨Z1077,Z4979,Z1077,Z1077⟩,⟨(R u71 Z2007 71),(R Z5695 u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2891,(R (R Z6660 u44 44) u108 108),Z2891,Z2891⟩⟩,⟨⟨(R u7 Z340 7),Z4214,(R Z7832 u99 99),(R u7 Z340 7)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R (R Z5107 u20 20) u84 84) u93 93) u109 109),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨(R (R Z2237 u99 99) u108 108),Z5855,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6905,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z618,Z4594,Z618,Z618⟩,⟨(R Z1658 u94 94),(R (R Z5181 u20 20) u84 84),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2500,Z6136,Z2500,Z2500⟩,⟨Z3498,(R (R Z7114 u44 44) u108 108),Z3498,Z3498⟩⟩,⟨⟨Z783,(R (R Z4830 u76 76) u109 109),Z783,Z783⟩,⟨Z1860,(R Z5527 u93 93),Z1860,Z1860⟩,⟨Z2671,Z6400,Z2671,Z2671⟩,⟨Z3762,Z7295,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,Z7439,(R u65 Z23 65)⟩,⟨(R u65 Z847 65),(R Z4883 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1920 u117 117),(R (R Z5577 u93 93) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2731,Z6476,Z2731,Z2731⟩⟩,⟨⟨Z270,(R Z4111 u120 120),Z7730,Z270⟩,⟨(R Z1126 u94 94),(R Z5008 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2061,Z5741,Z2061,Z2061⟩,⟨(R u121 Z2959 121),Z6725,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4405 u93 93) u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1455,(R (R (R Z5130 u20 20) u84 84) u109 109),Z1455,Z1455⟩,⟨(R u62 Z2360 62),Z5956,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3351,Z6959,Z3351,Z3351⟩⟩,⟨⟨Z679,(R Z4664 u120 120),Z679,Z679⟩,⟨Z1734,Z5240,Z1734,Z1734⟩,⟨Z2581,(R (R Z6220 u44 44) u108 108),Z2581,Z2581⟩,⟨Z3596,(R (R Z7184 u44 44) u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3876,Z7486,(R u1 Z39 1)⟩,⟨Z909,(R (R Z4914 u20 20) u84 84),Z909,Z909⟩,⟨Z1951,(R Z5626 u109 109),Z1951,Z1951⟩,⟨(R u62 Z2787 62),(R Z6536 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4146 u20 20) u84 84),(R (R (R Z7763 u28 28) u44 44) u108 108),(R u7 Z309 7)⟩,⟨(R u71 Z1163 71),(R (R Z5033 u109 109) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2099 57),(R Z5789 u109 109),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3058 121),(R Z6832 u99 99),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4456 u117 117),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u63 Z1557 63),(R (R Z5148 u20 20) u84 84),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2405,Z6020,Z2405,Z2405⟩,⟨Z3390,(R Z6995 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z719 7),(R Z4745 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1758,Z5278,Z1758,Z1758⟩,⟨(R Z2611 u122 122),Z6281,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3645,Z7243,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z88,(R Z3963 u120 120),(R (R Z7608 u44 44) u108 108),Z88⟩,⟨Z1034,(R Z4966 u93 93),Z1034,Z1034⟩,⟨Z1976,Z5661,Z1976,Z1976⟩,⟨(R u63 Z2842 63),(R Z6604 u99 99),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4175 u20 20) u84 84) u117 117),(R (R Z7804 u44 44) u108 108),(R u71 Z328 71)⟩,⟨Z1210,(R (R Z5064 u20 20) u84 84),Z1210,Z1210⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z5821 u109 109),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R (R Z6865 u44 44) u99 99) u108 108),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z551,(R Z4542 u120 120),Z551,Z551⟩,⟨Z1638,(R (R (R Z5167 u20 20) u84 84) u109 109),Z1638,Z1638⟩,⟨Z2458,Z6084,Z2458,Z2458⟩,⟨Z3451,(R (R Z7033 u44 44) u108 108),Z3451,Z3451⟩⟩,⟨⟨Z758,(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120),Z758,Z758⟩,⟨Z1819,(R Z5509 u93 93),Z1819,Z1819⟩,⟨Z2652,Z6340,Z2652,Z2652⟩,⟨Z3716,(R (R (R Z7274 u44 44) u99 99) u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4036 u76 76) u117 117),(R (R Z7674 u44 44) u108 108),(R (R Z191 u76 76) u84 84)⟩,⟨Z1082,(R Z4983 u109 109),Z1082,Z1082⟩,⟨(R u71 Z2019 71),Z5700,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2902 u64 64),(R (R Z6676 u44 44) u108 108),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z4236,(R (R Z7843 u44 44) u108 108),(R u7 Z344 7)⟩,⟨(R u91 Z1374 91),(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2241 u99 99),(R (R Z5863 u117 117) u120 120),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u126 Z3303 126),Z6912,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z625,(R Z4607 u117 117),Z625,Z625⟩,⟨(R u1 Z1668 1),(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2504,Z6152,Z2504,Z2504⟩,⟨Z3505,(R Z7134 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z800,(R Z4836 u76 76),Z800,Z800⟩,⟨(R Z1867 u99 99),(R Z5537 u93 93),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2678,Z6416,Z2678,Z2678⟩,⟨Z3776,Z7304,Z3776,Z3776⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40952 ok40952)
