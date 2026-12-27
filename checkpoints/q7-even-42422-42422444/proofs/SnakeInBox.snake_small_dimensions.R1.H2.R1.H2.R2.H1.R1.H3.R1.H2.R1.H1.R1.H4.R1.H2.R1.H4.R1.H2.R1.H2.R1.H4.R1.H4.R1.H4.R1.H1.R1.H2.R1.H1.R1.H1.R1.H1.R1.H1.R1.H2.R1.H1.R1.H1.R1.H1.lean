import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s41799 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3318163) (lf 891809488611885104) (lf 155653)) (node (lf 2751766537) (lf 8486367059599694495788) (lf 2751766537) (lf 2751766537)) (node (lf 12175328513094859710530) (lf 1130511269750145062) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 860263) (lf 720657306655916052) (lf 860263) (lf 860263))) (node (node (lf 1695889) (lf 105564391079976) (lf 1044957166320730192) (lf 1695889)) (node (lf 91882494582086001678942224) (lf 8634058111277509328950) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1728595) (lf 630578717038575624) (lf 1728595) (lf 1728595)) (node (lf 1657386792259289136) (lf 7305766419586253045782) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 117659959279767) (lf 131955623329876) (lf 117659959279767) (lf 117659959279767)) (node (lf 8120623145) (lf 126458467762266) (lf 8120623145) (lf 8120623145)) (node (lf 6510288983) (lf 8560036922513145774088) (lf 6510288983) (lf 6510288983)) (node (lf 3187075) (lf 7010555469509138186272) (lf 3187075) (lf 3187075))) (node (node (lf 10625756950164884652048) (lf 8634112140179386712092) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14161633475) (lf 1130496974890811412) (lf 14161633475) (lf 14161633475)) (node (lf 53332690018337) (lf 8781316788803793485836) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260715) (lf 130849266335780) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2483101701) (lf 3162479) (lf 8560181067388035842110) (lf 2483101701)) (node (lf 127555161366664) (lf 117659287601196) (lf 127555161366664) (lf 127555161366664)) (node (lf 1053962173398212802) (lf 1130525563669954602) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1925227) (lf 7969759133148945661972) (lf 1925227) (lf 1925227))) (node (node (lf 11879456909) (lf 123156845821996) (lf 11879456909) (lf 11879456909)) (node (lf 1080969475564863632) (lf 116561118134336) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 46734814781461) (lf 675614713312362504) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023669) (lf 8560181045397803286550) (lf 2023669) (lf 2023669))) (node (node (lf 119857237680274) (lf 131956831289446) (lf 119857237680274) (lf 119857237680274)) (node (lf 1414164371881738266) (lf 8855491124144743727206) (lf 1414164371881738266) (lf 1414164371881738266)) (node (lf 136354476007636) (lf 7231979435594699227144) (lf 136354476007636) (lf 136354476007636)) (node (lf 3293449) (lf 8191264183819008819232) (lf 3293449) (lf 3293449))) (node (node (lf 2617548835) (lf 8264952085320225423400) (lf 2617548835) (lf 2617548835)) (node (lf 116561924366468) (lf 1130511268676403222) (lf 116561924366468) (lf 116561924366468)) (node (lf 7181492323) (lf 7305631306099873546252) (lf 7181492323) (lf 7181492323)) (node (lf 3178809) (lf 7453367402570055188518) (lf 3178809) (lf 3178809)))) (node (node (node (lf 92368641532036) (lf 3408249) (lf 8191246189211708604484) (lf 92368641532036)) (node (lf 26941055131661) (lf 100067638165556) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062970472097464460) (lf 1130522266477199422) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9224444022773874507946) (lf 1044916484390387732) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 12013756563) (lf 1474612) (lf 12013756563) (lf 12013756563)) (node (lf 3557072917) (lf 9150593979034708475980) (lf 3557072917) (lf 3557072917)) (node (lf 9002984002601856041108) (lf 693629114774667272) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007253) (lf 999883785980117018) (lf 2007253) (lf 2007253))) (node (node (lf 121506572181645) (lf 9150341751067296202780) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228309023) (lf 1130494775062216712) (lf 4228309023) (lf 4228309023)) (node (lf 14832853205) (lf 7969885227341442498568) (lf 14832853205) (lf 14832853205)) (node (lf 3293461) (lf 972870983906312228) (lf 3293461) (lf 3293461))) (node (node (lf 88253503491431971867082756) (lf 8634031081983163662376) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 126458200178887) (lf 1130514567479771162) (lf 126458200178887) (lf 126458200178887)) (node (lf 57731273252903) (lf 7453250294686092181516) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211591) (lf 7969786166841337839658) (lf 3211591) (lf 3211591)))) (node (node (node (lf 112710479093893) (lf 94568469331996) (lf 7969903275824812474438) (lf 112710479093893)) (node (lf 129754184654988) (lf 128654940913716) (lf 129754184654988) (lf 129754184654988)) (node (lf 16040714443) (lf 1130522267282505802) (lf 16040714443) (lf 16040714443)) (node (lf 13503516619794991923246) (lf 855766396733521942) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 954848892909928580) (lf 131954281152576) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 100617327796375) (lf 128657088397396) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415255) (lf 891787497707962376) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121032793) (lf 8191264180520473935898) (lf 8121032793) (lf 8121032793))) (node (node (lf 6375858207) (lf 7896071240443822080028) (lf 6375858207) (lf 6375858207)) (node (lf 106115624206496) (lf 1130491476795719692) (lf 106115624206496) (lf 106115624206496)) (node (lf 12913153249393756454942) (lf 8781695088973470040072) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3277089) (lf 891820483057057828) (lf 3277089) (lf 3277089))) (node (node (lf 126456052383911) (lf 128654135607336) (lf 126456052383911) (lf 126456052383911)) (node (lf 5973254153) (lf 1130534359092019232) (lf 5973254153) (lf 5973254153)) (node (lf 131407143526599) (lf 8781532961585907662860) (lf 131407143526599) (lf 131407143526599)) (node (lf 3244369) (lf 7969885246033140170794) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548899) (lf 3514795) (lf 8781560002974881234992) (lf 548899)) (node (lf 7046832169) (lf 7822338316140471222316) (lf 7046832169) (lf 7046832169)) (node (lf 120410416455883) (lf 137999850012710) (lf 120410416455883) (lf 120410416455883)) (node (lf 925801) (lf 7969714097152671875092) (lf 925801) (lf 925801))) (node (node (lf 1140957193) (lf 119858042454056) (lf 1140957193) (lf 1140957193)) (node (lf 106114751766697) (lf 8634112154473037873206) (lf 106114751766697) (lf 106114751766697)) (node (lf 6107619411) (lf 7010393326728413020168) (lf 6107619411) (lf 6107619411)) (node (lf 132507057856689) (lf 8781505945485701529622) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1946378259) (lf 131955757547606) (lf 1946378259) (lf 1946378259)) (node (lf 8120705065) (lf 131956025983066) (lf 8120705065) (lf 8120705065)) (node (lf 66526963769429) (lf 7231889363602151653384) (lf 66526963769429) (lf 66526963769429)) (node (lf 3252619) (lf 7231979448788838760480) (lf 3252619) (lf 3252619))) (node (node (lf 123705863954589) (lf 128653330300956) (lf 123705863954589) (lf 123705863954589)) (node (lf 46734412128323) (lf 1130514567077117972) (lf 46734412128323) (lf 46734412128323)) (node (lf 1585320401457315872) (lf 6493929530858903093260) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3522861) (lf 7453250308979743342630) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4630618117) (lf 3342703) (lf 8191264200311683235902) (lf 4630618117)) (node (lf 7181017131) (lf 8855446056262632734764) (lf 7181017131) (lf 7181017131)) (node (lf 42336231399437) (lf 1130512369932877872) (lf 42336231399437) (lf 42336231399437)) (node (lf 1630363545429098570) (lf 7453340371076686266388) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 792721505079361672) (lf 136350985551916) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 434227) (lf 126456722931776) (lf 434227) (lf 434227)) (node (lf 12544182333624451366932) (lf 7305586267904576503816) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2056439) (lf 972859988790345750) (lf 2056439) (lf 2056439))) (node (node (lf 18143888236557) (lf 136355146301546) (lf 18143888236557) (lf 18143888236557)) (node (lf 499757) (lf 131956831289446) (lf 499757) (lf 499757)) (node (lf 1558297154224275530) (lf 7969849198544423469064) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260685) (lf 765703198936973348) (lf 3260685) (lf 3260685))) (node (node (lf 11476983971) (lf 7527091329569755938856) (lf 11476983971) (lf 11476983971)) (node (lf 6912925767) (lf 137998776270870) (lf 6912925767) (lf 6912925767)) (node (lf 15504007331) (lf 765688905285795852) (lf 15504007331) (lf 15504007331)) (node (lf 3309881) (lf 7453376409769309945894) (lf 3309881) (lf 3309881)))) (node (node (node (lf 11275468937) (lf 3506553) (lf 7969903274725300846660) (lf 11275468937)) (node (lf 26941055082509) (lf 8265096207105371308084) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465227) (lf 1130512371275055172) (lf 5436465227) (lf 5436465227)) (node (lf 16175177933) (lf 6125012669280108625942) (lf 16175177933) (lf 16175177933))) (node (node (lf 46732801187861) (lf 117659958689846) (lf 46732801187861) (lf 46732801187861)) (node (lf 16376045716) (lf 126457528238156) (lf 16376045716) (lf 16376045716)) (node (lf 52232775720983) (lf 6125039683181291503624) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147479) (lf 747682205907861530) (lf 8121147479) (lf 8121147479))) (node (node (lf 990878240020267148) (lf 7084324429206577840156) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12886466742) (lf 1130511267736879112) (lf 12886466742) (lf 12886466742)) (node (lf 15101305037) (lf 909801896888844296) (lf 15101305037) (lf 15101305037)) (node (lf 3277079) (lf 882802288551657508) (lf 3277079) (lf 3277079))) (node (node (lf 10846928735012546469922) (lf 8855401018067335692328) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 7047012421) (lf 1130534358689366042) (lf 7047012421) (lf 7047012421)) (node (lf 65428391780391) (lf 7010555458514021908492) (lf 65428391780391) (lf 65428391780391)) (node (lf 3342663) (lf 855777393057972266) (lf 3342663) (lf 3342663)))) (node (node (node (lf 918820095555379332) (lf 116558702215196) (lf 999907975236288582) (lf 918820095555379332)) (node (lf 7449485359) (lf 7896071254737473241142) (lf 7449485359) (lf 7449485359)) (node (lf 1071978770998051014) (lf 1130534361910591562) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 131957436268774) (lf 6272640665065582018582) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 954862087519248516) (lf 117661435084876) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 135801968320663) (lf 8634058128869695373398) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804653068439) (lf 999873890375467016) (lf 135804653068439) (lf 135804653068439)) (node (lf 136905708437720) (lf 1044919782925271066) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 14966595743) (lf 8265060165114212745244) (lf 14966595743) (lf 14966595743)) (node (lf 12953452704) (lf 1130500272888872972) (lf 12953452704) (lf 12953452704)) (node (lf 123710025195679) (lf 666609713080860684) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195173) (lf 1071964470836232228) (lf 3195173) (lf 3195173))) (node (node (lf 2751782949) (lf 7084360466799689891884) (lf 2751782949) (lf 2751782949)) (node (lf 7047094281) (lf 138001460477988) (lf 7047094281) (lf 7047094281)) (node (lf 135805726941351) (lf 7969903243938975268876) (lf 135805726941351) (lf 135805726941351)) (node (lf 3424597) (lf 8560199070791429079082) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1597573) (lf 3457381) (lf 882809985938522174) (lf 1597573)) (node (lf 128104984289447) (lf 112161729380396) (lf 128104984289447) (lf 128104984289447)) (node (lf 129207314784459) (lf 1130500274902138922) (lf 129207314784459) (lf 129207314784459)) (node (lf 132506789404841) (lf 909808493555646484) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 2214731785) (lf 131952670539816) (lf 2214731785) (lf 2214731785)) (node (lf 132504104607917) (lf 131953610063926) (lf 132504104607917) (lf 132504104607917)) (node (lf 14295916739) (lf 7969624018563054534664) (lf 14295916739) (lf 14295916739)) (node (lf 132507124957360) (lf 7969876227838769135638) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 6107127827) (lf 128657491050586) (lf 6107127827) (lf 6107127827)) (node (lf 1405189058732671016) (lf 9150621011627589025888) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 136903762043093) (lf 7969759126551875895304) (lf 136903762043093) (lf 136903762043093)) (node (lf 3350935) (lf 8191210140623480274976) (lf 3350935) (lf 3350935))) (node (node (lf 123708011454621) (lf 6715389554328785485864) (lf 123708011454621) (lf 123708011454621)) (node (lf 696389) (lf 1130534358286712852) (lf 696389) (lf 696389)) (node (lf 123709890961569) (lf 693631310845132812) (lf 123709890961569) (lf 123709890961569)) (node (lf 3260721) (lf 8781442903887011250214) (lf 3260721) (lf 3260721)))) (node (node (node (lf 13221568645) (lf 3457393) (lf 1044939574134571070) (lf 13221568645)) (node (lf 11544125602) (lf 9150620983040286703660) (lf 11544125602) (lf 11544125602)) (node (lf 121509793849541) (lf 1130525564072607792) (lf 121509793849541) (lf 121509793849541)) (node (lf 131407411962059) (lf 8191237155624174780436) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1812127763) (lf 116560312827956) (lf 1812127763) (lf 1812127763)) (node (lf 12148170899) (lf 136352327729216) (lf 12148170899) (lf 12148170899)) (node (lf 119311307530437) (lf 8191029983444245594120) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056419) (lf 8781623039076013375510) (lf 2056419) (lf 2056419))) (node (node (lf 10478020867438799912972) (lf 2031736) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 4362575901) (lf 136355146301546) (lf 4362575901) (lf 4362575901)) (node (lf 122610245001371) (lf 7453367386077380771848) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244303) (lf 909818389160312868) (lf 3244303) (lf 3244303))) (node (node (lf 15235113123) (lf 7822338313941447966760) (lf 15235113123) (lf 15235113123)) (node (lf 12027736550504854511682) (lf 1130491477735243802) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7046996005) (lf 909804095509135372) (lf 7046996005) (lf 7046996005)) (node (lf 3522875) (lf 8191264187117543702566) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9887652997286160605188) (lf 3391869) (lf 1044942872669454404) (lf 9887652997286160605188)) (node (lf 11068316686594672459788) (lf 116560312827956) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 5302214727) (lf 1130525565414785092) (lf 5302214727) (lf 5302214727)) (node (lf 1957999) (lf 8191048005539336503318) (lf 1957999) (lf 1957999))) (node (node (lf 99516339626131) (lf 131953610063926) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228309015) (lf 117661971955796) (lf 4228309015) (lf 4228309015)) (node (lf 52232641372183) (lf 7453205256490795139080) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986667575) (lf 8191210137324945391642) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214846487) (lf 7822230220953321111580) (lf 2214846487) (lf 2214846487)) (node (lf 1581121) (lf 1130522262853320712) (lf 1581121) (lf 1581121)) (node (lf 14832738461) (lf 8781559980984648679432) (lf 14832738461) (lf 14832738461)) (node (lf 3244315) (lf 972874282441244708) (lf 3244315) (lf 3244315))) (node (node (lf 10847144912193109418018) (lf 9150566937645734903848) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 5436399625) (lf 1130500274231050272) (lf 5436399625) (lf 5436399625)) (node (lf 131407277777123) (lf 7231979437793722482700) (lf 131407277777123) (lf 131407277777123)) (node (lf 3162443) (lf 8781505956480817807402) (lf 3162443) (lf 3162443)))) (node (node (node (lf 253969) (lf 126454307012636) (lf 8781623065464292442182) (lf 253969)) (node (lf 4228243495) (lf 7896125297933001785398) (lf 4228243495) (lf 4228243495)) (node (lf 7583965263) (lf 1130534362850115672) (lf 7583965263) (lf 7583965263)) (node (lf 131407344877774) (lf 7969741119849947774998) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1252047979033059346) (lf 131955086458956) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 1107986125593821334) (lf 126458199326806) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076798002144061571222) (lf 6494001586253917896712) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056411) (lf 882793492458536992) (lf 2056411) (lf 2056411))) (node (node (lf 12819095703) (lf 112160655638556) (lf 12819095703) (lf 12819095703)) (node (lf 97322144410151951708749891) (lf 137998105182220) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 122610245099679) (lf 7010429357724455305228) (lf 122610245099679) (lf 122610245099679)) (node (lf 3211559) (lf 999907975236206628) (lf 3211559) (lf 3211559))) (node (node (lf 26940786663433) (lf 9150395803058917769260) (lf 26940786663433) (lf 26940786663433)) (node (lf 12101532535098593296392) (lf 138002265882660) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 9076870068535266394278) (lf 1071933684510752780) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490135) (lf 8560262121186212380714) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 106663500726404) (lf 3359083) (lf 8781532989073698357310) (lf 106663500726404)) (node (lf 127555161366694) (lf 8634031084182186917932) (lf 127555161366694) (lf 127555161366694)) (node (lf 981897982156300482) (lf 1103492970789290026) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 131957033582760) (lf 7453232284685629177876) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 5436088337) (lf 100067101294636) (lf 5436088337) (lf 5436088337)) (node (lf 132503030800529) (lf 8633995066380284166208) (lf 132503030800529) (lf 132503030800529)) (node (lf 14430134419) (lf 7305577260705321746440) (lf 14430134419) (lf 14430134419)) (node (lf 811091) (lf 7453376400973216923670) (lf 811091) (lf 811091))) (node (node (lf 120407060603027) (lf 131956428636256) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228276251) (lf 128657893703776) (lf 4228276251) (lf 4228276251)) (node (lf 123159866687700) (lf 7453277314084833198088) (lf 123159866687700) (lf 123159866687700)) (node (lf 3178761) (lf 8781532972581023940640) (lf 3178761) (lf 3178761))) (node (node (lf 1008911880453079196) (lf 8633850937998068514856) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 116561924366530) (lf 1130494776001740822) (lf 116561924366530) (lf 116561924366530)) (node (lf 123709823844512) (lf 720652908609404940) (lf 123709823844512) (lf 123709823844512)) (node (lf 3391797) (lf 7969849215037097885734) (lf 3391797) (lf 3391797)))) (node (node (node (lf 882786900221427845) (lf 3391859) (lf 8781623061066245931070) (lf 882786900221427845)) (node (lf 15704875170) (lf 128654404042796) (lf 15704875170) (lf 15704875170)) (node (lf 130305886822541) (lf 1130512370872401982) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224444023324234498250) (lf 8191246162823429537812) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 14161191059) (lf 126455917625396) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 116561923440716) (lf 1482805) (lf 1482805)) (node (lf 119311307415701) (lf 6125012661583527231496) (lf 119311307415701) (lf 119311307415701)) (node (lf 1859763) (lf 7453205266386399789082) (lf 1859763) (lf 1859763))) (node (node (lf 121506572230805) (lf 7527028272577902870556) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564735) (lf 1130485978969063432) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029609626) (lf 8560172030501967134728) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178773) (lf 1071947978161569828) (lf 3178773) (lf 3178773))) (node (node (lf 3557105701) (lf 8855355982071061905448) (lf 3557105701) (lf 3557105701)) (node (lf 127008023109831) (lf 1130500273828397082) (lf 127008023109831) (lf 127008023109831)) (node (lf 195719646969892) (lf 7231871351402665394188) (lf 195719646969892) (lf 195719646969892)) (node (lf 3350935) (lf 1044926379995037734) (lf 3350935) (lf 3350935)))) (node (node (node (lf 95118293082253) (lf 3506557) (lf 8781623064364780814404) (lf 95118293082253)) (node (lf 96768634470540) (lf 9150593965840568942644) (lf 96768634470540) (lf 96768634470540)) (node (lf 7449731143) (lf 1130525565549002822) (lf 7449731143) (lf 7449731143)) (node (lf 62129856897071) (lf 7453205264187376533526) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 117108525670533) (lf 117660629778496) (lf 117108525670533) (lf 117108525670533)) (node (lf 65425170161703) (lf 8634112170965712289876) (lf 65425170161703) (lf 65425170161703)) (node (lf 122610110881991) (lf 765686706262540296) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577781975) (lf 7453376403172240179226) (lf 16577781975) (lf 16577781975))) (node (node (lf 4228112411) (lf 7527091322972686172188) (lf 4228112411) (lf 4228112411)) (node (lf 35738356162593) (lf 1103463281961631756) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690034767) (lf 1071931485487497224) (lf 53332690034767) (lf 53332690034767)) (node (lf 3522845) (lf 909831583300042788) (lf 3522845) (lf 3522845))) (node (node (lf 127005875298467) (lf 123156577386536) (lf 127005875298467) (lf 127005875298467)) (node (lf 5973352517) (lf 1130514567882424352) (lf 5973352517) (lf 5973352517)) (node (lf 131407277777095) (lf 8781505939988143390732) (lf 131407277777095) (lf 131407277777095)) (node (lf 3342667) (lf 7969876238833885413418) (lf 3342667) (lf 3342667)))) (node (node (node (lf 647199) (lf 1277980) (lf 8191327257303536304202) (lf 647199)) (node (lf 62126769446957) (lf 116560447045686) (lf 62126769446957) (lf 62126769446957)) (node (lf 62128917192781) (lf 5460866824533992112136) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856716849) (lf 7010528442413815775254) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 118209782210711) (lf 119860995244116) (lf 118209782210711) (lf 118209782210711)) (node (lf 3691421737) (lf 123159932829786) (lf 3691421737) (lf 3691421737)) (node (lf 1777753) (lf 7453232278088559411208) (lf 1777753) (lf 1777753)) (node (lf 2007277) (lf 7453232291282698944544) (lf 2007277) (lf 2007277))) (node (node (lf 1318945) (lf 8634058096983858167836) (lf 1318945) (lf 1318945)) (node (lf 15235326147) (lf 1130488178797658132) (lf 15235326147) (lf 15235326147)) (node (lf 1008928926440472734) (lf 666609716033650700) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3326247) (lf 1044946171204288548) (lf 3326247) (lf 3326247))) (node (node (lf 57727112241161) (lf 7527136367765052981292) (lf 57727112241161) (lf 57727112241161)) (node (lf 58829979623499) (lf 138004682096676) (lf 58829979623499) (lf 58829979623499)) (node (lf 9076870067985174806694) (lf 6125012668180596998164) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490139) (lf 7305793455477668479024) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 286725) (lf 3408225) (lf 7969885249331675054128) (lf 286725)) (node (lf 7046766629) (lf 8633941012189639344172) (lf 7046766629) (lf 7046766629)) (node (lf 12175328519692063703115) (lf 1130512369261789222) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 7584161895) (lf 6125039689778361270292) (lf 7584161895) (lf 7584161895))) (node (node (lf 1695903) (lf 112161460944936) (lf 1695903) (lf 1695903)) (node (lf 91882494649641645491191824) (lf 8855419040162426601526) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 5839167571) (lf 6124949611188743929864) (lf 5839167571) (lf 5839167571)) (node (lf 132507192107241) (lf 7453340372176197894166) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 963870386419851410) (lf 136353669906516) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362510377) (lf 8855491117547673960538) (lf 4362510377) (lf 4362510377)) (node (lf 66526963769431) (lf 8781397851398063046664) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195139) (lf 7305703374689027883040) (lf 3195139) (lf 3195139))) (node (node (lf 87046201075363972919820304) (lf 9150620974244193681436) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15235375299) (lf 1130500273425743892) (lf 15235375299) (lf 15235375299)) (node (lf 53332689952801) (lf 5903633720499123699724) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309867) (lf 1044953867785797668) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630585349) (lf 3244399) (lf 8781541996272953114686) (lf 4630585349)) (node (lf 1400875) (lf 8634058105779951190060) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 1130531061228175402) (lf 1679437) (lf 1679437)) (node (lf 61030076801099) (lf 7231916391796985692180) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 10805715081) (lf 126455380754476) (lf 10805715081) (lf 10805715081)) (node (lf 1080969475564830864) (lf 8265123235300205346880) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 48933972254741) (lf 6124994647185017716744) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056437) (lf 909809593470238742) (lf 2056437) (lf 2056437))) (node (node (lf 119857371898002) (lf 136354877866086) (lf 119857371898002) (lf 119857371898002)) (node (lf 1414163271698956314) (lf 9150639029324633423974) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 1794139) (lf 7305766411889671651336) (lf 1794139) (lf 1794139)) (node (lf 3178765) (lf 8560199065293870940192) (lf 3178765) (lf 3178765))) (node (node (lf 2885984291) (lf 8486313014205142695976) (lf 2885984291) (lf 2885984291)) (node (lf 1630279) (lf 1130512368188047382) (lf 1630279) (lf 1630279)) (node (lf 6913024067) (lf 7453205258689818394636) (lf 6913024067) (lf 6913024067)) (node (lf 3211577) (lf 882796791798988838) (lf 3211577) (lf 3211577)))) (node (node (node (lf 9664798852) (lf 3424633) (lf 8560181070686570725444) (lf 9664798852)) (node (lf 33538124898341) (lf 7822338320538517733428) (lf 33538124898341) (lf 33538124898341)) (node (lf 8707854107422429315212) (lf 1130525565012131902) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175177963) (lf 8191327227616722354196) (lf 16175177963) (lf 16175177963))) (node (node (lf 14161240211) (lf 105565330604086) (lf 14161240211) (lf 14161240211)) (node (lf 11363464594523139899412) (lf 123158993305676) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 9003002017000365523092) (lf 7969687068957837836296) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007221) (lf 7010510430214329516058) (lf 2007221) (lf 2007221))) (node (node (lf 720662262378037388) (lf 92369446043676) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11732417495893667069982) (lf 1130496974085505032) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14832853197) (lf 8191246156226359771144) (lf 14832853197) (lf 14832853197)) (node (lf 3162391) (lf 999892582073188388) (lf 3162391) (lf 3162391))) (node (node (lf 1368103) (lf 8855392010868080934952) (lf 1368103) (lf 1368103)) (node (lf 1035945575865442498) (lf 137999044706330) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 61029808365639) (lf 765688907835981836) (lf 61029808365639) (lf 61029808365639)) (node (lf 3227975) (lf 8560081977201117233194) (lf 3227975) (lf 3227975)))) (node (node (node (lf 112711552835717) (lf 98966515908636) (lf 8191264204709729747014) (lf 112711552835717)) (node (lf 3288719403) (lf 9150666023434607001652) (lf 3288719403) (lf 3288719403)) (node (lf 14966972615) (lf 1103503968053215306) (lf 14966972615) (lf 14966972615)) (node (lf 132507192090855) (lf 882787994900398102) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 954862087519248530) (lf 136352327729216) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 105015642742935) (lf 9150666041026793046100) (lf 105015642742935) (lf 105015642742935)) (node (lf 122609976631495) (lf 909801896485879816) (lf 122609976631495) (lf 122609976631495)) (node (lf 1693419988264484952) (lf 8560199061995336056858) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10805829787) (lf 8043645193033766928412) (lf 10805829787) (lf 10805829787)) (node (lf 12953567408) (lf 137998104821772) (lf 12953567408) (lf 12953567408)) (node (lf 12913148743045081579550) (lf 5534689831825006821388) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3293473) (lf 107757508788260) (lf 3293473) (lf 3293473))) (node (node (lf 126456052375714) (lf 9150666016837537234984) (lf 126456052375714) (lf 126456052375714)) (node (lf 7046995977) (lf 137999849668644) (lf 7046995977) (lf 7046995977)) (node (lf 131407143526567) (lf 7453376395475658784780) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342673) (lf 909820588586516522) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1161964990027153412) (lf 3375461) (lf 999895880608383024) (lf 1161964990027153412)) (node (lf 57727649128457) (lf 8265060173910305767468) (lf 57727649128457) (lf 57727649128457)) (node (lf 129206509478091) (lf 1130525563401519142) (lf 129206509478091) (lf 129206509478091)) (node (lf 991337) (lf 792714901499183124) (lf 991337) (lf 991337))) (node (node (lf 2214731789) (lf 123156577386536) (lf 2214731789) (lf 2214731789)) (node (lf 97318390276241) (lf 8855473083357955145782) (lf 97318390276241) (lf 97318390276241)) (node (lf 6107586627) (lf 7231754255613330292744) (lf 6107586627) (lf 6107586627)) (node (lf 132507124990184) (lf 7305793441184017317910) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 50029725442067) (lf 136353804124246) (lf 50029725442067) (lf 50029725442067)) (node (lf 1405158271735988264) (lf 136354072559706) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 8120901717) (lf 7305676339897124077576) (lf 8120901717) (lf 8120901717)) (node (lf 3285391) (lf 7453340377673756033056) (lf 3285391) (lf 3285391))) (node (node (lf 123708011454623) (lf 131951865233436) (lf 123708011454623) (lf 123708011454623)) (node (lf 5704818755) (lf 137998642053140) (lf 5704818755) (lf 5704818755)) (node (lf 1585320401054597152) (lf 7231799293808627335180) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3178801) (lf 8560054953404329705510) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483200005) (lf 3375473) (lf 8560199081786545356862) (lf 2483200005)) (node (lf 7181033515) (lf 9150593961442522431532) (lf 7181033515) (lf 7181033515)) (node (lf 44535388872717) (lf 1130514568956166192) (lf 44535388872717) (lf 44535388872717)) (node (lf 1630363545429098538) (lf 7305793440084505690132) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1204243) (lf 1409068) (lf 1204243) (lf 1204243)) (node (lf 450611) (lf 8855491103254022799424) (lf 450611) (lf 450611)) (node (lf 1531270608053633044) (lf 7453160220494521352200) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2023651) (lf 1044917583902015510) (lf 2023651) (lf 2023651))) (node (node (lf 15944730714125) (lf 1917034) (lf 15944730714125) (lf 15944730714125)) (node (lf 499741) (lf 136354877866086) (lf 499741) (lf 499741)) (node (lf 1558297154224275482) (lf 8191210127429340741640) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293453) (lf 792724797103849508) (lf 3293453) (lf 3293453))) (node (node (lf 12013854883) (lf 7896026211044618059816) (lf 12013854883) (lf 12013854883)) (node (lf 56630151012419) (lf 1130525562327777302) (lf 56630151012419) (lf 56630151012419)) (node (lf 15772442819) (lf 855760899175383052) (lf 15772442819) (lf 15772442819)) (node (lf 3359035) (lf 891803991053746214) (lf 3359035) (lf 3359035)))) (node (node (node (lf 92368641532036) (lf 3187075) (lf 8560199085085080240196) (lf 92368641532036)) (node (lf 11068316686594672508964) (lf 8486457135990288580660) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 5436465223) (lf 1130514570298343492) (lf 5436465223) (lf 5436465223)) (node (lf 16175177901) (lf 6272586621870053474326) (lf 16175177901) (lf 16175177901))) (node (node (lf 10182836931262867980292) (lf 119858981978166) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1499191) (lf 9150639015030982262860) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 7010483398720960593928) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147447) (lf 7453250302382673575962) (lf 8121147447) (lf 8121147447))) (node (node (lf 990879889489035404) (lf 8043555121041219354652) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12886466718) (lf 1130512367248523272) (lf 12886466718) (lf 12886466718)) (node (lf 15101304989) (lf 7969903241739952013320) (lf 15101304989) (lf 15101304989)) (node (lf 3293463) (lf 891809487940616228) (lf 3293463) (lf 3293463))) (node (node (lf 10847144907794660253730) (lf 9150548923247225389096) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 4765294601) (lf 137999446999072) (lf 4765294601) (lf 4765294601)) (node (lf 61029808136231) (lf 7453277316283856453644) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408201) (lf 7969849217236121141290) (lf 3408201) (lf 3408201)))) (node (node (node (lf 918828891648401540) (lf 117658213859356) (lf 1044943972181082182) (lf 918828891648401540)) (node (lf 3154468903) (lf 8043645207327418089526) (lf 3154468903) (lf 3154468903)) (node (lf 53331750412365) (lf 138003608223824) (lf 53331750412365) (lf 53331750412365)) (node (lf 1080995317913796814) (lf 7305658333195195957270) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1237015) (lf 123158993305676) (lf 1237015) (lf 1237015)) (node (lf 855784546461073558) (lf 119861129461846) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 135804116066455) (lf 1044909887320260616) (lf 135804116066455) (lf 135804116066455)) (node (lf 1121531563521933528) (lf 8781650062872800903194) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10671579287) (lf 8486421093999130017820) (lf 10671579287) (lf 10671579287)) (node (lf 1597507) (lf 1130507969470382092) (lf 1597507) (lf 1597507)) (node (lf 123710025162959) (lf 6124985642184786214924) (lf 123710025162959) (lf 123710025162959)) (node (lf 3227941) (lf 909835981346619428) (lf 3227941) (lf 3227941))) (node (node (lf 22542605918217) (lf 7822230229749414133804) (lf 22542605918217) (lf 22542605918217)) (node (lf 7047159817) (lf 138001863180324) (lf 7047159817) (lf 7047159817)) (node (lf 131407143297191) (lf 8191264172823892541452) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473749) (lf 8781559999676346351658) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1335443) (lf 3506533) (lf 7969876249829001691198) (lf 1335443)) (node (lf 128104447402121) (lf 7896161321232462676012) (lf 128104447402121) (lf 128104447402121)) (node (lf 129206509461699) (lf 1130507971483648042) (lf 129206509461699) (lf 129206509461699)) (node (lf 136904835915945) (lf 81369229459476) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 3288473609) (lf 136350717116456) (lf 3288473609) (lf 3288473609)) (node (lf 132503030833297) (lf 136351656640566) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295916691) (lf 5682263782215928414216) (lf 14295916691) (lf 14295916691)) (node (lf 132506990739632) (lf 8191237156723686408214) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 10404368998033204142098) (lf 136354072559706) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1405189058732654632) (lf 126458870415456) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 136904298930391) (lf 8560054936911655288840) (lf 136904298930391) (lf 136904298930391)) (node (lf 3416479) (lf 8781505950983259668512) (lf 3416479) (lf 3416479))) (node (node (lf 123708011454609) (lf 7822194198753371848744) (lf 123708011454609) (lf 123708011454609)) (node (lf 5704884293) (lf 1130488178931875862) (lf 5704884293) (lf 5704884293)) (node (lf 123709958095064) (lf 6125012663782550487052) (lf 123709958095064) (lf 123709958095064)) (node (lf 3309873) (lf 7231979452087373643814) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10000375941) (lf 3482023) (lf 1071961172301447230) (lf 10000375941)) (node (lf 128654404575394) (lf 126455380754476) (lf 128654404575394) (lf 128654404575394)) (node (lf 112713566560397) (lf 1130531061630828592) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407411962027) (lf 8781532965983954173972) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10134659219) (lf 117659824472116) (lf 10134659219) (lf 10134659219)) (node (lf 12282388643) (lf 8486457149184428113996) (lf 12282388643) (lf 12282388643)) (node (lf 119311307530389) (lf 8559964864919107715080) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056403) (lf 720660605190799386) (lf 2056403) (lf 2056403))) (node (node (lf 88521223397525) (lf 6346436651858344083484) (lf 88521223397525) (lf 88521223397525)) (node (lf 4094074925) (lf 136355548954736) (lf 4094074925) (lf 4094074925)) (node (lf 120410684874907) (lf 882780299124572168) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260687) (lf 91264834125860) (lf 3260687) (lf 3260687))) (node (node (lf 1017911383730471075) (lf 8043699242826365239336) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 118211393151171) (lf 137999044345882) (lf 118211393151171) (lf 118211393151171)) (node (lf 195720049868868) (lf 76971182948364) (lf 195720049868868) (lf 195720049868868)) (node (lf 3162431) (lf 8560199068592405823526) (lf 3162431) (lf 3162431)))) (node (node (node (lf 9887797112474236461060) (lf 3416479) (lf 1071964470836330564) (lf 9887797112474236461060)) (node (lf 97318390292621) (lf 117659824472116) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989323) (lf 1130534361507938372) (lf 6375989323) (lf 6375989323)) (node (lf 62129856929895) (lf 720658406167543830) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 117108525670547) (lf 136351656640566) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691307031) (lf 119860995244116) (lf 3691307031) (lf 3691307031)) (node (lf 103367511432038939215151174) (lf 720650712538939400) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130791) (lf 882790194729222170) (lf 16712130791) (lf 16712130791))) (node (node (lf 4228128799) (lf 7896017197248293535772) (lf 4228128799) (lf 4228128799)) (node (lf 4362592317) (lf 1130525561388253192) (lf 4362592317) (lf 4362592317)) (node (lf 8265136760400524181660) (lf 972852292208951304) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3277083) (lf 1044931877552914468) (lf 3277083) (lf 3277083))) (node (node (lf 100616656707747) (lf 119858042454056) (lf 100616656707747) (lf 100616656707747)) (node (lf 7047159879) (lf 1130507970812559392) (lf 7047159879) (lf 7047159879)) (node (lf 128108608643271) (lf 7453340366678639755276) (lf 128108608643271) (lf 128108608643271)) (node (lf 3195211) (lf 7305793452179133595690) (lf 3195211) (lf 3195211)))) (node (node (node (lf 385041) (lf 128653330300956) (lf 972888576092667978) (lf 385041)) (node (lf 7449468967) (lf 8043699250522946633782) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192783) (lf 1130531064717836382) (lf 62128917192783) (lf 62128917192783)) (node (lf 1974385) (lf 8191102048734865047574) (lf 1974385) (lf 1974385))) (node (node (lf 1252047979033116695) (lf 136353133035596) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1107989974220062870) (lf 131955757547606) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9076770979996205891734) (lf 7010510420318724866056) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3113020) (lf 909815090625413152) (lf 3113020) (lf 3113020))) (node (node (lf 14966579351) (lf 9150539909450900865052) (lf 14966579351) (lf 14966579351)) (node (lf 13356277955) (lf 1130525561656688652) (lf 13356277955) (lf 13356277955)) (node (lf 1008928926708973774) (lf 7231790286609372577804) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3227943) (lf 1071965570347876388) (lf 3227943) (lf 3227943))) (node (node (lf 57727649128487) (lf 98967589650476) (lf 57727649128487) (lf 57727649128487)) (node (lf 1663051) (lf 16844980260) (lf 1663051) (lf 1663051)) (node (lf 8781695141208057757862) (lf 7453160227091591118868) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3359067) (lf 7231979457584931782704) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1089541) (lf 3391851) (lf 7453376422963449479230) (lf 1089541)) (node (lf 1044931881915957384) (lf 8855392013067104190508) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1053955576194228418) (lf 1130514568553513002) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 136355080093864) (lf 7969741118750436147220) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 5436219409) (lf 116559775957036) (lf 5436219409) (lf 5436219409)) (node (lf 132504104607889) (lf 112163071557696) (lf 132504104607889) (lf 132504104607889)) (node (lf 14698569923) (lf 7453151213295266594824) (lf 14698569923) (lf 14698569923)) (node (lf 811059) (lf 891795194960723990) (lf 811059) (lf 811059))) (node (node (lf 86871888846994) (lf 136354475212896) (lf 86871888846994) (lf 86871888846994)) (node (lf 4228210715) (lf 9150666047623862812768) (lf 4228210715) (lf 4228210715)) (node (lf 1117015867454570708) (lf 792708306576998408) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3211529) (lf 7453376406470775062560) (lf 3211529) (lf 3211529))) (node (node (lf 1008911880453079184) (lf 94569274638376) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 954875284410613892) (lf 1130496975025029142) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1859683) (lf 6125039685380314759180) (lf 1859683) (lf 1859683)) (node (lf 3424565) (lf 8191210143922015158310) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1122313) (lf 3473779) (lf 8781695118660283990078) (lf 1122313)) (node (lf 1417261) (lf 9150666019036560490540) (lf 1417261) (lf 1417261)) (node (lf 1062970472097464516) (lf 1103492972131467326) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9224444023324234498218) (lf 909808493958610964) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 10403111059) (lf 128654940913716) (lf 10403111059) (lf 10403111059)) (node (lf 3557187621) (lf 8043744298613848326220) (lf 3557187621) (lf 3557187621)) (node (lf 121510330671253) (lf 6272586614173472079880) (lf 121510330671253) (lf 121510330671253)) (node (lf 1728691) (lf 747682203089272858) (lf 1728691) (lf 1728691))) (node (node (lf 88521223348365) (lf 8043537106642709839900) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362592311) (lf 1130488177992351752) (lf 4362592311) (lf 4362592311)) (node (lf 9224362949183415074970) (lf 8781532959386884407304) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195157) (lf 882798990016725028) (lf 3195157) (lf 3195157))) (node (node (lf 29140078338053) (lf 9150503887250951602216) (lf 29140078338053) (lf 29140078338053)) (node (lf 117661570228418) (lf 1130507970409906202) (lf 117661570228418) (lf 117661570228418)) (node (lf 195720049623076) (lf 7453232280287582666764) (lf 195720049623076) (lf 195720049623076)) (node (lf 3547567) (lf 8560262118987189125158) (lf 3547567) (lf 3547567)))) (node (node (node (lf 112710479126669) (lf 3539325) (lf 8781650085962545086532) (lf 112710479126669)) (node (lf 129754184655018) (lf 123157382692916) (lf 129754184655018) (lf 129754184655018)) (node (lf 7449862223) (lf 1130531063107223622) (lf 7449862223) (lf 7449862223)) (node (lf 61030076833871) (lf 747680004066017302) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 117110136348821) (lf 123158187999296) (lf 117110136348821) (lf 117110136348821)) (node (lf 65425170161687) (lf 9150621005030519259220) (lf 65425170161687) (lf 65425170161687)) (node (lf 122610110881943) (lf 792708304429416456) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577781943) (lf 8191246166121964421146) (lf 16577781943) (lf 16577781943))) (node (node (lf 6375596059) (lf 8633895967397272535068) (lf 6375596059) (lf 6375596059)) (node (lf 35738221944865) (lf 1130484879725854732) (lf 35738221944865) (lf 35738221944865)) (node (lf 53332690034719) (lf 8191327221019652587528) (lf 53332690034719) (lf 53332690034719)) (node (lf 3178785) (lf 104458973855780) (lf 3178785) (lf 3178785))) (node (node (lf 100066833784994) (lf 9150620980841263448104) (lf 100066833784994) (lf 100066833784994)) (node (lf 7047094341) (lf 137999447359520) (lf 7047094341) (lf 7047094341)) (node (lf 131407277777063) (lf 7453367388276404027404) (lf 131407277777063) (lf 131407277777063)) (node (lf 3391821) (lf 8560172049193664806954) (lf 3391821) (lf 3391821)))) (node (node (node (lf 647215) (lf 94569274638376) (lf 999917870841004112) (lf 647215)) (node (lf 62125695672337) (lf 8043744286519220420662) (lf 62125695672337) (lf 62125695672337)) (node (lf 7584096337) (lf 5534653800828964536328) (lf 7584096337) (lf 7584096337)) (node (lf 62129454063665) (lf 7453250300183650320406) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 100066162565266) (lf 123159530176596) (lf 100066162565266) (lf 100066162565266)) (node (lf 8120623157) (lf 8634112174264247173210) (lf 8120623157) (lf 8120623157)) (node (lf 53332287348821) (lf 747672310303211528) (lf 53332287348821) (lf 53332287348821)) (node (lf 1941725) (lf 747685504442744864) (lf 1941725) (lf 1941725))) (node (node (lf 53328528793629) (lf 9150566931048665137180) (lf 53328528793629) (lf 53328528793629)) (node (lf 13624729795) (lf 1130491477332590612) (lf 13624729795) (lf 13624729795)) (node (lf 1004422578034032798) (lf 7969660049559096819724) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3162411) (lf 1071967769371164708) (lf 3162411) (lf 3162411))) (node (node (lf 3288670245) (lf 7822284272944942678060) (lf 3288670245) (lf 3288670245)) (node (lf 58829979639883) (lf 1130496976098770982) (lf 58829979639883) (lf 58829979639883)) (node (lf 1908841) (lf 7231817312605183361044) (lf 1908841) (lf 1908841)) (node (lf 3162463) (lf 882802289357127728) (lf 3162463) (lf 3162463)))))) (node (node (node (node (node (lf 548869) (lf 3440993) (lf 909823887121399856) (lf 548869)) (node (lf 57727112224777) (lf 8855301941074556616748) (lf 57727112224777) (lf 57727112224777)) (node (lf 12175328519692063694914) (lf 1103492970520854566) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8121032807) (lf 7231844334202947633172) (lf 8121032807) (lf 8121032807))) (node (node (lf 13825720464) (lf 116559507521576) (lf 13825720464) (lf 13825720464)) (node (lf 91882494649641645491159056) (lf 119858981978166) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 6107603027) (lf 6272523563778688778248) (lf 6107603027) (lf 6107603027)) (node (lf 132507192107185) (lf 7969849206241004863510) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1269787) (lf 1736788) (lf 1269787) (lf 1269787)) (node (lf 8120705077) (lf 9150639022727563657306) (lf 8120705077) (lf 8120705077)) (node (lf 8120901719) (lf 6494019600652427411464) (lf 8120901719) (lf 8120901719)) (node (lf 3219847) (lf 7453277327278972731424) (lf 3219847) (lf 3219847))) (node (node (lf 10625756967207516225552) (lf 126454307012636) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8338874188302428700867) (lf 1130507970007253012) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332287299617) (lf 675616912335618060) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375405) (lf 1071978764487606308) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 909831583702794302) (lf 1409392645)) (node (lf 3154485291) (lf 9150566939844758159404) (lf 3154485291) (lf 3154485291)) (node (lf 44535388921925) (lf 1130534359763107882) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030076604459) (lf 7453277320681902964756) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 11879456905) (lf 128654404042796) (lf 11879456905) (lf 11879456905)) (node (lf 1466419) (lf 8634058116775067467840) (lf 1466419) (lf 1466419)) (node (lf 1531272257522516036) (lf 6272568599774962565128) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2007267) (lf 7969903249436533407766) (lf 2007267) (lf 2007267))) (node (node (lf 1286173) (lf 1884262) (lf 1286173) (lf 1286173)) (node (lf 532541) (lf 128658296356966) (lf 532541) (lf 532541)) (node (lf 52232909840411) (lf 7453340364479616499720) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195149) (lf 8781559994178788212768) (lf 3195149) (lf 3195149))) (node (node (lf 2886000675) (lf 98967321215016) (lf 2886000675) (lf 2886000675)) (node (lf 6912794691) (lf 1103492969447112726) (lf 6912794691) (lf 6912794691)) (node (lf 15772475619) (lf 720652911562194956) (lf 15772475619) (lf 15772475619)) (node (lf 3227961) (lf 7969876236634862157862) (lf 3227961) (lf 3227961)))) (node (node (node (lf 92368641532036) (lf 3449251) (lf 8781541999571487998020) (lf 92368641532036)) (node (lf 24741897609229) (lf 9150503893848021368884) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062970472097415308) (lf 1130531062570352702) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 15906726093) (lf 8560262109091584475156) (lf 15906726093) (lf 15906726093))) (node (node (lf 7748434236364146507923) (lf 112162400469046) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16376045746) (lf 8855473095452583051340) (lf 16376045746) (lf 16376045746)) (node (lf 9003002018649834291348) (lf 8191047997842755108872) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2023543) (lf 7231871359099246788634) (lf 2023543) (lf 2023543))) (node (node (lf 990879889489084564) (lf 6641602571436743295004) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 106115691372703) (lf 1130500272620437512) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832853149) (lf 8560181037701221892104) (lf 14832853149) (lf 14832853149)) (node (lf 3211543) (lf 1044928579017981988) (lf 3211543) (lf 3211543))) (node (node (lf 30239321546787) (lf 116559507521576) (lf 30239321546787) (lf 30239321546787)) (node (lf 5436399685) (lf 1130525562596212762) (lf 5436399685) (lf 5436399685)) (node (lf 61029808365607) (lf 7969759128750899150860) (lf 61029808365607) (lf 61029808365607)) (node (lf 3260743) (lf 7231979454286396899370) (lf 3260743) (lf 3260743)))) (node (node (node (lf 112711552966797) (lf 100066027552796) (lf 8781560015069509140550) (lf 112711552966797)) (node (lf 3288719399) (lf 131953475846196) (lf 3288719399) (lf 3288719399)) (node (lf 16040714439) (lf 1130525565817438282) (lf 16040714439) (lf 16040714439)) (node (lf 132507192090831) (lf 909809593067274262) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 954862087049461892) (lf 1572928) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135802505322663) (lf 131955623329876) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804653068487) (lf 74772159692808) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775456473) (lf 8781559990880253329434) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10805829783) (lf 8855301932278463594524) (lf 10805829783) (lf 10805829783)) (node (lf 12953567392) (lf 1130494775330652172) (lf 12953567392) (lf 12953567392)) (node (lf 123710025195735) (lf 5682263784414951669772) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326241) (lf 972885277557686308) (lf 3326241) (lf 3326241))) (node (node (lf 1384489) (lf 131952670539816) (lf 1384489) (lf 1384489)) (node (lf 7047159889) (lf 138000118136868) (lf 7047159889) (lf 7047159889)) (node (lf 127008828350631) (lf 891789697402585100) (lf 127008828350631) (lf 127008828350631)) (node (lf 3375445) (lf 7969903260431649685546) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204357) (lf 3391845) (lf 7305793463174249873470) (lf 1204357)) (node (lf 7046766601) (lf 8633995055385167888428) (lf 7046766601) (lf 7046766601)) (node (lf 120410282221763) (lf 1130531060959739942) (lf 120410282221763) (lf 120410282221763)) (node (lf 860201) (lf 882786895388770324) (lf 860201) (lf 860201))) (node (node (lf 3288473613) (lf 126455112319016) (lf 3288473613) (lf 3288473613)) (node (lf 132503030833321) (lf 126456051843126) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430150867) (lf 7453115184498247565320) (lf 14430150867) (lf 14430150867)) (node (lf 1085498367919587504) (lf 7453367393773962166294) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 6107144219) (lf 1753174) (lf 6107144219) (lf 6107144219)) (node (lf 11511308769138041061416) (lf 8634112177562782056544) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 8120967257) (lf 7453250292487068925960) (lf 8120967257) (lf 8120967257)) (node (lf 3293443) (lf 855771895499833376) (lf 3293443) (lf 3293443))) (node (node (lf 106113677893777) (lf 136349911810076) (lf 106113677893777) (lf 106113677893777)) (node (lf 5704884293) (lf 1103500665894404116) (lf 5704884293) (lf 5704884293)) (node (lf 123710025212121) (lf 7453160222693544607756) (lf 123710025212121) (lf 123710025212121)) (node (lf 3211569) (lf 7453277330577507614758) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9463472261) (lf 3408241) (lf 972881979022901310) (lf 9463472261)) (node (lf 10994736874783114616866) (lf 8634112148975479734316) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 1495237412451287052) (lf 138000521101360) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1630361895557480490) (lf 882786896194338836) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1543675923) (lf 105565196386356) (lf 1543675923) (lf 1543675923)) (node (lf 12282405043) (lf 128655746220096) (lf 12282405043) (lf 12282405043)) (node (lf 1531272257522401300) (lf 675614716265152520) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2023635) (lf 1071939182068891670) (lf 2023635) (lf 2023635))) (node (node (lf 18143888187405) (lf 136355548954736) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362575925) (lf 9150666053121420951658) (lf 4362575925) (lf 4362575925)) (node (lf 1558295504352788506) (lf 8781505937789120135176) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162383) (lf 855775192826560548) (lf 3162383) (lf 3162383))) (node (node (lf 15235080355) (lf 100066832859176) (lf 15235080355) (lf 15235080355)) (node (lf 56630687883331) (lf 1130531059885998102) (lf 56630687883331) (lf 56630687883331)) (node (lf 15772442787) (lf 882782497342259212) (lf 15772442787) (lf 15772442787)) (node (lf 3391803) (lf 7969885243834116915238) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1155085) (lf 3219847) (lf 972885277557784644) (lf 1155085)) (node (lf 11068316686594672508940) (lf 8855392017465150701620) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 6376005711) (lf 138001863278660) (lf 6376005711) (lf 6376005711)) (node (lf 15906480301) (lf 7010456384819777716246) (lf 15906480301) (lf 15906480301))) (node (node (lf 10182981046450943836164) (lf 123157516910646) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3691405351) (lf 9150666036628746534988) (lf 3691405351) (lf 3691405351)) (node (lf 52232641470535) (lf 7231844327605877866504) (lf 52232641470535) (lf 52232641470535)) (node (lf 7986798679) (lf 7453277323980437848090) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302559) (lf 9150359765465805717532) (lf 1302559) (lf 1302559)) (node (lf 105565935550622) (lf 1130514566271811592) (lf 105565935550622) (lf 105565935550622)) (node (lf 14832804045) (lf 8191264170624869285896) (lf 14832804045) (lf 14832804045)) (node (lf 3162395) (lf 909823886718533668) (lf 3162395) (lf 3162395))) (node (node (lf 10847144912192706764834) (lf 117659019165736) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 5973352519) (lf 1130494776672829472) (lf 5973352519) (lf 5973352519)) (node (lf 108203214782563847118798918) (lf 7969786150348663422988) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424585) (lf 8191210146121038413866) (lf 3424585) (lf 3424585)))) (node (node (node (lf 918828892453732493) (lf 119857237147676) (lf 1071965570347958342) (lf 918828892453732493)) (node (lf 4228243499) (lf 105565330604086) (lf 4228243499) (lf 4228243499)) (node (lf 62127843434573) (lf 138004279394384) (lf 62127843434573) (lf 62127843434573)) (node (lf 131957436268750) (lf 7453232285785140805654) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 1252030385236402194) (lf 126457528238156) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 1107989974220161190) (lf 9150593984532266614870) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9076798002144061571270) (lf 1071931485487136776) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905574121688) (lf 747685501624156192) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 12819095707) (lf 8633995046589074866204) (lf 12819095707) (lf 12819095707)) (node (lf 5033730115) (lf 1130512367516958732) (lf 5033730115) (lf 5033730115)) (node (lf 123710025162911) (lf 6272559594774731063308) (lf 123710025162911) (lf 123710025162911)) (node (lf 3309861) (lf 108857020432420) (lf 3309861) (lf 3309861))) (node (node (lf 57727112241189) (lf 8043591158634331406380) (lf 57727112241189) (lf 57727112241189)) (node (lf 12101532535098593296452) (lf 138001997414436) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 135805189808295) (lf 8781559983183671934988) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490133) (lf 972870983906623530) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1597587) (lf 3539301) (lf 8191237178713918963774) (lf 1597587)) (node (lf 128104984289417) (lf 8265096202707324796972) (lf 128104984289417) (lf 128104984289417)) (node (lf 129207314800843) (lf 1130511270018580522) (lf 129207314800843) (lf 129207314800843)) (node (lf 136905372803241) (lf 972858889278357524) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 5435957257) (lf 1376296) (lf 5435957257) (lf 5435957257)) (node (lf 106114751733905) (lf 7822338327135587500096) (lf 106114751733905) (lf 106114751733905)) (node (lf 14698602707) (lf 5903624711100845686792) (lf 14698602707) (lf 14698602707)) (node (lf 974947) (lf 8560172038198548529174) (lf 974947) (lf 974947))) (node (node (lf 87421711769747) (lf 1785946) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228358171) (lf 8855491120846208843872) (lf 4228358171) (lf 4228358171)) (node (lf 136904298930389) (lf 8781415865796572561416) (lf 136904298930389) (lf 136904298930389)) (node (lf 3482023) (lf 882793493264105504) (lf 3482023) (lf 3482023))) (node (node (lf 864779649745649808) (lf 8264916056523206393896) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 117111747289283) (lf 1130491477466808342) (lf 117111747289283) (lf 117111747289283)) (node (lf 123709958095008) (lf 7231817308207136849932) (lf 123709958095008) (lf 123709958095008)) (node (lf 3326257) (lf 7305766428382346068006) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13221601413) (lf 3506545) (lf 8191327250706466537534) (lf 13221601413)) (node (lf 15704883371) (lf 8855491092258906521644) (lf 15704883371) (lf 15704883371)) (node (lf 130305886871693) (lf 1130534360165761072) (lf 130305886871693) (lf 130305886871693)) (node (lf 131407411765419) (lf 891794095449096212) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10403094675) (lf 119858847760436) (lf 10403094675) (lf 10403094675)) (node (lf 12282388627) (lf 8634031101774372962380) (lf 12282388627) (lf 12282388627)) (node (lf 121510599237829) (lf 5903651732698609958920) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056371) (lf 6125039693076896153626) (lf 2056371) (lf 2056371))) (node (node (lf 88521223397517) (lf 6641584557038233780252) (lf 88521223397517) (lf 88521223397517)) (node (lf 4094074909) (lf 1130480481410842632) (lf 4094074909) (lf 4094074909)) (node (lf 9224371956933029675210) (lf 7969876220142187741192) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293455) (lf 999890383049900068) (lf 3293455) (lf 3293455))) (node (node (lf 29140078338083) (lf 8265060171711282511912) (lf 29140078338083) (lf 29140078338083)) (node (lf 127007486173379) (lf 1130494776270176282) (lf 127007486173379) (lf 127007486173379)) (node (lf 195720049868836) (lf 972854491231846412) (lf 195720049868836) (lf 195720049868836)) (node (lf 3244351) (lf 8781559997477323096102) (lf 3244351) (lf 3244351)))) (node (node (node (lf 9887797121270329483268) (lf 3441021) (lf 8191327254005001420868) (lf 9887797121270329483268)) (node (lf 130304007577771) (lf 9150566944242804670516) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449731147) (lf 1130514570432561222) (lf 7449731147) (lf 7449731147)) (node (lf 62129856929871) (lf 6125039690877872898070) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 117110136283283) (lf 1490998) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638307680279) (lf 8634085149367948017748) (lf 34638307680279) (lf 34638307680279)) (node (lf 119311441748167) (lf 7969714090555602108424) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130775) (lf 8191237158922709663770) (lf 16712130775) (lf 16712130775))) (node (node (lf 6375612447) (lf 8633886960198017777692) (lf 6375612447) (lf 6375612447)) (node (lf 4362592305) (lf 1130531058946473992) (lf 4362592305) (lf 4362592305)) (node (lf 1826911) (lf 999873890375827464) (lf 1826911) (lf 1826911)) (node (lf 3326235) (lf 882809985133166628) (lf 3326235) (lf 3326235))) (node (node (lf 127004935774371) (lf 8634085125178692206632) (lf 127004935774371) (lf 127004935774371)) (node (lf 5973270537) (lf 1130512368859136032) (lf 5973270537) (lf 5973270537)) (node (lf 128108608643239) (lf 855760900383555596) (lf 128108608643239) (lf 128108608643239)) (node (lf 3244363) (lf 7453367404769078444074) (lf 3244363) (lf 3244363)))) (node (node (node (lf 647185) (lf 131951865233436) (lf 999910174259544138) (lf 647185)) (node (lf 7449600047) (lf 8486421108292781178934) (lf 7449600047) (lf 7449600047)) (node (lf 6510223437) (lf 1130534363252768862) (lf 6510223437) (lf 6510223437)) (node (lf 62129856913489) (lf 8781397859094644441110) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10256777044239291965458) (lf 1671244) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 9076653868811560468630) (lf 136353804124246) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061472918) (lf 7231871349203642138632) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056429) (lf 999887084515000352) (lf 2056429) (lf 2056429))) (node (node (lf 14966841503) (lf 116558702215196) (lf 14966841503) (lf 14966841503)) (node (lf 13624713411) (lf 1130534357749841932) (lf 13624713411) (lf 13624713411)) (node (lf 1008928926708973726) (lf 7305577262904345001996) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3260711) (lf 111056043720740) (lf 3260711) (lf 3260711))) (node (node (lf 2751782921) (lf 7084369473998944649260) (lf 2751782921) (lf 2751782921)) (node (lf 50032947060803) (lf 138003608223780) (lf 50032947060803) (lf 50032947060803)) (node (lf 9076843046387410583718) (lf 8191029990041315360788) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3440987) (lf 7453340386469849055280) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 872488965) (lf 3441003) (lf 891817185193279550) (lf 872488965)) (node (lf 127554691580040) (lf 9150539918246993887276) (lf 127554691580040) (lf 127554691580040)) (node (lf 1053962173398221003) (lf 138000118448170) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1117024664621465768) (lf 6494019607249497178132) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 9731940489) (lf 117659287601196) (lf 9731940489) (lf 9731940489)) (node (lf 864788446778294416) (lf 7896161332227578953792) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 14698569875) (lf 5682272789415183171592) (lf 14698569875) (lf 14698569875)) (node (lf 679987) (lf 7969885235038023893014) (lf 679987) (lf 679987))) (node (node (lf 981871590655615122) (lf 1835104) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3422904347) (lf 131956428636256) (lf 3422904347) (lf 3422904347)) (node (lf 136354006221012) (lf 7969786148149640167432) (lf 136354006221012) (lf 136354006221012)) (node (lf 3227913) (lf 891800692518862880) (lf 3227913) (lf 3227913))) (node (node (lf 1008911880453062800) (lf 6715425583125804515368) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 112163408068740) (lf 1130500273559961622) (lf 112163408068740) (lf 112163408068740)) (node (lf 843875) (lf 7010483400919983849484) (lf 843875) (lf 843875)) (node (lf 3473717) (lf 8781505954281794551846) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1188972292932182020) (lf 3506547) (lf 891820483728162884) (lf 1188972292932182020)) (node (lf 26941055131685) (lf 131952938975276) (lf 26941055131685) (lf 26941055131685)) (node (lf 990904631520952460) (lf 1130514569895690302) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9224444023324234301610) (lf 972858889278717972) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013723795) (lf 131953475846196) (lf 12013723795) (lf 12013723795)) (node (lf 3557187605) (lf 9150566957436944203852) (lf 3557187605) (lf 3557187605)) (node (lf 9003002018649834406084) (lf 7231817306008113594376) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9224480056518695862450) (lf 882790193923653658) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 121506840682645) (lf 8264898035527627112476) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362592303) (lf 1130491476527284232) (lf 4362592303) (lf 4362592303)) (node (lf 9224371956382669815962) (lf 7453376393276635529224) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227925) (lf 909820588183601188) (lf 3227925) (lf 3227925))) (node (node (lf 3557138469) (lf 112161460944936) (lf 3557138469) (lf 3557138469)) (node (lf 126457663250626) (lf 1130511268944838682) (lf 126457663250626) (lf 126457663250626)) (node (lf 1892455) (lf 747674509326467084) (lf 1892455) (lf 1892455)) (node (lf 3457347) (lf 8781695105466144456742) (lf 3457347) (lf 3457347)))) (node (node (node (lf 112711552868493) (lf 3383707) (lf 8781695121958818873412) (lf 112711552868493)) (node (lf 1062946280693907596) (lf 9150620987438333214772) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 13893198023) (lf 1130534361642156102) (lf 13893198023) (lf 13893198023)) (node (lf 110620845065368920025317422) (lf 765694402843934742) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117110136283269) (lf 126456722931776) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015642841255) (lf 126458065109076) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804250415303) (lf 855758700152127496) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577650871) (lf 909811792493494298) (lf 16577650871) (lf 16577650871))) (node (node (lf 4228112407) (lf 100066027552796) (lf 4228112407) (lf 4228112407)) (node (lf 4362477601) (lf 1130485979237498892) (lf 4362477601) (lf 4362477601)) (node (lf 53332690001999) (lf 8560262102494514708488) (lf 53332690001999) (lf 53332690001999)) (node (lf 3211553) (lf 999903577189629988) (lf 3211553) (lf 3211553))) (node (node (lf 126455112851618) (lf 126455112319016) (lf 126455112851618) (lf 126455112851618)) (node (lf 5436383241) (lf 1130525562998865952) (lf 5436383241) (lf 5436383241)) (node (lf 135805324288199) (lf 882782498147827724) (lf 135805324288199) (lf 135805324288199)) (node (lf 3490125) (lf 7453376411968333201450) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1216014783430770704) (lf 98967321215016) (lf 1044953867785797712) (lf 1216014783430770704)) (node (lf 91880723694654925561987088) (lf 117659958689846) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6510223377) (lf 5682227753418909384712) (lf 6510223377) (lf 6510223377)) (node (lf 1657386792662138960) (lf 7010555464011580047382) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 117658348609682) (lf 126458065109076) (lf 117658348609682) (lf 117658348609682)) (node (lf 4362526761) (lf 8855473103149164445786) (lf 4362526761) (lf 4362526761)) (node (lf 5973401685) (lf 7969741112153366380552) (lf 5973401685) (lf 5973401685)) (node (lf 137455329968348) (lf 7010528447911373914144) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 53330676293661) (lf 119857237147676) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161600707) (lf 137998641692692) (lf 14161600707) (lf 14161600707)) (node (lf 1843297) (lf 8191020978444014092300) (lf 1843297) (lf 1843297)) (node (lf 3195179) (lf 118753162035236) (lf 3195179) (lf 3195179))) (node (node (lf 26940786647049) (lf 7896071249239915102252) (lf 26940786647049) (lf 26940786647049)) (node (lf 58829979607107) (lf 1130500274633703462) (lf 58829979607107) (lf 58829979607107)) (node (lf 7584161895) (lf 7453178241490100633620) (lf 7584161895) (lf 7584161895)) (node (lf 3211615) (lf 7969876242132420296752) (lf 3211615) (lf 3211615)))))) (node (node (node (node (node (lf 286739) (lf 3490145) (lf 8191264192615101841456) (lf 286739)) (node (lf 3288670217) (lf 105564659515436) (lf 3288670217) (lf 3288670217)) (node (lf 113813212455107) (lf 1130514568285077542) (lf 113813212455107) (lf 113813212455107)) (node (lf 8121098345) (lf 7453205263087864905748) (lf 8121098345) (lf 8121098345))) (node (node (lf 1187857) (lf 117659019165736) (lf 1187857) (lf 1187857)) (node (lf 91882494649641645356941328) (lf 123157516910646) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 5704933443) (lf 6493884492663606050824) (lf 5704933443) (lf 5704933443)) (node (lf 132507192074417) (lf 8191210135125922136086) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 2080612379) (lf 123159664394326) (lf 2080612379) (lf 2080612379)) (node (lf 8120606761) (lf 128657491050586) (lf 8120606761) (lf 8120606761)) (node (lf 6510288981) (lf 7010528434717234380808) (lf 6510288981) (lf 6510288981)) (node (lf 3227907) (lf 7969786161343779700768) (lf 3227907) (lf 3227907))) (node (node (lf 106113677910173) (lf 9150638988642703196188) (lf 106113677910173) (lf 106113677910173)) (node (lf 1613893) (lf 1130512368053829652) (lf 1613893) (lf 1613893)) (node (lf 1585320401457315920) (lf 6272568601973985820684) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3457325) (lf 7010528451209908797478) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483134469) (lf 3309935) (lf 7969903271426765963326) (lf 2483134469)) (node (lf 58827026571307) (lf 8634085127377715462188) (lf 58827026571307) (lf 58827026571307)) (node (lf 44535388921869) (lf 1130507971886301232) (lf 44535388921869) (lf 44535388921869)) (node (lf 58830516477995) (lf 7969786154746709934100) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 11879587985) (lf 131952938975276) (lf 11879587985) (lf 11879587985)) (node (lf 3691421747) (lf 119859653066816) (lf 3691421747) (lf 3691421747)) (node (lf 1531272257522515988) (lf 7231799291609604079624) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2007219) (lf 8191264178321450680342) (lf 2007219) (lf 2007219))) (node (node (lf 18143888236565) (lf 131957099724906) (lf 18143888236565) (lf 18143888236565)) (node (lf 499765) (lf 9150666050922397696102) (lf 499765) (lf 499765)) (node (lf 50033349713947) (lf 855758701360300040) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244301) (lf 999887084515360800) (lf 3244301) (lf 3244301))) (node (node (lf 6644097059) (lf 7084369471799921393704) (lf 6644097059) (lf 6644097059)) (node (lf 6912860231) (lf 1130514567211335702) (lf 6912860231) (lf 6912860231)) (node (lf 15504007363) (lf 747674506507878412) (lf 15504007363) (lf 15504007363)) (node (lf 3277113) (lf 8560172046994641551398) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11275411588) (lf 3473785) (lf 909834882237677636) (lf 11275411588)) (node (lf 33538393350181) (lf 112162266251316) (lf 33538393350181) (lf 33538393350181)) (node (lf 1695823) (lf 1130534361105285182) (lf 1695823) (lf 1695823)) (node (lf 15906726061) (lf 693636808403271702) (lf 15906726061) (lf 15906726061))) (node (node (lf 1220629) (lf 116560447045686) (lf 1220629) (lf 1220629)) (node (lf 134152566751380) (lf 9150621000632472748108) (lf 134152566751380) (lf 134152566751380)) (node (lf 1761367) (lf 720650709586149384) (lf 1761367) (lf 1761367)) (node (lf 8121147495) (lf 7453232287984164061210) (lf 8121147495) (lf 8121147495))) (node (node (lf 990879889489084556) (lf 6715389547731715719196) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 105565935550622) (lf 1130507969201946632) (lf 105565935550622) (lf 105565935550622)) (node (lf 15101305045) (lf 8781541966586139164680) (lf 15101305045) (lf 15101305045)) (node (lf 3227927) (lf 855780690384781348) (lf 3227927) (lf 3227927))) (node (node (lf 56628540153895) (lf 8043744278822639026216) (lf 56628540153895) (lf 56628540153895)) (node (lf 5973270597) (lf 1130531060154433562) (lf 5973270597) (lf 5973270597)) (node (lf 65428391780423) (lf 8560054939110678544396) (lf 65428391780423) (lf 65428391780423)) (node (lf 3293511) (lf 7453340383171314171946) (lf 3293511) (lf 3293511)))) (node (node (node (lf 774704907479523460) (lf 105563585773596) (lf 972886377069412422) (lf 774704907479523460)) (node (lf 4228259887) (lf 136351522422836) (lf 4228259887) (lf 4228259887)) (node (lf 16040845519) (lf 1130531063375659082) (lf 16040845519) (lf 16040845519)) (node (lf 131407411994831) (lf 999881586956861462) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 7822230220957683957892) (lf 116561923440716) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802505322647) (lf 136353669906516) (lf 135802505322647) (lf 135802505322647)) (node (lf 122609976533143) (lf 972852292208590856) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905708437736) (lf 999883785980477466) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 12819112095) (lf 105563585773596) (lf 12819112095) (lf 12819112095)) (node (lf 106115624206496) (lf 1130496974353940492) (lf 106115624206496) (lf 106115624206496)) (node (lf 123710025195727) (lf 5903624713299868942348) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178789) (lf 999906875724562468) (lf 3178789) (lf 3178789))) (node (node (lf 26940786663461) (lf 6715425585324827770924) (lf 26940786663461) (lf 26940786663461)) (node (lf 5973352457) (lf 138000520839204) (lf 5973352457) (lf 5973352457)) (node (lf 135805726941383) (lf 909804095912099852) (lf 135805726941383) (lf 135805726941383)) (node (lf 3391829) (lf 8191264189316566958122) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1335429) (lf 3424613) (lf 7453367415764194721854) (lf 1335429)) (node (lf 97318121824393) (lf 9150503889449974857772) (lf 97318121824393) (lf 97318121824393)) (node (lf 129206375243971) (lf 1130534359494672422) (lf 129206375243971) (lf 129206375243971)) (node (lf 136905372803303) (lf 891794094777729044) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5435957261) (lf 128654135607336) (lf 5435957261) (lf 5435957261)) (node (lf 106114751766673) (lf 128655075131446) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698586323) (lf 630578719991365640) (lf 14698586323) (lf 14698586323)) (node (lf 132507124990128) (lf 882787995705966614) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 6107160603) (lf 123159932829786) (lf 6107160603) (lf 6107160603)) (node (lf 1405189058061565992) (lf 8855473106447699329120) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 123709622509781) (lf 765686708812726280) (lf 123709622509781) (lf 123709622509781)) (node (lf 3318163) (lf 7969849211738563002400) (lf 3318163) (lf 3318163))) (node (node (lf 123705863938193) (lf 6641602578033813061672) (lf 123705863938193) (lf 123705863938193)) (node (lf 630853) (lf 1130522263658627092) (lf 630853) (lf 630853)) (node (lf 123710025179297) (lf 675616915288408076) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244337) (lf 7969786164642314584102) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10000343173) (lf 3441009) (lf 999903577189777470) (lf 10000343173)) (node (lf 129204227498147) (lf 8855473077860397006892) (lf 129204227498147) (lf 129204227498147)) (node (lf 1495239061920055308) (lf 1130522265537675312) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 131407546245323) (lf 7969876226739257507860) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1812111379) (lf 112162266251316) (lf 1812111379) (lf 1812111379)) (node (lf 12148170915) (lf 131954281152576) (lf 12148170915) (lf 12148170915)) (node (lf 121510599237843) (lf 7969669054559328321544) (lf 121510599237843) (lf 121510599237843)) (node (lf 2023603) (lf 8560262110191096102934) (lf 2023603) (lf 2023603))) (node (node (lf 10478020867438799962132) (lf 1966192) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4362575917) (lf 131957099724906) (lf 4362575917) (lf 4362575917)) (node (lf 122610245066907) (lf 7305793433487435923464) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211535) (lf 882796790993436708) (lf 3211535) (lf 3211535))) (node (node (lf 12013887651) (lf 105564391079976) (lf 12013887651) (lf 12013887651)) (node (lf 56630687948871) (lf 1130534358420930582) (lf 56630687948871) (lf 56630687948871)) (node (lf 1053968771877191842) (lf 891789696731217932) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3440955) (lf 909818389563260966) (lf 3440955) (lf 3440955)))) (node (node (node (lf 42334217805837) (lf 3375485) (lf 999906875724660804) (lf 42334217805837)) (node (lf 11068316684945203691532) (lf 9150539922645040398388) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 7449747535) (lf 1130522266879852612) (lf 7449747535) (lf 7449747535)) (node (lf 1080994218401956012) (lf 7453178242589612261398) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 10182981059645083369476) (lf 128655075131446) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4228309031) (lf 8265105231896812109908) (lf 4228309031) (lf 4228309031)) (node (lf 65427317907527) (lf 7305631303900850290696) (lf 65427317907527) (lf 65427317907527)) (node (lf 7986798647) (lf 7453340374375221149722) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214846491) (lf 7527082315773431414812) (lf 2214846491) (lf 2214846491)) (node (lf 12819284126) (lf 137997836746760) (lf 12819284126) (lf 12819284126)) (node (lf 14832803997) (lf 8560199052099731406856) (lf 14832803997) (lf 14832803997)) (node (lf 3195163) (lf 96762392346660) (lf 3195163) (lf 3195163))) (node (node (lf 10847144912193109426215) (lf 8265123222106065813544) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 7047094343) (lf 1130496975696117792) (lf 7047094343) (lf 7047094343)) (node (lf 108203214755541699262988326) (lf 8560081960708442816524) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3490121) (lf 8560145027595900534826) (lf 3490121) (lf 3490121)))) (node (node (node (lf 918828892453707908) (lf 123155772080156) (lf 8560262136579375169606) (lf 918828892453707908)) (node (lf 7449468971) (lf 7822338321638029361206) (lf 7449468971) (lf 7449468971)) (node (lf 6510223439) (lf 138004682096720) (lf 6510223439) (lf 6510223439)) (node (lf 131957436235982) (lf 747680006884605974) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1252047977422446610) (lf 128656551526476) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 1107989974220161174) (lf 123159664394326) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8191327264458147414166) (lf 6272640657369000624136) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056427) (lf 855771894291660832) (lf 2056427) (lf 2056427))) (node (node (lf 14966579355) (lf 9150503880653881835548) (lf 14966579355) (lf 14966579355)) (node (lf 5033746499) (lf 1130514566540247052) (lf 5033746499) (lf 5033746499)) (node (lf 122610245099727) (lf 6493920523659648335884) (lf 122610245099727) (lf 122610245099727)) (node (lf 3162407) (lf 972886377069330468) (lf 3162407) (lf 3162407))) (node (node (lf 3288670247) (lf 8264952087519248678956) (lf 3288670247) (lf 3288670247)) (node (lf 12101532535097922191368) (lf 134703730999332) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 9076870068535266394310) (lf 999876089399083020) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3539285) (lf 1044928579018293290) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1597603) (lf 3359079) (lf 8560172060188781084734) (lf 1597603)) (node (lf 96768366002312) (lf 8486457131592242069548) (lf 96768366002312) (lf 96768366002312)) (node (lf 129207314768067) (lf 1130512369530224682) (lf 129207314768067) (lf 129207314768067)) (node (lf 136355549880550) (lf 999880487445233684) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 3288604689) (lf 98967589650476) (lf 3288604689) (lf 3288604689)) (node (lf 132504104607913) (lf 8265060184905422045248) (lf 132504104607913) (lf 132504104607913)) (node (lf 14430134467) (lf 6493920521460625080328) (lf 14430134467) (lf 14430134467)) (node (lf 974931) (lf 8781532967083465801750) (lf 974931) (lf 974931))) (node (node (lf 120407194837147) (lf 126458870415456) (lf 120407194837147) (lf 120407194837147)) (node (lf 4093992987) (lf 9150639026026098540640) (lf 4093992987) (lf 4093992987)) (node (lf 1117015867454570708) (lf 7305703361494888349704) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3383707) (lf 8560172043696106668064) (lf 3383707) (lf 3383707))) (node (node (lf 1008894837821505680) (lf 8486276985408123666472) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 117111747289221) (lf 137998775910422) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709958062240) (lf 7453178237092054122508) (lf 123709958062240) (lf 123709958062240)) (node (lf 3375413) (lf 7453340380972290916390) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221666949) (lf 3359091) (lf 8560262132181328658494) (lf 13221666949)) (node (lf 128654404575394) (lf 9150638997438796218412) (lf 128654404575394) (lf 128654404575394)) (node (lf 121509793800333) (lf 1130511271360757822) (lf 121509793800333) (lf 121509793800333)) (node (lf 129207851638955) (lf 7969885233938512265236) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 12013707411) (lf 123157382692916) (lf 12013707411) (lf 12013707411)) (node (lf 819754100241744018) (lf 9150539935839179931724) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 121510599237781) (lf 693629111821877256) (lf 121510599237781) (lf 121510599237781)) (node (lf 1859795) (lf 7231844337501482516506) (lf 1859795) (lf 1859795))) (node (node (lf 86322065875085) (lf 7084306414808068325404) (lf 86322065875085) (lf 86322065875085)) (node (lf 4094009373) (lf 1130484879457419272) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956933029675162) (lf 8191237149027105013768) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326223) (lf 1044926379994693668) (lf 3326223) (lf 3326223))) (node (node (lf 3020234789) (lf 8633995053186144632872) (lf 3020234789) (lf 3020234789)) (node (lf 127008023044291) (lf 1130496975293464602) (lf 127008023044291) (lf 127008023044291)) (node (lf 1603338648525766692) (lf 1044912086343516172) (lf 1603338648525766692) (lf 1603338648525766692)) (node (lf 3309887) (lf 972868784883367974) (lf 3309887) (lf 3309887)))) (node (node (node (lf 9887797121271134814221) (lf 3473789) (lf 8560262135479863541828) (lf 9887797121271134814221)) (node (lf 130304007577741) (lf 119858847760436) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989319) (lf 138001997496390) (lf 6375989319) (lf 6375989319)) (node (lf 62129856929839) (lf 7010483406417541988374) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 99516339626117) (lf 116561118134336) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638307581975) (lf 9150593983432754987092) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441748119) (lf 747672307484622856) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130743) (lf 8560172040397571784730) (lf 16712130743) (lf 16712130743))) (node (node (lf 2080595991) (lf 9150395794262824747036) (lf 2080595991) (lf 2080595991)) (node (lf 4362592289) (lf 1130534357481406472) (lf 4362592289) (lf 4362592289)) (node (lf 53332690034775) (lf 1044909887320621064) (lf 53332690034775) (lf 53332690034775)) (node (lf 3490077) (lf 891817184522125348) (lf 3490077) (lf 3490077))) (node (node (lf 127005875314855) (lf 8855446054063609479208) (lf 127005875314855) (lf 127005875314855)) (node (lf 7047012361) (lf 1103492970118201376) (lf 7047012361) (lf 7047012361)) (node (lf 135805726957799) (lf 8191210129628363997196) (lf 135805726957799) (lf 135805726957799)) (node (lf 3293515) (lf 882798990822244394) (lf 3293515) (lf 3293515)))) (node (node (node (lf 385055) (lf 136349911810076) (lf 1071967769371213898) (lf 385055)) (node (lf 1450033) (lf 112162400469046) (lf 1450033) (lf 1450033)) (node (lf 7583965261) (lf 1130534363923857512) (lf 7583965261) (lf 7583965261)) (node (lf 62129856913457) (lf 6494019608349008805910) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 118209782145171) (lf 117661971955796) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362526773) (lf 8634085152666482901082) (lf 4362526773) (lf 4362526773)) (node (lf 9076798001593970114710) (lf 7305658325498614562824) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056413) (lf 7231871362397781671968) (lf 2056413) (lf 2056413))) (node (node (lf 8191210140627843104918) (lf 8486484144393913319452) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14161584323) (lf 1130485979774369812) (lf 14161584323) (lf 14161584323)) (node (lf 1008928926708908190) (lf 7453151215494289850380) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309863) (lf 999910174259494948) (lf 3309863) (lf 3309863))) (node (node (lf 7046766631) (lf 100067101294636) (lf 7046766631) (lf 7046766631)) (node (lf 58829040083011) (lf 138004279394340) (lf 58829040083011) (lf 58829040083011)) (node (lf 9076870068535266164902) (lf 693635708891643924) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473755) (lf 7969849220534656024624) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1409359877) (lf 3457387) (lf 7969885257028256448574) (lf 1409359877)) (node (lf 1044931881915957384) (lf 116559775957036) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1053962173263995074) (lf 1130522265135022122) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 136355549880488) (lf 7453250299084138692628) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 10805715085) (lf 119858310889516) (lf 10805715085) (lf 10805715085)) (node (lf 1080961228892078224) (lf 8634031095177303195712) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1744981) (lf 5903633718300100444168) (lf 1744981) (lf 1744981)) (node (lf 1666396739890462770) (lf 8191246163922941165590) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 119857371906203) (lf 128658296356966) (lf 119857371906203) (lf 119857371906203)) (node (lf 1414164371881738282) (lf 136354475212896) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 136354476007638) (lf 8781442887394336833544) (lf 136354476007638) (lf 136354476007638)) (node (lf 3260681) (lf 909815091028377632) (lf 3260681) (lf 3260681))) (node (node (lf 1335331) (lf 7822230227550390878248) (lf 1335331) (lf 1335331)) (node (lf 116561454579844) (lf 1130507970141470742) (lf 116561454579844) (lf 116561454579844)) (node (lf 876643) (lf 7231844329804901122060) (lf 876643) (lf 876643)) (node (lf 3522869) (lf 7305793449980110340134) (lf 3522869) (lf 3522869)))) (node (node (node (lf 92918464454789) (lf 3252619) (lf 7969885260326791331908) (lf 92918464454789)) (node (lf 33538393350187) (lf 136350985551916) (lf 33538393350187) (lf 33538393350187)) (node (lf 1062962225558880396) (lf 138001460625470) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9224435015574619766954) (lf 999880487445594132) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 14161207443) (lf 136351522422836) (lf 14161207443) (lf 14161207443)) (node (lf 4094074901) (lf 119860458373196) (lf 4094074901) (lf 4094074901)) (node (lf 9003002018649834406036) (lf 7453178234893030866952) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2040053) (lf 909811792090529818) (lf 2040053) (lf 2040053))) (node (node (lf 121506840682637) (lf 8855193845887406506012) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738356211759) (lf 137997836386312) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101305051) (lf 891787498379329544) (lf 15101305051) (lf 15101305051)) (node (lf 3277077) (lf 93463857414180) (lf 3277077) (lf 3277077))) (node (node (lf 3020201989) (lf 8043735271623384268840) (lf 3020201989) (lf 3020201989)) (node (lf 126458200121538) (lf 1130512368456482842) (lf 126458200121538) (lf 126458200121538)) (node (lf 61029942616103) (lf 7231889365801174908940) (lf 61029942616103) (lf 61029942616103)) (node (lf 3162439) (lf 7453277332776530870314) (lf 3162439) (lf 3162439)))) (node (node (node (lf 95118293049477) (lf 92369446043676) (lf 909835981749305414) (lf 95118293049477)) (node (lf 129753983303820) (lf 126455917625396) (lf 129753983303820) (lf 129753983303820)) (node (lf 14966972619) (lf 138002265931850) (lf 14966972619) (lf 14966972619)) (node (lf 13503521126143398363182) (lf 792716001010810902) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 810733704834072708) (lf 128655746220096) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105015642841239) (lf 9150639019429028773972) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311441649815) (lf 882780298319003656) (lf 119311441649815) (lf 119311441649815)) (node (lf 2039929) (lf 7969903251635556663322) (lf 2039929) (lf 2039929))) (node (node (lf 6375596055) (lf 7822284264148849655836) (lf 6375596055) (lf 6375596055)) (node (lf 106115691323553) (lf 1130488178260787212) (lf 106115691323553) (lf 106115691323553)) (node (lf 105784551419033653416149022) (lf 8781623031379431981064) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244321) (lf 1071961172301299748) (lf 3244321) (lf 3244321))) (node (node (lf 1035927981128999074) (lf 9150638995239772962856) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 7047159877) (lf 1130531060557086752) (lf 7047159877) (lf 7047159877)) (node (lf 128108608413863) (lf 8560172032700990390284) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178833) (lf 891806190077001770) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1302673) (lf 100066832859176) (lf 1071975465952673872) (lf 1302673)) (node (lf 91882494649641645491191848) (lf 8486484158687564480566) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 101553901350691461298487312) (lf 5903588682303826657288) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1657386792662138928) (lf 7453277321781414592534) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 117659959222418) (lf 128657088397396) (lf 117659959222418) (lf 117659959222418)) (node (lf 8120705079) (lf 9150621008329054142554) (lf 8120705079) (lf 8120705079)) (node (lf 66526426882133) (lf 8191102041038283653128) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162371) (lf 7453250305681208459296) (lf 3162371) (lf 3162371))) (node (node (lf 10625612834976808796176) (lf 123155772080156) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15235342531) (lf 1130494775867523092) (lf 15235342531) (lf 15235342531)) (node (lf 53332690018385) (lf 8559955859918876213260) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244331) (lf 122052099571748) (lf 3244331) (lf 3244331))) (node (node (lf 57727649128485) (lf 8043645201829859950636) (lf 57727649128485) (lf 57727649128485)) (node (lf 12175256455500821782594) (lf 1130507971215212582) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 8121032807) (lf 8191048004439824875540) (lf 8121032807) (lf 8121032807)) (node (lf 3277151) (lf 7453376415266868084784) (lf 3277151) (lf 3277151)))))))
set_option maxRecDepth 524288 in
private def p41799 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c24398919d2226460c1298c250dee1bbc04c870b06a20d2c0ba8c750b2a44742c1807d04562752385d13b22b62f8489882e3175e0b2c8d080ed0e861c043ad8099234a2f248c1917f233e314c01a87490e161f1435a86a3058a1bc40c2817f0afa16142c18125024e31c463a8b91097205d42bb857308c6117c0738447098e3174634801306de07748d3c5bd076146960b6915f069604948d1c35102fd468605580b122b22f228cfd16307ba2d5a8cecbf9230645fc0f2820122c62d5a89dcbf9181e07a45fc8c0f0342444c11d913b00e201dc0a6913117c2456c61a834f069645061658351230d44ee5fc8c0f0342460c8bf9113227630d41298c2504d645048ce834f059607243b9883f0e620214223807ca33b444c8c18253184a09ac0ba817118ea2ebc88e807d0e621c243b982d3225d450689d8c3522b645045f0519b8512011289dcbf9181e0684889823b233644ec8cc519ba2fe111c88e808502ea31d28ccc26500fa44ac39883510e120d243b982cb0391465e1a8919585960d228c9c1e503b6464616580eca28f451c3b75123a24631ba8c7c15701d9463609a915ea317007c01e518986ba09f28c3c27d219207228c2c84b0edd460e88986f52306097a8bac52522e9460e5ba91132302456c5f0808b226208ec37886ef04722fe40078013002e06a40138c0f22b22f2409480510e461c043a691830696020c0ba8171084231d45d78c69016214940895183a2b22fe4889918122b61ad43518289058a07a45ba8be10dee2f240a38129126a0b0406f8b90a3031bd4130517fa2261bd403f834b051e0984889807f06960a3c8bec09f06d1444e8a18c252226456c61a88ab047a2fe28bdc44918dd45e637886ef219e10cc62e8c53078a31ba8bbc84d0e5d45d6089874f0e0a45ce397807ca2b7059c890c35f0695444e4559143184a2f84898911300fe05d40b8816d18ea2ebc5e4911d224245048ad822500f945c6380916f8eb606028adc0b122b54586131835d227f025c8b4511397c2444c8b09116a27344e439a5113a28630941a7911305c6303c13581a505962f84898913f010e0d2c1a8836902fe02943ad8b570e0207d43b781c8a27f450c612834f22260b8c607826b17c244c489f916aa2db07bc1ae81c902fe1dbc425875aa2d70d2c0428351088e45a60bf916780fa4596892875aa27f2f840458091227d444e1a782cb17c244c435a86a9175e0bc41a5835106d2444c07687430e021d6c8b0817f010e022c0488b7516ae083c8b1c02d00894586092915f1792448409480a116e9457e378811ea2bb02c403e915b8e5a1cbc39887010e0a1c243ad874f0e8e0604089855701dd45660b6910ca2af02cc07d515583e203b48a9c1c922a31d248a7c8250ee94536049914b81da00f48a4c743228f212c38c473b909a1cea8a2c85d106d450e3778234a2830264637513f96ea2d5c89ec02d008544ee04d8c6ea22702ac0589112a273072489bc70f0eed206e429881aa26b1ddc03e870f0e6944ce378912ca2630534378814f02a22f248968baea25f06940e4512d8176048a895c27d225301f4893c78b224b212c39651238de21bbc04d827d0f161c04396807d0892112c88d5121824a049c0948b9116ea447e0198066a23b1bc4377845708a6446e62e90cf18d1446603f834e90631aa435186e68e2b1c54418511786d20d2a88ac0310089444e8868bc8a2230274022510f81460102886c6f10245442e35a86a905e14426377867101060d2a883c6f5220b0a5c34946e98d8214443745103835606b435e50dd8aa24372880c6c10df943fe36386050dc504be086812ea1fb1b8c38988408f33214c3cc50f78d8643da38bc717109f213c37950fb88f643e6428858689a71b341d484d2a1ef0ab416350f582ea0d2a879c6d721d916262c4885190061c4e38988510de543c635f848d0a22036c25f50ef8a861bf2876c6bf0dd11fa642287e8a1d7030435e50e98d7e183c36986e68fe721743f950e7814e0a72872c1910b31438e0c786bc8f3721143cd50e186ce437e14d8084831f004c00a85ae80b7154402d818f028d43760c6805b028d436e3228543082210ea86cc4fd21af120c25250d5801a00541cd50d389ce138c06250d18a9206640cb816706c5428e1bd90a2a19f11741bd8420958f1b0c16245ff8bfe17f43038ac68bff2b342ff8ac4a19b43346a983cf1a8143368618d5707a634fa865c28121931dbc863c84b0f151ece42587b2a18b02040418196a1870f941e68d44a1830ef436c83baa17f20943a445dd88ba0ef42e985dd0d7942f62dd90bb8de6203c422885489df1b64277845d077942e622e83baa16f117c21050b5814605940ca50b388ce0212858c6d30dd542be224847ea15b028c0b28196a157028c02147fb90961fea0cec549088906660ce807f033142a632686fc8ddb1afc37650a78c3e186436986e8a14b029c15050a388ba106227ac4f50d5a13ba850c6f70b31427e5a6852516a515d61b983bc8ae715d40418572a13b154437e509b87f214a437987f3213321744275097835208c284ac841101b214c40650938c9a42462a486fca11f0fe4296508d8bd642124b2c32506562592845c49109260062844c6550cae01f2843c2ab06760c9418f50858352078a841c50108ea420a560c47708f62b02841c3a907d9) (ReplayFast.packedGroup 6 0x30c45e8844f04e61dcc3848731011e01f40a687710e0a1f4c617845f08c630ac6148625084e0dbc2004c2f8de215dc2bd858f09ce30bc1e68c2896fb1c2c37b86f50de21bbc5be9181235a46d48a6814d06960d3c171836922fe2da45ce91b702be457c61881910aee30b422f8c2b0882189421388eea2ff0d4413791b30482053437a868f147a19e433b8ba918da055c1098bc317e6457c092917ea3671bd43478b71234319e4497514d8e1646d48d681e516fa46048d0816706960d448e7914d23da09bc8d9514d86a21bc48a68447089e116c04281930aee31aa8e7c26f03ca1bd45b4868f185a113c8e78b4504262f9c61982450cea28f28e7c01d011244928e2c02f215546868c0836906920d2c16582e302ea05b48d091cf16d1468637b814704de07948f38241011a47d48e2845b00fa1cc4384874723414536120808d229947368678c58a36b46b45be918122861c2c6088b67236a473404681e502ce47c41a5835123e645328dacb7d2302450c5b38c110e161bdc37a86f1029a0d2c1a782e3239a2e6c8da815f22be30840c885770d1e307422f86790882306c8f1c42711e146b65be918122861c2c8d68c1116ce09a404691cd02ce0d2c1a782cb05c62e6c8ea91f1237a46d48f191f384922f928f8c44f1839475605580b122b22eda8e6cc11011a09a41b48bcf06920d2c171814d02ea05b45cd8c21239a2eda8d6c70b16fa460437b826f23aa46b41b4834906960b2c171814d02ea05b40a391e7048247d422d808d048247c45ca8b9306ba47ca8facbdd178a470c8f9c129129147c6137807d0e621c243a380ed234202c45e251a18de21bbc07680f3000e02c426891a123df2efc8678bc0a3cf2d845ae8b7316be025c22d91daa35b47543858b7d2302059c1a5834f05960b8c8d691e723db08f45b151eb8126081c03e872d0e621c0438487190e8e47a601e800101d946ce5b8809b089e46ca141c28300f9479e37a868f16e219e445351ad848246b44cd91e583f62e5a8d6c24106a209bc8d681571336081c8f280a3237346e42278b4ea3cb023413780850162055c22391bca35b478c4cd91ad1765478e1a8910d22be0034092818d008245fc59f820710f545fe046802722fe4786028827d23bf1c948eec84d0f1947563858b7d16d2473c0b3834b069e0b2c1718b9d04de30b4047844f23aa2ee48db91db816246f28ecc70923af1d1c07651d5a21a457c006818d00822d145f382011129474e0178040a3a300bc88751cf84de0da45e883490696022c171814d02ea05b45ce8c311772473622d812922b9472e8e0807ca37b46f403e51c9907e1d1a8e3c09706ba44aa8e2cb951756025c1ae845b2299470e1ae8bdca3831d1c8dfc83f0e6146f639991bba17e03b28dcc26922622d3c8d9c07d0cf20a0e39a82830e1f1c3c3c951af840e2ce28cfd19f178a057c5c9519f82ae056c5d5514d84d244aa898c09b01262d3a5bed1130e161bd435a86a304b644c45be834b069e0d4416582e3058a445c1b48085231a46448d8914d233e27cc1608b8316ee2de41348157088e02c4895809b235e2e2a8cfd1b3233d45368a691b3236a08f48dbcbb902ae2e728dacbb702ae2e6a8d9cb9702ae2eca8a6c6f504b60da48d886b50d460b141a891b3229a467a8d9cbb917ce2e745c180b1235d46c609d911ea35f0b0418580ed234b46743d0514d847a2edc5cd80b1234a019c00d802d229a2d0a8d2c13b17020b04460519f888e1bd412d86b50d662f9c5cb8bb317ca02c48cf806b00ce108c09d80c500320dac20380ed17e21d1431287050fa610028cfc01b005a453459f519d90961d0a8c8d19f005a46725bec6f52226096c385807f029a05d40b8816d02ce46441378b7d234a07948b1917ea35b07ec5dc4b7d97ce2e5c5d98bcb17ea025c22d915d024a049c033803316f946963859113232209bc0b3816d02e205d40a6807f0dea096c8d28bd117722e74618845b23562d140168067024a457404c8c2ca35700840489125807a01f48928718a34b1c2c88991910346059c0b6817102ea053437a825b047a46ac1b48349059646928d5c09701362f6a8d2c26f0de21bbc8d28bb1172a2f74058845b234201f45ec8731219e1c245ea87472353134407a51a586ba281a8c8c16702da05c40ba814d18222edc5cd8c21179e09a4058845b012e01f439887090e8e0da48c88348a263003c8cf91308ea720943a951a184de1bc437784550c4a288c116877d0e0a1cbc03e8097176214945ee519f83ca445c020919da2fe2f9c1038b3ea2ff07ec1008b44a26344c40e99174a263003c37a911304b61c2c35a86a322ea0b8c162899b22fe08a45f28b9b222e019c898808306960da409d8b8123070b0443e511780fe027c88b5131802e1bc43778421002645648898bb702ae003c0338085024a05d40b39130a2ff1bbc4f04beb97d62cfc1e58beca2eb0d241a7816706d144c65e78c11176e308460d809704d202c422d9174a2271bbc4e9470b8dea1bbc889913b0e1631c612d89d3835208e2385d13b22261bc4377919d0e160d241a78289010605d40b681db18ea2f2400b842118d214944e9470ba33a44ec8ad8be122622fe416582e3175e468407687430e021c64385820f16ae0084629c09100791c2e63782cb22760b8c5d7915b17c244c48d080ed0e8e)) (q (ReplayFast.packedGroup 6 0x433c60b52578dde06948cc822913c149563778235047208ec0cf9198a4a70d441425251834a172c0e8524fa25e073c2e58c16a49b01f48df912ea49720fc3b9524981da2e6a923c093011a2cd2922c1e703e22cfa921c24904822f92920c75f247f20fc38e523d83e2462a916d22d0de21bbc07680ef0596131c1a48351030a15f42b98c0b09a2155c6018b07219e1894603523b8de21bbc22a84592473301c8678c02a46f01f48e080f4a45b02ac058922ca46b1e2c1425233813601f2918c85d0f5548be2df85cb18b548b68ac8bb4a457020c1a7522785a62a22912c6f10dde486e8678c56a433025c0498b3ca42f1bbc5564c2f82a2055c5d847018efa4774140427b84f62df438047098dde2a3a380d1f30b871ad4354816705e20d3a13dcb7d0dde485c13d427f980e172c62a427b84f605c4899870b185e09a40f28b7d0dea1bc437787090b86171c13f8c07219e300c22c92190e02194c347921aa4472134392521b8de22c24114810f0e0b44a4140470196fa30bc90c870b0e0a1c0290cc09b18111c063858b7d185e09a40f2921905021e2c3809226a43308f45f14b2f9682208e1e88c088e0b19e4604427f8e162df40b8913304f6170c2e38709185e079437886ef04fe433c411823d17e109fe38585cb034a30bc13481e5165e4864116877b0efa1c04382878b0ee244bc165834906a209fc33c8c56a4331c2c2e5865b0ca630bc0f286f50de21a3c62b8b090136043c8cc4b2f8e16172c617823d17d9171e37886ef176a2f042e590cf177d170e3848171226630bc38586f50dde18942e185c70d1e2cba2e3c6791785170e385870902e209ec5be921b0c4a48646058afd1806171c2e186252446149c18b9224a453481c85652278ef608b40d18be2a4371c2c384862504f630bc2e485c5243608fc9118527244b0c7484cc69f0de6426441b52238de21bbc583522198ae2bf4635521b8c4a1bd4377825b1471451634f91451015486637886ef0a4a2c1a519d0bb0b69215642a86f28e1305c4899827b0e1630bc13481e516fa1bc43778bfb176e172c60b90cf15fa488460d8c2108aa056c292807d0e5a1cbc39887010e0a1c243c587d30ee628cc0e482cb06920d441428653160d28ce37786f10b96305c8678c1b08aa1bd400484050ca61a3c584427b82e244cc3858c2f04d207945be86f10dde28cc8678afd04f648645fd8c21176e306c22d922102e22bf4610815b243601f4895873106a21c241a487730596073a910c087012602345a1921fa27a2d9a90dc17115fa3084292815b226608ec90d807d010e024c0468b4316ce48769039208a43708ec39787310e0a1c243a787d30ee6073c0e582cb000e002488c811307fe0494211804f00da2d9a90cc6ef242f08d410b9181144700b4906427b82e228cc57e91330e1630bc13481e516fa09ec4118625164a2ed45118c0a964b06948bf822d0ee22c0e426877c94471c2c5be81e5185e28cc0b8827b1046189411186f50de21bbc292825b1445208e0b88afd0dde1bc486791331782301c632815b034a116c592919884f72bf437786f1219e44cc13481e5160619e413d88231782301c632815b22fe116c89a51bfa37e1dca411c1e508aa189441187090ee645fc60451e783220da2411c8230cc12c0e57e913304d207948f384550c4a197441187090ee62c0c8bf8c0a9607079437a86f10dde2c0c3468611242e2bea581c6f10dde2c0c90bd17f0a4a2ed28f3cafd0dde1bc4867913304d22f046038c6522fe116c0ad87730e121cc403e8b258136317a57ec46323cd28ce5be86b10d5217e457e8a330dde08a45924a338dea2bf4111825b1465432e6038b4d22fe024c8654a3396fa1aa435885f9146548560a7812900fa014c909c72d10961c8a57ecafd16fa085a908cb43182e483e1e88c1c95fb1bbc57e823504724604007920d813a010a905c08d04920a02904c02d00cd481e02192058dee47f6016802f02912bf63858c1708b22df435486b10bf230bc13481e50dea1bc43478c1d013619e48fe8afca407115422c8c548e2301f43888736a4031c248ffc73100f947f60b8913306960d3c1a882cb050a1e2c380872d0ede01f40e7810f176947ee0cf8238a2ff06940e54c2f985e45fc043913d168a025461651f9839247de05891bba3761dd28fac087227947ce35a86a905e20da41a451cf86de13441d8517f8e1645fc5be8bfd04e607948f9814d02e2473c5ce51e78de2479a8f9cb7d17fa1c2c61791f3182206948bf827303ca1bc437786b50d621aa41a782cb222e0bc40e4808522661dcc5dc87090e6201f40ad8c3108c6117c2fc8c291856172c312810f15f547ce3778239001e445c0218216a3e3004c11c51cf80fa1cc4384877305a61bbc0e4912f033e08e460851b7a3e246dc8d6d18d17a130be385917f16fa2ff4139918116d2450c6088c2f239e46b41a751f1829e05445dc91331739479e273857aa39f069413981e50de21bbc39787310e0a1c243be87730396172c61490cf18561894116824517cd46d600e803ca36700c40214c2f96fa30bc38551ad829a059c03e808b17a130be6178c2ca2ff1bc4377845508b2453661590cf1851442e312836f0a4a1012617cbfd2302450c60881a504e6079416581c90ee61c243988b69011e113c03e814d221644cc5dc815b029e) (q (ReplayFast.packedGroup 6 0x4b4c03e8731107e1dcc96b91fb8dde44bc0e491fb17354b6e0b1803b25b64b8c979c09124322f42971d2db25c64bc60f881eb17cd4b8e0e2814d25c609c497252ed8dde44bc0e491fb179d4b968f488010eee0724003800322954b6e0e2816f029a1bbc96d92e304e24bb497291e910021ddc89781c925df47ec61051e98e421d2c8f452eda5b64b8c13881c502c60534048808916c245641298b7b179e02b4975d1bb225d4b9696d92e304e207140a680830dde4b9441287330eea073c2de807d0ce24b9e22d911ca5cb4b6c9718271038a44cc0b686b50d52070c17a926102c6053404186ef25ca4b744d692e7051a19b45488be10ca64224974d1bf039d4b9e8a189f704522f3a972c1c5226605b435a86a903860bd497052e3838a44cc0b686b50d52070c17a816302de1bc48c88bd31886024401e871f104a4b745424bdf97be1a1c5f052e18de22a1296dc16303d605bc0e2913302da1ad435481c305ea4b6a96fcbd9219e2f5296ec7610e92053437880ed01e602ac2ab8121024a060296dcbcb0dee2fd45f985950b062a1a96cc09125a302545ed52cf829a1bc4076817f01564b3a0e2c16d038a0b5c96881eb17d145962c183f780fa45940c241c5a4c2058c0b69133172a2e7c0488271038a4b240f8913302c62e540b68b9f06b205bc5d592d3029a44ac11d914304522e6a0e2d13325b22d7400e816f17564b4c0b68b9f04e2058c5ca8091029a01f4397884d0e061cb4425875b0e321c8c930807f0de200f40f281c507ee0484092817f00a22dde1a8823b05390fde8998163172a020c37886ef002a02ac05a842100162ddc5d383f7025a014a96cd13302de2eac969816d173e09c40b18b950122053403e872d10961c648ac8b77003e00f496bc1eb172d4b561298b5ca5a71bc4377845308ae2e9c8678ba2a5a3058c0b686f10dde0b5c8c88bd3012200f438c871b109621343968725259609941358c271826450c129823904762dac0098051259f049409052cd88a601f2965c16d02c62f4c048816f1886053403e922588a6113422b922518794b2661382d717394b1e13581a50dde1ccc3ba807d03a216f432d8671223a31d2962d1c90ea145de005807d22ee1c0a3c1c8010f054b0e3438668a5834aec5e452bf89be17e295ec17309b603f295dc31b1849094e377825304694ae6343866ca56f484c03e51e5812202245e691e516c94ad605780ad176a44cc5cc52b398220c6c61352b1a48205fa93cc6b10d521bbc93c52af80fe0a72956d23f0e4d4aae05880eca21b1bdc378829d00fe028408f910d016a052a954c12302c6052a953c6f50dde4a9611c825e8f5b214c3d652a3812205440bf80ed254347243af529f814a011294ec4c70ae62f1294dc6b50d520bb294cc3d1177d4a5e11680510f064a56400872aa527456c5dc47118e221f8a439c8bb11fe03244394bbd87962ef2948c8010e194a3e006802d02960482946c07f23a549fe37b86a30d6649fa421c84510854a2e39a807ca5132eec8998b9ea50f2e4c9318b768fcf214c3f35285884230f2941c23918254a061a8927aa18f1dec863827ca4ff143c25f527d8dde44bc0e491fb176d28e63778a38a4f71bbc384833b155949e62f885f508ca19b293bcc3d08aa311a93ac16d069d49ce0cf8236a4e302d4091526f859e2ed2935c1bd14c14986377892aa3cb058c8c651d594420da28d8c24517d144ce0b59132a2b31bc48ac51918de2007400f8b6b170a456605a81370241288604f91b08f570c8438bc7170f5501d603a8a2113352cbe5db86251781288613b8a2116fa4562510ca21165e45660f781fb17c5427e84f8b3aa20f07bc6054b2f80ea266a510d107069e01d48a186ef05c62884334867103ba19cc2238467002645648cf899b04ee0d2c1a8919103f62f945b18bf304c6023c1414a2184ee1aa435985eb0bb645d427b899b23ca2cbc51084d10412316a8bac6f50dde119c349866ca20f01d413b86ef010605c40b3867106d247cc2ed8a07220e266a898c0b1246d441e104835d17bd2cbe1048c7280eb09dc8ba9143220e09dc13d86b50d521bbc16582f102e20d2c1a8836900ea119433885d9043101d689991d503ca2cbc0438075011a026c60e921108c2119c8988c0916e22f0c6358c5f18ae44bc016806b06de14943bb842310021f5c1ff52118d621aa437786710cda18442fa51d584c609945fd4b2f83ca09f43c7883f0ed61dcc5979109225e028c0f28be30346010c8e2801b16fe46a616081c0a21307945fd81c903422f92597c1e504fa1e3c41f8773165e44bc9084b2f965e300a883c27704f60794377910906a20da40b3834f0596075c17186690ce219cc883846508ce084c898926b050e1e3c41f87070e8e46a41319260a353308460b91d502be46a2930c6ef0ce2119c232846124c2467c0af915918b22d4c5fa8c650156068c010926d86de002a935cba917460f4459c51098692075c8845269805e011a91cc45708a648e2933c1fd17c5499604e9208a4c702d48ac511f80fe447a5bcd26316f22d6c0938b5e96f304b40948b78a4c72dec5d8812b16c1498637786690ce219cc2238282a4bf2f640a88ba6985f30bc5c9814f172949760a68bcf029e05445db91331735496e116807d22ee1df2921c84b0ef547b692191ed16cd496637886ef1836) (ReplayFast.packedGroup 6 0x4a0a95ac17901d600040bb8c3f07a20f9c95a8c3909b2310295ac08307a20f7461c8c3723cb0dcc1dd51d798720f4461f51cb81de0604263857d0ae531461a881c505960d24624c2d117fd07161a88091000205340e2833d176a4aac3a1884b0e322f8c3c0c021040200f219fc01d0f010cf6000833d039b2ecc0488001029a020c37781eb03424b948f4827310022f243bb81cc867b05343a8833d01224aac3a1884b0e320cfc5b48be7003a07ac01e4751812207c413292e4867f05349558749104a1dd43a1884b0e321c8c19e809101061bbc19f875125ca00f4139800300422fe40e6c1cd180316f43384751812201fc0f281eb03f20a74151823b18021d441398bf90d0e2fda600c6ef033e000c11c8b670f0304a402847518e66053403e877501061bc437781d10b7a19c45fc865b160e04344c4433f829a4aac3a488250f021dd43998091010601fc37781a504d601f497281d103ca16f414e8671047608b4963865b063605d4623433d8122053403f833f25561d0c3a4884b104a1c6439987750f022fac0f281f103d607e45f38253053a0a8c11d8be517ee06941358687045a01f40e8865b17f107160e286f702f200040a3814d067e4aac3a1884b0e321d24412877517d607ac0f88747107e1d440588125067a044c2928be704a62fd45f2817506362fa25f5c091029a020c37792e5007a09941358273000600845f381cd04a616f43388c24867f0244000814d067e4b94132826b1772094c5db433f800207ac5d9433d824a0244000814d0de21bbc19e88250e921d8495580f303022f04263857d219e15cc5df84d117890cf60bc80910e3e0cf439986f702f200040a38091029a020c37886ef00460cfc867841d086601946248c4d046a112c60a826b00f90cfe0108bf0867b1bdc0008147007600f40f58bf101061bc437790cf083a10cc5f541c58002049404880eb029a1bc43778bb501624aac3a48747104a20fc39987510226071460390cf1046300a0e2c14d0d6a1aa42928c0b02ea0bd45ff9281067a0fec03e4001829a1bc435a86a90dde44cc0b6816f02c6071497b833f00020bd48f28bff18162f3497e8c0117f6450c11c823b002604840928c5106b24b845fe92dd04a620945b2872900a1314697e91e502fe4a8c3b092b5104a2dfc394915900a22d92000c0830dde31449658c5122260cfc97b816302de05b4899814d2396304c5e7809125e601f439892cf107e00048eb52f3a2262f3c04186f70d521bbc3598275184a19c42f58595183a13dc60b858309a22bba967d2f702c6444c5e7809102da304c628833f029a01fc378872d0e62212c41f87230e321d6c3a3803d01da4b3c0f280ab06a20d640908c11024a0a74988823b00a1472e986833f25ee05b40a692f300024644076826d23954bce9868c51067e4bdc0b6814d01061bc437792f30242004c00a80ab084203b43a187491096209438c87330f8a00f403e81e504da09bc0ee8c3d188e16f42f591cf18714bce0b1803b26164bcc0b6930b262604946289261029a01f4988822926114c4e1368263184d4c2e6289261029a4c2c9869311045601f2988c33f25ee058c0b69133029a1bc435a86a90e621ccc41f88250e8e03b4056930f25ba0bbc542530f96c245645bd530d82c64b62985c12524c2058c0b6814d01124c2411d822700fa1cb44258719007a07941b2910ca6130224628833f25ee05b40a6808300a21c9c392883f109a1d1c39780f300fa131c268826d04de30e462385eb07813146889833f25ee058c0b7816d029a310c5ee8c21012209b4628807d0e5a1cc4425883f0eb61d1c1ab92ce98a305bc04186f10dde4c1463290cf084231641ba83cb18a10cfe97b816f02da0cfc1688c42a60b020c377845108aa316463a87bf8bd619c219fc1c502c605b40a686f10dde1efc8f28bff179a48e497e8c0117f6450c11c823b002604845f18125067e2134392805116ca094c5fe835904ce07f4895433f8e5e1d7403e833f02fd30060e2923925ee05b45ff91e524c2053404186ef04da01f4398883f0f8630046038625181e19c42de91cf18061764981cc0d07d2302297ec01d003e2d948ac8b7e9803071404186f10dde433c2108c0306ea0f2c60052398de21bbc91c47bf81061bbc3df92cb88b6113422b911d0ce217ac62b47bfa226058c0b692fd0f7e1f0c425883f0e321cc49818021260a2f4c60992cb012209bc01e8c47040a4b6c622530784ea3092982c2d125ed4c0e97b816d05a22fa2980c35905094bfe1688c3ca5fb0b2c97b816d25fa0b448d3c0830de21bbc61e90cf084230e400b836b09a2469c0f152fda2264bdc930816d25fa18941688c12a5fb0b2c97b816d25fa4bfc98085bd239e4c0c2f582d118714c0e1688c46a603020c377867117f14bfe88992f702c605b40a680830dde4c0433891130b7a473c2f58c3917aa4bfc60b5301988e2f8461292ff84da46aa97ec1e503c216f48e792fd18ba2fe42ef820518ed4bf62f592db17da081462d52f7838a49848998b9922262e6c97d8ba70c4a4bdc5d752fb81061bc437790cf08422e8c5d0c37507962e8297cc35706854bde04186ef0ce217ac96d8bad07ae2e8a97ac14d00fe197c1a1867325c70d4415152db81061bbc2ed8670838b058c0b7816d226605340e292db172a2e7c5d5809104e2)))) (q (q (ReplayFast.packedGroup 6 0x40a686ef176a2eec5d88bb9176e07c41ac8239033e485a267c9cf02e2059419f836708b600040a68b07176a2eec5d88bb9034a07c41ac9216867f116c844800101061bc4377833f24c22ed42678b2f219e10845df856186ea2ef2267c001029a020c3778239002e067c5d981eb226a16f42e583bd177d0cfe22d9089139e05940a686ef00fa1cc4399883f104a1dcc3ff8b0725960cfc5e68bd9179e2f2c292823903d6158c00992ed098e0b2c07f433f88b642240a6807d160e4b2c39988250ffe1cb442587190e46273c0b280010dde133c2b08525183608d4129823b067e2dba2b0d089139e05940a685610b06307400086f70de2094c0a3897d02522fac5b144cf8dee1bc46038bfb0a4a094c0a38b65025225f2266c4cf099a4262969c6f11836149458052cb81061bc495cc6ef07e6108400b8375047230541e59258960f273c37786f102e22c1c867831b23ad4ad62e58c08a52b0f4461c4b078de21bbc18d8b07187942264e7816525b1273e0e681c5029a1bbc5cc8bab21124b4c94a8b9b0472005c5cb81eb139e2ebc13992b5226a024c04492d517394ad604185bd0b960ef45d149cf838a00045c981cd1756020c37886ef252a2e6c11c801708422e9c2928b99172e07ac11a92d32112053437b86710cda16f495c913504e209945cf8b9d0b860a345ca8ba90b2a160c4e75135a26a072a94ac1c5039a2eac9698b992112053404186ef04d64a545d786710b7a4ad40e5877710021cd403e92b9812a2ea295ac1f103f22e748fd8baca52b07140e68bab00022e4c37886ef25f62e9c583c5250c4a2c1a0e6c1c502e62e6496b81cca3f7020c37792b8839b07140b98175173e05a45ca835703992756224807c839b07140b98b99211200045c98175173e09c40b48b9501221ad435482f5029a020c37886ef039a072c2de91fb0ce22e745d785cb1746433c5d3845500fa1cb4425872313a947ee8448b9501222e7c0a6827706ce49ec8f98baf0cb6485a844c6ef033e069411c8b9a839b07140b98175173e00045c98b9902d22e5404881cd04e21ad435482f5029a020c37787770ede200442587350f1647ec9648367050a49ec33990890cda2eba8fdc173038a00045c98175173e1ddc400872b13ab27548a7c31b173527560008173172605a45ca80910dde08d4129823b067e2d720e6c271029a020c37886ef23f61ddc400873500fa0c6c5cd8239002e10845d38449175107160e689d5038a0b5c0fa914f05ae09c4377831b0f6a07240cf81a104722f923dac14d0f6948b64d981cea29f09c4000814d24fa1ed63b9883f0f6a0d0a0e2c1cd03ea00040e28bbb039a03ac35a86a9229d485e139809300fa1cb4398884b107e1e2c3b982850396194c90b51f384ca020c37786710cda16f433981cb1367432414241c581d607148fc8c51039a000404186ef0b862ec40fa89b323e60994135827317a22f3c5f09143052219b28f9c00117620b4c8f951f784722f3a4eac1c501d600044ea91f923ee2eec2e18bb0a3f305a40ba8bd2a3ef07340fa80eb038a27546288351039a1ad435489b3229f0bd4169914e9073214c41c869ea29f4a0c0a691f901061bdc37886f50dde09941358273184e304c6238239046a094c336801716d60a342108c3f088230f421389a8936702c40e681c501d6020c37b86f10dea1bbc2e183490596453c5ec852523e60994135827317a22f3c5f0914304a619b45b0828d17b6110421389b2a3e705348fb92eca29f053404186f10dde433c2108bd5002e134411c80f5179e1d24135914f225d314662185c317b927560e680eb0d6a1aa419c82f513a9312604992e496ff014494a877693ab0b5c46a45c786764b8219ec6f1154d07360e28bcd01d6170c5ff8001176a4b3c0e28bcd02d2302c07585c317fe1ad435482f500022ed404186f10dde08e400b8421180e14941688a84838b00040a680830dee1bc437781790122071419e8175039a2ed460592390b8e3124165834913aa303c5bf828918a22fec11c8253002e2d940a38be3084204a41008c070a4a24ea628c26f00fa1cb4398884b107e1d6c3a3922c96ff48e40a686ef046a2fec137915d024a049c0948b7f223e2d924eacc0b02f2020c37b86ef0cda1a1c1488297181a08d46048595041a2fec2c1899504522752624c1c5067a07340ba8c0b00022ed4048814d25561d0c425875b030a160c60445c7867a05e407591f2839b0b4c00081cd029a024405892ab25461d0c3a481291096209438c87750b8e2fae0f58751804200f22e3cb6303ea2faa19ed2b5029a3124628875101221bbc13892e503ca07ac0fc833d046a171c541c31b17c9171e00086ef046a053403f926117722f1c5db829f034a1a1c5e18bc9089e189403e85c70e62492c0e8433d98a20534624809104e24b940f580eb0d6a1aa417a81c500022ecc0a6809104e24b940f5817901061bc437780b125564a8c3a48125104a0cf43998367052201f4336810d17f22a0432a8a8298a3312400081c501222ed45ff80b118a24a8c5b28125024e2dfc88f92cb259f0c6c5fd4c4985a63122965c23b04a62ff45f18267258f07f4010827d007a48fc3c74c5180022ed40e28091029a1bbc094817f0ec20c6c4128bfb0e5208d411d801d00a107161a881c505960d2462882d725694a0e377819f034a) (q (ReplayFast.packedGroup 6 0x444c0a687812216446c0bb8ba10e1609bc03e872d0e62212c41f875b0e8e04348e58bab224e2f728e5c10d038a444c2b087810002446c0bb8ba10e1609bc885814d0de21bbc29291cb219e2f648ae8ba6a39715840a68bd522ba2e8a88dc1c50ac2444c3c0817106362ba2885c0830de21bbc88592e718b24c14901510b8f7e31642268c56986f1bc4377911a974315840e2808325b61efc62d83e918ad2ba637886ef1872310c867852518791e0692c8525184115862b0878122164c2496883a3038a444c37886a90dde1acc0bc816702d24a146098c47186e2e7c27b84d1187a18942928ae88f031e04885930925de4b4400081c5222605345d091cb00fa4c5c1d186f10d521acc27b817726361c2a8e5d10b26120534396872f109621343ad874f022602c45cf8b9502ea2eac0c0858317512e863c0910b26124bbc96881c5222605340888ba100fa472c98bc17525e3304c1378c46a3970714889800101061bc437781770e1609bc6108525183610841ba92f097434c240a686f10e5a1cc4425883f0eb61d1c5d0855502ea47e48d3d1cb139d2e86398883f0e8e1cb4425875b22164c24000814d02ee4c5c5d0912782fe465c9554ba1a216020c37886ef175614945d38ba10841442e98492ef25a20714889814d01d605c44e78c13188e09bc03e872f109a1f4c61b910b187930de98480830de21bbc21083cb06ea30da3c0d30925a20e8c0e291130de21aa437786b3021a04243c0817902ca059c0b49285173e13dc6098c4709a209bc5748625234d1e06893817525a2449c38581710746071488986f10d521acc27b8781263709bc5cd8c21263313445754781a24e05c498492ef029a01f43968731109620fc38c8747262e1e0407784d117ea08048d547818f022e5a98bc14d250a2e5498ac4d101dd449e092930925de4b440e29113029a304c6238bd304de049c094807d170a2dac397911f109a2fa411d87030efa449a984d3090ac14c46041807f0dee1bc437a86ef00ce01b40088035084210ea2b0d2d10002020c37886ef260e1584210530b86364c2a986c03500cd4c2e5e7812717014c2618d81c517ef444c907475183ca08443a88bf6a60f07148898001260749845978bc8a5f7189420252f7800207148898bb7029a05cc5cd92ab067605fa4bec6f10a4a25f2979c26d260d4bc61e58c14a5df4b4422c844b18dd4b7e1eb8c6ca5bb131c05880eea5a3071496d92cf87ae0f446365285a3f2310c0b38bdc8f7f1bbc3df523985a203b2912c31b179d0b6e11e827c85ab0b6c16a9098a407433c63251a7829a489403e8731107e1f0c37886ef187a469c86782cb1872134491b5127838a444c60980830de21bbc01081a3001608b41b58625250944769018c5d08a231a24e7cc4302e62e7a19fc72d00f90a0e98982671825073603e872d10961e2c1ae8284838b00040a680830dde07344e7817102ca0cfc3368673038a44745da8bcd17fe302c91c8091224e2ff41ac8283047608d49675127a23a0cfc8fd9302a23b071404186ef067e19c42de89cf02ca073488e912717ba024496e92df25c230c41ac91f3033e069496852e181061bbc33886f10d621aa48fd85f518d6433c2248c64a5bf053403e8731107e1dcc377913522fe4bba968c23918414b2e5db91f7834a44d28f7c6f10dde114c22b91eea24f4b740e280830dde0cfc33885bd139e05940a686f1224e4734968913508a6115c96f51cd8dde067c0d291f6a24f4b740e280830dde0cfc33885bd029a1bc435886a90122449c2fd85f50746433c8e6819f0006069411c925908a644928e6d135089a114c62f512781224b7488e81c501061bbc19f86710b7a053489381a1226a113497091fb18d9449e04892dd223a071404186ef067e19b4339814d239a4b84965807d06b2449c14252e181061bbc338845308ae30cc1ac91f3033e069411c9258986730cc2ec8c28a5bb07c40f581f925954b5e5dc91fb178d4b2e04186ef067e19c48e68c330bb230a490bc3d1185947368fd8bf6a23b071404186ef067e19c42de89cf02ca05c40e6814d17a64a0c6218091244a44d40f881f9184e47ec62241c581061bbc19f866d139e05940b881cd038a000437b911d04e20994135928917a6310c6098c27046a47ec129828d188a051c5b58595187e07e4844511d81061bbc19f866d139e05940b881cd00021bdc5da8bcd17fe302c136826717f62ff411a91fb04a60a34606814716ca2f8c2ca8c09040a4226094858312790cfe4e78171067e133e267827304ea2ffa267cc0f04e2311a19fd089039a053419f8c0f18ea447403e872d10961c645f58bf8867f42244e78171039a000419f8c0b18862f142678bbd86363082583d1cd18c9133e0a680830de21bbc11c8017033e10845fa8c6503d6115489a85bd0b960ef462c433fa112273c0b281710de20cfc1b384cf160e4b2c5de8bcd17fe301c90b8bfca5ab0d645534bbda5aa4bc45de52d582e205941b386f10dde067c0d0928304722f9c5e78c1b242f0d642928aa6977b116c0a6807d0e6620943ff8731107e1dcc0b8816506ce44d40e485cb05964b545de921717b214942e352d58b7a116c0a680830dde30f461c8c130a4a08e400b83c3098e158a5ded21706b22ef42e3521788b61bc45539217177b14946154b07939e05c40b2836708b6) (ReplayFast.packedGroup 6 0x42c00540578222015c2e4831b17c6024404a8c3f21122df25f1c0570222172418d8be316fa445a5f1c11125ce015c977831b188e00040ad826f00fa1cb4425875b021a2f8c61f834b234642225f1c07d0e5a212c3ad86ef0de2433c5f1498581020a8a2e4c9850b924c160488093012a30fc6169089a2b62f6a2e4c05702222614623826f0dde1bc497790cf25ce056c03e8731107e1dcc98285c907a242222e4cc39180630a413d85c8a60b0444973815b00ae2614623826f00fa1cc441f87730dde1bc497790cf2612056c137807d021a4c12984d08918ad4c16396884b0eb62f8e00083d118722f8c8ad858317a94806165834ea11309bc0008c09187e06942e5834f059607425f1cc390696456c1a8818317a9261618d805688670dd4050844485b30f4463740578222000402b82d92226304c1a7834b16fa0b2c171835122b62e6c5e780b1021a4a8a16cd2010222015c62392ef020a000437b86ef05b208d421984cf04d209cc1a58bfd17c63024144825322b62d942ca8147179a080484444338de21bbc11c8017083e108c11a823b0d52433c35885f925ce056c03e872d10961c8c4c493050866094c4c24c478e16311a900c0570dde1bc497790cf02224b9c0ad8c2517f6304c13982d924021dcc1398001069e0b2c0fa924ea2f303ec27b49858dee1bd4222868f00ca0434377898480af0b6402b911317ee1e0216cc0930112025460e8c2d04a62dc202bc1110672133c37786f125de433c973815b00fa1cb4425872305b245e411a8239002e107c08680569313007402a4057884608ec03e872d10961c8c35486b10bf21bd43778057260a094c032868f130b262c4c4865313094c165b883d116d945e6907878085b31bc43778c25046a08e411d8017083e2fe42119179004201545ba41a780fa1cc441f8773226a073c0d382d9213117260f892568b8b17242e29098a5df149462f8095022231a4973815b00024c1498b8c1b04de01f4398883f0e8e1dcc984831b187a0d3c16592eea61309bc0008c07063630f41a782cb26114c5e37791130472301c00b819f04e62fc40f591350b7a0ef413f53058a4a317c04a811118d24b9c0ad800108d20e8c9828c1b04de01f4398883f0e8e1dcc18d8ae9069e0b2c98492ef180d4c260fa912ea60f0b3c60353058222149463492e702b6000437791130472301c009819f04e62fc403e81eb0e6220fc3b981c9059603ec1a791a705ae30f2978d23f0efd43260f88285219244ba977c2e32556469a936c09301122da28aac1a5227307c489a4bf387a20f2c626493d80020d3c16586f50d2630ac2ed8263180e06948aa479387ae308a088c10f021a044449e8bf317560004377913918860d3c1a582cb06a24a8c5ee8c5122b6444c6188c210126081c13191e923d6200422387930cda19cc1425117987e0f445744bf38dea1bbc88b86f108c2107437b842106ea111497b90cf25de1494000808500ba0284936930507a22fcc61f92f118594c165748bed18524bc611e8074a4db483c92c5117a5de149449e8111021a043c00091a7187a317c1a7834b089a0b2c1a892a317b2170c8ad91131856306c13191ea927b0444086810f000224f489c8c43069e0b8c60581f500020d3c165834b0dee1bc437a86ef18d602548cc911718c94666635844923323084135924ca33331ac22483f3020a1bdc37a86ef046a4954618825322b60a245b98441028e109c49c51398dde0c6c610911325ee08e46058c65033e09c45fa81eb004231ac3778095089244d403e85bd0e5e19c442684650e0649b462c493da5de466457480010696149408786f70de21bd4377893d2272445e230841d0842021433683750536445c222513998be113489c493da3324bbc292810d021e24f43c0844d25ee317a8ccc10f021a14949778457127a1bd4377810f0a4a115c89c86f108c2107437b842106ea1114000808501420f4488b8c3ea273000461e8c5f012a0d3c16582e3180e09ac49fc1a503ea44e403e493d80021bdc37886f50dde24f4230841d25ee10846098375088a02140509116927b041400086f70dea1bbc60d8c3d18be444c11a834b012a08e4603823b033e07d48cc8c2b04a60a448ad8289028e110449f8595127a11e449c52ef8a4a043c377831b25de1e048898239033e4bc497bc6ef0472005c378846108414bc63778c5518be301c5f88465012a113413881eb0ce216f489a52ef8636149437886ef038a1184210801707a2158611c8c1c838b0f4462f40018002158404a81c517854b6e26380eea5b31efc62b4ba198ea13445d741c59742059c2b08095038a444c968cc1d063630fa5d0d2d90ac3071400080830de21bbc2b08ba1177e433c3df930697432e84901c6f11229472e39b807c974315840e291131742059c0b48ae906361e028d3cbab0a4a2e9a88dcc750a4a30da5d0c561038a020c37886ef174205d490191a72236472c86787bf063649da8e5c1750ac2071488991caa237444c60b87bf2235480e901826d04de30e43df8c46a407444c6098c170f7e4bca8d3c14d00fa2e8408692030e6220fc3a3872d10961d6c0ba8555029a1bc4088831b234e2f4a901c731107e1d1c396884b0eb605d40e2911318264bdc5e751cb982e0c6c61c5127907e1c1a88dd25908aa3092885d2f325e12e862b08001038a))) (q (ReplayFast.packedGroup 6 0x1efc33885db17ed0e6e0ce86f100ae000408585770af60b6437b839b188e113c96c922d04f64b7457e84d90b86166296ec6f50d1e300c61481f10cf2279296cc4cf211148b637885770af61bdc35a86a922b60d3c2cc84db05e142260ce80570de20004085857b098e0b6461c8afd173e3136058815713bb01f48e080ee8737067408582d900ae1bd4377839b13ba19b433886930bf6176461982651805277602b82d902160e6c0ce87c91047000437a86ef06960d3c336867106a20b2c33986930b7a17ec2ec8c33180607c491647c9833a015c3788001021615ec16c8c3909b20f9c620439b8de200042bb857b0dee1bbc3c984d90cda1664343915b07d231120cec10b05b206741e8839b0f2a2df461f47958dea1bbc411439b87a2067408582d900ae0e6c623845913ba4b743e1883f0e62043c03e439b87a20674378810b0dde1e541cd845107960714210837518991e56604826518590e6e1e8819d00ae1bc4000810b0af6131c16c86ef187e0d2c336867106a219cc2de839b181230b41d881f10f920a143dc879487370dac1b7924f18bd06761d186f100ae000408585770af60b64844819d07a24ad496c8c47223a4b7c137875100fa317c312839a8ea304140a78c2f17a60b8c1a7439b86de131c37b872d0e5e1cc4425884d107e1c643e987c308020ec421183d7079616f43a881dd001e005c2cc8c4d0a1e0e6a96fd11318394b66377866d0d0e4b7a8dfc0a1010942261d1810b05b2015c3c98c4708b20f448df89dd0f8620fc398807d029e4ad48448bd2a56b456c61f49dd93ba0dac1b781c5249f1bc43778420a37f09cc60449dd88b21bc4000857b098e4ad41d8410b85b2015c37a846308ce311c4ee8c3925b2042c614868f16fa09ec33c8c0303e22792085c00105b2015c23189dd18720d3c1658467188e111c8ad8bd5029e042c88982e3182e4c6c5d1410b80ae118c4ee82d91872456c5ea814f00020d3c1658467188e117c2238c0304e607d4085807d237e493a4eec2d900ae119c62384630d621aa41e88c3f262e30b45be827b181217e42e581f113b94c5e00082d900ae0f4461f834f0596119c623844722b62f6c0a7931722260b8c60e8ba9263709bc8ed531787a2015c16c8c3f22b62f6c0a78467188e117c2238c0904e6172c0fa810b226a069460e52dd84d209cc5fe52d988c6315a95ccb7104a630725bacc2504a62dd23c9c6b10d521bbc3c942d985b202540448093185a2dc412992ad86363072907c6f50dde113c4118c36989f0f541e58c4e833b1bc4377842106ea107437a80850142067216cc31b05b1172635886a90dde19b433881a70b9144e62ed917498b71bbc96c87bf0cda1a1c5fbc3e918b52fb69108ba8822305640884b6388c6119c62e48238cda19c42ed86928f2719b433885c98d0e17d218cc46718dd0b6602b831905b11716956805486331bc422f92b885b30b6418c844f08aa317a18cc2d904ea056402b80010de201f4398883f0e8e0c648898bf7182e2bf4231882317350c6616c827502b201f4398883f0e8e015c00086f10632042c3c98b630b8a315457e84630b922e9a2e2c05702b209d403e8731107e1d1c5b185270b892d8e00086f118062bf42318b9910474b742bd45c584ea01f400086f70de21bd43778235047208ec0cf82610b8a118c2bd8577010a136404f85988b8b1cc441f87730e5a212c3c5876704ea30a45f681f1004207040e5827d03920a9c19685c48f2709d40ac882307eb1bbc2e583d1047230b40cf9138821701f402b80010dde094c11a82390476067c08581a707ea31520d3c6f70de2118c2bd81a70aed0fd6397884d0e061cb4425872317da2db401083f4821701f4397884d0e061cb442587230f2600845b18c0716ca0dbc0854b638b9607ac89a47938e5e2134381872d10961c8c5f88b6306de0074085c10b00a10c6613a815900021bc45fd920f182e2bf423185c917350b6602b831918d245ec6129113181e0ce4267815900021bc416c8c5d15fa118c5d785c98af602c416b84c7246d0c6637784670632444c3df8671182e176c3c943198002119c18c893f0b924c264c48c00a5df07c416b92e49803300462a91178892315a600c4510896317a49fc26704e22ff22e4c0010632119c0ac86ef00fa1cc441f87c30ee617245f18c01127d2f8e23389898dea1bbc33686710bb21a4a49fc6ef1806305c614823903e2067c0e545c98de20004233857b098e1bbc0e2836f18020ec218cc6f108ce15ec2bb86f70d621aa4377866d0ce21a1c2fa81a789b216640538084822302c416b923680af015c08886ef0de2433c62c83d118d5044602b81110122024c0448bdd18622dcc8ad8c4304a62ef2088c11100ae31d46328455020a00040d38c430632308413786250b92302c1a782cb05c6467c8ed91a68b93044402b8c750632308413786ef0b9230c413d81f113c11726000915b069e2f74165814f127d0c6600086ef2226450c6058239069e0d2c11d8273033e0b2c1a88bf503d607243bb876f1002212c39a878b00fa09f40a78c3122b62f720d3c057034e444c5de41a780ae2ef402b8c0b022231d422a815904ea01f429385c9186207c40ac827506320c542e281a68b931cbc42687030e5a212c39180570dde094c11a823916e608ec0cf801d07eb262402883f50217) (q (ReplayFast.packedGroup 6 0x498400086ef177e2f245da8bc1165e115412982352112069c5d98b5f010a4ca40d081eb01120a2c89a865313c91f1e1d1911d00ae2f245da8bc10b960dbc1d88bb30f8e06840f588010eee072a5b1c56100020f445b18bdf8dee1bc45ef4b2f80ae4c0a2b0d2610de21bbc597856122264c7c98b8c1d0c4a486c62f531f8b922d8c89986f10002048c00993310d6a1ac435483a3267147665cd92a3179d2d8e02b8bc28ac3015c59783192652172400086f10dde133c5b18bc32266048c00980ab0472486c99991c08633015c93080010de21bbc18c845f1786317c0918625002615825b1c6a90b921ac41d185f9165e015c3598c6f1786302463585cb22662ea427b84d115e12cbe22385c900ae000437886b10d521bbc04a83d116c64ca4997911325e62cbc8998123002602ac998931f219e2e8c2f7821100fa076c39882cb23b14c7e2de911325e6015c9948095088e498423485df263e01f439a8801104e4cec3128c670cea197a99dc3e918ed4cbe02b83d116c64ca42e484cf26752d8e930800116c6069c22f932f0c4a315299dc095088e000437886ef165e44cc0918013015608e48e090cf18062e8c16b91bca383111c93091c100fa1cc441f8747242618946039139174d484e5d79139181d47062238bfb17360b5c03e91c124912cbe04a844700ae498437886ef177e2f248678b2f1782094c11a8bb316be08ec03e8021084e484c02a53398bde084499bc2ef03b54c660ae8baf174e4ae63128b9aa2730b5c0764c6d984a172c5fd4c5b85ae2a322e4c05700021bdc3788c6d00ae000437b86f126324ae498c800107a2316c3c985c9034e44e22e4c6ef263219b434386710b7a1724999805700021ad43548793034e422486f9329067a0bd48998bb5178e09c40fc92caa633172402b86f10d521acc2338465266e0f445e1930b22662ea427b9318a66f015c233932908ca111c99980010de24cbc5df826d2266048c03e8ba301561cb4398884b107e1c643a380ed266e0b5c60153318d6a1aa417781e2a65b09c45fd52958d0e2f1a2e4c05700021bdc37885c918db2eec61f915f024602d4998846525291726999805700021bdc3788c6d0b924ae65ef8bc28b934ccc636805700021bdc37883d10b921efc5df8bdfa2be048c04280b52659172637786f1266631b43c990cf07a219b434392b904da015c00085c9010a4ca489c80a700fa1cb442587df17be0fa46334bdf8d0e19cc999865124c20fe485783e918e6160c5ef533380ae00040488089012a2f6c5b8918d178531b602b84672652119422392b904da0004378807d0e5a1cc4425883f0e321d1c636933707a22f0c985913302464ccc5d4533780ae00043788bbf2266048c5d18013015602d45c3801f2327464c01e533583ca0b2c0ed533381564c52636d2b904da015c2339329088e01f4397884d0e061194230933307a230246368c5ea667015c93080010de22efc6018c55024606941fe80ab016a002c00f8b86a573015c00086f70de24ae48898c1d176e457c09180b526564cc6042932d8142029c0a5532b88ca0f4499751f180ae000437886ef177647c460952b980021bbc95c87930ce219b42ec9089263e307295cd2b900ae11842338465265a4cbc995932904e231b295cc089012a4ae2636c44700ae01f4398883f0f860f445e1930b18da44cc8e78ba8a65f015c00086f10dde2efc8f88c16a65b015c00086f10dde2ed48f88bfaa657015c00086f10dde2f0460d91f1a3e2048a994c15d02c22eac8998bc4a64f2ffc62386f10d621aa437785f91872172c57d405780ae480a992c12503294c8e94d8363067b171c19e4b078de21bbc583530986b20cf297bc44725ee4c228c3c001069e0b2c1a583510dde307488991430472302411d819f03e209948c3514d8de21bbc8a65273847649ca990cc2908ca262298fc3e918454c7633c931b8de22c2298bcc6f08ca315a985c46718d54a869508184a5f70dbc97d53059842118c60b52e782b2056c6214af98dee05e42c185950de22be2910c70b25ce1164910522d888e112c9169138a5d300041a586ef21be19b296fc58315f1000e3968731109620fc38c877303ea00f400181c8a5bb4ba403e52d982b6053c5ee52b584d644ba4bec12912f90676263819c98db1bbc2de85c10cd21a1c63652578f82495642687d2a2731bc4377844d08922c1a898c2cf03a14226377823517ef0a4c0424bed814e065a3e4c03500d11d465fd825316c90e6e5b5825318250b6635a86a9033b0bb4080410b8d6a1aa408582ed0205042e0ac86ef002602ac05982392616044a02bc2d9260a015c377810b0f9206745fb8b7d227219c20cec39b033a1bc402b8001021615dc2bd82d9256a1bdc3a88c568f930e6c0ce80570aaa1f2484491310ca209ec00086f10dde30246168c5717da07c4867815718be115492b9255183944c684480570002042c91650898f9219440ce82d90de21bbc61c92d9219e49da3e4c39b033a1bc402b8001021615dc2bd82d9188e1f245fb8c09185a09944114bf785b20e6c61f47c98dee1e4c95a875189b216621cdc19d02160b641cd8bf7188e113c3a88b7d184e09a4844475185b2042c02b86f1000215ec2bb819d07362fdc623844f2226131c37b87c9069e456c16582e30ea2166426c8c17174609bc8984bf78dde) (ReplayFast.packedGroup 6 0xfd60498091038a015c9498bb08007071400086b50d52000c1a783f522660bc21fac05717822ed4132826b17722edc129914317662d7c11d8bc300422fac21385c48007000437886ef07ea048c00982390866000c0e2926100761d0c3858b6308b2115491d865b0caa49640f8822921951d0e21984470de20fd400081230156457c09281c52266000c37786710cda0d2c1a785c306a20b2c8ec882308a224f45d3443387ea1bc400081230156457c0929133038a0d2c1a785c306a20b2c03e872d0e62212c41f875b0e8e05fc0768b9487eb000c02b8bb917822ed41fa84491785000e0e2805700021ad4354834f05960bc48998bb5000601f4223922d25d248820e2c05700021bc43778433038a2eec944913302462e2c009801501561d0c61e90cf084230e4223846108be08e48858c4302be2e823a1c057038a4a245dd86f10002048c055801308662e2c8c892610e862ffc8898c130506189462389891356057c6218b0788ce1e524d5c9dd00f9262622384510f7e30e23a1c057038a4a245dd86f10002048c05a8b8522be04942198b8b2322309c91e871b109a1c943a1815117a630fc8c68b6b084e014a3a1c433038a309c02b928917761bc40008123016a2e145c5923d0e32212c3a1872d04ca02ac03e80ef088e114c263857b18850716219805700021bc437781c5219e26248898283171226ac37786f1219e0fcc02b80010d521bd43598b87186e45345df80932266048c00a8421083e111c22f842300fa315c3478b0709ee1cb433c931d10962bcc3ef855708fd2e1e37786f100022e445c38123171600540558421088e117c5d0c07d0e6220fc3a383d117524c546354b91a2662e1a5c4c4610f29262637786f1038a433c02b8001131226ae994845f0af6493c61483752266136c6278bbe931310cc49f86ef0de2071486783f300ae26248a68bbf1806024c89991ac9313071437786f1219e000435a86a90d662e1c899812305ea005421083d108be2ea46048c6b09ee0b5c105c4d114f9071693089891356444c5979133263226244d59113165e1bc40008123016a02ac0098433171644cc97981c504162e9c5c4801f13ba01f4223920f18bd27763968731109620fc38c87472325082e4c489ab22262cbc3788001024602d40558015002610cc5c5913324c22d8c97981c5041645ec03e420ba4c2444c8e0872d0e62212c41f87190e8e082c3128b812492007c165803d03ca076a105c731107e1d1c396884b0e322e4462e801f007a03bc10584c718ee177c1df49ab838a262421980010dee1bd426789ab226627740ae8153173a2ebc5d38b95231a1a3c5d4844116ba19e48f149dd886626240e284cf13562e2c89989dd22aa45324eec989099e10cc0e289ab22662e2c37880010246004c0558c3313ba2e848bdc45522f52e868a186f10002048c0558b8b226601f43968731109620fc38c874724262e848eb92fd24ce00f28ebc07d0e6220fc3b9872d10961e2c11d926103e20a043299135039e068489cc2d7172d2e865ce913917f927763788001024602ac00a9133262e4cba4d5c05700022f245dc8bc1177e2ed422a89ab02ba4ca457e8b929357024c1fac07d0e5a212c38c809300ae2fac5d941c5931210cc93083f522262cbc8998b8b26322cbc97983a3223a27740e286f10002048c055913325e649848e0807d0e6220fc3a389ab25b615ea4eecb2f0de2000409180ab22660e8c88e926113ba01f4398883f0e8e47048eb8625174203ba8ebd3151841470695c8bae93bb2e9c63284d113b92d8e6158c110c4a30d21fac3a3131210cc02b8b6322660fd499489ab18510fd62198989099e2d8c5c583a3223a0f440e28c6f18120fd498b4c338dde08e48e04b6387461aa435885f900ae1bd45e48bb9176a172c3478bc30cf22ca24d5c3d1063126262198b630f2a10cc5b189ab131244cc5c5893f0dea1bbc338866d0d2617ec2ec8c33180630a48d6d2ef1745262602b8989177d26ae5b184330f2a2d8c5c3913308661ad435482f51355455660392ef174d30a602b80010de21aa4359815d02a64ca45ca857b0aee2fce2c784f2971700040488093235a49b24d5c6f10002048c05a8015001a004c89983a30dde19c49088085047216f404389ab0af615dc93f839f17e526ae49f83a300ae1aa4359932909ee2e2c6158c07174e31940f884d105ae26aa5c5c45107a23074604915518592e1e02b83d117852d8e219805700021bc4377844708ce1194999932916c644cc0918013015602d411c8283171630a45d18b87003e01f43968731109620fc38c8747247a00f4076933518052e2e378800116c6048c009913317164cc42ed92ce85074c4c1418c1097171bc4000843316c6048c05a805708ce4ca49998447127e01f4396884b0e320f449998c09171648f46164b6380ae17262328561a5322f0a219d2610de21bbc2e48433188e15843128c3d219e475a2b0d1f10867172400086f70de21bd4377856116c6444c5ef8b2f083a1084219808496c7158402b80010de21bbc5b1921b219e10845df80150245486e5b185c9099e15840008bdf24354cbe5d78c25181e31740ae82d7034a484c3a488250eea074498fc5bd07794c5e3788001024602ac899926108aa18945fd8b9b05ae03b43a488250e6601f40488089179e46345b3521b80ae))))) (q (q (q (ReplayFast.packedGroup 6 0xc0ce847d08ca1d3a23ec6b50d520bd437886b307ea13dc18d8c3d17fe30e46218b9f09a214941698a7a833b1ad435482f500022d0c6098c1b17f62e6c05282d7033a08ae2328084833b2e6c37886a90d660fd460b84f7184213442928a7a800708ac0019303033a1d3a16ccc4317a61bdc37886ef0b2a30fc2c18af6833b0204001822b0dee1d0c23e82d9033a118c26f8593245106763a182d9010206742b590ad033648148878215052e1f4c35486b10bf21bbc18d8bff187e311c622922f0c4a19d4590465b859e303a23ec22b0006111c085847d15fa24f461e8c0718aa196c634807d0e6220fc3b9930724a124f635480030d6208ac3a1847d15fa17e404086ef06362ffc61c8c470b961894993810d240e26023fec2ed01f511f63e986f70b2a1ff437886ef0a4a4b4418d8bd3188e160c3128af6833b1f4c3fe852506364c9c3128c468007000c05380850006029c00086b50d621aa43778465033a2cec2e182ed01f60034887821508f90676233822b0fa606743fec31b18851f4e18d8c3c8b87481c85a419d888e000c053822b021614943e9884d0e5e1ff403e819d05b2131c2e1855e88fb0a5c2fa8668833b149422380010d6a1aa45a7847d033a157a3e9c52508ca111c3e98743063630fc61c836f07fe109c5b58823805a42aa3a1c00106362d1a001c10b00021d0c59d8bc31762029404c800301091d0e11587430e9d1f1e0fb809922691d3e000831b0b922d1a3a1c22b0216000c18d86548cb7317c04c8bd88cab30fc04c8bd28ac3000459e8099169d08ae5db822b0ac200045a185c9814a02122e1c57d2451158660d8c2508aa042c2b085c300f9171633a8a8a8b8700045a180a525a2023c90f45638d621aa460b85f918da4b4a2b0c0011686309422a80a50e621ccc41f88250f861ffc2b0930506de31b41d884c70086003407e456188aa14942b184c705b10c66018804b842a012a115c001168602940428c1b183a11245db8c1300022d0c08586b50d621aa4377846708ca3084292822b00fa023c5b3802d2222085417685f5067a0a5c334422b9836305c1b78bb7184214942248001168602943978731109a20fc3e9877307fe108c2128427182a2d9c018806b22220a2418c91088217042c136826b17fd042e9968c128007119c223807d00060d94085822b24de2eea115c44708ca01f4398883f0ee6119c000822b03ca0c645a38bff187208548bf85c118890c66165833d260e14941678c0a8457119404082a30d0e0c6c0e2cc3f18720f3c622410b888e119403e8731107e1dcc040810b176a2efc93e81a503a207942e092950545042e223807d0e6220fc3b984670d6a1aa4176810b03ca44bc5ff8c071816149419e410b88ca0204151868706362ffc61c8c45034a17040e84057a4f219a2001c733104a1ffc397884d0e9e111c6098c1b176e30746108bcf0a4a160c2af84c70215000600081c50006015c1a5834f06a20b2c171822b0632456c61785c508be2f7a18cc22b00ae19540e2422b838a015c000834b222608ac18c8369231a46043a18057038a0c645be80010456457c1a5834f06d20634042846705c6000c5ce815f18610c6611581c500ae00041a782e305960d2c1a8911322b62f7c32d85c508ce1c2a115c1c500ae00041a782e32226000c617919f165e456c5834057838a000437886ef0456015c8998123002a108422f834b069e170c1a882cb0b89015e02b86ef0de208ac86785608457000437886ef0632048c009823906320004899822b038a49842e4870b16c6196c8c691810e8747b403a473f904a1cfa32dc00324c24974312925e8b930714931800122be44cc115800300e201dc37b86ef06960d3c2e18351059649740a591b70b8a119c33688230ce60f448648c088b8b1bc400081230156457c092913300061714951815f17b917165ca815517550c66115800300e201dc0e2805700021bbc5da8bb903e20c648a1823904760d2c1a7819f22810c6602b800300e201dc0e280010dde2cbc5db834b069e0d4416590c90ce61724336422b800601dc0e2805700021bc435a86a922b608ac1a782f122662ec40aa8bc515fa2efc1fa87c7098e0f4418c857a87eb119c3c94003838a000c1fa85c50cab2e245be45c5838a000c99983f500020d3c17182cb06960d4488986f122b619548af81230b8a2f7c09280ab08c24764137870a8cab000c37786f1219e015c2b043f5800608ae37786f1219e071402b80010d6a1aa41a782f122661582001d333038a000c000834f05c60d2c88983f50caa457c1158b7d06d20634042865b04c64cac8c3465ba42e4c82115c6f10caa000409180ab22be04940e2834f05960d2c1a8926122b608ac8ec465580ae49841158bb687eb0714001800106961bc41fa915f024602ac2e28369031a0214223807d038a00041a782cb0e5a1cc4425883f0e321d1c07681c500020d3c171805700764a1c5ce91af231517163788001024602ac009915f024a0714931834f05c6456c5ef8081088e45ac03e8b9516f6007c4ee43f5838a000c000834f05c60b2c889805717822cbc5c983f5177247ac22384510f7e2efa1fac001038a0d3c165834b06a2015c378915b17622f0c224807d0e5a1cc4425883f0eb61d1c0c280f30afa160c94e4003838a1ad4354800307ea10ce89982f124e9) (q (ReplayFast.packedGroup 6 0x26b20cecc5f01060f6c1f28c4b18c20dcc26f83ba8223000c04186ef0cda47ec37b86b50d52044417a819d04a608d4148828d067a09fc0b481470ac624f416b8b95175a2d745cb812903da0cec49b4563867a04344ae427f8a4a020c37786710b7a47ec0a68bf516e626ac9708c0b18d631cc0f68271011e4b720cec6b50d52044417a800301061bbc33885bd021606740b481a70636082e0b4814d00fe00045a18c1d179e2fec5cd802d0892026416b8a7b25b9069e37b86f50882051c18d8c1d179e2fec5b38b9b084e04a416b8958833b1ad4354811105ea03ac1d18003000205dc0ce81a7067a208c84f41a781061bbc336818705224c420cec6f70dea2bdc220831b0de230745fd8b670f02109c16b8a728223000c04186ef0cda01fc0b28173033a094c11a8239051a003c022800116822cd45a98b4f167a158459f827108a6109c088419d800605cc0b280eb0746042c94d819d0416302c0d281a68417059429283650679069e0b9816501061bbc33885bd23f605349708bdd18d61f1c639419d8dee16543788c1d179e1e0496f8c2081d7000c0a680830f264474267819d187a2ffc6238c3925060dbc2e580eb173e02c40d3862507362fa4013800b0e06213439787c100fa473c0459284834f03ac5cf86b50d520bd45ff80830f26311c61c85cb0d6217e4377922681d72ffc0418793188e30e42e586a90d6217e437b86f101d605944e78bd30a4a4c9c3128c130736094c094814712ed0676354800301061e4c35885f90d6a06746038c6904fe069c17a8c5b174d069e62f86f702ca05cc5ec859518ca160c589419d8006020c3c984cf0d521ad40ce82f50ac605a40d3804d04a6082c4b8831b0ea125c616b914e84170c6c10547fd80020c6c5a141a78d521ac42fc911d0dee1bd42208147034e1ff46048b65179a109c09489708ffb1bd437b844116c62cbc55d41a78636069a2b1c6b50d52067417a800301061e4c35885f90dee1bd4377831b0ac6094c11a823908822bdc11d819f15160b44583419d8006020c3c984cf223a1ad4354816502e60c6c2b182ed06ca0cf42928bf518d62f74129819d16e5158e2b18c20834f31bc5ba8bf917c20676213808f0223009c90a400380021bdc37a86ef0006094c11c800f033a04445e08b3b176a2f245af8a8914fe2f0c2208bc7084e16fc5644111833a000c377823900021bd40888b47188e1ff41d181a715122ba461f868b188a19d498d47fd8006088c088839b17d2009c0ce9277187a133c3778239033e30e41b787fd173e02c40ab800b0e062134397807d011e30fa088c19d00061bbc11c800f046a08ec12982230d6a1aa437a815902220e8c0d38a710ffa0bd453f8a890d1629d46338c0718d2317c33a85bf165129d637a868b0dee110457b8a750e1226ac16b931b181219d4606470995761c243298a9094eb303c16b8a7495130294007804a94ff02943a7c6b10d521d3a53ac6f118de2dd488d842714e529c60008b4d130300045ab8455130104460ce84cf00061bbc12986f70de21ad435886a90dea44742fc87fd05ea29c42aa844116da301c5d38c6904fe317c5b782d714fe2a2453a808f062a0444244909a96db1bd437b825308821bbc11a823b04721aa435885f9033e088c5458b07127a2d8e37a86f708820b5c5d48b5d1746109c2e58ac8960f094c1118abb165e1d445838c0895771bc43778abb14fd2cbe2e58c5716da2c1e2138a7695772a241fc8a7495172ebc6378b7517f231740588b0694e3000c3778253046a08ec0ce815914e20294234808494e3447454547fd80061bbc3fe8238833b000c377823904a61bdc35a86a90dea1acc2208b2f08ce11940ce8bc5177e2eec5e08bb517862d7c3fe842705ea2e4c27b82d709a229c20cec003165e119423386f50dee094c22086ef0472088c37886a90d66067461e8c3f0736310c61c87fd084e14945cf84f709a22aea597c6ef211219b20cec19d0dde000c11a823b0472094c1fa8c0115161ff45978c07174e315462f8b6f18ca09c416b80b109a2023c91b4b2f87ea1aa435a82f50f26020412986ef0472067c007823504762bdc0588b2f0a4a466c19e4b2f98d631645fa8b73160f0dbc0138427011e015400591270e4d2bde37a86f708821bc48d38ba916ba2afe2138abe951700044c08b4c8ffb004c35a86a90ff926060008b41169e2cfc59a8271004e109c3e9c08f0e934adc02a400380060674981815902ae4b9c61e8c13188e2e7c57e8625021e4c9a0cec74917760574994819d17251d260ac815725ce2e7c0cecafd07e9000e08580010d6a1aa400182f5033a4c0c3e9898106362d1c61e8bff188e2e7c052862505a61d224bcc001168e0e8c37886ef15d20114017802d240a2de44bc4749816200045a383a30de21bbc540810d15d2256c231857b240a131c07a8749104a1dd48978a7b83ca01124eec2cf127926ae29291a705ae302a4c0c7d3033a1ad4354800305ea1ac437785f9130230f45ff8c39188e2e7c2e58625244d26060ce87d306364c0a49ec2d117311f4e0ce93030d6a1aa400182f518262fec5cd82d704160e8c0d3847c8e9f011410a85f088fb1bc43c08a8484171ac43548c170bf231b4546419d8d6a1aa400182f5000206745dd8b3b014a08ac5da8b9305ae1aa435983f5177e13dc1058bc4833b) (ReplayFast.packedGroup 6 0x24f43e08c0b0f6b0bb43c9c3550c470b3c536452780060d8a105c653160106760018367033a30ac5ec83590f2506760ce807f00060d9c07586b50d521bbc3da817305ea25f411a823904162f345e88b9505ae0b561aa8a6c841708ec35a86a905ea0cf4293893f02b2082c1ac809724f60fec4c0862313562e64536831505a926ae89581e7227229b24c0cc0f17f2079c895495d867a04344ae806514ed25f635a86a905ea0d9c959922506b249ec8e092bb0c4a26ac5fd47b580061ed449e47438c4a31d20cec00306ce00043a18b4d18562f641ac8a2317b21bdc5b7814703391e4e0008b4d0dee1bc4553810d12ce481490681468e87000c1b380eb0e861e4c3da878112fa0d545e686b50d52260457e82f5172a26ae16b8a6c93032f845e686b10d5217e45ea85cb155125f64be8a2302b20d6400086ef046a08ec8dc497d8002288c5ab47b580060d9c3da8a2300021bc459e909f25a91ed61b386f7028e1ed43e08bdc8f6b0d643e0819d16e51e4e0008b4514461e0637a86ef04c208d23a1c00306ce03ac37a92b30d1e0c6c2e3cc25179e30741ac8679155d0676094896681d7000c49f81590dde03ac11a823b033a4bdc3c08c0718562fc462f81e70e85067637a80030dde03ac11a823904c2067404f819f127e1ad4354808302ca19c433682f50b7a082c4c0816902ca00045a0909f248a2ce42e381cb05ae1ed23c0c6f500061bbc075823504c2067404f823b127e056497b808508ce24f499185252616441c3a1c09b06aa44aa0cec0eb0dde08d411d8003127e05640ce8c0718562fc45ec81e706b2025c97b912a833b000c37780eb0472067c007819d00fe020c338866d04161d0c4be821900891d0e0008b41167a4864922835923e5082e007800100862d120cec6f50dde08d411c8261033e08ec49f815900024bdc0ce8467010a02741058b44833b0d9c37b86f1022216543a18c09179a0674605474382b224fc3c08731107e1dcc396884b0f161bbc89885bd0cd219cc3e08bdd17ea025c0f39300841700045a08b3d243249141ac912a82231bdc3788bd1186214942ca92df185903ae4b886ef01d6020c336867100fe000c35a86a9022205940b482f50f26082c89e8742841705a40b285bd00fe24fc0008b4318222fec6108b9b139e149416b8c230b8e1ed40f981ce82231bbc07580830cda19c403f80031356044418d820a939f00b44be420b82e6020c37786710b7a24fc10541118d6a1aa4075807f01061bbc338866d135605cc08849ab80060d9c37a87fd126e2606016869312fb184402240eb81d625c24bcc09b089a01f24b8c31b183525b6019804292c71ccc03e493d8f8230c249bc6f7028e0c6c3788c1116ce2f3c610812906b214944b140eb800603ac49e893692b71124919493d88ce1bc42bb858f0636307460f8be3079a305a49bc31b0f8230823c9c6f70dea110418d87928f83149499147938de22d9c6108c1d0a4a2afa075c7fd144603aa3c0c563185a2f6c63580972599158e224807d013602645e8447d813a48720d3c6f70b2a1bc46088bcf184230740cec3590a4a160c55140eb80060d9c37b86f10d6a1aa437a844101d6119c2bb857b0b32136c088c2f5034d03ae18d86f70b2a30445b38bcf1842307421383590b062a5a001c6ef000605340758bbb17822ed4138811126062f24129823508aa2ecc5af823b004e06743a4808f178506762138bc282232ed41388bc1029a020c13b86ef0ce24b5c5e185bd08920444129823917662d7c0cf81ed08f904465e08bc30892020c37786710b7a09dc96b8bb500022cec0a6807f0222023c89e8b5e822309c40fb92ca81d7000c0a680010dde04445a38bff250606742678c4724ee03ac609839b04722fa45448c450b7e07b461f847d811e44d2075c111033a311c0018bff187a00045a380eb074601fc35a86b10d521bbc312847d05ea2e7c2b1816923f21e04016804b0be231142df92268f031bdc3778b6b028e04a4169895a8ea330fc61e86f70dea1bbc5b58441028e109c2e2c12912d9158e5cf86f10dde2ba41698a8088fb311c5ff8001168e0e8c03f86f10d621aa4377816502e62ba44bc82150be231142df8afa833b04440008b470006020c03f86ef0cda067411a8239051a09fe0078044833b042c088800301061bbc33885bd23f6311461f8bff187a00045a3807f033a44f45b5419d88924a0c0a6808f03ee44d2088c0010d6a1ac435486ef022206745a68c0718d211f417a8ba705ae0c6c60d8239151217c463385bf04fe171462f447d833a000c37b816525362f6418d8c1b04a62dbc0a38129260e25720cec0030dde067411c8017046a08ec12986a9022203ac0a680830d62260454485f107790676001847d02d2067403f87fd227a1ad435482f50dee051c18d8bfb16ce2e6c5e782d70252257223ec6b50d52067417a811101d60e8c001814d0dde11f41118253046a08e411d83a30d621aa44c08a890be229d223ec31b17f62e6c16b847c833b000c03f86ef02ca05cc0ce92070ea2003c01682390ac51d4603f80428ac70c6c5b38bcf12fa30820cec0010dee2d4c59e831b1686094c0a3897d166904460758003029a020c35a86a90dde47ec338866d0b7a04446038c6704e2067417a8ba701620b5c13f81a52376074213fc6ef18362fc411a81ed051a))) (q (ReplayFast.packedGroup 6 0x45a2313cbfd17062f9c96481a122a6149a2e3d133172a2e745cb8153012e0d64895823b047a450c5cd424d83ca49848998001168e2d1459c85c704ce05741b39219167a170c1ac91430476093489545c782c6457c0998125231a44cc0008b451672491c59a8b3704ce057401285c700a21c94426872f12b62d3a2e3c001047609048a18b428b8744cc0008b4524322ce459e815d06b2170c59b80ad0b8e05bc5a9845300fa1cb4398884b107e1d6c3a3818501da03bc16585570679171e000913316721bc48af812502fe1d7c3b0883f104a1d1c39980ef00fa131c22384530af62d4a2e1c00116862d1437a9159166a09742e0c241140d158604b895b0b0a45c43964527815a03b2085c10b0ac2498410785268ac3042c07591330de21ad4354856102c6048c00993368ac3042c88980eb22661ad435486f506ca0bbc886926103b6097c293800f01420112293c10b222600045a68b430a4e18945ab44cf8e8630820e2c02b0015042e0759133020a1a8c37886b50d520bd40858163231a457c091813300260e6c0e2928917fe2dac5c28c1323620b1c5f492a705a6133a0e2d13324c2058c8c686f10246071400680a70085133e16089e687371bbc11c42c5858a0cf20e2c0010dee1bc437a8b41169a2ce416b88cb07f21104462410b81d6041400081c525122d1c61e8bff17a605442b081e5042a2fa462282d30342042c111914307360a340458057099e311c93b85bf2269042e5ff810b182644bc3bb88010e6a30fc32a89d48ac300042b08b46838b03ac89986b50d520bd40e280a5099a010a2b0d29f099b00bc37b86f1251d0b661ab822913e9015e3778056858b0fe453b41c5a4c244cc00086f116822d3459e8b3904e2054c16b811116ae11543128b432286094c11d8b3f166a022c013874907f22a12088c0010dde2d3c2b0844900fa1cc441f8773022207440cf81a504722d0a088c0010dde16f433486710d0e11945aa85c1169503ae37a80eb222604445dd8bb7038a2ee41b18bb304b60d5411e8a06838b0444075911326060d4c5df84cd17860f3c5e3411181d6444c00086a30de21ad435486f502220b645a38c3d1826170c61385c704261b9c1b18be904b60b1411e86270a4a310c8ba8c470c4a0712313c9ed144a0c144ff45c785b203ac08885c300022d1c35a86a906c6171c1778001168e028c32d45c38002170c5a342d986360b622e3d0b5240a443a16cc0eb22260b6414181590222000437a8b431822306c2e381e506c6096c1aa88230de22d9c8f6808d147227fc1fd912a8b8f0b64075911302220d8c0008b430d6a1aa42e3800f240a076c85a82ee8b8f0004889910f16850b6618d82d88b87083c053804885b3044405380eb222600045a1820f22c603ac8898b6700022d0c60d81110dee1a8c35a86f517ca0b1416c802f240a00c45c08c15088604ac1608429129d158e0b280848a4f0d4c0008b4b169e170c266c6ef0bb64b0a16cc20f014e01120e2cc472226304c6138001168e1bd437782130d1a31145f4825b0cee08f451a4111822230f407591131826071416c8c470c4a2f4c61383670dea1bbc3478c3f0cf20d7455542d993122f4c0a78c27012e444c1418353187201f439988250ffe304c61f879508ce310c292858305b2157c3138317063a1332088c0eb222625c408880eb038a0d9c889831b0dea1a3c2e38c10834f025c0458b68822303ac0e283670a4e444c14186f50dde1e540408467126e069c088802d0ac619a43498751842601122b1d11306a61e1c0ac804503ca075c19e92ad1506149404d823d238644aa0e2c563187a03ac8898c13038a311c3128001168e02941078bd322c61d423dac27f03b9158e07581c50a4e0c6c10791130dea30743da8c170ac61a2c54487bf8bbe07723dac0a5041e444c1e287b48ac7029410783650545149e88987fc838b158c07586ef08ce0d4c33686870a4e07123dad11518291e4e3c98bdb011e2d823c9c09901162dc23c3c451222d196e13f81da8b870f3c5aa45638ac630f4621852518862f4c57c8c3e8ac703ac889897101d6444c1b28bbd0a4a0c6c3788bcf06ae2a9a293c0eb22261ff40528353041e0d941518687255a0c6c60b83cf18450d4e23287be81d703ac5da800317762ee435a86a906c61ed2126c3fb261106762de92ca81d7000c075819d06a60d8c0b48001049a2d1a1a9cc2717fe0d8c0f78c4325ce00045a38265187e25e4398883f0ee60d4c5cf82d3250607221a9c0a30b8506760758bff0006309c1328c3d17a6053c04b819d188e49dc03e872d10961e2c1ae81ef050a19e461f419d984e2f4c04b814f06ce2ffc132835d03de0d4c6218c3f184e2f4c04b85630e5a212c3c5819d05090d4e37886ef08a614948958aa5047608a411a8c12833b119c37786730cd903ae0018001033a149c0b480eb169a0d8c126c0a3240e0652075c0eb00061bd434786b50d520d8c32d8793049a0bb41aa8aaf0cf2188c604424d84460d8c37a86f70d6a1aa45fe82ed26460b3c536928106a60fe4379885710661e1c53b8441009a09344ae89f68f27000c1b186b50d524acc176831b0f262fea32dc93f02b21bbc61a8c0f18de112404d807d0e6220fc3b992c10cb60d540f7912324e60722293c0030d6a1aa429387c118560bb498382d48f83149c00186b50d52) (q (ReplayFast.packedGroup 6 0x79c124802703921ddc3b7880110961cd4395878b00fa015414083fd88da3f8a1fdc3fb0636393a1fdc1a504ce0b5c18d83f59b2e0904116877f107e1dcc0f7912e84a7056416b92aa80af015c1298ece8737024c1cd822d0efa2134397875d00fa060423790248737024c11d806b084640941a983d107ce40a480d902708c6136401e802323ca403a1a9c979089a160c396884b0eb61f7c0c2827908fd015e02b833d9f120bd618d8ec6858b068c7984057821609c41628cbf1d9a393c04981f100ad0b1618d82c51f7d0b660b4857a858b09c40ac8e7b1a1a07c462442838aee15e424a853a84bb20043db419d83de0672129cf971fea34947418265012607c4105c157038b0b4c97241a786aa3efa0cec1f51a31042e16782d11cd9015e0ae92e4808b03ac35a86a908664984075805722320d3c04186ef069201148a182910cda0e6c007915b029a05c40ba8253047606743a7870b0de2042c105419d8002069c59c410b81d6015c1a780830dde0d240229143052219b4385839b001e0a2437b915b04a6051c0ba81712232000484f83fd0e9e1c240858bb505a62e4a085c10d0505011693080eb00ae0d3c0ba8171029a020c1a4911922b60ce4377810b033a00b412e81c5260619b414b804484bb03ac8ad8057069e05340b8810b01060d2437886b10d521bbc16280eb22b6015c1a7814d02e2042c0ce802d223201120e2c14d01061bbc1fd852518a2302c61084cf04d606948fd867118d631cc2de87c6833b03ac02b834f02ea0534041915b04ee1bbc0e28bb517622f145db930316be09ac8f792d70ce2022c0fb819c838b1bdc075915b028e015c1a7814d02e2042c04183490de21ac435486ef038a0974162c297042a19b4162425d80ae1bdc075915b028e07141a7814d02e2042c04183490de21bbc12e8625227619b414882d90452252a16cd28d16f1097612e8bce838b03ac1a7817502e20ce437b86f507f2469c2928c5118162dcc169812908822562085c00116722d04169810a80af03ac35a86a905e205c41a581c5014a015c8a1839b051209fa141c52507f2302c5fa81e91271015e0e2828300ae498216ac0a500910a0e35486b505e211f40758171014a00b48cd834a80af03ac35486b505e205c48ad86f70de21ac437a814700ae2bf41fa85f90e164c0c3128bfb179e2d9c60b81290b9625dc1fc844112d5015e37b80eb22b6051c0e280a50d521ad4178817106961bd402b8bb1178a2edc5af8441178616542c1842712d208a45bc8a0b0512474a02bc0eb22b64b640e280a50d521ad41788171010a111c02b8bcd17ba2f3c5b0826b0a4a189489d84650f262f6c5ea807d084e0dbc39b83ff049b1ee43ec405781d6071435486b505e205c41a582cb0de21ac41268283052e085402b82c58be21c2c105c20b26350a0e07581c5014a1bdc8ad81470de21bd412e91d316f208a412f894a84bb1bc45fd8b67025224ec0f48be4849b0294042844722b64b641a5852507f2302c6108b7304d604a404592152332006c53d41c581d61aa435a82f102e20d2c8ad80010dee2cec59e8b41038a094c8a18b3f028e2cd414481e90252250a0e2c0eb22b60b2c930800116762cf40a7810a834f000459d8b3d213e2cfc59a80b1004e04a4045805102261c8c088c84b0e99042e0008b41168609ac312811116ad03ae0d3810b18560d8c35a86a901d644cc1778ba725fe0b5461e41a781d6041435a86a922660bbc930810b00021bc40d38163231a457c09181250266004c0e29289168e309c5b58b8501460234012824d2226304c3128241188e01441a989890e4e02140f18c39107e119c2de87c3239e310a126c0eb034e058c8c681c516d6457c0998b85004a0414944810b184e1bc40918013024a2ffc16981ef049a304c9539142849b0994046912f04822dfa0e2c0eb2266042c1b181a702c6463435a86a905de4984126825d0dee1bd416881c484bb1bd4889825d173a2d745cd83550b81093607586b50d5244cc177926102160d8c0d38163231a1bdc37a89dd038b110416241a781d6041435a86a922660bbc930810b06c609340f281a725122f4c6138151038a2ffc889828318262fa4312823d188e26248e341c586ba0414944815124c21bc4169826514d60fec8e3823b0452450c60941a7849a0794075810b0d6a1aa489982ef24c20d8c37a833d07f60fe40e291130506096c2e382d9034e2f2c5e7835505a208f44fa41a782ba0a0c93081a722b20bd216ccbd118220b4416c42f582ba0b4417a41c581d6042c0e2824c85eb025c1ac912b00fa1cc4114883f17021d1c293424d81d6042c12680eb099a0bd403f804487fb1bdc37a844085eb03ac26686f70de2457c09180b52222052a126c6b50d5244cc177836300022d1c5a28b39049a099c1aa82d10b86269c88981ef168107161b391330d6a1aa417a824d03ca498449f833d07f60ff41fc85c702ba195403f862717a22f345e582d7239a4bb43bb88010e6a1c3403e808d261e02b40e2462782ba24fc89981a722b2189c04b835900fa44ac396823b109648243ad812502fd069e0d387810cb60d648f6912a8cb72da45f38c11048a009c3a44655927e171c3788123015602d432a8bcd17962dec16b81a10056072400592910eed19563788123016a457c092815d127e44cc313809706b2) (ReplayFast.packedGroup 6 0x49417b87c1007a39b485a8cf8909b081c67c483f807a45243e043fb944633e4103805702ce3cc46038c0507ea01f470c43f584c608f401582f383460b0411681c10ed61dfa02bc3fb05e61c9402b83f51f8e370477f83591d96069e0948f3d04ca079c04680270492478202bc72503de03ac02b872507ea3b2c1798dc105d60b2c41f81a6909744dc390803c834f3f1c6e08d0d034e0b2c00e808d04ca056401e87b38e320d0e3d98342907f3cf40468265004e068412481c90ee24614911878b00a209f4092835121690fd6392826505e603ac02b82cb034a0fd40d28265107e1dfc92581ef0391211692592b4907f08b418d82411ba50bce17983fb87f63fd2179ca230e4a03ac02b82f31a1a0b2c0f88265107e196e32d81c8907f024c89b8721107b2fac79e465b83423cf203ec03300f90ff604981f11832195401e8e1f003601f2179c72504ca288c0758057059606941798d2503e24ad43b88b0307f90bce17981f1063632fa179c1a504ca0b2c95a8771160608b418d865a85d70bac35782f28dc31b8418847259d8e1c947cb435381360d4a41dc45b25e920de04b916c9067056c8ae435b84c60d6a414c02f0085209e0a891aa89df13bc27845dd86f61772412c2672601208622991ce903f17ec86648198aa2434240bc15101dd20461358b24901f0f9c86147cd908a1f32404c845101d1f6e42987da8f4b20fc3d2476b907e1daa39ec83f0e790cfe425833e8dff212c37f47d1909620823ddc84b0fa11ec63dd87b08f3f1eec3cf47898f761e223acc7bb0eb1201e40488068ff320243fc47f190121fc23f6c8090fd91f7640487dc8f9f20243e7475790121d5a1b8c83306e12006419881e8fff20cc408470d90ba1c323fec85d10311f8e42e88168f731ee441447df8f721f8a3ecc801104d1ea640087a88edb20043b647a7904a1e9a3b0c8250ec11c0e42687028ed321343b446f390b61bca3e3c8590de51f0e42b86f28d3f20f434f47bd90761a7a386c8370d3d0dc63de837080171c3400547038e06002a37fc6ff00151cd604887348e13053c38447c18162463a3dbc09d22c51e562a790f08dd31b5437447938d7e42c231dc6ef0c7512fe36084be8a6f1bc429b463f8dde18fa29cc6f10a7114ee378853a8a6b1bc429a44c58d821312260c6c1098112f636084bc89871b04261463d8dde18f2320c6ef0c8118e63778638858f1b0c16342c98d860b22373c6bf0dcd1bae35f86ea8a7b1bc429e404587e601123c3c37b21711e0601890aa8efb00045a9477b80022d423bbc001169d1dce0008b4c8edf00045a5474f80022d223a6c00116891d1e0008b428e6f00045a0472f80022cfa396c00116791c760008b368867000459a439b80022cea17ac001168d0a060008b5480fb04ec2e1405780ae0a047cb8ff51f8e09940d284331e16025c03e8dd3048207bc1ae835a80fb3fd42198f0b1d9e053c7e38a231a4a0bd403e8e2886b7431c116407d816600cc0f881a504ca03ec07f807f02e640a41ad823b223e049404b839b0e321c74425883f0e5a1d7c03e818108ae160439b435b834a0994116877d109a1cbc4bc902485eb07c404b814f034a099405781270e12007c91e835b0e32212c37f874d0ede002c089917f225e168c245831d05e91d0e2a881448e6f409c26f901a88673f1c0d28ecf1fea09941d28e290866374c0468241004a04ac94b4433874a38a44118d251fea024c7e381a504ca48f438c884b0ef60ff6116823d1eb10bd636790988503015c14082f507f6099c1fe87371d8e32fc6cb8ecb1d7207c412081a5045a10cc267473782b21c9418d8d0d1b823bfc04981f1003a0d640948735a56200f2399cde909be378a392c31b1f110ff63998ecb1b820e9470f812b1f1234340f8809302b2007c133923d0e321c6c38e884b109a20fc39687250f1e01f402983fd034e0a12399c3a504ce0c6c6fe8ec7197e365c0d28241045a1cc63bf883f0e3a1952311cc9b025632321d2c16522ad0bd61fd828100ae0bd47658f891a1a05643118eff06b21c241d28e1e8e1716ac00c43a5816603ec07f81731fce0d64049870b030a16041d28fe48e17099c3b088250e6625e47f147098126049c958923c8e0f04fc351c6450df9188e0b28c191f1203ec00685c3034e059407d80b31c3e04fc05f810103e2024c60c83a51fca12fc91e871f059e209446188c70f4e0644188850911990e9626f8fdd07a23f8a17ac3a505ea0c6c3118eb8874b0a0402b83a505e91956049923c874b06940b2826701f6040400a80ab01660c6c65f8dfd012607c400f8655074a08b432dc23d1d7d19560b08ee109ce136c76c83d51dbd0e960d2877f0efa20fc42687070ee61cbc005917f00fa0e942de8447077a3b62313c83f0e3a00f22e1c09f00d2019c849819685030a041fd433d82ca03ea140c057067a170c1408eff0c470d641b086228b8f193412d45c384ce06941408a230636365c75c8241045a1df4426878d03de133a2e0c5c10252049c6bb45c19b4604ac70344cf84ce133a293c0270381133e04b835904f91336120823d1b6111f62c18fb0886747743be428182ca03ec00690aa80af015c1408f971fea3f1c7418ecf0162055c13282d303de4baa140c28107f73b3418d8fbe8503099c511833d07f63b2c73d8dc102b20b5c79e808d0342)))) (q (q (ReplayFast.packedGroup 6 0x23c7d745c38c921bf21fec0a522790d4e323825e80af19d48bf865d0f721de2005c00b1d9a3efc7c680570b8634640ce893b1cfe0d4c7828091029e05c4135900512f2389405980fb01fa0b2c1fe924c86a73efc49d8e7f06a602548024353834a09ac1a98dcb003a00f438c9243045a09147a6435382e20694135809f104616f441b900721660d4c80485cb1ffd20de04f815b12d245cc19f8b030e3208b401e823b003e2884712482384d620448bf823b226e2884390918b1c49170e00585c31e0a3efc4118087011644f46e548239f1a3b34782826b1446372c094884d1e991ef6911875c8b87002c2e188231b96023c8024717848a0bca2e1c00b1f7e3e3476680a304d6208c6e58043005e38947a6812b10990ff6225844d1ffe139c803433d80560b1616080ca834f0cf4006804280170b140058ecb07fa3bfc0d385c31a191c2600e81290e69170e13281ef012e053c1ae820b1cf61c2470f8fe301660f9c7f292bd1fce11348b241a79dfe0d7476581a70b851c0e38b831e8b87288c6e043fd80160ff4043808d0126370489e8d0c87fb015c0b382c500163b2c41b83fd0b86370232dc4670cdd170e0f78d0d003a00f438c918504ca082c73d865b1a1a007401e871b0e760b2c07d83a50156387c095870287fb002c1628ecb106e0ff402b42df85ce0b7c35e437186e21ef21fec16703de34340678c1b18320ff403e85c30e36387c092873b015e007c381c0cb05823cf21a9c46306a5033e00d8033006a00f470f8f3d1faa1c6c05781a105821cec381838b019d20de0058ecb10463704855801b005e387c79e80af02560924398c2c100a2032c39e87268cab0b4c3e0846da2a2073a1adc6430c7d002e16281a504ca11b4120822d0efe492c91f808d009a002c0f7835b256a0d441ae82cb05a63ae472783a51bfa19540128cbf1302049485a446d858a002c0f7846d012e0d741fd8ebe88e31dfc169884488db002c6cb8eb9058a07bc4118cbf0e623afa1a9c4e70781002e162800b06a607bc0d2809706ba252a1a9c00b058a015c51189ed03e2053c04b81a508da00cc4ff835d06b608ec238807f010220dc1f3893906a600f401183d110ba02cc51c80fd257a137c8314a39a09241e4830837312f921767468e9910ba3a9241bc35d03e206941328ea3016603ec4ee82cb024a20da238c35d006607c404b826500ce04948b0817f0e6a111c3af87630046492c387917f050a0e9c2de8471208e15d482f4a0ba48206024ffc1f1127524e604b8265127111b60f8873106ba1c247084353834a025c1ad826506a6160c236818493db025c0f7835d07f6338a4eec0b301f6037c16582b912b7256c95a49d58f4e1dd24e7d1c913570b4c3e0484d848a21324d3c2a9063d26262a684be9303090494b42c59d8e0b147c4497d89ce0eea4bcc01f012209ac49b897792ee00f242dc23b10b524e638c871f0e420cfc4ae87610e1e0d4449c497786a2257438c497186e613641dd44cd802e0e72236c08704c61d6c266846d067d25ae35f86fc92d3111c0424853867e45ba383c55d0ab203bc9628112899b01fc13187630eb61c3c929895c80170b140f782c5034a098c0058093099a1c1c4298da28e0f133400582c500ae059c04981a504c61c1c3998719230a490c0e4822d059609041d2894e8e6700f400e894f1bce02cc1f383d10e6603f2383c16704c6195438c870712bb06948c2885790ae072232ac0930caa00f400e8d7690a7090400e8852927f12e41cf4707812606941a8894a899b133400587311de5133600582c500ae1cc404f8167000200ec0d28263042e2fbc447807d127e1334708823b0caa1c648c281c9059603ec00685c30e0e01aa398c09304c608f442c44cd812606941318859045a1cc470843f5908a1dfa005c2c5001602344ae8da3011a069413184cd1b6208b43bf924b03920b2c4a783f5074a35da4aec00b013647d46a4494392763a8a49fc93b1cca0fd46f9472b810e010a13cc64704b5002e16281a504c6015c49f800b1b460904116877f0f06492c39581c9059609e449d8e590c4705c48ab42799b4617044a18e06801706941318279191a0904408822d0b7a1dfc3c191c924961cac0e482cb0c460e946558157016203bc94584c7075e111c69e83c306d60dcc00580291a61188e64686231286326a13cd1c504f1256e3ba87a70615253e49d8d8c84f3028c0d2894b06a209e40b385278336152c0a44279834a1334380894b06a242d40d2894b04c609e4116877f0ed6492c0e4893b05ee39942938d8c92970fec1ad82411b61250e0128050927f0b1402b893f0066250c9068cd0928706940b3809f144204ec11d835b06a2065249fc93f12851c0613187010459250e70383f51de524fe4118c9b07ea338a49dc2d30fe34ad48a887c0858b24ec162469f8fe21a7a49ed19d0f8124ee0fd8f30858b0b1477c809706ba0fec7984939830a11cc1424937829e049c00f873490bb12e41b9839e90b71e0c116485983460084429c22d25e200f2426c02703464a5a3a1c23b24ca1d0c03543fb847a068c1ad42c584c60fec6dd8241011a214c42681e523a23864095802500a21c8c92182c50459214e6dd88531e61215e165834c8c4f0144313872690a702341208263004e068c116835b0efe1e0c1a8923f23921dac39581c100a2) (q (ReplayFast.packedGroup 6 0xa7a02bc0a502e209ac10a8ee321663b9476e85bf00ad1576052817113fe0d7c75c80a502e209ac0d28ebf010a2a94223812522e62a145818d97048a08b2162c2c508e307a475f42c5858a05340a891211d710b16052826b058a11c475c82d3256a1dd489b90bf0ec24a2c07981810aba3b840ba8aa488e311c4052816713fd11c61a8835f1d7205fc16988450ebd0b160528125058a365c4ee816708e127764ee80a513ff25a442b49dd824a0b146cb80a506be11c675c812d05a62a0c6fe42c584d60694932823b08e208b2012c02500fe020405280a1014e32346688d490252053c1628cab13ba0d2c0528d49014e3344040826b06a20a6c0bf875b03ee0cfc6a7844f0896354469e85d90cdd27760a7826b13ba0d444ae88570eb6112c22681811a7a35342be84e70af127760a7817f0ebe492c4e7d20125690b161a5814f139d009601282c5106707a4671447d9606113c8b942c5804a20cc668814f08fa32ac0b882c5191a04a455242c5829e09ac0d28aa5010a29c41624833804a0d7c23e8cab0f7305c41a547678f7219cc32e45c186be05c4992447d84d606940ab89ab127607dc3a290bf03ca353c5818963045a08ec14f86871aa2113c6a4402584d611f48ad88330b8221343b381e523a600940a78ef2804b09ac42681e504d63bcc70881f7015e00947bc89ff00a208ec14f829d0d0e0d447bd8f7502fe113c8b347679de6053c0b88aa51de517060b8804d04d6069409281290b8200bc05991d303ca277406f8ef306a20ae4013824512ba1d9c0e04833a2b609ac5488a39109a2a8c0ba8e65016209ac7798f77135620cc383919d22dd2a8e8ad826b1472213454b81e51545273e1a889cf02fd2a8e548826b034a0214223833f22e61d6c581822d04762aac14e91a31cb12a5e49d8e649473013409485c11cb200bc51c4675935637ca23ed15b152e19d4551915b0cea368c0a7817108fa2a9233ac17104d6069404284470cea079455d814f150a4a2c4b181250f061d840bf8b77045919d60b88085088e09ac553814f02b63c8485984631e4a3c7c78d85cb102245fc11d87790f7219743398675053e08547914aa782e20214223802d04d6069454291ff2516492c3c192b5045a0b2c11d806b0aa2455c0a24a97952e253c551c1e91b612a5e5488a97154e2a8c55d826b155605d455f883301621c1c0c089cf939e1d7a55fc1e91eed2aee0f48ef2955709ac0428447139e47fa553c26b034a0b1411d822d0efe47244d58aa383d2399254bca9104d62a8c49d8e59154a2a5c8ff896324961d8495a919702fd2a5e0ba8a96954b09ac042844710ae0d448b44aa3952209ac0d28125058a2a1411d8175045a2c0c8b9893b152f3a9c22689429523053c0ab8e589517059c1a3485784d606948ff924b10ad2a260b3835f04d606941a382cb0fe21f040f28745053a2c0c11d822c950b49940428a718476111c92d43f580160fd40528823197d0fd61128a711d9e0fd465f4a83805e3afc13581a5048a08b43bf924b14f64ad21fac26b07ea049489e8d97109a3afa1fac26b034a2a0c6cb8ebf048a0fd2541c26b034a499475f823b07eb07a411682cf07e929c61128a71150a2a0c094831b1e152a1653f8a8384d6213418d8f5895031a1c14f4a7f824a04ac53ac82314e70c6c714802f23a2079449d8e8302ca42d41a889dc94e3208c89e873094d707943db4a3994f624ea4f6c0af0e7a0cf47ac485d859e4ad2411c31b1a491cc618d8dd28e4b0a243db447d905217021c5c159029e3c2a162c12524ca019c6688033024e326a112c00b1d8e3e243988cf9058a36ec39289ed10ba3be41c5882304de3ed411280811f5e0fa41ee83d11f663e847d483730bb20ef2112c26f1f6a022400e847d0e36488c11280508717053c4f6801d06a20e2c39a482380163e2439882c51b76208c392447d807a0794151868708f9208e7638cf913da022441149ed824a04a477c89bf814e27b2411c84d1e6111f67d983e91f5d0b163988cf9058a0e2e1008f30858b002c050873119f23b1c7c482c51df20e2c18d8f9708fa0084798447d8122053c39a803d06a21c6438f923f233a04443b0818108fa39b405888170f82044c2ab82cb1f6205d41a3447d82e2021422391ff04de3ed4859847d1f5d1d062a686fc871702440508125024e38647988033034600840338069007a08ec38c8859233a09b47cb810d02121bfc1c5834b02e239b48ca87c08717095c6038c0505121bf42a68543086e26fc1c58fa0858b002c050873119f23e247638a3906363e5c1af8f3100421d0401e871b0e76208c09d8e19015e0b1251cc00b01423e24763812506363e5c4f6c35f1047059c0ca4741812a3eba398c00b1f1202943a089ed1b763b1c3988ef9029e04a44118f3093ff1c9c394873d0ec2032c181817e9047022c0f28027048a080c42680511f6609bc3948fb50ec21a1c971817e8e6336ec0f28f8923a23864057812b1e62208c39849ed8e82079400580a522c51d067c4885d13da002c77c8dbb01163b1c09480a51e6221343a088291c3127b61fe800a8e8700ac3a182f28e83068c057802b05820cf43a0876d044a07024c0c175216525e607080e9016e2b1a4a5c66f0cda169431f4939814a010a42ec00b22b61c9238bc0250e2d20de33280848e63009412287309047) (ReplayFast.packedGroup 6 0xc6c7148dd30e2e3d62057c1a5005a0c6c61d8e2913da1dfc116823b24ca01ac09f8f5905920b0435188ba80af015c05780cf024e2aea067c1e91c2102be02b8a7f0e6207943db883280af015c18d80ce80af208c0928a7f00ae02bc85a87310e4a4992057ca97015e253c015926504760bca067ce29024e3c2a057cd2519560b5c3f8405794e6326a000c0010016089402b80af0546387c76581f5019e370400e803d0e3246744d58e7b0166039c38f876122b63bfc0a781811fc60f9c2c18fe5257a3f9a067c0e70546387c76580a1019e04ec77f883d029e1c6438f923f233a1d844d581811cf605c418e844723fe09cc7f590b31fc6160c7f340e79d9604940678dc1025226fc77f40cf8546387c0fa8ecb1836306405080cf00ce01a479e823b04ae06840108beb0e321c6c8ce87691356070473d82b901661d0407342a39d9607d400f803d0e361cec16281f5003e00f438d8769024a04ac6e080a1019e019c79e823b034246a2057c057000208947e3827103ea0b3c79e81a117d6451c0e440578002089400582cd1a1a029476580571b8202bc1a0829d0546192c12f43419d96370405780a506a20d7c77f814f025205fc3af873d23a6387c162c0251e7902be05282151e7a3fa41628027034202bc09580250e721cfc37f872906d6014c2d884231faa00c41ce433d88ca0ef218bc2ad158d0b360008225059a07a479e42cd80023f1c0058d0d1d96089479e82cf02b209c405281a103921dd489b90bf2516094c2238e7b059a0d5c2b18efe859b0b3c13881a103921dd43d380a506160b04162c8291c3d09461678271034207243ba87a706160b048e98e1e80af0ff46864025815e0cf2000c2250016009402b800104a2365c0fa801d067209ac0d2803d0e32461492192b5045a0ca415587aa84a307d40008251059a0534050826b230a257495a917f06be0b4c75c8e4f02aa0c74770846708c63b942e58ed884a30284166826b230a0cfc95a844705a60c74727400183ea00040a7814d04a20b146d1801d06810b161288001029a09ac1af895d0e3200f400e801f0e6635da128c00102b602841288a97063a3ddc2318f7507a23daa128c14d062e2faa000c1f50001032e2278dec800300041358251019601fc1628341003a007c6f38d7707ce02cc6f492bd0e6637ac38c844d067d0d0601e83178e3246144e742c584d6253c1a0801d12ee1c22065c26b01961c6419f8447063a09ac06587190e3e1d8438d9223067e253c1a0801d02520604029846b12850946000826b014e0d7c0b3895d10ae1c64223803d003a0c744a740cb97d600f400e8db0800309440fa80a104d60b1438c833f088e0c740d29243045a08ec38f8761230a467400092b505960d0418b80cb0ce90c5e0508447063a00cc033812502fe0d44150834702ea0c5a1a0c20b1cb10c760b88084862f00cc88f814100d6049432486fd17ae2e94631818101621c1a162c1f517d6028401e801b04d6069454b8ef302e202145528447024a4a2c42d806684a309ac1af8167058a1c644ae81eb04a10b160b3835f01422fac4ff8251814209ac0d281e503f20a741518f7904761a1c1168f7508fa3dea02bc02500ae002c11282511d9e07d46cb801d007a1c648c2885c84a33b3c12881f5058a0b3638c8beb1d7d0b168c283412569094676782511d7207d4050826b034a0d5c16792b50ee21dd489b8b030ec21c84116817f007a08ec092801b00cd0946767826b034a07d416792b50ee244dc5818721045a00f411d801f144237f202bc025044a09ac00580570142029c1c5831b1ba63c2c812801d03ea24ec06583e7007a3a0c71490270e3202cc95e833f089a40a202bc025044a07d402b40cd82e603ea02bc025044a09ac0d2800b00ae05640668dd3003a00f438c9243045a09147ac40cd82b20e2c13581a504ee01341628a211c5202bc00f803d0e321c6c8c292430dfe1cec95a917f045a168c367831d062e041c06684870e1a1e1419e8250822304fc37e4057844a00941fa826b034a015c18d831d1ba6007401e87190e361c7c8c2833f24461cec3b092b522fe0b2c36781111c520e94785812900a606042359024822304441b8405780160894012831b07ea09ac16282cd1e16032c714803300ce04941d380571eb22fac38c871f230a0cfc3b092b503020b2c17f829d0066019c0a080b30076087407d8173054240a429c86150ab2244a1d3c26b02fe1cd43af875b0046492c19f900f22fe111c1d385bd0aea406a065c0af126e007c093803d0e321c6c8c2873b256a0bdc06543898c8a18fa166c26b02ca2884714801f007a1c644b4833e80af0d4416680570636374c3848f0a80af0d44135831b1e1624dc71482c500ad0b3613581a508e20c6c6e9801d007a1c6438d8111230a0cfc911873b256a45fc16586cf059a0e947148371815e04ac37f811300a603342d183ab09160e241b8447182ca09ac238831b0aba3d64510823b10b11576164831b1c52460c7ac447185122884042844723fe48fc01e831b003e38a21fac3f506363a0a1fac26b04150b1611d88591eb1015e61d80010066019c035812502821cd437e80230872403a012c22500160fd40128cbf08e20b14727855d0f7201e40b880a504d60d7c75c81551dc2015c04290b308c63b9476c85cb102245fc11d87790ece))) (q (ReplayFast.packedGroup 6 0x2eae0de85ba975316742694ba78b3a16ca5d2c5430e612e8e36a86e697431b5c3734b9f8a8a1bf238bc0e105911a7e5b0871689a71b3434f84d2973b08540244b9b8c6a18dc2f74b9986aa07bc1424b9784ca44d25cac4df01f92e4e2a2814a9723068413981ca9717039406f8b898a9e12f25c3c031008d2e1604086708a5f14bc0914b83a206076a07ac157016203d25c0c15f25152dfe24b8b7b87061af25bcc0b7001e0abc06f4b778a8610241d34b758d8642a25b9c14724e211aa400c4610c620e0c20d47f790021fda5b8c48d16df1b7435e4b6d87222dae2cf85b296d3152c2ca4b67892a14d45b2c7bd09ed2d8e1c7860b0b652d86283860916bf0e443b34b5d8d3212842dc4b578df62d560a38145006601aa5a9c41108852d463ee8812969f1b742764b4d856203541634b4b8ca616843144b49806a01ba5a3c2770cfd2d161688f2c96873a241678e749683398c1698f2e967f06dc2dd4b3d88ee19f259dcb3b1b1e10946c54b3b884e10a47474709829e1c2259cc6d30dcd2cde74382d31f352cd630981e2965f0a7c1b44b2988ea161a592c19706c92c1e289877e96070e4c2d94b018fda129257ec55108812bee1ce84c295f31ffc3ce4af78a8e143c3994ae99c0204a46b44ac9848a08f46e44abf9b5609047a34abb8b3e16d2555c485094d2a9e11483f91f8e39ec16b8f888c5b167c11483f90c591fbe3cf87ee8ba3174435e4aa58f861ffc2d94aa386521c0a385c70b10a92a5e3c284a4952306a40ee49b1871e26c2381c2290e0506be0d781b10d790ec6228836f0762495c2024a8b8b1e15e2544c41b08422a162a187f49507114c19f4a7f9d8e10a47624a7b82da046a53ac167010929ce0538a7182d20212535c465078115762a5850f091a157251cc427084a35ca4ffc6410c8a10624f6c09f1af1032e0658df108aa379a128c62504a127761f383dd1d21032e22480ca939f17ac0f147238ea61ca4029452788aa1894137808f084e014c39187bb0806043c29349bfa19e428c4bbc6450c7525b605680b11ac925a62d386db0d792576040866c929f098c0d1823d0459250e04087b4927f19e4142493782d602ec081485d89b2216e23183c08f7b11743de434782da0d1a42cc20f053d215e12b80a100d521161b2813d0df920f61688e70906716742da48238a8e1bf2408c54709791fd624a853681d302d408d40e381d2003407147f1891e12f23f3c6430df91ef61bd83bc8f73202440e43a1806e0e721ccc39900220e823d5c7c30e2a1a023c2c7ed0f8d1dfe36a90ec8edb150424784be8ecf1f9c40685b30d3212923acc48f09851d0e37786fc8e7f1b7427b473d8dba0bba39dc2970d191ce624684c08e67123425f47318d861bf2395c19106c91c962a184110a691c5e40185868e1b1fd4385c7e9094d156636185588e0f0a5c1b447018eb21bca37fc0d909851b3e24785348ceb1a8437e45e781b60b1a2f0c62f0df9170e14883688b830a4434745a381b60b221d5c28906c5042e1d5810b05a63e5a2aec0db097d156632386fc8a4f115419f448b813e0212243d0dd010905fe2a1853a80a305fc3de805088fb121c0ab847c890f121c726815f1da1121e0ae815902c2394223ec15b02b23a1a238c5a50c7111ae2a5814a87fb0ff480183e11ff10ff61e583d51ff90fd601680688757042c74143a78ade125429a438b82d602ec08d43718c9a110a1a0c0810cde169433643198b860a7a179c0510f7a0602166c0c102350b1605283188547125429f85650a690a7605a81630266046a129c11b023e030c29a4251847a068c3804225806e24fa073c5ad0e15033e2f085e70d7902be0538a21027600cc12b806912f2015e2a691008057153c37e402586fe0df435e400b814a20a2001c5490875000600080030016343404a8fe28017000c000800b1dfe02647f1400b8002000c0058dc1011e3f8a005d1c5001608940008087000629ac76580731c3e015c1af8f3d034200ac16080af024a009439c918503920b2c54540af834242d49328e7b047602bc4d540579f8e0b3c70f8057019e049479e81a1004a07248c28738819f42d49328e7b1e7a08ec12981a100560b04057c1c10eda1d2a02bce1f005a306c60c8057027e1bf412b8f3d059201ac16086451175015e1a892651e7a0a2412840038002000c04a8edd0002000c0058057012a02448ad8f1e80af0004001809506364092001c001000632fc8fa8d97011e3b72001c001044a002c0018057015e0a74017872a815f015c0578833010e24ec65580e702e20d7c09d819480af015c067829d991a022c8ad8cd0819f033c14e808b0132379a14ecda3011e3c7a067c08706be059c06785272169033e1af81a500e6021c06781e5053a08ec116877f23920a8c0478a891d450a8e4d58d8c819f01cc043894f151237cc38b8e6480af01cc04380571936033c073ccd101323522067c35f02ce338c0f4895d12761ce465585c10049015e043802d14f6021c039915b00ae02640168073010e38ec3a18f7480af00b470387431de5000e0008003019e0c6c02b40038006089400080e70636374c047902481cf031c09d8a74819f00040018823015f021c4b640038002000c18d8f0b0132409202bcdd301163c2a001c22500160004043807300ae208c00180af019e0c6c0f48f58819f) (q (ReplayFast.packedGroup 6 0x90c315481d903a18aa752c45507fd21460de88509c533a9458e4c77820a051234fc5070d3d266e3e7881290a3266c4f944fb89f631da3dcc5511c51091e23c8850847f167c33f823f048e1ee43154b35842e2cd4110462b8b3e18aa78fd0bb16d53c6e0db887c8d3f11ec34f4f058146052a628c47b0c122d846284eff8c0220ca77cc02507853bce1c98bd31dcb317c2dd4ee389e213cc23185769dc305140a3803301c93b7e04085789dbb0c044614ed9817e03fa765cecb0b0d3b4622f841c9d9f125c35e4ecd8a0223da765c80710693afe389882d1822214275ccaed1d4f00d40a4482b8fc620aa752c65316253a6622f841a9d230e3486c4aed828a052404f806a95af246c2838902959f117c2bc4503959e141c2814acf959e142c5764acf959e141456b4aed89fa2bb2743c6cb0d8e2a3273fc0fd05d539ee36590fc94af295c2ab8a529ce3028414f4a698a0a241a2bfc57f205e1614788457f8b0215fc78646c98d961b245344c6ba19e107463584f69ccb17d42f88e5988ca0eea3c9c6130f2539460de83332179393e1ba841e951f1b2c5474e3ba09e41a41e58d549c5319244b54e25837a06e44ca4e1f8f361a6e34d82c29c331b6c2d486bc9c2300cc703c0a100cd37f636c851e9be704dc2614df1860a0bec4614deda12a1b8a1e9c3e507be0f4c81e43a18a82123c1d04deb8db21af21d0c4bd0eda0dd41d04c178022305a6f4c387018e130a2e0c64b0b81379e0de8a1c9bc70a341304dd38906372e1c88dc996da2c0658088129b83141c1c884a49b770e4c3b342bd857a42626d8c06504bd1a761c8869c9b57027c0334da385fe27ea6cbc4d11af9363e3b98d6a997f32fc409499b8372266a6a8c29706c52d3e24a8b4e9a9b0a5c3474d3da1be0da268cc6d70fb9343614c808499a3182c5b64ccd8d5e1b9a5bdc38116f51f7630a86e68ed71dac0e0442d809e1f1c3ee842c955b167c5b1469d85861a742554a61955a0c145304cbf8fda12b264dc305153532561c987858f0a12b2649c4830e1531de1c990d698eb0dec22e841a98e7167c5194c6f8da617e262dc08118b52ea61548489175131b636486cb14f9305e00c80df182d1bfe2a683970dfd207640e880916d531ae04180fa96e706445b94c6985120982633c497003131961c38bae98c7005400880e498c31a543714955864e255262fc7ed102531762308c5b8472005c2104c5988c219b25bfcb7f0841315e2ce85fd1549315623d885098a320b433e4c4f8da617ba625c6e70dda1b5428c4c49819221e2407c4990d791e363c6880e988f126407b873e988b0e443b38840988711843474c3f860e223a56ec65315b917361d485cc987b0e4486c4c3b877617e261cc0c90e1530de27e89068f731ee42da4c3590821b8a619c2fb060e21fa618c47b0f5530be0dc90bc985b0a441b14c2b801e08e2614c07f0472004c08d45039206140c47b4c27915a0bfc5204955865625525ccc509117d282e0488a0a96e7152c5b942f381160bca105c1f504152b261338b9880fb1bd403e41c583ea071255fcac9157d24fe04d893e978b025c8c4412f865604ba5dfc02717892ede1eb8bb6977b2ef45df4b538a862d4a5b8c6c116e12a2e0b48a8a984b057491c4825812e2092611c45125f52fa62248be897c305bc5f04baf8aa22eba610c16501f921660528858809702940254c1f8de2048400a86ef023e020c210816d01d514be0b7852e97b717545ed4c1d9fbe3f5c1e58d0e983718441de4c19883a106c2478c1786ea130a4b8c46312e1305623c8586849f06f41274c1383222da2608c68102f209dc1b44c0f8c262ce24ffc38f0b65212e1698c08815b1ae42fa407193fe18ea00fc2d303ea02b400f8c0f01da01dc038884b039d303e00f81f50e9642fc89b871f039e01cc01e4c0d8d760bc2605c23d099d30260d081e90391301e2338c0582ea15da4afc3250656257a4b0c32506562582601c547097d300636686c916552ee647883931201207e1e88bce8f1b1e3440f480f8f1a355c4078d5c8f1b1e345dc4bff8dba139c1784627803a189a297c0c30a5d2ff68a880f297f7068413881c887eb02741fa4bf9891e14da5fac16f01d12fc62d4801897df235446082fb12612fa61b6842507fd014603b807302520914013805097cf176419e46278112189a299c53302452f96051804897c708442ed81e097c3117c298857697bf19142d5840f0c7124d649a81b70372251249ac933037a24d25eec54b17752f6e35586a50d621adc1088bd9a20607725cec0a517392f5e2a684c297ab0f146aa4bd3890a12923b9c1a10ee52146428858a97a3057c98a4bcf979e0f741f1906a979f40f41f49042979b153c3994bcb8a42147c2a6848d09852f266668cd3078a333a5e3c3c519592ede1e78bb69417282c01e4bc5849201525e1c75b0ff6157a388c71108fd2f0611490868bef17dc1f64bbf977e40fc1f59042977f0f841f1906e977b0f2c1eb83d520ad1e361ea83d107ae41f23b4c7690f192eee32586fc8ee7079c5cb4045808a1dca214cd490852323a5dccbb907ce0fa48374bb9a0ce0fac8354bb7879234ca5dac6c3213917de3e788488be717dc35585f29767054475a4bb1882218e25d7c64d00ca11125d6cbad192a31e40948c92975b2eb463f812b19692eb6096812718f9) (ReplayFast.packedGroup 6 0x45142d951d383c6085a8e8c59d1549473e57185fd15b53fa67f4891ca253026c8944323855208a419151cd8a9a450289cc16317d92d2e32991391695470e1458260a3830164130402b8d8200aa8ddc5f917060b7435e51b989b21e1a5b8c6c105da0bc40b8904716e203f28dbc17f17ea14d2125c329049546c63b38c34a35f33941ea8f6c899b003c26651ad806601ba7fbcff700313e4624a90948b9b180c2e64f8184de09ac1318f909ee7055c0a78c9e8ed31da47b9844f1ed91da622584591f01070604982630346008411e81fd04fa1da40e041838b06060a8d5c6fb028d027636086f1221900b6016809ca35342641ba80ea99a333442858deca34f2bdc2a3850f234700dc25e519f88ce19b28cdc29903ba31762d28c5ca333153c26151978cc611c26c9c12d024e364a8cac271039d38160eb82189b3f18543764d959b2a04ac0938d9e9b2b36540968eb69bf337e46b54e039bf604a47024df99bf204a470149e7837206dc4f351938c1a18244f151878042461a8c8c6c11045463e00980dea31b151c2cc518b8bb6077208ec523023946260d78230a30f07f401e439b983e0e6a8bfc11b22e700348b9517b82de046a8bac2e306c144a61349129127d45ce00a839ca2e3054495080eca257098c11e912a9f3b098c1424e5b859e396a7c3cf870c4a3e727cac2d31f2945be3238fdca2db06a40ed474781761d1a8b5c2c1025a218a8b4c02f01c9459622e837b0785458e472891d02fa21e24c2c9850cdd3a661ba8e988b0f116c2278586a2c3288c10b515f8c96096a8aec41102fd456605980fea2ab05c4080515384ee1a02666cccd158d45462d383b70be9181e303914fa1fa1a54519514d81b643da8a3c6bb0d5e13c28a0c6ef0c8a25aa4eac2cf17f60c364ea830ca27b059c89dc0a3032d44e6212867ca267075c17551318b4a17c2897cc430cca18e2893c34506c117de2fb86e2a247105c29a5121a10a086288ec09b089a44aa5d2c6f1174941de229844d08b641da88dc163023506c611a8231036218e288bc6350cd92fe62a08bf88e8319243a0511185520c9c1904f9585a23e52887c3cb20a144362a086fc9ce70b441678e72a217032425651098d721aac178468d8c960a44346510780d209826dac5eb03b901f637c807c927f09a449f45138daa144a62ec6431b690dc60328370977f18d462e408d811a2efa5a9c64516a510ce29f84328233151408c47f18a821fc241dc0b3184110fe13a883a887b10fc37d843c97f70b3c5fd5101851a0882878c28f0109435601b90d501c1144e28986eaa1cb0ac416350d986561c4a86bc0830cd941e631d90970bf12ef65de8d3520f23572868c0f709e6421c2784ff7953a203a04ec09d00d53c3e0c887069e0f3c1c7fb835d1e1d269e11489a6874f15141d350cd8d721aac17750cb8bd21af2864c19108d50e9e7df853b074e05bc04250c78db617d2861c18d06d13f06247849302453e0e0b181229ea300dc0724ab1856a048a549ca9315613d060b381429d9f125c1c24c018dba3b3a363cc010d8d37367c18d5d03d63eea6e2cedd1101092e114824a886715943fa40758e9a01d42194db58cc618ea578caf11f8237341228f5095e32bc411e82491b892bc66da82411e81046608c8af096df12545b7474782d603f203ad14300ea09043a350b982d602ec07d50b582da048a859c375003142c684f88c0a15b0ca419389f2a1570a44130509f860e225284dc2910472096a84cd24f01d542561c08418a1271aec163508f85e20bb4844c17101f93c9603f8f24959f2b3c29d508788c60ef208ac115028a05940625025a04a28fa549c33b1525400618488949ff70bfc4d64d1b9a363fec1e59000a0f30f246a05063823200625cfc6f1173d418608b8536a0bf1b6c54e86bca0930dcc8044a698a1a29a2823c2f1205302fc35e502584522cc2407c6dd101d406e118863ea0130abc1588018953b0acc54e500789c2135c35e4ad79f2e2b5a54ec2b50031238e54e88e2a00b1b7424c82b50d79400e7c68ad69fff019457e4ff58a0a23227f5c50511653ea64728fa912613c1e1aa83571e0d3b362838ecc9fd324547f3c55712193f964718fe391a60bf44494fdf85fe0c2443f43b18a4a0ec27e3c6d71f8d3f762a5896a9fab02dc05c86bc9f8f0ad417643718aa20dc27dfc5450a692906520830113493ed623a8fb495e3127429b46c78d8e2bc27dac38d0a0e41323a1c6470e853ec648284fd12192a7654e84ff11b13ebe1c88e509f530c14460462b8c562a827cdc60916653e5e285889a9f1b142c48248f78a0a142c47b4a138a1614145094a9d8a0a2a727c4c90309fa242a17dc8c105f62352653ce8f194e0f447454f7b8a964392276c4f3019a13b27bcc54b0df93dde03f834c9eeb28c40de8a5c96d310e40a4418983122da27b5cf47117d3d6635790ec9e9b0dcc1df4b278c022c9a4e3c483138d2abe557830514c93d1e0de8a3e8b9b194c2e64a63947606f45314f3d95ea2b9c5998f2d890637261c886091b913c96040857a95d7120c575423f8bfa194c11f4f238a9e12fa3fbc7f7211d31ae7688c6a9e431b6435e8bf18b4e2fc26f8c3950985309e36588d4903737c4613462b860a2942121c3b90bf108fe11f8713109e31cc41687fd0cfe08f4315423f847e20b4406881b1576)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7940d38d7117f6492c3c782151ade0d5449f8d7881eb1ed46b580f517c9070e0e192431af107461ed8d72839311b407941a7834e070a07acd6903ca2fec3ba90bf059e0724041816302ca48bc07a8d648393028c6bc92430109070e0518a74834f069c6b582130bbe250a0d3c45d08c6111c0518167045636040d392391add069e1398d690342070c6bb8d7d1af207bc04d86790f0235cc51c81a703921dc43bc924b24aa1f7c8ff8be90ab642ba0d3c2cb014635ac16981a71ac5001e0ae82d723fe48dc925800703a149260218c78a42b0f9c63c415382a2054c382cd6305c635c20ffc5eb1aea176c6bf8087010201fc8cd8c79014617246bc8d671ade112c33d8263047a07fc38281551afa487c1e68d7aa33717ac92d5029817a40a2413c0a518f200840538d671af2021c0a8919b1ad6209c224844b242a35dc6ba81dd03c645940f282cb098e00f48a480f2904f021c0528c79014e359c8cd8d6b02a200840408b5b16b249b46ba924903ba078c0f282cb007a209c38c826d233a35c407982dd05ca131c77c526d814a497e9298c78a493005c04083bca42b2d6c5ac8449089611346bb8d751afa48548b2519b82a209ac0e240f196b62d6400980c101e21af440786d903c503c605580150026131c5ad8b590bc607740f181e50596497c6b680f10e961c3c19e8d75188e260432d8b85010e19cc8cd8d6f2492499e6b39261a45227b292fc16d05ba06a411c863316de203c091525da33a497416582e301e6358a92ed08d210a496e6ba85db21d70f5c6bf40f581ea358a62dc44f1af11396903857a868f14bc0ba8463010a021c5ad8b59068e35bc0528c7909ca30a60e28d6a89cb425c145916d15221b6c16e85e50d790d1e297846302ea02145ad8b59068e35dc3c3853118b61394091863721d50d1e92d852f08c605d4042808716b62d6422491cb049a0d1c6bd897109b235cc51c83bb06da100400b85618c4208e21a3c0870892258c3b085850ac20614092835114f630a41a3800d002a169482f525b8f7a421c42e8d77002a35ec53d81250ac149662ef89430779495e16582e30f82358a929c3d11af149460a98267067d493e13691fea49b461c6b4524986ba3e72923cc0f0a3d363e2248099078a0f345cb8d731af635f41628d6f2316487c19f8d8ea43f05340a8814f1ac6359426d80bb01f9363e2248d691b1e35d4914921f1acd363e42e85bd0bbe363a90fcd6908921e2c90f9245970e489290fd18b03ca084c90f8d6b1b020d743b982850b7a19cc32d4b97879e35fc1e28d73058a35bc8c592291ace02642258155067e2e5c04091b2a317098c13282691ada35ac6c081a90426462a5cbd2291ace05541e28d73079e35fc1628d6f00620264225878b008e0794109921f1ad235ac6c081a106ba09945cb82850b7a19cc3375243810249061e291b31ae548f61ae8184932b35a413f8b5916b6003c00b81ad035648f40d48081014602946b78259035235b411e8d7b1af2359c2c2801716b62d641dd83bd242a177c2cb8d7f03fe265291ec4d5077602040204d979302365a91dcd67245b48a46bc47b5a45a360405185db04261ed291cc21517c948ce5ce8d6ea45b2e746b7922d1af148be0518563010a358c0b48d96a45b0f3c6bf921f17c948a61e883c518f21e046b9521fa43e489e1e88c78a44b0f146b951358f823592004d1cb226a0934004840483cf079c6b441a5812e05540d25221889635e20d2c6770b7e07cc0cfc265226a1c140cf81a5047608c46b6521f84d219e40f2809b042635ac6b485cb17220f149258d730f1e1e0490ec28506ba359a90dc1710202136c6bd83cd1af12fce0f48d688baf2fcc27b45d18bae174202cc059029548663248b56a42f485c69a83d12099485e1e283cb1aa5475e28591d6955317ac23287bd077a0dfc1ad867085e704a4013858305e51c0e19482ab0e052a36325828d04b51376554833b1519135626e84d50d7927de503833b13ed485627184e52205484e46a833b11c9397e11081e09b13397c122823d1b11397e6c282411cbd1c363868904a42313ac35e520f888a00e42a880e28e7b2a7439e520d913621840648896a0c3151483051318bd629aa64dc551087522be4798c9b115d3cde30d868a9ce711946da85eb002e0f0a680c45b104d0a4e14682930091312633191308407080c79b820d19ad080e10082031a012cde7398b368e1b31244604529890a1c34294520994f20cec550517787a20f1469c509d87b6419a6f5c48d1bd53ace14b82208e0311e42c5412f8e0204ba705c2450482382a700c64d213937de35786b90bdd2f3e2fd83d7179d2ba65748df682133664759812b1c01041e083810922ed321e0958d9a990b32149048c81047a321a904c241048a336a056c6af015916c66b485b11ae5481e2bc92058a7e14ea410ccef0c4a340a3e2c1570162134441087c5217e03ba642cc8519b2092468251fb892a14f215bc017002a0ada8bdc015093605fc8bd85349bdb37b45b551f98812159c29a51f5814201a28f9ca9117b618ea8f8c5f90f0e18e28f7c5670b2947b62c18155030929165228a4ea3c7070c10b51e183ae185a8eec5f90c2d29161c98a44869b059c1af834ca30708048c149ef8bf2186a4d0c9a1036e27ba5a8c42f16a216ea8ecc50b1161475e28688faa28b) (q (ReplayFast.packedGroup 6 0x2f9a077c1af0471010602081d5233a041c6b78211041e35fc63c80ef040a06d46b88d7d0e3e1d840dd8d6706ae47b46bc41bb82ca069c0dd4107820e07fe04b809301e7359c07a8c7881df07548ce80f3008205340b8816d06b2358c4b68d75068603bc6c081ff139d041e083835d06aa359c0b38d70820f07548ce814d020e1e3c3c8923f0ec206d463c80f51ace061413f82331ae909fe07a8d6706b235c413f8d7d0b0635e213fc17302de358c4b68c24846701041098d7f03aa1f4407982330b7a17ac13f8d810686358c0b98d7d08b609a432f42338106078c00b83bc820f09dc0798041130a08cc0838d751ad208842ef90851ada098c16d4107846607548ce83591ae231e40838d68846707548ce80f30082261407a82131ace35fc6b4825d1b020d4c6b681a9211a35d41ac8d71099e08ec11986351aee11449284359829a05c40b681751ac625b498a8d7c83ab03cc02089850e321e2c0da8c7901ea083c6b38d6f1ad207548428d6d06a7098c11e8bc483ab261402082131afe083c6b780f51ace0d7404b825d1b0216f40ea85eb0bd235d413f8825050e3e746b8823b1ada05c40b6817504662e6c6b18d651afa18846bb84d1076109fe33d8d7884bb09a493741fd8126461a0dac9851ad2008412e40f381e631e416589851ad2008412e8719233a07f40da425d904e00f20dacd7101e601046b4825d1ade08446bf8c7900420b2c4c2814d233a06ec6b3809106ae47a46298d630e3e03e43b087a7030a1b84188857d036906ee0b28163037509760798c7900420b2c4c28093007a1c648ce81fd020e35c20fec17102da06ee89a8d62820f024c1aa8267258e08ec11e81ba81e701040eb82cb130a03d4109820f020e358c89380f28377425c6b640f381ea359c6b7835d1afe05340dd84c701e61d2c3d483110c0a23720ddc0f51ace35bc1ae8083037635940b6816f06c235f446c84d1078235d20ddc0f51ace0d7404b80b10f8245c43a5857d0f520c4437081b58dbe147c6bd4107808243dc0eb80f51ace083c6b7835d012e35a44c2814d01062d6c5ac817102d645d417082e901f235c46b28143115a23644338ef911ba099c6ba83af075a471c0da81bb020d0106020894318f101065c0804102ca359c04881731afa05c46b88985029a00f438f923f0f4e07f48b68d6d249e11346bc41fd808205946b381711ae2261416583570622427c1854041930a358c0208d81128609fc6b18985029a31e412e80910996132407990bf0e3e2e0401e404186a601fc00780411ac631e412e8d63099607f46bd425d9ace059c6b881691afa058c6b2872103ba076c1a985bd059636043e0845b04ea1d2c5e8825d0fb2024c1ac47219ace059c6b881631aca06a433bc31b1ad9132e63c89850122132c6c08353035235a46b68021007a1c64390919d0e1e19dc6b891e918161eca33bc14d02da07fc4b680ee899731e433b8b81130a0534048827f107e44946b2827502da35c2264cc79098e26146bd84c9099635f46ba816f02d239cc6b28d671b02024413f8db5970220fa554d2331afd261640b81e5128701fc0244209841235ba40bd22518f116069298d7486a707742ed8d7f1b6a35d403f922f248508160b9817502d2358c8f48d6683fb31e40a68d69004207f41028d7102ce05c40b681751ace358c4b68d7d0122132401e914901dd08160d48d6d040a359c0b1831b1ac908160d48d6d04da0ce463c81fd1ad200840a68091007a449438f87210ec21c3c6058d6f040a0d4c6be8d7f02e647a46b14205829a160422b8d75030a17ac5548351130907f66b4820503fa1ece6bf83531add19de22c845b08aa35d421fcd7d237235da1acc43f1add0d0e0f2834302ce205c6b3434383ca05346b882750f6603d4109820f1ace35fc6b783590cee025c168828506861e2a3d9cc791ae21ecc6b38943170300846b4494382d235f422d827503ca05348928827812a35e23d9cc791ae209d40a6809123d235fc1088d6f1ad20d648c382d10f65205e0ba8d7d128631e440b88271ad1250e22d8213041e35fc6b782690cee025c1ae8b810e1e0a1240bc269102e250a13fc2cb00fe076c8b681e11ada35a41379271104e09fc63c527185a235c21a9c08300fe1a1c2ed8a810cd62a441a951e998f208346b882d123d2360463c8091029a35a4010883f007a359438c816f233a35f407984c709a244c46ba51e998f2205c1068d7105a235c4048814d23d2097497c526f8cee0a126cbc80f07752f46058814d05a246f240bc08300fe31e403982751ae229d40b8816d02ea359c6b1896d1afa35a40108205007a1c648ce881717a2131c6ba91e507c635ca680c3e91af1209e0b381751ace34046be427f83aa09fa0ffc1a91ada35a441385eb03fe365c6ba4827835235b46b484c7002e49b46ba84d1099635f46bd84671302209c54580a8a4db11941e1525b84de36041318d6f03fe209a92cc1710205490e1eb8c78a4730294107922f808235fc01885b0a44b08046b44563814e158a8f6c09523d92fee1e88d7497d315d41ee8d72928735fc1088d6e8f6b119433547798426070a2adc2c52449070e1e78d7e834f0b446b140f58f0203d42d88d7e81eb069c6ba81c301ea35c20d3c0a3034e35ac1099259002201020d3c0a3034e36045f3846d8022010a0d3cd6917ca) (ReplayFast.packedGroup 6 0x56422e8d751af208ce040825c82b302ec6b280f1088e041c6b591cb049a05640098233047109761e89248846735dc6c0844701e2472c126928b0fb218840fc85251afa118c6ba8d790b960dbc32e8477080107e62238015001a1014201836d08460e746b94159888e004c232846708c235d46be8d770a4a0dbc119400981763594078801302b20b6c14c8009088e11942338461239635d46be8d77049a14941b7831b05d21012004c2db053202ec6b28159020e35ac05f80bd01e2004c0038b5b16b209742de80cf0ba235d46bf81f9063635b411c83550c4218d46be8d7708ae149400441f9800e07cc0fc8d6f0b9231e21aac2390c6618d435e86d9240e0ec212ec2db0176359400983551aee0d6412e4355802a0b6c1d783551aea0a6405d8d6501e2056405e80bf035a472c126836f0ce2001c5ad8b590c42101429183b10d7a18cc33b43b189d215ea1d7c2db053202ec6b280f102b2005405e80bf035a472c126801316b62d646be83af1aee149418d8d6d047218cc31086bd080a0dbc6ba84eb24d90ebe6b28359075b108420d85430a6d0d6631a8676835b2d6c5ac83591afa115c2298d751aee49b40d6921086b30d549108d7486ab139c93642db85320b6a174c621047235b216dcd8105b6041c6b580bb1aca03c40ac82e9251644dc1678c091ad10ba605e80bb08b6116422a8d7d1aea35dc869916485b7001c16d86d90db6040216dc0bb1aca02fc05e801316b62d6435e85a504bb08e433b41078176359405f80bd16b62d6408382e905c61af46b8825d0b4a274c33b429981e635e212ec01303ba09746ba8d7904db1de4913425d8176359408380bd017e2d6c5ac82e90d7a03dc00a85e522ca0f0c6bb84631afa14f42928914820f02fc05e801316b62d640f181071aea17942f686bc820f2d645ad80bf017a004c0f182db03b602ec6b280f1020e497a119c5610809041e6c084590746079407a81070426359c6b78d7f029e0d7404b928b0e1e0972078c26d1b02004c119829903c6176c6bf80f106870d0c6ba429984da36040788d7504660a642ed83479afe0d0e1e78d7885330ad41368d8101e235d414c8621046601ec00a800d00262d6c5ac81dd068e35bc13182671ada35c4319863505ca1af46bb908b01860dbc6b292570e8a49541cf8401147235e2136c0f11aea0a6411980130ca209bc1348d6d1ade09b41aa81dd041e0d0a1aac47106a7191c1184343842243ac63c426d84d235bc32880f10466004c13681e303b6041c108834284db0a641378d6d0c6e09a46b782751ae219440788d75046601cc0098b5b16b20b2c15a82e305ca1af46b180c31aca09b42f7925318f2156c6bc426d83ba07941078d6918f2008441f40f1853208cc5ad8b5901e235dc1a98d8104ea09b46b84353802a004c4e785eb0c620ad41aa426d800e03c46bb845d010a08cc00982691ade09b40ed82951eed09b60788d7708ba0a641378d6d0c6e00545ad8b59056a365a078c299046601dc03980ab00260fcc1a982cb056a09b46b882e31ac603c46c0826f04d235b46b782310c8e35a431c847117b6077491c81e518f200848a540f19ac600542f5926d093203c4062426d856a0a64119801516b62d6413a826d1b0235b42f5863306ab203c93643538466004c0f181db139e177c6c08d7f04d235bc107833e868f084410783439afe0cfe6808c78853308cc14c8d8104de274c6b6429985321194102c4671af235d46be83d104090a661198013000e021411c8d6d04c635bc2e48c79233619ac14c81dc85b7178c86542d78af635f2119cd6b04ca35bc003823304e235c4042826b1ada004c118828f069508ce6b58d7904d635b41328d6f04e235c41398d8100e602ac009800716b62d642338d7d069e456c1a5823905960ad46b383510c66160c82382e722e2358a102cb9718f106b62308631151106ae1028b5b16b206ac0d684d51af6005c00783bd01020f9c3a88c78840b005c1df415d82ba48fc079924f1ada1c6419f827104ce35ac6b7820518f208cc548821104ff0fa46bf42338bd62fea102c20f1522176c91c41ed87ce35ea0eac4650393001c2e441b5879a35d2083c215041e17ca025c0070109010602081071afe00440258d6f06f635dc1b98d731af211240da83d91af506d68c580f51ace025c42e921f0bb2177c6c08d6b0cf20cfc1ae81ef2469041e02083730b6101062319087077613646bd80411ad6177c6bf83e51af1010684380f51ace35e40da80411afe17646c0827317e6041a020c1b51af2118c07a8d67000e01040838265037717246b74107a10e16f423183bb098e139c6b18151020e35c407991f7189a35b41a38d64836b35e407a8d6708c60eec2738d6302a2131c84385bd00f6113c6c08be71afe010416981c8820f0b5c5fe9194808307b46b44007829a01046b58d7901e6001c63c80f51ace041c6be817302ea05bc6b18d7112da09c416b91bd08de06ea083c00718f235e407981b51aea01046b5814d010601fc22680431ad2004401883bd1ae616f41ed87731551001e6bc80f3036a35d40208d6b01060f9c1ee83e91af635cc6bf857523ca25c42de85d9098e137c6be8d811ac6041c1398007189a35c40b68d6483770d5c8b840f3812a026407941b59af2489c6bc807f2481041e22b8d7508b6114c6c08d7706f6))) (q (ReplayFast.packedGroup 6 0x6ac13481e307ce0b2c0b08d7b23d6067a05dc0070455011e0208c791ade011c6bf80f51af202ec6b585df035902ee0208c7903ea35a46bc8d6f01ea02ec00380f30e3246145c8822b1b0103ce0208c7901e62faa07ac10f1ae902ee0208c790b0235e40208c7901ea35ac2de80f30342118c2328d7d1b0209cc1ee8d7306e60efc1f38d7b09be02ec6b141a1808231e42de8be8833f2e546b1410f821e35e207acd790b7a03d40a9cd75021f010491340f5808231e40d68d78808f0cfc020cd79038603d40238d7f008236046bc8465021e0ef207ac0471afe01046c081d51ade16f42f58d6b04ca07cc07a878f2496072c0d08d68821f0dcc0e840f5808236040ea8d6f008e35fc2f58d6b03e609946bc867b03f101066bc81c3033e011c6bf8041010235e488a81d08083011c6bf804103920822020c0070376067c0208d6b132a067c07a8d6703b635e40a9844f021d01060208d7d08b6011c6bf80f51ace001c0d281ba833f0a640cf41b59726048a0cfc19f1ade083c6b580471afe06d413981c4836b011c6bf819f1ade06d40e2cd8103aa0d0a0dac0471afe001c0cf8d6f0b92111c1078d6b1ad2079407a8d670b7e2e4492591ff02aa35f490f84631af206d46bd419f9af2079407a8d67039a35ac1ae819f1ac605440e281c3838635d20e2c0471afe19ec0ff80f51ace07140c287630e1e3e741438d6d0476425a0e2c0f51ace160c0e241c3808e070a0cfc0f51ace07346b5835d008e35fc0048007033e03ec0a982e31ae2099c11981e6839b011c6bf8009000e07346b183cf1aea2e541f28d7a83f307fc07a921c839b011c6bf81cd03cf0f3c6ba41cd81ea359c0a88265008e35fc33d81ff03ca079c6bd81cd0892113421f41e7808e0f946bf41c5808235f2023c0f51ace08146b181511af203cc02381e5042a084c6b78d6b1ad2462c1ae82d318121dd492591370ec21e3c136828508e64a2a023c1c51b02079c6ba8be70022011a0f3d2451af1071616a8d6f05ae35d46bc81f91ad6079c0e242d79af2113c16a8d6f231603cc07a8d67040a358c0a880411afa160c8b3826c840b08146bc426d83fe48f2102c25d01ea359c0048007040a05540a78d7d1aca139c6ba8d8f1aee14c40914205840a48ca12ec009000e03f2102c19f231603d46b382051aea0d74119cd6701e6002400380fd09ce35f422683f6840b03d46b38d8f1aee00241e28d73006242cc22580f3000e2d6c5ac835d079a35ec5c380fd1ad2079427084d7225606bc6b6419f81ea359c00485830b0a067a0e2cd7501ea359c0fc8d6b0b9635a45c8924b0f1e07120fcc779248907161ae893e82c3057c0b08704835b09fc10881ab0f7d069e42e81ec833f35ec95e8d7c820f1ef431c40f18bb2185a061c5db0cdd02fe1af90e68157191c1304009817e35d49108299017e35d40048d630156054491d40ab8012358c0558d6b05a600240838d62815735e40788c790156359406180bf1aea0054006801316b62d643bc81db03ba417c2ea81c281e302fc2c040ed8c6a08e205dc15f038902ae05f8d75244202ac6b88007240202ec6b781ff01d902ee05d8d6b0012358c0ab80f1000e0a640cf85c9038a31e20cfc19f1b0202fc102419f853200246b180bb1ad60b4c05f8d7508b203b205dc105017e35d40048013000e0a6405d81db05960ad4062849d093203b4223845705ad03b60048d6302ae041a05dcd79017e09b46ba40ab817e35d491080090532358c0ab80f10156258c85f80bb01d902fe05f819f017635c20cfc0bf02b30b2c003834e821f0d7489440bf817e118c6be80091ac6111c0af8d7901e6041e05580f1237902fe6bc8015077602fc6be84d91af6010490a40cf9afa13640f640bf81e600541dd84c70012358c07880ab02be113491b40bb834e002605d8d65002a056405f8d750012056c4be8d7c8013001c0ac80850012359c4f680cf1b02158c6b78679089e07e404381071ad6043c0cf4009819e360462d8008821f02fc6ba8159002a4c7a004c0bb1aca053c0ac80bf1aea005498f81071ad603c40038159010a021c0fc800905b635c205fc10f1aee033c6c081f9000e05640428087001235c40838d6b0176359405f80f1002a172c22c92611ace053c94582e90fb20eb43108660821f001c0048d71021e03dc1a7410f821e35d40678d8108aa0fcc0fc800702b2021404380091ae2041c6b580bb1aca02fc0788015078616f417384e51af9043e0678d81020e35ac2e58354819f07e40038159010a021c0048d71020e35ac05d8d65017e02f4078801516b62d641a383591aee033c11981ad0d7a18cc1a78d6d059603dc95a8771249649548ff810f04b908ce0038009046635c2067cb5916b6001c05e80bf001235c41a383591aee16f406783551ae90d6631882330d790d1e0ac80bf017a2d6c5ac8671019e17441a38d7486ab07e40038159010a021c0048d71020e35ac05d8d6501e211441738d7d05d2053c93342e9a5ba0b2c90d42e782b60b6e90092dc84bb18842d2840524da0dbc6ba41f9800e05640838d6b03ce35bc2e481f884670b9c1a741f983ea31e20acc29902b235b422380bb1aca03c41198d7508c611742328d7d1aee36040ad85250c4a472c12681f8846735e4006823282b302ec6b2815902b6053c6be8d6708c648b46ba4159801a) (q (ReplayFast.packedGroup 6 0xb9c29d40c181820482390c6c10e811c3e1e791768e0b1b046f546f9881a45ea370c643225d13962a384e48b0b1a942c241e78a92079a119c6ef04651b3e3268ba4835b1b640d645eb8bd61ed2363c54d1be101d68c080748d4314fc8fc40038c92000a34dc6ef22dd1a16148915e8cf71b648a8467788c2445a335c6df0d8d19862a086ce841f04ec107465f8c86465a32ec48d234d05ae0b5912c8cab192c84d4637856a411a319c643203518c63698c3a8c530ae442846218de22dba302c8f71f1117ce7ef8fe28bd30acc70c45e58c92310a2f1c37306fa130a2e8c09f0f91172616981f5107e01cc32a45bf8a6242da2d8c6ad181905860b0921707aa0f341e38d3282c305842d883e107b234fa2d8d03d07ce34ba0b0c161207d161635586b90d6208122c0c3930a1246c22bac85521fa202434a8b628ac314345948803100a20344218c6116c5156e4cd908289f7167427d85fd18be2c0a297c64b005514ae30686d1075216740e385ce89e70a5486144eb8c9642aa0d0c169034113a60ec81b289cf2e741b444e58a2a12fa237c46f18791386326802a89ab1214555852b018e31da268c1a90739133e3b587268997454c1b444c9873238ba239c6010b3a42ec4ff446f98be16ca22cc6d321d905860b0906688af16d4228caf906a910fe584810d131510b65958b330ca62cc2202c17105c6455a1d3c3a7082a0214201c57120c10ffe35f86d51f221af21e1c411236e1274070803700662d4a1d8c66f0c710ebe7668c3711f50eb62a684bc86df12e416a4299853236246c3436d856e00921acc4f3016613b21aac2a9064e0b0a1a5cbd905e10d1e7ac8ac686871454376432187f21fdc31442ab855620e20ffc1bd101a1e6434d85b483e7039c1ad410583fe07ca054c46702ea43d469e865b01521a9435086a70d7e1be44c0834321ea052c0a38467064204145f0894b24ea0da40ba829521e2187c84b8bff218d0c8632d817508ce3c94298894b06d20a54878861f212e08c400b8e64820b02d40ba8565024502a60ba834f130205d41a1814721ea052c05a9263020a0ce423386510a5e0d0437e86db01521af415282dd055a34f41b48277052a02948788321125e17ec1a3432197420c841a581ff0c16278a1a5c1f313c90c8630483210cfd0d1e19c8b47064320b43d6832122220ca44f9434188ce196c0e1867081532fc41a0802f0d0a02a20c0c15103010d0e2a2854b180d0cfe0a8873486471a1437e42e986520c944a442e7823604840b7853485b70b6c172cd33084e34c216dc20103ea3cba16bcb3b1d190b5601b8c63073d0a660268d891cba092473b4029803a009c0148cde850f003c00980e0850b0544505427f8492090479d4271872226c2136c6131741099e43888fd019222e2131c09f00d909762228543084210f2127d07d20ae09361ee8d5c817302e463342338c8e25aa115c64b013904be195812e841f027c104c03300d1081601283be84071b0c80490990d7907fe0fb820283f3182c0ea41f3840607d40f48cea83e315a483041ed8c8a2ec20f3c6a10d5242a20eac609164d074600b8230822700a404581290e46044a0e6c64b2431072e23c867c8393192484841c58c96378a0e1c6ef0fcd06ee32582910d2506d61cb8bd6835b169c1db85ee8357193413041a9802a004406f41a788be29c2025c04b1b9e36dc11e8dc6834b155c57941a1a18a15e20cfc6ad0d760bba0b0d21707ba35020afc5a50c2d0576108836282b3136423180ce82a70e1c6f6410f85520cd40de83230452093c09582c281eb0cdc21640f385120da2067c1750af102ee208838880f700648458395233101e63268ffe80ef32f476281eb1d79016656382c9016e00cc0a080690a9a0382002c44d011e109c29281130eaa1d4c126872907fe0014029404b80963f0c1228f52809709241208f44808f05b47a0404189ae138488140098cd219bc230863e800f012c6b1800724e20564003c0cf1ad601e40258d63008e001c6b6925b1ad1001e03d8d71019e35ac05d804b1ac6010463c8077008e021c0048007035201646da8d6480f7011c6bc80bb0096358c0208c7900f201ec0438275170236040ae803c80b329ec11881230a8a0162067c07700f2002400382711ae2033c6b281b514f5033e0258d6305a6011c05d804118f2021c6da40bb8082205a03bc04713da010463c80a71ade2fec03c82671ae2098c6b682691b0209946b58077008e021c040804118f22d6c5ac85eb211a0b741728ef9098e493492e871880f302ec03c804b1ac6011c043804118f235e461492211aea010463c844d089e35f46c085eb034d02ee0208c79244a02ea055c0ab13a502ee05d8047010e010463c8b81224902ee023804b1ac605446b389ed02be35f40208c7907ba35cc91483e71aea25c46bd404b81760972023c009000e043c6ba80470096118c6be815f1ac603f40238d79021e35d40208c790176358c0af80ce817735e40878d75008231e426f81ec808f001c042804118f2011c0ff80bb1ad609940878d7508ba35dc0f884631afa2a0c3c58d7908ca360433c828506a2001c079834b1ae103ce02380bb1ad609940ff810f1aea11746bb84631afa2a0c3c58d7908ca360433c8ac8817735e40208c7904fe054c023804118f2002400385df034e35f422680bb1b02) (ReplayFast.packedGroup 6 0x1d0412d494586560ca44a24177869206640bb4c718d761abc5c18790838b017c0e2421b98e2086a40fc00f220d1a9e353881e843f397c10f4a01864a2802643cdf91b26321c75a4dbb86c60d940c390de86830d043484db7907205b407482c68e23026438844038806125408c91789b6b1efc1b2817509ed02e66d982c701ae02e41ac4db38d760ac42764db1958e0b2406b90089b2f3bc466f833f1cc536460ba817109e9363e03f8081031a0d3c8704d8d864a0ca44fa4d8985fe23924f4c32706520c944f44569831615a26c3cfdf1b892e4e1578b929b0300440334d7f8726442a6beca8d051a448269fcaf703523132697c64d00ad2f867928594979f1b045f04bb7979e2edc69783db1a7d22067fd888082df05bc2bc4d7ba01235e661c82c69aef2bdc62683b706b12816192832914090b0e19a82c29aeb14fc391493386560ca44994d73944608826b8c081054135be1c28a9c9adb3f54070434b8d720d2a6b5c28923cd35a603f829e8ad315a42ca4cbd868a32f26b3c6dd21a135960c78fd494030ca45004d63831e40126aec53f0df90ba619582e89a8b00340354d419fd2390a680c19f17b133fe24684f699d72fe422f8c9c8c7b061c2a2811716a9100e24a8402836306c431e498f864e263a66dc75922fe2fe265ec18706c9327624785410e4602d429d468d98ba198c624868d212d263e194898e991b01fc0408576991701fc76f4c79806a052a63bc6291349319e36086f1091e1af2632c02f09853186360908b20bd0b8635d82e109ed317e28288869873037461c4c4d8cba313262dd1a3097d31361ce877098771d1c0a24b4f8aca2d3a61cc0d50031159e2b38c12894f18dc84742c38906032416184a6986f1d1427b4c35832630a614a8368984b1bc40e4473b8cc61cea611c167069d302e2a38c0a981b143c3b84c0b8a1e164a600c64917691316144916118d11096262806508492dd62a48b7497ff199c042428580420a125fec4b7058d2fee0d7823697e70a6c347462d821a122431647f7870e031c39c462d8fee18b25f5c1bd06a92fa614a808497c312347904bd18df60982062c0c5176706d400c428b851602125d8c165020106560408083032910a601a8856884b153c3b684bf09260522172c2e5085210942158c8c82934aa40a444c58a9e1db425f84c5092612441ce8bb1006a4aa25d8c79f073919861d08660973705c427b4b97843a24e410c4b95a3c208825c9c287058d2e1e050806c970331945b545398a3243ca22bc1bd08ad094e1298538960319344b545818726160434a8697160216ca5b7cdbb18692d9635f81c896c70cdc2428c3896b7169483c4b598aa245024a1c94315752d4e3268db09287250c40a4b5185120b241108b47a38a0da25a2c32918ad196e36081c28177191420880bb0c7a169432d4b3b893a448c00c4b2d8a861a8a594c39507592c9e05980fc95f340a407e4af38b4a191c320909718dd0b961728c8a95d30f2c7d145cd8b421732412c8251cb63982564c35f05d52ace32285490e612aa61c390bc951314840b042ab89060aaa541c0db0bce1aec25f4a7b869e0d92538c20103ea3cd252bccff03d233a251cc6490e612076114881c88df0e442ce846e9417154c37e49ff8d76300a3acc5410eb1050e035814293e715945b3498581b626120d5c065035527b606d9093233127960f78cda93c73e5474082cf1cd519f6329867c93b716742fe85b28f3f00dc753410f9016205491887890f3e043a4d8c38f16a126be37d863e9343183430089da8e1f1c3c6ab910f20d5266e76182d31c992656216903a93173e2c0fa8d12903f1ae435786b50d762e0c2fa463fa31218fa387c81f0e1e35124c2c54f098925f681d902b0c4a3f3a4b8c0fb16c902ae055825892db38944d0410982122ba24b1c60b0c122cb2084c109025a049c6c8495794ae296a4a5c44f2251026e04d82509293028c1b449438f12092a49fc60b2325116e227845b08aa41d247cc3c9213923de82b906f078a41f2470d08b098523766008ff686af0d5c1ae8e7c893b127424d801885af2cec16b8d8d08563a8a46cce891d0239e46118e828897112c227844920c923260589170917b080462948b98b3205a42c947c9886e1f2245ac35514b122b6195832712ad053e456814f02ae3952456cbb31c9121467b98cb502a23272421ce29162920e60b682cc904f0e4455942419e7e36cc1208f4e904b0b4c5a24817a0ba3f6c312904a901f18a44d28805836e06e44f947ef8b56105c32047e790ea032445e44ff918e234c27f88c88fb3382c00347d18bfa2cca3dfc17102ca0d9495747b5872221a23d6c7ad02851ece0a1814b0a8a42d23d6cb9302d51ea635d85e68f330e4c65f8b028f231abc35c85f088831104986843a8643122408683208b5b18042ce89fe89a71404244855709a506ce2d681b28f1711e4340408d811a477c90541fd8e3e07f22bac60b0ae91de61f083c719311dd618089ae8ee702248da476b91f2032445a4427884e1daa3b8c48d10211dae22487488ec7240c43b80c9117d1d8682d8f190b06414a3aac2cd21c6046a277c49509de14d23a9c5d505e11d4610889d304b11d2e48c88e102fa21d2277c4950fea0e2c27742c38fde0b0a3a2c4db07161fd2394c6af0d4e1ca23a0c6af0e531ad435d80ee8e47)))) (q (q (ReplayFast.packedGroup 6 0x26ae42883130f42467458c89ab0116061203ac07506c52e063d2831296f300dc16449c3938624125b7c519068d2db60118dac935731ec64189ab18f92d7e1b48b3d98460d8a597cd591a9218946874b2d9a9e344c3128d60963b36941e88da09633327c66489ab1969258623d89609613193c703843c8edf1ddc3a783c50edd2ace02180dd0591019e5108c2900cd2ab625c817d872a05f2550c91b0a02242a54fcdf9075a2a6e1ca8771158d2a6693482c894db257486b8197145f0d94509c317069d281e04090c5165d27f60ed8ac716f20b220d2c1a5163927ee35c838493ab1ae42d38d78939308a451749c39e5a24324d0c7e30fc925a61c88cbf16d9259e1148a1c92cb11d456641a5834a2c224b0cecb0d01257e40e8a14928f270c6e989c8926f0e447728c3c844b00dc112801501c1238e155861e91bf21741c246cb8d960b22465cc551631231e3e187ff072216cc34c8a96918732fc4ed481b85120b2477c89788f330da41b28d69069d1c062ce87988be725a45f8905e88f311e40e58701182a1a042c3826902aa44fa2e6cbf72382021211ec23d0b990cc66c0843c82fb1dc4163415382a6233c613815382a636240be850b118d05f66c488c302a613e4305881b0be62194198817d11be30320bec865066223340be8f1f070e1fc439c88cb018e04ba46fc3871e3d206e6c48ff502a517ce19b881a82a7054c2f98fdf118517ce0a985f2917b0edc433c52109d9211e35787758a4236ca024c049144649a478245f38dbe17cc3ba4325975e42cc03c41539036054c6c4860b1d0e29b419290fc8fcf2b642d68ab48fb71f9c480467d88f619f23d4c6d9091a143c6bb41438c960a3408a4101820224dc8ac807f02ca050a08ac25b04c242148b040bd81fe040405e8114807700ec8f147718d7638622b4c53f0ad116063248bf285c31abc17045098a1216023a8c6f116591d0630589a083ff0ccc0ff45618c1615820c1c09903051be63778ab28d9b008445e46c78a861be2248c4910d8d0f0e2a183c2874f12541d3400582b60012364c21123e5173604992c68a0b450c8c4418382aa060a27fc1e913a90bfe36685cc84370c5c10d82ff11c613fc1948f9689ff086c27c84ff1c9a37e457b865d0d921dc227fc153043613e417f88e309fe3dec534421b85fe1414471860b0e82086c194889a8e830ca445245058a0a0bfc0a9914d01b639cc16386b51cd6193c01546cb806e25e2364c6d91cb5171e8ac90e501fd141647182ff09ff0ca4195886085ff054c14482ad03561b7c75a8b50855b0a2416482ad1df20aac4bc42ad85122b1c3618d930e810aae14485c71d4e3b7c4e98d728437334434b8dca82a7238c36f821b055a0aac0a984f905d20bfc1948ad685ff036c5e64153862e238c1568d8d0d96238c15682ff0c160cbc0a98cd1085d054e8a680db0f5236348cc86cb02a50bfe15688e3062e0bfa217c325065227ea156c6df055610bc8018505085e0ab418b88e30c161b24305880d16be13fc5568b81152910be2d182ac8557086c47182ab0ea2142c217475184360aac282860b11c60c5c3648b5f085d1b2642086e30d9629b2282c32511c50ab62fb88e285570c5c36c8af7091a2d3406e850f06b20d243b883b91cb9086e471860b04360ba419782ad055613e4509833781b61ea479142ff85fe0cda156c6db055a075c87b82ed05e2034484442ab8a0a1b8c4208d8d05d237b42cf838713da0c941948da3055627f2197c3250652280a17fc32f06620bfc4a3433792ce0cdc50345f7864a0cac4334505864a1b2227fc325153d086e18b821b09fe3b3463688e30c1610bc5b78a9a885f0c94550421b8b460c5c63688e30c16141410d8cd112bd086e10d8ec3085d141619288de8437184410d442f91c610bc2828960885f182c18b8c6d11c61b8c420880d12ca3cfc563842f064a2a62217c6b90d5e182c37188470e2a21043ed838f167a11dc2fb842f0ca20e8c02685f90ea237da79fcaad15370c9454d4f198c9a01748e14eb585920a2477c8edf073225e48f385211d693be6019802f0ea2085a76fc2890592168c06e8ea70ea245f40344e618db21ae473090089d9b19341648ac7055e3b144bc806325493b1611c8b528b8f171c4e98ea69d87193456386b500ad3ad675385df04260582753cac7042e288c751c72904b13a3663580ea9d031ae435786bb070a31642fc4ceb993a106c04180e919d539f61c8838f11cd086e325828d043639de511826099b7020c66d4d739ae609623a0c2210e820fd412c4e738f521b1c6d84e6b9aa2308c38344ff8dbe13fa6bcc5a91af1238e18b88e29cc30edc2fc4a8f8de2125479048e3951e238c72ac50512192a3e72a8e610c163e345474e618db2143c2468af70cba204472dce5b06b139768d486c320923c8272dd049158d2a3e87e86970d962a3c6e58a789cab3934471c60b11c53936286891c9c9330e41644e25876e36ca70cc2af187206d48044e0b9fe2256c7dd4c2785fe237a471cc2721f913fe47182ff09fd2c0e42a88090e26210437186950d96231c58188c49bf31aec5634df1851208826f5c327065227aa509c6df14260cbc4714de3a1ae467c8bc4d938c9a364a31ec07f0c792f065708aa11782287a6e7c5650805371e0ba834e9b8b04048aa816506c9364e3618289158e) (q (ReplayFast.packedGroup 6 0x208241ccc5d0c35208635c863a8fbf190c2e183690d0e01f6118807c82531f7c5c983170252181428e893f165e1b2c82b839111091f7e30f812997260c5c02a8347199a2b1c28c86b90c3204a42c88193031608cc5ff82f30f0e1e46118864085e7076c6374129999a01543658619059225e4019801b00220d1c28c86f9158e1ae435d86e50dbe2e4c18b86ef06a21b0c15c836503b62f342ec8667069e15a420c8947175e1d2417281e91105001652b812903d2338c6508cb7198e32040028ce48253335c6648c8319720bcc67d4005816204a40024009801218ea3b2cd3717aa350a32ac02305a6362a03ec0e70c75015602a807d0caa1c1c388d1c50591195654c807d97260c5c02a807d0c1b0a5c11080cb8c22474a03ec05500fa3334302851d0195171613881efa0ae41341f48d34833b18346e640cb9726195411b831703b633341a882b916da04144c5860b112501f603e83470c0a17145c9823701960c5c5b682c91442067457881db19a221ea0cec31706be27f422d407d8b8a2e4c11b80cb062e015428e85190dbe183c2c8818b0b1e114c56382c903be0b3403e86490d061a2435d897906c614dc00881ef083e0b244bc801b0d960d4415c894712222ba40ce827110351c2601b8d6c8c63339c7be83d11edd163601b839e8197171418b805506a20ae45b6836906ca2b1c16486cb0d121a1c11a89fd0d6a1abc35c883912f21cc4008801b0066032c1a3861b0bf248ac1dd40cb8ce6147428c858d0dbe183c0f7857d0a9214fc20f89470c622f2417280ca8b8b0154293c6850e522b1a22dc83d11a9114e28e85190b222b1c35a896a86431e44328860b139625044ef89bb13a2167c19043f99e2e3b5c6ef87091a710fde563838d855e474a185c08b05a62774754418599fa3e941ee8fb6819709ac42880cb05a632ac6568cb108a61c42065c30b12b2032c22d907702523baa00ec43d029e00740c288211992320c65c82e50b89061621e8b6f0a4e02240c2875f0eca48fc3ef877314fe0c04094898712e625bc4bd838d07f23e82185c85104d60c2c1fb8c9f196a334c04791da8617214463f8c7d18f6323c04c91da811707d44ad830b0f4e1c7c3b98dbf07ba370a00ec01d1992320c6518cb90116232200ec14f16de0074293cef707ba3bea00ec089003a06143af876523921f7c53f87c1025239a47378e750a4e39b253fcec71d9229fc85743f781160fda135c26b04e634520f7d22b078106760f781f503392d0e7c382d1168618947344cd199a207bc0fa8d1c99a333f41038f8e98a7314c67e483d907a0b4c1678e84907b20f47cc4ae9975e00740118bf695972b7c1c68aca928f2ba44a34b2f83b63732488cac70d5e1b0c35a86bb17f60d4415c835f165e3214452405580aa24aa477c8ff12223bcc4774cc1888a107202ac6c300aa2b1c16486b519771abc35c802f1ad932967a6878c987b0dcc3c6405580aa1b7c302860b0a3a30f4365824e81c3005400880e098db25e41644c539f4a0f2c7d64c3d976e015249ec30b12b61e84652893d1975305660a82d31ca6391c3848d84984f3bb475d87091b4d3056185895b0f4e36a438f877297ef36fc6ed86251bc12ede36f86170436187a4c5ceaf1f760b4c70540ad8f2202b41da866c80ab01544c54b6d862e171a4c5c6051e7911f64b48a1c841b029c14f405580aa2a6423e8ccc83ef083459681f71041083610681f513163ef43128fb288fb015423e8618965f1c9c58cc207040207d479549c3840207d479983dd1e5d1f166718ced0c4a33623a4cce119ca0f1466f447f970211fc00e802116d911f61a38351158e0abc16483170bf6015415c85bd0a32171c4bc801b006e00cc23e85db0bb208e43a483650b1e0a7462c843d175e0b943e2894703d21f844d44947976e33ea3a4c317138518c65c0847e88fb0d441648979006600dc00d8011062e171c1a3851909f22b1c15786b90d5e1ad435d80550d860ae45e6836506c6029c2c7829d03b611f42fc86310f0e111c394829f0476251c21e8821165e0b9440d8b19011e09c43a481e904e633b24a3c317158e0abc0ed8bf3128d2f365c18bcc8f8b328465b8ce119c61f146744bf3840207d479c8f290c4a3cc25e6d22b0c61270e915866c928f270c4a34bb799ea0f1467b419d833a347c3128d04975f1c9c5c0c1f515d32ba41ee83d11f3d2ba65748faa96df36f41ee8db8935734446af86251a9520864108cf884eb340c13a8cf280ab0154666484b8d5e2b1a0c2c09103091c3e5db870e80ab01541a3407386261e843d391850e3e314c01e877300e636646c1884b1b35206e6848d3b0c4a34c202acb6f186a0b24414835103ca0ae45c080548fc326ac3f083c51f2a32a23f0cca705a23482113cdc70b2901561a88c0f16de0b241438c3512f20c5c8e982110b8e00441df8ac70d6a00cc00d881b046e1b2c2be81e50572089c1b28669031616442c7829d010a1cc423e84470c9e108c02a872786261e9c38f803d0ee602546f283cb1bb901563f087271356015458ccc81190613fc64449ab983a330418d8d26844f0d446078b6f05920a1c4bc831723a6084400885c7077e00cc00d81e5057236dc1af847f044d195e1ee83cb1d3511fe18987a70e3e314c3b98b1c844f1d7c2be835113550156047805523fe11fc11386571a29) (ReplayFast.packedGroup 6 0x32c408877281970c5c06580050052333456382af0d721abc35d86ef0a3e093c387878704aa29ac3c842558be21e640c5819317fd032e0028029199a24fc37780550d86191c41187270ee500a630f80550592037456382af0d721abc35d83170dde0d1c12784b9096e08cc4b586191af600a43c385d90f2100a635c86bb070a18bc637400580aa00140658547062e2b1c16486b5055e03743988d7b00520e54327860d062e0b2402a8005158e00a425c83470196151c35a873101ba0abc6bd83950c9e0dcc11b86b90d5e1aec2e383510572093c05781050d4e24f43a0898a815f1a0c4f74029819601542a38ac70d6a1cc401480af043a085c344825518b2032c02a8ac7015e00a410b82550f0e151c35a8731043a1a2435d88110a2a1ae435791dc84ab02bc0148217019601542a38ac70d6a1cc410e8689000a0b2406e8b08815f032c0578113862e0952057c02900aa032c56386bb102214542a386b50e6200141578237062e171c36180af06461a2463881050e1e1d043c383c1111e21fc915897d02160b3c5a140af800a032c18b8055158e1aec40885150d6a0b242a38799015e044c0658055158e1aec40885150c3d00a602a80cb158e1aec2a386b50e620b2406e86af062e0014127802904ab0da41b1818b069d00a614b82110051093e3618b82845308a4169887711e622a40278b6e84530b5c4b78a0f157a08a40868e4a8163329c32b80b083ef07dc46783011251044e49f82810e62193c4ad843c8197015418b8ac705921ad415780dd1af6044c06584b906e612ec398824f0f19032e56386b500aa044c3908005062e0abc11b86bb0b8e0d4415c8255068e1fc425e81290df6032c5de86930d160a5c0ed8a6b020a0c844c540cb862e001456382af046e044c12a83470d76015425e86fb0fe2030435a8721059203740378d7b0b8e0ae413a8297019509d60b0878702521fc41a8861b076a17642ef868f030a437c2b980ad02ce116a12ac05505922b1c35a83170a3e12dc666896b049f1a245af411380aa2b1c15782c901ba00146bd86b5022612ec1ca864f0e61044e0028ac7055e08dc0898347025205843c3825504ea08740f785eb049e258c1f189aa84eb044c1a3805502522b1c35d83ad062e09540b08787055e0b2406e800500de1fc406082370b8e0d4415c86170bbe085c0c28573015a0d7c22d40ad861602b212ac61f127e093a089c055158e0abc16480dd000a0c5c6bd82370d6a171c1a886c30572147c25b86df199a1bf40898067166a0844327843d0d8e1e1c2b9808b1fd21d92089cac700aa0b2400286c30d6a12dc37e864f158e015416480dd000a1b0c35a84b70dfa044c3c3843d03bf2c248ea41138a3e333430c8ac7055e0c5c35c8a6d05e502c65e38ca8815b330c6578d4b192234d46ad831310a2335429280b10225022e4a38b81011500a64ad8b08800b01541a886c305720aac5a68317158e0b2429385c70d6a0abc00281df0052151c4118b750c3233340828741127a014412a898b09720954056866906ca446c3878787111e205c4be8b2d07ba3ba418d8fee815b0d7c2ca885d0e1d00a601483470c3a23c2014c51f0c323332002c0550592037456382af0a4e0c5c15580050a8e00a428a88e30159053e1078258815b1ae435781db015a3992002c055059203742938ac7055625cc37d864d00520014028c369041e3a8a014c6bb062e0d1c25e861f0ad1001656382af062e015415581db0592037429384b9000a1e1c7408d7a800b149c02a82c9097225cc12a80dd0c9a47d456382af062e0aac0ed828f0b8e08ec0028365032e29b444a814d00a207a41008cfb190609d467c82e5089200a43e94051904a233c5f987c4800b2b1c02a897305560c5c35d922b06be1bec5a682e70592147c66686df0972095406e864d23ea0abc0ed85c704760d4415c8005112a07a44e18cfb190633bc65c8cf9029e3324014808f00a2109a002c35f06a20014447847f0bb21f1460a8c2688ff11fc3a4400586be08ec878814d02ea270c0024973958e0abc35786b50d761b0c952897301de096a4b9cac7055e0b2406e8d7b0d6a149c18b82ab051e076c8fa8059015a2c0430f495b8f0e1c3a49ecc5f112520c637687410ee51c9e28f88310e4d23c63768741194a1dce094824e8e4f147c373896b0d5e2ff232ac47508f623c22b4d0490d4d04a65348aa080ab1b0c02a86ef02522b1c65d82c8825304a42b4865510721c1a32ac569025224f418b8b9304422cd430b43139a6a32442158d5281170c4c3d3871f01161c9c3b9865492b333dc1e38cf4927b15a40948c0f0a3a1b2c11082170bbe05823f0c64718d115a60948b6d03ca01541a882b9052e0a2418b8b930d962b1c16486b9056208c44bc8011003600cc4ac895b03c6087430b86df068e14642b483652236251c39387e11279256e607851d02c125663c38e590c8115a6118922b069e19bc2b4807092830214915836292231e1c2ec8640919329ac3204821904233ec1f08fa290430f9c1ec8cf482532a64094468d95822b345718fb51635114e7d68fa5078a3eda094c12908a63334302851d00aa1b2c56382c90d5e25e43468bbd00220efa229c82108a620e618b8b3c88a720845c980550252190c1488453068e08c441c4821972604a402a86430b860da456386870462))) (q (ReplayFast.packedGroup 6 0x2d7c56386bb0562080c0fb80110e2d080e91590c506c907de14890df077a02ba056c317083e0a6c0568083164a48ac05641c78db22fc42fc414182ea14848a340ad883e0a5c148829b010a1efc056800502820d942908a73038d05060a0841f05360a4404280ad000a1b0c0ba816d019e47ec2a9873107321a241f540cf9f220dec06790c10a09050620f829b010a02b4002820302ea05b40fb91fb0aa61cc41cc814084070a5c148829b010a1efc1b2852114e613d20fbc005052e0a4414d80851f22212c05740ad815a020c8628a2e815b02b416441f396f24122067cc7518ba1ef2057c7bf1b6a29cc27b40ad883e0a5c148829b010a1efc4fe8005091a1b0c06e80d5015a0d940b18a7317f202bc06781f3046a071c1c684b70e620c8c344820303ee1d0443f89e106260b444be41c7a28e2b1a067c48d09ee13d4357838d096e033c38740af883a428c0e184b709e902b606a80dd083e0a5c148829b010a1efc4fe8005091a2e1c1a886c306be05d40b68427089207cc11a80ad096e1cc4191868903ee2252056c6c30572451c2788f2121820dcc0c280ad015e071c0fa82e4838f23140e388ec83e7197c0f981d1077911261af8297052200142468db51b221b641c6830a884f05b40ba8bf9083a428c0e184b71b2106164108184883f0c5c5af43f9874a439407d43eb8a420c02186c61f06190f966358015083d0f7e1c88900871b12e486a434184e20fe219bc081053d07ae0f58bac863740b41ee901286030c040ce83eb07be0f946994029863600a41e583dd20390c86172881b136d0c6e8088d2107a24032189c08b19650c361cc819c8617186c38741c1990a0c2c1ee83d11ff23f4c0e08f608617321468d8c1d03820902180c19d06020f841ec8d56860334e41f3905085cf190c34942739f2e22a212ac08322ad0936126847508f626e2126c9d708ee26d2101c6d90cf62fc410140cf891a186c30f86d9179e2a3c0e18e8c815f224c286888a800b0b24057800501ae47149348c29008502be00280af019e093412a827305ce14620c4c17503110b9e39591e7032215448a083171b622b1c00b82390d761ad435c8b531fba49d402d8147053e10e421a8c0f11be1652139caad13d909561648317000a035c12682550e56479c0c88ac70d6a3f7442b92752355095600280cf0b461462126c0cf000a147c0c8854b0e56147406d914d03df49d40a240cf868e033a0becea913ba32ba09cc0db02f9033e0678b79000a0cdc09c8c3d073d04e609c80051ef604a40f7422788fa28da09cc005019e04e45418398819f00144c28605033a001406789850c0a07be3bd8bb50c8a02bc5db8930819f00144c28605033a1b0c00289850c0a1dec06786fd015e185c30f80051b62169c00b81610f0e17642ef8217051208c412a419d83de06741ed824c833b354c1f1907c819f02bc002854b130a18142a282aa815f033c002819d015e2de487485a30a320e641cf91e70f72005c1ba8045062e078a057c0050a3a147c06d90c9006a2ab41ce83730a9e036c8648035073a0de487b81911e1e13340ed86c30bce1ad4357919110ae02bc2ca85f5068106760678005033a43b435486af0f720b1c06d8398833b00140ce8337019e18141cc877b1471067606780050273153c2a88398819f04e4067800513da14640c8872b062e089a0a0c6890e1d04e6067800502721bb44f686050ef61cc43248317158e0abc0f78eb304e2076c0824139819e0014339835113da0c5c1a386050ef61cc434486830c9204e45638611071904e60b0861b0b7a177c668818504e23d9469a90591ffa2e4413980931365033e002854f0a961464002854f0a960ebc2a886f70d860c5c0678ac705921aec357813d0e0e2e0c0ce85c4819f0d1c18b80050a9e152c1d786f70df60d4436182b9158e0b242e386af0d720ac415780d7028204e409e884506d21c1c3ef81db0e521a1c30d85f9030a48ac3c380cf01590b5e4c9896913310a06454892911a623cc553891284eb198c5ad40038392000c3c3876e84ab190432741eb821207ac643408b9d560f7474a4055871e26a2014cd23078a349a002c055000a2acc54c82951291001601480050e0e0a5c41c400580aa022c0028b79158e0954164415f8c163e6a002c029011637c40028055062e2b1c164821d0d760abc06e8d7b03c6256c2d286ef0d860e142f6913123121902045c029000a01540458b7904ea0a045a68317158e0b2435782af209212ec54f90b3193a2d7c30b815f04220a542fc8bff117204a4155c57301963fa483d428189720b2213ac08b00aa0b2425c83468197195448c847711d5022e014800500aa022c0af8ac70d76185c06584bd0df605843c385d908e1032e56382af0592037418b8d7b0d5e1aec377851f096e1cc432380cb04622444135c3850c5e17e2065cc35042225040c58368811700a40f280050dde01541a882b90dbe303c8e68317158e0b241a385c70d761ae415780dd096e35ec59a823312d6084442b8231011602c63c388c881170e1405889470c5e022c169874904d60c346044029800a1bbc02a86c3062e2b1c16486bb0d5e1ae401486430386464412784b709760d1c065861b1061032e321866323e100a602a82c901ba2b1c00280290196095625c90490f19032e0028029199a24fc56386bb00aa) (q (ReplayFast.packedGroup 6 0x2dd40338369041e0984028c64700a1019e00f804b16ea019c1648005160e0a3c10480ad1b6e0d7c03b83510c3e24fc1cc8055068102b600f8ac70d5e0d9435d800505920e942eb829d00962dd414782090d86019c5c186b9160e187c49f8055015a35b438482710036377c76b8e951a72405c7d382cf011220fa056c50f181a0dcc626404b80ce2b1c15786af0d760b2400f8005160e02b41b4824f0462288430f893f020a012c43d40ad80ce02b41af8798815b019c106836480cf007c00280ad0512019a056cac70d5e1aec164836907ee0e941c685d680cf007c033835f018202b400f800506722b1c15282c9018e2c1c191821b142615b40b8914709f22cc40978aa30c1228ea097caa3044d030603b8004815b00146db843306be2b1c35c86af0d760b2436186f900ee35b40088a13245615b420c89af0b2901de287918c80cf0b24563801f186a1abc35d8005160e0d941d2818b0bae02141dc8322803f007c031c6b5158d016637b86f10dea1bbc07591a91981007e18b8067003e016403185c3184630b2031c00514721ba403186cb000a1b5456382b10d7643a43248ba500ee0da41b18819015a059c0e0897080ef001436a87dd158e1aec8748649174a0a6c10180af03ee433c1984063800a1b543ee8ac70d721aec87486490d8618fc3de840b015e2d7a02cc00500ce1b543bf801f00c601642a18b770e8a2d9c2b88a7b14e62cf202cc067000a1ba403186d50dce007c30c80590d9601da02ccb010c9a31a478c805880ef001403386d50dce018c30c801f000a1b5437482030182308c3378363052a29cc2b1819705922b1c5c9911f00ed030636a86e906d20d9414a866f069e0c741648ac71726447c0ba80778d761ae4118843d137e13da031cac7003e019c00281410d9e193436a86e7181e17ec3bf84f90dd21aec15286b90182093c0ef8b7900c60b2412f80c7044610f41f98bbf18de137c03b8339184604bc1268905122a2aac24285290fd61f942c187150fe614b4265843e849b23ec437832b063e1ebc3f48391095904be44a808b123a04bc23d8391087e3ada03bc2c9018e00143bf84f90dd20d940bc807711aa266c21f891d025e11ec1c8901080ef2254097839100ee0c543c2412f95a604bc4ba41df800a1b5435c86e90d8635b41644141981e106c59e879880cf0c5c03340ad813e10f2033c2c9000a007c0ef80ad06d2019c29083a506c619245d28ac70382451a056c2c9028202b40028067055905060ef8291052e02b403380050db20ee486f87bf049a0b1c0a086bb06ca148453984f0849b077c14880ad003e384400283b707721b6414886490d862b1c35d81f32312317412e41df815a019c0ef830b0591077e05681df00ce09341c6c2210bbe085a0efc2c900ce02b40ef830b800a0ab656386bb0d5e09520efc0ad00ce077c126cac703e6187c1f541df815a00141dc8295051202147088ac7000a007c05683b70db2019c36186bb0d7207cc8c4843d0a420c042ec89bf0a8615c427741c18c920702057c291015e437a0e0cc070d1d02b60338ac7108e0012033c01f000a153451c8067015a1ef42a682c9158e03740f9843b087a193432281de815b0edc4ea87710e0901ce1db830a80cf007c2a68a3900ce01cc30e878d155a1c3a039c54d1472001430f86a713aa1c12033c01f0a9a28e40338a9f155a185c3874067803e2a7c5568bcb01aa037427c854d1472001424686c305723c8418589d5055e0e1420782ad043608dc039806704221c3a033c6d906a20d8c2028cff0aaa019c1b481c102f22534515832b0b1101ce36c848d1bc6071a00fc317015a007c1c680050efe137c36a86e70dd20b244bc801104060ef460785df16be001437486cb06a20ae4039835f049a107e065808b811608040fa8f32849b1b7c138824d20223d8c27f8fa280e7001437482c912f200cc00d86cb06a20ae403989c30196022a039c6df04e209340398d32883708343cc438d803e001436a86e7015a0e3430c8ac70d721ba45c982f316be0b24374897900662b1c15886bb0daa029c1018de321e208cc323855304be15c433b841e814f1b543738a81014e1e621c6c6e9059225e40088ac70d721aec5c9877f181e2cd414a828904621b5410180850cde0e34327841b12d6154c2b8841f89ee42e429e438d801201c437d8571186d095629089790022421c1de825509e1076e387838d0f19007e00f81db015a0c8e30b8ac7043a0abc0f141db803e2d7c056800503b60edc185832307320faa191c005076e0c2c14a83b9010a1b6414486c30ba603c456383990d76462429090030646086c63a868d20fe41347f690730c4a2b2a191c0710c7615c437d84ee8617275438282af1c91076e0ed80050db21dd456341db803e00144ea870505620abc72480110db236cc3618b5f015a0b2425b84b91d9e1c3c10881c70bc23a02045cce503d233ea00fc01f083d01565638105055e076a00fc2c9015a007c30e89fd000a24fc56386af055e30e4082830b06e609341808fb91aae414426f808b05a6015200fc9fd015a00142de8323058e187c35382c7127e07cc39c84df0626032c7208fb9003e355a191c0ad000a2b1c157861f064630e220fc0ad061b1484801830c86470edc353430b81aa123427684b9061502b618b80ad000a1b543ee90e90dd2) (ReplayFast.packedGroup 6 0x22ac7f48abf1f99062692381079cc2084c0d640b7958e01bc1578e49059212e456382af016e384408340b785922b1c25c82af016e041e10b81e3000a0e340e040b7800a1ad425c82af01ba01cc16681c1016e044c2888d71078102de03984b709720d240e0837b076a0edc64e8b0908860a0c9098fe9031101be00286ef00de2b1c16486470d761abc35c8223022a02dc4bc86cb002200cc083822924260d2412681c1077e421c8a3424d8f26400c1134229869245648ab835901060ef43c990032426089e18d8d28820f001429081070437303c21e87bd0381041e29081c1041e184c5f38106841f0d2490980cb202240c41f18d26822b050c3089100816f01bc56386bb055e0b2406e8d7b02821abc002834905621ae43238199041e086c07f8573016e1e4c37592131fd2045406182110afe2cdc46642238d86007451180a50015086e1ac837b07660edc1d8420f80de0b2432386ef096e1cc2106c5190a421b543ee420b8daa0d62104d00903a20302101c615189507de3048601124107ce30084dc83bf0cf43de81b0839b1bbc02b41c1869205c20cec1290a3e2ca41554189819640ba0a0c0150a82105c39140b7869204a428f9213018501ce03f82a080df1bbc00286c305922b1c05b86bb0d5e1ae4157834900de25e4365802f00e6190c31f87dd0a42400c0a087872426404c0bbcd290796407a0a0c7dd10ce09541188c5c80e701bc36582c9000a0d240398519075e484c80980c3078639f2061c5731fd240d2039c06f0d960b244bc802f002200141a48ac7055e1ae435786bb016e01cc03f8081046203ec06183c302820ef40b8d2130051050600283492426303c0a040c39dc615dc038852109ee19bc4e78613043901ce1a480730786484c06181418a42400c065902c819f0a848e9407380e603ec771852101870a8459a4073810608c415080710442030c10b406f958e0b2405b82af1872033c09080dd0d721abc35d86ef000a1b0c03986430c7e104c20790a304ea05048ac857302ee343403783490462078c5cb86150a3e05c20a0c6c3158e1aec35c86af0dde190c31f90a3059236cc25b81c280e72b1c16480b7055e30e406780dd000a0d24039807f010208c407d8577018201bc0a08fe91156484c6eb8fcd048a3d720b8c2e9033204a45788f0713f215d4454414d9e023c4c33c8f0c82831ae43578cff06f60edc337864080e7001456382c9055e30e4067834903322acc90980730ae63fa48b18f1080e71ba416480dd000a0d2456382af02261abc37780731b6612e4014412f846202c2089c617020b078c5cb40ef925221dc485891311e618b445440d19216246c481892311e613ec49640cf882e3272060c6b9014e4022004c231001102be20b8d74815b117432040a7881e0e22025c5ab0c81008e5678536803f2c7c585855715e90076021802f0591002e12c82610c8e03ba002c005059247141b4800500160b22002c317000900062008000800b0074002872b0312284c395400580c6007400f80050b86012c6164005803a00140538795003e1b0c7008399174636c40118017002a004424b861917e20edc1798ecf08c202b40c3818d14ea43c41b140ad8daa0da41b28a7b051e26045cd40a7803e008c00e86c31c02168c1864023803a00146d88ac705122d4400b8015092e168c357802280ef005436c88bc803f007c00e836906c6012e0c6922b14e9008e59a821710ce177c30b401f84ee007400286c30b460b245638db1018e034406b86bb0d5e1ae41578231003e0a5c14d8b83004607cc1d983b706f602146dd831d06b6061c0ba867102da451c0e684f90a422ed4373806b0bf6012c03b82d7014e2fdc4b482db1411029e5168a190e02283203bc077036e270c66f4077911e25a4442404b84e2012c033c38f07222822025c38f072206dc4a18ab480470a5c43380af0dce48ac3448844803f007456386af0d760b2406b80d11b62168c00286c3003e1b9c0118b830c32029c7304023803a2b1c35780050b4636c416480d1003e1b9c3bf84f9055e08c435c82a504ee079460782950422012c1d181f307660dec26c84df010a19bc320814d030e0d9419c816d0bf6031c092835100ce008c3b0807708f63c547eb8ed31f463a3c699809104de082a03bc92712d22402011c02307bd019e03b805580ce015203bc391142a2a8c56a402388f61a0441788350f9a201c1f8858b00461cd2033c077144e2d14586404b803a2b1c35780050b4636c416480d1003e1b9c14a8c0f0bf61dfc27c82af04621ae435d80c704ee012c0bc8187074a021427b845f08ce15543208385070e019c4b08077144e0ca446540779c5225a44af406780aa019c194858880cf28d44b48a1a80ab210c514881d1629012e1b2862309ee05d453d401f8d5e1aec801852110ce07cc1db8617033900760318317003e044c00f8005009600740c590df0ad6302c1fc835f0d86072414b8b07158e1b2c35d86af0bae0ee430d874100aa0c4c138887f05a2405a00ec005003e012c148807706ca1b0c0e48297160e15f41a88ac7142636dc91586bb0d5e1ae43df856d1b6a10cc5c18505228e033c0f984f906b6007402a8894803b2e1c33985fb0d0e019c00e88d511de2d043e283dd011500760f4801c80cf09c4499888f10fe0c8473d82288097007c1648ac70096))))) (q (q (q (ReplayFast.packedGroup 6 0x4e41cf8017002a0de419280ae83370dc46d880a78b56074405340c3800a0d2403180eb000603b42a886c303322ed40a9866912ba435c54980c30872000c076813900c61544002819b1b62051c00a8377024601dc15640c3800627b46d880170022169c76783850a36140c24e80c280c703b4001806305b21ee435487dc85b3000c00280ed1b62103c0a9837513da2a4c0318649069214848018c411769018e00180051b62103c206801512ba435c16c806317690b660918435033646aa16bcd9f0fba1abc16380db04190ab62a28fbf0a7605be233816e81db03b40018ac705420aae2d1839885431aec35c829b870a36c2080c5ab0c6503b608080031b62005c0768a8d08c219bc6078101000636c456386af0d6a0dd44f683810a42088c0b0428b8a320a6a140cbc114f1040656380031b62004435782811b66040400b828b06ea27b4002834905370ebc143428b8c6a08da143c00502c209745118711042a084c783883d15e227d2140c6af000636c41ba89ed05020a1c230851b0af215cc3ee841721ad0a1e35780031b620dd44f68381002a1184433820d0507303c3374281800636c41ba89ed0502146202cd03100b24082140c6af000636c41ba89ed0702005400b84611002100c20e862f10ce0834607800884eb2b9456e8ae084bf097c1e683e71a8d097e6ac83d520d9097612f83d304ba41441e6904284bf23dc47c904d079e40fa12ec3d9078e41aa12ac4170709089e81883d120410896696901907ba40ca10ec61703f2265210dc5170a0615cc00f9034841f2a4c90480f50c160e4425687eb0fda1ffc42486e30d2a16ca0cac85518e642f440483910fcd03d6549850b2411038626e90bb01b903560f1821c819b137485d81f301b902de01f9012815f08c41c4403f871e0e4455b402f81aa2872005c07f019d000e001801d007e31b401780030e224634001801d007e002c6364059878a405a019c3cf07924042005c003003a02040028f771446016405286c300662b1c35d86af001500ce5638003003a00bc28785150a8e02040028f771446016438886c30d760ac401981c9038616540a98f250e460fcc454887711e60e3c07a40338006007435d800514461b0c01f9009056200bc388807f0102143c0198f7700b2151c37e85950c9e02bc79240338a8e1b1c019406f8e1e0e145f88616800700141a4802f000602dc0378ac705921aec35782b10d960d1c07080cd2426089c30291470ada13b4231908705160e32066c1db019a165a037c06f059105c673e901280df000c07080b7005e16340378b070f2603841df858d02c104568138fcb0c4a40e206acaa315bd01be002800301c202dc180816101aa065460d806e81ab02dc00281610602000c070802f0d8642842cb80d508c6421c37d853f0a9243041dd85d30832138c31f8255158d01be002806e81ab02dc2cc802e816f000c06a82c912f200443658005005e02dc5838c0f02e102de56386b5022a00140178b7509f2057c2fb80b7118e240a0edc16507f1035606a82c8833b001490941998dde1a8a0b8c3bf038105063788d5c81ab035400282e909f2000c56386af0dce17ec077c8c7120903762ce85b30b5a0e44537833b152903560018225000a000c06384f9069200bc36180d501ba054c54982f51252240c0e48f9b12d103760178549000a19140e08445087638441c687bc81ab000c27c8005018e0ba405b8903192a23ca05bc60b1605000e0018347000a00bc00182c9158e1aec35780dd0a8e12f4824835924260d244988e5501a9000e001802f000a14540c48ac70d6a151c2ac4003805e000c05b89ff058d02de001802f0a8e001436180dd1bf212f454d839d043613341b98375016e065407782d90b2503be11883a50436151c1a48b070f52078c0ed86170386054c14040d5a05a34a41e8901e816f000c8c6802e80070b2401785150a1e151c002834901aa12cc25c80032236163c5108537016e054c549815300521e1c21e80ee816f1b0c00281c300df42941a48221042e185c2ef8170800712e4259802f0a2a143c2a3806f000a1b0c01780030386054c2ca81c117ea46e429d80ee80e7165476888de80df00bc28a8ac700de00140c4406f8a2a037415781132012143c25c84b30a8e050400281c1076a0e3403980338af61652017c02f059200cc4bc8ac70d6a1aec3578223022a01bc76686cb000a0d240cc820f0bf63be413b92130bee032c78687ab0e9500ce0178ac70d6a1aec3578223022a0abc16480dd187200cc594821b21da1aec1578113016e067210dc3a1193902de3578e24806700bc1648ac7055e30e406e86b50d761abc1118115000a0d2425c80330a2207041bd8c9d0ae63fa4909902f202a0f746954033958e0abc002851f02260edc0e0402f80de00bc002815324260d1c45488d30e0624a2017c2c9016e00cc0178978806702dc03780050a420a1c11b86cb12f200cc12e80050435097610683492426032c7ad8dd51f924044122806684ab0a94127c153242622a45518928816f001405b806f02a62b1c35787dd126109363698dfc8453167451940b7800a01bc56386af016e43b40c4c153126102de563806f055e392416480dd096e02dc00e8a230d6a1b0c35d86af17f601fc166800512ba02941578189069201fc0f18b970c2e144464580232426) (q (ReplayFast.packedGroup 6 0x9400185d90bb636c46e78011160e0ac435a86bb0db215742a586c3006601542eb84f70ada2ed409191ab144610e421a806e80ab0ac435a86bb0d8642e40ed80fb028e435c0329189018100ce1cc86b90d6a1aec36c854b00b2118420e826b0df9009e1078028804b000c6d88027004a018c0198055158e1ca45464055800a000c01282d700c6009c01981531526005c1a4823700aa0e1c1ba837306f2019c595859d0c02023c5524067835a17bc1268aa1022a24a202ac017046e00140a9834913da080c5498055035a2b9c1c88b2b0c02405a02ac5030a2e404c04a8fca8067190c2d580550c722b1c6be837b1bed009e0128063000a17ec30a8611006601540a98027070e2cac5d3808f2175009e01280770c92000c00b8033000a018c02a823702a6009c30a86110bf60d244f680cd15ce0e4464d837b201a00a403385cb04263e4a066d0191fa202561c880b880ef005c0018025006600140318055046e009c30a82ab00ed023e1948a3e80fb408c81983d11a5901de0a9834913da00fc8128fc480cf280478f8b2280ab004400a80170c8601f2019c6110285009e00286150c2217ec54984dd02a6190c2d5863906ea27b407a9209188a43fa012c01700c600141a48003004a2f7c0a980331d8a07440138067070e04e41b9837700aa087403b81f7011d01de1a4903b012a3f4202ac4dd0c020152033c063004a000c013803300ce27b400b8bdf1d8a0744002834900ee09d41c890171f8a0256300860913922c8203bc005069227b481d90190722180447e4067800627b4031802517be005c76280270066001490484dd072207cc82e8ba700ce42ea013c063004a2f7c00180171d8a0254019861706ee0dcc09c80770bf60014013808f80ce09d446384f90505009e5ef80171d8a00141a481d11fa20dd40758423024a0ae40f28f5f03462ed421c8dd92066023c0138053048a133a05cc96715bd025605c8003015e018c0128bdf002e3b1403b81d1084600141b58349019a40647e2900f0c4a09bc22a84010faa1f5c91f878303ca3d540d1894f045a3fcc0df82151a42404404a803c819b000c031802517be27b400b8ec5000a0e440cd40b9819a000c0318033004a2f7c30b89ed00ee005c76281d1000a0d241c0840d01ba1b5405c802881bb00141a4800313da0b248ac828a8173005400b8003050202e203bc5fb0006005c012806317be3b14019800500ee0e1c02a4077800a000c031802517be17ec00b8ec5006627b4904839100ab13744fb8ba70ffe01543e1823f065d015650287c28067018c01981ad004a000c0028bdf02a60d246078a9300aa0dcc4f685030a2e2ccc304903680ab37dc5634033804a000c002806317be054c1a48613152600cc0578373076e0dc44f685030a2e074408a901307222b7a019c0050006018c0128bdf02a6184c54983490d8600cc09c837506ee03ac70081d1166601542818517022a40b423d8b1680ab184c03b40338c26169c008801713da00cc7678385093a086a019c61300220054206821b0052084c0e3402580aa00cc1b98025000627b4002806301ba06741a480e10c1218045628bb9161e11d480840e1a02e40ec1c8827481bb00cc1bf8003015e005c03180dc80ab00cc1bf8373000627b40578063000a0d241db80ed02a6303c281851701e10096002800300660df41b989ed00c602bc105825d004a0d240758ac70d5e088c9098349044a09d41c880cb202100960018063006602bc1b989ed041600941a38616804b000c0318033015e0dcc4f6820b000a097430b864f0bf60d2407586c309f21b9442e80250dfa0a94070805480cf28141978653140101561a489ed0592031c09e80672022405402a85831e11019e1c8838f00ce2a8c55a40e193ee0ca4070425d86fe03b2105c37f06e600141a483b70c26140c28b80ed02a603c6549868d205903b600b80dc8067000c1558033019b2b1c02cc6bb13f500ce031838301da0974001837513da0e0400b800500b200cc56386b50d5e088c06a40598702001402c8ac70d6a1abc111837503810166076800306ea27b41c08059002e00141a48237019a0b24141820b22b20a1a066c0ed00b2193c031838304ba000c1ba89ed0702001400a83490d861b945cf80cd050200a2076c00306ea0e0c02c8063000a054c549834901da10b48119033078a406202cc01700c616ac02c80dd8c72012e1a9804a80b3037403185ab01e20974001837513da0e04377870f00b22b1c357822280b30014019c349019a0164019900d07b64072066c9f70652033206ec0f101ba0d1a141c2c904160eba06ec0f10bf6018c2d5825d06ea000c4f684170702001400a834909f21b9414082c9018e00a490484dd072232fc06e4281803a146403f8c8d22f109763098c4e81e30dd4031800301e227b430b852104b903c61ba85ab01db03b442585ee81db27b442585f904262a22031c0031b62000c03180af08ca005c1b9837f13da03b414080f10fba1b4c33840f1800a054c549837d08ca0d2407883b70ce10a0632f81430c6503b603180ed08ca0a0a078c2ad043503b60768063002e273c0088b9681db03c403140af86f636c2031c0050692000c076806301d6300405740c38f861e1454b87ff16b902be03180ed0006030c0578c0f0cd1066e21786f30f620a02057c19b16f2) (ReplayFast.packedGroup 6 0x184439d40ab800615d4523406d851202ac10b403b83a20c5c858803b03a21b7c10d803b03a20c5c03680db01ae24bc45581bd1caa181a06dc1d1062e2302036c1d1062e035c0e88317041639f43868f8d0f0a241201dc1d1062e42c40e880ff0c160c5c14b820f01b6080c036803b115621e447a8925121a0ea40de838f009e36b47a68dae80773fac3358a4714a606b452f838f0752202c409859d0fc61f3c2e7803b07dd080e0e8831701b61b7c1cc851d0c0a038c3868e7d1c5d03fe34284eb0b86062c0c98069001e080a06dc1d1062e0824107820b01ae182c07f80db1f1a22ac43c890516c6245206dc0db0e1a2944523870114bd036e06d850b08e6290a07fc2a30f7a03fa10dc289186a086c5ca821684370a241fa80430fc230ac12c420f852e1844702420b8a1e34fa104c2970c961a141d58c35103e0d14101c239106e17020e8c1d1000a076a0f9c015182d07c604a82fa83bf07a413841db986629020e8c00305f5073625f8c5b09a212f2085c5a90215071e60f8754818b124406241c18c1211ba0dfcaf308e1055e0ab91da835b291c2d68a5e82c7058c5fc41a396e6095c7bc41138656218a01ec567007903762e18c2d218a027c53a401d8a8e123c06e801d0225067686c8878822b1b043778647104501b65a48263235a01b43ac811483370adc5bd41898bbe0b820c0c305116d05fe36e80f709323b8a07fc6dd0a7e03fc3a28b4e82ef12b45e9876b10d905c62478759053a008a0a9c6b70d620d2a0a8cc3f117505367a68e4f08d1050e0c59126819f123c2a080cf18cd05062a7800d01b2052209ecd4516e504e61938a64826f06442a58b54825f059417541158a8e16542cc850f1e49044e06e875882170acc274410785660772082c57908ce1a3a080caf70cba123428781a91ace037a07fc53f13e503ee0b98bf881eb061c89340f18ba20da2076c50d116d03ae144827a81c30cac4a940dd835233aa06dc50b1495035e4a2833506662182067c2cd0045033623385928183000c80088e4812b001404a40b78dc20212058d00705e102be2d291f08137361c7f2409988f2239a04ac09506123b7204ac0031101023e24289c681131434450407f8c12231a03ec549033101e624e840d02fe04dc57e401d803a45cc6ba407783a60022039c7c70f861fb43ff85b90d3216742558ada80c7018c00c406f8d6e16ac57d406b9b2a380c00340679e3e28da031c49d04a9016e13491c680ab167448f4003862e000a029c4670761012e32281cc807b07c404240338b0a02c2017ce9319620f2c74f402994d61a2a013c7bd03be005c0804025804e00940bb4027a01a34841ea9012804b0f841e38d22803b393c74c8cdb1831002e57680330291000e0028349000600942a586c30016070c0a98ac70b461ad435781c90fba2a4c00e83990a3a181405b401d800600942a5800b158e1ad42d186af0fba001436181c302a62a4c0e48f7917ba0a9435d834900aa0f940178ac70d761b0c35a86af17f61f7415786b90592035c2d1800502a619cc0f2839907223d547e2900f003a041434186892022033404d8ff2803b0a6c1db8db08017000c6d882c9004e004400b8105000a009c014804b004a2c1c005800301b6126c01e86f1002e00745638ec50d5e0e6411181c0807b02bc42d8fbe803b001401380290096009458386c3001605040019213002a126c0f881030a460dac00b866902a60d242be81250572079411b864f084610343509205078204dc099803d042a084c00e808700b6014c033818100c63bba033c75f0eba1e9492a8ea502160c3a031c14d1e023bf41288f0a80b73a248198fd11e26112c7c0815110a5014e7418e791cae0a643128357140500f658383c10c9e15f409281e5084619a401e8f5b1eae0f4466e403d80fa00f46838d251996349c644826f0c4a0264426403d807a02440448d9c807b008401e87190e361eec91188d900a60a1458e400b85922b1c01280030a96012c5838067002a005c0138029000a018c762800b0246016c0674063804a012c35790ed00061ad47ee86b90d76152c583806701b600a40028349004e04940f2839900e6484c327813b04760e64334822504ea018c3138dd107ba3752031c39907223482025c027005219a4002815306922a4c10e4029958e018c00180270d7236c400882af004a152c00285a300961a6c104812f07320a8420b92130052019e00e871117c100a61cc83490051012e025800280c7000c0128b070097009c6d88011055e044a019c06b00fe048a013cac70592009c00180db0066001460786050a3a0d24909815f206d009e0018db10c260ac400283490066000c07f8027015e0dcc2ef85d913da181428e883d00ce0abc35c86af009647c2013c2c9000a184c35c86af0006031c06d80630bf2084c0c48bdf004d018e30980330006036c28e8605056203fc00283490bb620f4031806782a6234a031c0030c2600cc012800501b6031c2a586c303320d2428e86050732083c0b84033958e000c6d88003004a1b6435d8033056206b41db8de300c60044104840f00f1018e1db81ad0d6a15742a586c30732178402c4055854615946d8837b080500ce0018db1006600140128b070006157415782a500220edc08382c900aa2f7c762824e80ab031c583802787320d2401340338db2))) (q (ReplayFast.packedGroup 6 0x3f1c73f4137960e1b5c5d08c0f0d7e479c39584f3197a0a241088b9d17d22dcc09b80611826117c23180451ef207fc21c8299221235bc17842998d7e03f40c782de8517479c3958cbd05150a365f4836285170d7c8f78be880471adc884874700450a1e2488bb2850b28fc598898d021e299a0a4c493096212cc0a4407b8dd21b5c248807b153a3f1c178835f18750a0e0ae82ea80f3123c65e86ff00f2008c1ca906282932384030814885031914040840b088109d65838ba123ce13cc65e8211026e07fc01e41f983f2185c722426d844a029c136839f21b509b6322841100c22bf209ec1190c7a216c2bc846700c604f41ce41b39592085a0d7c6ef0566074c0d781b284d7295457f8a250b3a115a128cc2105dd03de27983a68187094406182510dae346407b90ed04da145412ec90d125e082648281c1124903de12880f704b907fe36b86bf0d6e1aec25340fb8e8e03ec04440f784a2346407b81ff120903de1288d1901ee24bc472860904da249413589db070e1fc427c891d18620d7462a40798eb2123c2a086ff01a6006420680790a76082421e426b90161f8c49582ff1219018e3ac80d901a6039c03140f784a203dc061cb0700061ba448288c10186247207bc2511a3203dc1368925125e070448641ff923a07fc49740f784a21b5c07b8269a1da145448240f784a2241407b825d9fd2247468c890d125e140487d40f784a209b436b80f7124a180447a85ad071e204c3e7891d2106243207bc48f01ee1c948ae86b90e8e43d417741cb839622fa12ac38f0ab616b2128c0031f5107fe1c881fe821f06f4087424f8c0228c2126c59d2289091624184fd1b950256193809483db0c9c19489f080b72b6c5718a4f143a16742fe805a833b0e6428b819c81870e440f640678722030c300806681872c447ba83910a0e030a057c6db03ae02ba0e4c1c90cf9086e24182bd192507fe3e388550fda20246e086990c1216ca0f6c5070f0a0b0406141cb94660b0438541c990560bfa0e2cde7149d067601f85030333050482641939ec23d8c1e8874883030e3c41340898a8202220b7c64902de2e140c9416f8c9202142f2844082a337fc3e08df482832b044b28b1a82770aa40ce40ffa17a47441608a5c81ef1c940f6816f22b9019e78f814100cd03063e187ff1066088c52e4089891e008a029ca55134e2c12025c6450e4a1044029403b81fe0014060803b23b2022407f80c109f23dec01d804b01ae182c455870d022100ee07f80890096182c06080f709f23dec01d81810a8e1b0406b80ed18e606640a840f781fe022406084f91ef603dc72a40ed837a3c6a044c0ff000a02248eb80c08113030407680c10276012c06b80890c1606f427c8a691ca21fdc111413b818204ec025808882770304076854f0c160ccc0de84f914d204ec3994181912e0c1c43d41419ca222ea060c04b0c1622ac06088c0827b08c43f7413b818e088a088c1bd044504064638a5081ef1b7432e8af701be0ad407b82f103ae0402082c80d03fe37a45d540c18666072a057c6111891012e02580050182012e12281052162012c05782211cee191c11c8a2304b1041614490b080b3101c1da8058815f074c10c405f80be0502025c04b000a0304025d0b1009602bc325824d01eb05ec06ec24f098902be02586df0c2e075c12680af0512479c36f821a80970934144804b01ea13ac0d580dc81eb09340258c2d068a170c325828900761a1427584c50b9a444c0888251049d014640681ac8097093436f861703ae012c02880af8c9a1312028c6df0a42400c09d404b8096093436f86170d8212340eb8289098a085c37a8647144617a411c82588097012c07a804b00a201943268c6914d2012c02881050dbe147c3bd864d00060604270862b015e0a340d540af80061b7c3058617155e1b6c0eb8c5116c2194442080af0dc6298434b8dc880a3012c02880f59ad60932028c04b0dbe29a428f813d051203d402881c90c96170c0e284f3010a010c3bd868509d613144e9811104a31a9437041c98dbe147c534813b873239f4065904c80a304f414486df0a3e012c02885c3084a14bc09d918080a3012c09e82890dbe147c30b86db03ae1094069908f00a2131209ec6df0a3e000c30588af030214242b0862b0aaa19847f44105842a06aa025c24d0076193402581d70989012e326828900061b7c30b8c2d068a012c07186050a3a1c345c68b8f03921bf408285431a81012e3268d4d05120d440f2823b1a5e012c8c08b85049e288c4c0839b0eee1df43a6873702b604f2127c9d30d09093600182458dbe3ea211bc5470cb506060c088da845b004c15981d3211d014e02986388233151408c8b3a844b01943228c688447215470f8a32843b0eec2318c12841710f409d8bd68413154421c8df2840706e445d41db8d5219d20e8c58312d904f6132911c826f04dc09e8122833b167426941939a9a3cda0bdc5c1185a170c332819314e9043e0878aba807700ec07fc6df01823ea204ac32b12a100ee01d8095062e42c204ac03b012a076a02dc1bd146500ee01d8e4d00b60c9c02d80db8006044a02dc60b00b502ae32180da80b723d4055823b007603fc0f2891d125e21e4123817b033a016a055c0ab0aea28440e5c1bd229d016e401882d0f16072c2c3805a81ff13ac01d80dc81b7) (q (ReplayFast.packedGroup 6 0x231c389882d00b622ec5248a4d0cfa292a02dc713105a088c0de8ae51432285c33e8a14803f1e1478f91d115b1002600080c30076002414b8643003e13cc65e88370d1d007e68c800301c61d8c00f8055a006148402a401f9a32000c3b180e3200614845c68751003e018c2e1401f9a32000c3b18d1901560a5c001801f0bf60b9a00fc0c100e20712004c0090186007c07b80c3003e000401d807b00b600fe8018521007e0e640cc407390aa20240398f7514c6276c7a38a4480b7030c00f8001001201ec01d8003044a029c02d890312461f44491859d01fe128c25081ca814f154432280a70a4202bc1a2817f024643745ff8085081611c2057c1d70dba44cc17680f902d62a7414d91fd042d016e0618001003e01ec01d8003044a016c0ea807080f704945d090f316b201ea04cd0bd146616740c0408990aa2024044818110660b040d64089a17a474416088c7149501ee27c85fb06a21c4c401882d118e23ec04c890080df032c7b1401f807624c4004801f092a1b7435f81af00f600041cc800301c639f4386806e80f712542a18725046608c405d401f800200ec00f807a80e7030403991cf072617fa03dc0030ec6400c481807787221e1202fc0030ec6038c02f407190aa1e6c03887c70fda03041358aab173206f456b406387560d1478c819680bf400c29081f8803f000400180e30186303c02f80f300c60e6473e801f00df032c716406386ca0d1487984f9174217ec1b4827717d2102c32281b10ca21c4c416867f118e2b9202fc0c31742303c000800301c600241a881e5218a19bc02f839900c60d141af8c05023e39f400f8e2d1c4637ec7198e3102b6252a031c14106c603e410882ea80bf030c60790c50cde1afc00486ef000219145ef83bd00be0d141af86fd180a065c2458c4701461f8432290c50cde000c07181b10862018c01c80e680c7191403b821680bf030c60790c50cde2f7c1de8009028200be07c8169033e1cfa00fc7db18ae099a004c0c30012007c2a2802f052e070c2798cbd0d4a02da017c03b000214e40ce80c30002007c1368008803f000429c85030a36000c071803b0ec62e34004801f0c8600bc02ac03f099100be37790ee803f000429c85030a36000c071803b0ec62e3400487510339002600080c30a72140c01d8009003e00bc3838055015e034202ac5510f8e1fb43fc890309aa244a017c1790a72140c00f81d2801314e428d85030006038c3b18573003e390a000c0c30d820a946078d190dae1ba4116800902ba0d1411c8001005e123c04481c7173e193c1448369026a0962017c001018605741a282a50dd2002436b8ba11a3200bc02a83690512084432782a103e60bc202ac0c3054a303c68c800102ba1ba42b980090cd20d1401784f3010a05342a786d7045a08e41af827b0056193c02f814f11c100be00080c3054a2e8401784e70dd234641a881e500760b2c031403395f2063c07e402f818605741a282a50dd23464000803b0596065c051835f06a207940744001818605741a282a50dd2002436b822d181e1b042a68001091e01e40e380888003153421180c3054a1b5c374822d0012057411c8345174243cc68c8c0f06a2000c0f2803b059601542798149010a1bfc223802f06d20a24108807b01a62c9c85a801906d6101c7f4857306221e8c3d09255233a0004037859f006500be27986ff008615cc334822d068a1b041a881e500760b2c1af827b02ca06cc16e86bd040a063c2d78f8306f23fa401780c5027b0c448d287c0818b3b6c76a83cb1989015600480c3054a303c0ae86e9068a1b5c1168ba10d820d4400181e500760b2c154811f0b5e0314144821502a22c9c7f4813d0b3e01520a8c11f0ae6054457c8fe90ef903166078d1921e61b5c374822d068a047c062836882a315cc1888fe911821e848ce8151058201ba062c003055219a41a286c106be4314245827b084210f40b2839709620dbc54e80c482bb0a940ae80c281d315cc07441659842063c57c415d8dd20aac5d08365218a0a340b2828280130a948e68008827b15cc18887a1233a01bc019c033118101be76087c11ccd00ce0de82bb113a228444f84d31145002601982a50dae030c3748ba11a3200241a2813d00de0da40cb80a30ae60d440f2803b059603a67f4831101961e9c8058f7f03fa3552037c541019e0224074811b001a01ba09ec34506a2079401d82cb06be084410a802300c715cc7f4831101961e9c7938f7f1aaa1c7c36640238a82008c0674009974205743748d19181e0a6417580fb001100ce15286d701861ba411690f309f22e842fd8c0f0a9e2d6465e8233055608c4019806306d205e409e8fe90b122b0c2398b12827b1bbc360848f02e203ec1c3878103660b7435e859b1549018e2a786ef045a1b041af82a304221d1c1788ab1027a018c06c8c78855732f45d0815d05310aa60d4849083e71ad401541d38b122c7a038ca59145606f445a4009868a0eac041866f068a000c00486fb06ca05940cf82eb219a074c84b807103e61902004c66f0362106400b85ab00110a9601d89308253190c0428837188606c2057c0af0251058e0d0816282830d8c1b290c517d104a62b9801f028204a428f907a85470a2414a835f16ae1bf2150c54f02d603f459384931d72466214dc5a5052a2fa45ff82428533) (ReplayFast.packedGroup 6 0x774097829880ab004c15982508013000400480d716b201543748deb07320e44065880f1ec5015635f90f30dde2e84000800901ae18642d2800d197a14642a7805506d20d9419b8579053e02843d9814701b212cc09185e9023101565d080010012263c06b8619197a06345f28bff003e0d7c02d803f807e015202dc5a516b22e842ef8063037d007e1b1833701090026377800121e62e841a886d70d7e007c0928b590012169400680690dd201cc03b8b9d00f60d94033829f01421ecc072801b00b6107c1cc82711b2d01ee05f818d05d62a0495f40778b4a32f41b4818d17fe090c042407380d200242d2801f197a2d643778ba10002176c2ef81bf00e60cdc04283ff031a0b741b24073974200242ef80690dd2007c5ac800106d22f94038c80f00d70e6473e819280d31afc87986ef00121694006801f197a1b5c28c802b00d207fc5b882990bd21414035818d19160da405087b32356036408c8ab080d716945ff8085015a17e2034c6ef003e43cc004851900561afc2d2800d197a2d645d086d70002176c2ef81bf00c60cdc8df8085031a0d948d585332375018e36b90f30a3200041b48363031a0b740d38c671fd2203c029405f9dda07d466340559632279466b403f83f607a41008cf0803f1afc87986ef0012169400686d700aa007c03880090d7e43cc37785a5001a015400f86e9000235a408d8bed17422e7419b86d7046200fc03185d906ca019c2d8873f180a4574034403f80be0d9200fc6ef0dae1afc00f909703fe462200fc6d70b4a00046b486ef21e6146406783370af21afc57c811b17da2e845ce85bd06a200ec1658365003e473403580df00363fa4407803e80d7107c0a840558012169437790f30dae1afc02a806b00e30acc0ec80b080d7015437480e30d7e43cc37780090b4a00340008ba10dae0d8c1a282310236017c03186670bb2019c2d8873f180a45741cc80690f6e2f94035806d241a032c120406d9c1e384c1e28e0c80d70e6449a806b03be321a034c399019639f402d8f6280cf135c16f40638b4a17e431d864109b21bec3fa89be80bf16945d086d70d7e0b74310801e80bb48348c18c8480b7032c076808b10f5015687980090a32169400084f90dae0d8c1a280cf06d247340bc80518ae63fa4028805381963dfa028c58912d901360d485e2807f33a47338f350b923b0200fc5a50dde176c2ef89770c8246ec5039094801b004c0068015200a318428c400997421864000c03b0002002468c8003064e299a004c009003e000c460401f80020cb447240098002000c01d8009009a00ec0008009003e000c5d090f3160e17ec28a803f12aa0254193824501c100fe2a5803e803f000c00f804d83da0a248f388ac803f000c879801f01ae007607985910465002600080030076002400e804d0006303c879866901e613e402e8179064e04e452d847b0b160144401401d8006007401d804d917e0c9c000401d8012000411980f3064e036c09f87e08013000400190ac8003000c01d80c30002002468c8f0f003a1d8c026864b022a0372026c0c3000200247878d19000600ec00e8763046e014c4548d19041e248c3008929021e21da00ec0c30002002400e864b01e900760048d19000600ec45f80090076030c02687c710aa1fb43cd801d00063464036805b0d39007601d80c300020024026801d1aa1014e0018d1914cd007619c82970286346402f83550f3a1e5c3ff92312222083c2a38f0f052e000c0b78055003a04340298a2480bf34647a3405b9a3206f4107824f143a28dc139896880ab3bfc4c1404d8012030c0008297028630d40944009854a000406180090a96007c01fc28b026d007e0c880f30dde2d6413a40098dae0004583822d018643cc28a84f9181e1afc001800905120eac0798c3502f216443a18669047201740758259009a0fd4034821700220b742d786bd09021c343e3875702621c2c4ba4009800243cc28a80030e1a43cc28a84f9174217ec60780030012231c02f8111143d002687984f9174217ec46390f30a2a13e45d085fb181e1afc001807d0132287c0de81008003030c01d80010012007c68c820f007e192c06e403f8006019c573401f81860154000803b00b6007c14481ab007d007e02d80c3001200040018c0f174243cc33485fb09f2017404488c710aa1c4c427801f101220b43fe818117721f9c5a58ab880b700ec49890f309f22e842fd8c0f00120004001805b10aa2024463805f058231cc4198ad880bf22ec5268a4b047e27aa02dc5fb0006016a02ac0c300be0a5c02a8c2d0b86192c1a290c50916098202ac001000600ec02f8d190ec6030c071800900c60152036ca4f17d62872031c649052e346400182850bf61a4a02fc0c300760004004805f00c60eac0798345218a021424580a300d9018e0318c0f007d018e00180630ec601ca031c003174243cc2fd84f900b61f6c9068267032a08fc935405f8002000c0718009018600ec031876300e208ec144864d00be148480181d70b7a0d440f282cb171a2e3c70d8e2704ca073c925878f04fa2f140438e0910321bf2038c0090002030c01d800300c614843b180e3200601dc05c82351c41018e0018c0f174243cc2fd866900ba018c3ed920d04ce08fc439406389f2016a02ec289075603ac326896b01e6098402e881880b7)))) (q (q (ReplayFast.packedGroup 6 0x203c3978d630f72048c1cc827100d63af426f813d1cc5007e28c857300561cb43bb872f03a21df2005c00d21d2008c004800121e62f9400586e9003e201439787b9005e010405f803280830e6473e8068805f201426f806a803f002c3748ba100022f9487485fb131e31dc39787b90329002e8798ba100022f948748cbd0dae1afc28c854f003e201439787b900560594344815306c600fc0ee82dd005e003c8818c670966002a00fcbe521d217ec407872f0f72222c443888d04aa220a006c023197a04940048001174217ec87983510d7e007c020836906ca09dc5ce83370cda0a7c050806d0a72131c30c88050e5e014c00680510f66121c1b78c63024610f429184950b7e1cfc2ef80770116017c226818302aa160c5e140538e5e131c09284f909b6137c3d682e300ce1da406380770116017c2cd818302aa160c2da875b102620543fd87ed0f12157c5558a1504962b52020c01f004632f4004800117421afc5f280530c320154020836300da08d401f810b0bb6177c2ea82dd16fa401446e8123100a22ac035855100c21e7c6428069040e0f2c7a54055831a32f435f8b9f0c9e2ddc0424053a1e6007c28c402f8dae1afc00981dd0c6d009e45d81bd1331007e0118cbd001200045d086bf0dd2153c30c801f06d208d4085829f005e028402a8146803f009c5d0800121e61864011854f0dd232f400486d70d7e06345f28053003e00fc0ec85db0bbe17545be802f237600ac0a4864e804f2e8400086190046153c3748009197a1afc0138235173a0cdc085802f101e1cbc015864f00a60c6424380a100ab048c069814a80a732f4020c18d017e007a013c98f174243cc30c854f0dd232f427c86bf06d205e40c68be5046a0214085802f004e1cbc37e864f02921bfc020800d0be60a1c00c836f00b100368798ba10dae1afc15a8753001901062a7883b0e8e2da48cc402f8a9e2e7c03c864e804f25b4020858880472e840118009004e0004029802f0bf6203c06b8c73117622947d788fe80671b5c35f8d0105d500be5d086870d1243a411a8001005e203c5d08b9d0e5e1ba435f8001059600cc88685731fd201dc77a8ce91e863dfc7c28e6703ba0244137844f0026055c0908ec080671cbc36b86bf006603ec04181731fd20f046748f7f07a23dc2017cba1000217ec02b4023a1e6008c28c802700020cdc5d08619173a014c407872f01c635a400486d70d7e00bc24a80510a861d1402a866d00b605648dd8bdb2211016e2a18495150a094c39f82cd0bb9015617582ef237e0b340c481090aaa21d4437869f10d101461cc8e7d00dd00be000880f01c635a406b85fb023e42f414f80a102121ed2011c0510002009c6b4833700122e845ce82350dae1ba430c810b0046203c39785791fd200bc03b82a90baa46fc2108c61072e10f2028c027174243cc004805100a9015e42f887d10f6043c4474055800213e42fd803880a300046b4833717421b5c37486190af2008c02a811f00a10156000880e80a71b5c8628bed017e158c6b482ef05d643a40834027804e0da201cc03910f901467f4885f1112043476040418c52255a01cc88510be223c0648968805f15cc7f480528047008c2ea80ce804f002400090f30d7e2f94862802f21d2009c28c8039007e01c40ee872f001e005c020873d077a0d1433881970b0201aa01cc001218a00bc87490f30012009c28c80510ce200e2028cdab0916003c0ee807280730004004802f004e21ec11a8be500720144324868e80a30e641388f4904fe36b201cc0e300ba001c3ec82491c39009e5d090e9218a00045f280d70bf61b5c35f86e900aa0d1433881a1032e122c03a85810066054c013841d007200fc40281dd099a3fa40348f7f07ba33a201cc9bd101e2aa47f482e51efe0f747b3402f805e00045f2805a805f43cc02885190002002411a8ba10c32042c5f286d70d7e176c2ef85d500da01c439780630e5e431406b8ba10bf61b5c35f90bd070e00bc3278363068a0b742458b7f087900be80280e3005e015c01c841d1d9e0062038c0e3036e07ec100920d192d018e24a91bb06c5015e017920f11ba0b741b1405180022f9402d8001001208d45d08619021643148798be50dae1afc2ed85df0baa014437a864f06c60aa41a291bb18c2122c25984b10071014636b86e91742000430c85d5004e43cc5f2817901ae13e403688050e5e015c028402f9b56098c04f801110321084220402782c6033a004cba10dde00248748643004e00bc5ac802b00c62e74000807080c732f41b4818d025100be0048643174243a437786bf00c61ba401786870d9206c403990df081610545054073868a03e4175402f805e0da2034cf49040e337a017c063001243a43218027000201a45f680bf005d01a60008be500d200fc036c001112901a60008be500c61ba4071800921d2190c0138a9103ba003c00b8dab073e2254034870d00d901a6071805d03f6080464b4063801243a432186ef1742000487986d70d7e146403180730d0e2e7436481ff231218ec0e1809d00ae054c25b8573170e0e2c034808b03d624d402f80770b0625fa03bca7119d101a62b9806880e71bbc004864300c60da2034cfe9101e217c77a8e17024e3b02031d0f30a3243a400086d70d7e2f9402a835f0dfa12bc5ec805b807e225202ac6d700aa) (q (ReplayFast.packedGroup 6 0x357a03dc07b208a0f5469d407b878e0f846a34079877e0f0400b80150106061408182d31d2e3ac41ec8eac802f0efc00b81e280ef2d1c26040098012013622c892480131dfc004807921da1abc06382c70dda17ec3568ad109820e1c52982bf058242f2025c2c5009a0da2004c0c7001243b43578076801301ec6cf807900ea031c87686ab0d5a1164153807d00fe262447d8ae50012167457084d300962b4a03fc07d00f6367c03c90ed018e1ab422c877f00fe1db426085731e9a0ea40658fe920d101fe47d806f157101f606390ed0d5a300c7bd86af058e1c3203dc895018e43b403a86af058e0be4460407980f201d4376807b0c2a0be444a407b893e11643bf825c80f301d487686af018e0b1c3bf8a5300f622dc03c89a5090614ac4d08dc080f31dfc03c8a5280f743b435780c7058e127c7bd870c80f3367c0e08a6480ef0b1c4604075a1e62352039c42b0119014e377805280e31524140406f8c020952036c1c111f501ae08b813314f501a649586531249019e8b6825a80cb019466780971a2d019604980911e05017e4f3899d037a2642027d1591db202f2020c00b123900ee0b3913b043d00c600088d48017000446a805f10f2002c014851306861b9c369803111da23a4473860108dd00c601486e70d52152458080290dce1aa437684f90686144c01888c1054e00ec5b288a7120224240de82c2807700a41a186e70da6144c104890c8063000c032400b801600a60208001000a2fba005c00b08460d0c1cc80310c96144c37386d300521a4c149870e80631b9c36983430a260972005c03b001622a428983430dce1b4c44e889b11463a443f587ff0b59002e211803b00be01940058067008201a4496806b052e013c1c78221186a010c0188dac80d7000c01d8f6a80d30194001803b00ce3dac339804f08ee057c4d8406780be108c032800b0006013c1a180e30e1a001a032c89505fa0be4460800511c9017e02f80638002239446a82fd05ee018646080031129017e000805d8e56371c609404180823ea201eca230079016e291842080a7303c02983ab0cd203aa020c0030081016625c8f5080af003c8c740558a4615ca029c6150375014631891af07ce0f34670404d81464452020c001013500f60a58147016a45a201dc00103e100e62ec8a6a8067240427e890880570f041df808108d9009e02683be804724941d4890c803f010c8d98c64801b38ec3b283d107ba4102005d265170e0882004c603039100061528317003e1b5c00486e70016003437890ed0a2a2c1c35f890500460004378853f177617ec27c8c25101e39f42dd8813126e1fb445988e91afe21aa005c0010066002436b90ed0dce002c006853f0de217ec28a84f9160e1afc01586fd04662c04013819123ce0a3c12b803d0296120406389051cfa12a43f587ff0b762dac10140278076009c45982451175009e0dc8327004e00e201dc095116239f4617402b80121b5c87686e700021864006853f0de217ec28a8b070d7e00ac7bc81910e56479c14f80a1182646ac0a580a90a62318c16a821d087a06fc327402b920a035c27c802b007301fc43a402b920a000406b880f00a6009e064822280473de434491e680170c5c00080330016002436b90ed0dce0004006853f0de217ec28a84f90d7e1bf41198b0104e2009c01c819123ce095c0a580c70045009e4cf89c1064e3c7a005c00900021b5c87686e70bf61454583880f0015003636b80090dce43b428a8b070d7e00040158317004e014401d80570bf613e46e5800d0c960a442e191e717ca164437e81c301c621cc38e403b960e000436b90ed0dce183c18b85fb09f2015c1c884a50fd61ffc59f880f0b6e1674451402780120004015804100661b5c37385fb21da145427c8027007605ec01c4027960e023c30785fb0a2a13e435f8dcb00aa152c8f38b9d0d12070c4b580270e5d01561c881770fd61ffc5d389a31756265a020c6d721da1454020402b862e007c004806d0056014436b90ed0a2a1b9c35f8055197a479c5b981a3173a01941cc83910e9d015e2428aea80ab1b5c37385fb21da13e446386d70dce17ec876851509f20e440bb87eb0ffe16ec0dc811280a3002436b826880570c5c36b86e70bf643b428a84f900020144015805513d2231a02ac8b10606235a029c9371165014636b90ed0dce17ec28a84f901ae03ba020c001138900ee36b90ed0a2a1b9c35f8cbd23ce2dcc0d18b9d00ca09c41cc874e805732f48f38e7116e5002618b8008804725a4447400980121b5c01586e70c1e17ec0008895118206e4193802280130c5c004802b000200cc36b86e70c1e17ec87684f90dd200042e1822b17ca010401d8a5a808315cc0208a5f14a6255c12a877d1a5e291a020c925121a04ec48a403b922e241c7f48ba9121d00ae000802b0067003444a402b925e2e842fd90f309f2247401588c0805f20b4608858a805711ec1938ebe80130c5c0044023a17a0e4411488fc8013002400fc06d001b239418188c08017273449b89c4801300148798ba10d7e00041658009004632f400690e900160da469e8235173a1a243438447173e007c374802b100a1cbc6b187b902460e640178e7d1de2337c79d8f691d7a398c048826f02ad00ae00090f317420da45ce86890d7e2e7c00f86e921d232f41a8803b0596) (ReplayFast.packedGroup 6 0x5b442b8146802f00a40078ba1002e29ec014854f0026003c37386ad0986005400891c500e6007e02a80810196413c84083e31aa9005e014854f0026003c37386ad09862e846c788291d660092007c0250a9e13cc00b8a23003e2e740218829001e3f048fe40178002004c00b807100e60d946e38019802601c40398365011201b200bc029000e1b94025806b0026005400880550102005c35d80610019005e014854f0026130c06c80d3002a001c0028011010201544608001009e012c03586e5002e00dc0328058802f00a400080070dca00640248051051201f40008089002d016601480010a9e004c2618015000e0014008808100aa230402786e5009601ac04a80970112012400bc029000e1b94144821100b202447a18ec11e6a005c733409786c60d940c38be8812b48ac234836307562f8c03ecb37011a022a025c0290026153c00a80110d66480c01284c300aa13cc414804a802700a42a780150022004c4b5920300aa009427991b3009702043be40138052153c008800700962e8402784b9000a2ce47a6802509e646cc04a8013000a00c4460809700fa0f5c1f48e3505823db203ec07d05a2089a009ce5f069a004a04bc0310022008c65482d11a4502560148007004a012c5d08b3900223d342a7804f0972001410c8013069a00c401189e2809700a400386e5009600a40358011000e1b9437a854f097212c4002861909e600048d98dc511820124144821100260d7c048808a811b06f444c408b904a2352009c14b002610a2024c04923a502260b6829d14f502067f3891c80fb3a841e88eaa80eb1f3442a407380e601d4099818d00da069c03e4079851208bc13c407780e6020202ec47b0752180c1f6404d8c924412024c051042d007602484f31051002e03b80790109000e0148003002a002c2fd88c10116007414480d70122017200ec08b0006005400585fb009a007406b805d920a0e4485e401d80ba00540468c0f01120072026c05d0006230400a808d181e0224048801d803a014c0268669073239f47198e2d2342388a049ce391c620f1471f4091837a22aa045c05d0002022c395405d8006000400a805d01c5023630a800a81130094046808900061c32047c00122310236000872b018e022e0c8854b03dd022600a8028810f1824453408180ea01ba03fc523024501f629d891480f7102448a40798ade245203bc571122901d62a08914808f125448a401d803a001a00bc0171275003e023800e80e7123c48a40718eb22452037c535122901b65fc8914809b19342a4804c80d7184c012406990d61224432886b10e20a9c368824c806f00dc0cd4067806e3592032c03706d9018601b820480bf00dc6b14059806e4622028c0372205013601b86fc80971f74012403f802e018201cc003004900de35f80288067303c012c895002f005c002803105fa239200bc8c105f200c200ac515000d004e21c91ab029602d402c40118dd200a2007c18706cd00261b1913d06d1001e00288c1002a004c00782b921da1ab422c86ed0efe001c40884c10fe22e2400881a50ae606a41df800c800f003c00a877f0066003c00a8013057200240038f7b01c600e2003c00f002a1bb400b80130572002487686ad08b21dfc8798025000e00dc01cc3df1c5d001e0f28c8b10b6058410a8213144620a47138453000e38bc71e8e1504ca01ca01bc0e30a8a01ac29b4025834a15cc1ef9054802f43cc00a800f11220be44684015802a43cc17c88d4802b00543764013801e004c87988d100261bb487986150096005c148864b00ce00fc30a89ac802f43cc3bf86ed0026185402584591e9a0ae402f805080271bb417c8013002b185444a4013809a16741c380090dda17ec00984510b6d004e00782f9112206f451e90ed0d52004c580864d086e31a2009c28901e643b4356845921e60e6426691d3238a028c79184bf0f922f42007c013123a1dfc22c800f1e9a013423d890d075214048334013802a3dec3bf8459001e3d3403a82b9001243cc01c803722b2037c00980231d3a0b4c0f18fac802b43b435686ed0ce61afc15c800f214e3dec3bf84591e9a43cc7d8854709ca316c0e681e70b323dec15c80df00263ec42a391c503c6062c7bd821717d20334038806904bd003e02690ed0d5a1dfc879800f14fa00545438811038229e200ac06f14ee07041d68a78801f003c02684590efe43cc486847b0a020ea483383bf0782005c00a80831f6e040c1698ea8801f0ae417c800e80232e7403b400f801e013400490ed0d5a1164376877f002200947bd80e300563ec401cc0231c6d00960368aee8023204403b821513b1003e339804d001243b435684590dda1dfc879803900f21964329800f077e0f0400b80150022020c0c2810305a605f45c584c11f61003e03c800f00ca01ec16785cb004a49640598e2b0ef238da032c351210a1864108807d0046338468b8d0b19320fec41d806480fb084403e83fd07aa0f2c0498fd907f63d9203ec21107fa024c03e83e11fa60fec7b0407d9fc20fec7b7400f86a201f403d90850046003c0408fe103c2084403f8f6e801f32640f1800f00262e2a040d08507c20f547e981e104223d8403fc23d07f901f616985cb1d3a32a41f08e8a80f7314c4ac83e107aa3e7a01cc6ed0efe00e40b0407980f201ec83890590796))) (q (ReplayFast.packedGroup 5 0xd440658e7d1a663c5419f8e8e801b00fc00280cb1cfa38b41608f62801700a45ac855106d20d9401c8005001a00f462580250422002c901800124ea0114915814518c6016a005c029004a13cc6078005000e003428c86d50aa22d641b2801502da0044009807f001500560148b590aa200e4002814500ce3b82009c36502da0214008807f008e01ec037401186ca05b402f8a7a801f00940148005000e000c106400d80060092004c02908f6001c27c83910ece200c0174005800a003c004800d261a00d46d580a1011e0d82006c029000a001c00484b5001e00644b58d2f04ae03c2002c0290022001c0048017096a12e41c3800f000a0054006823309d600646979173004a004c00080f3075617ec86281a102ce306403b811d1182032c04080691c7e37bc0958ee6803300a40298024802f00cc014400d804a003400c8029181e00244538615052e1a441738017170a46ca00cc029001a303c014867300120e1c0078007000a005400884f91146227445080d7010e0ea423d807507d900360008029001a006430a804c803300a4607892f0052001c00a8009070e001446084b5096213e40fb8011020a1f2c486892500ba2472006c029000e0014460800f181e002400a8011001a43143c08a8b176213340f1821706be44e4045806d0032023200bc0290c2a3aca006c029000e003c0088009181e3d3425c80150e0e032c43c80231c6a37940968f1c801300a400b800d173a003c00a8008801b00a400b80250c2a0034038806b000e003c0028015002213e400e80270782153486280f30196007a006c0290022005c0358005001e06a41df8057002a00340d08025003a000403681e32272085a006c001001a0d9200fc0d7010243e448e401d80aa00da006c029002e001400781a9002201ac1df80151b8e0224006808100d9005e00b83690052005c01286e70d5a303c0078005002a004414a8297003a288c49c802b105206d40388055019602040498f271bde45ac7bf401d8052009414b86e70d5a0054008801d00e22f5c00f401d805200945d08c0f001e001402b80d4802f00a40128013181e2e840078015002243145d881a10782005c1af9139052e01b401b8011034244e40368859006200660408b36802f00a40078015004a303c5d08009043d004e0148c0f1742003c00a828901e600ec1d5400f8052003c5d080130a9e005400886e716721ab42618017003a006453d818d041601cc8b281a7006d006601480130a9e003c37386ad0986007459c8ba1002a0044041818707820d940ba8019006f020400640178052153c009800f0dce1ab426180d903b6005c0c3836506d2) (q (ReplayFast.packedGroup 3 0x12b43f587ff16d62eac453892701e60a241d58079227a474a004c029001e0014003800b09f200e4386800d0011003e002890480130094001801716261824004400d8722230a005c00d0bf600140058191001e24144978009123900360148005001605e4007803f000e13e43738b390d8a1b540208327121a2494497824711ea2d64482821b0b4224aa005c36900160a24012400b8052002c1b4800f000a003401680a510520a7c2358215189500360128013001e002c0018125007200141cc800d01ca02cc0658e7d002234cc0108f628027003c005800306ca0494002801b073200340008623002300141cc800303ca) (ReplayFast.packedGroup 1 0x63005200140128007000608340048901005200e4002800b004a001c001820d00121f6c62585fb0002005c01f84f90722)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41799 : (runProg 6 (evenMask 217) (s41799,get4 s41799 0) p41799).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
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
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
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
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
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
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h54 h63 h64 h76 h82 h87 h93 h94 h100 h104 h114 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4045 u12 12) u63 63) u76 76) u127 127)
  have u67 := (R (R (R (R Z4046 u12 12) u63 63) u76 76) u127 127)
  have u5 := (R (R (R (R Z4047 u12 12) u63 63) u76 76) u127 127)
  have u69 := (R (R (R (R Z4048 u12 12) u63 63) u76 76) u127 127)
  have u29 := (R (R (R (R (R Z4825 u12 12) u63 63) u76 76) u93 93) u127 127)
  have u50 := (R (R (R (R (R Z4893 u12 12) u63 63) u76 76) u114 114) u127 127)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s41799 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,(R Z7713 u104 104),(R u1 Z5 1)⟩,⟨(R u28 Z984 28),Z5242,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R Z1894 u5 5),Z6420,(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨(R u50 (R u36 Z2669 36) 50),(R Z7068 u82 82),(R u50 (R u36 Z2669 36) 50),(R u50 (R u36 Z2669 36) 50)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4755 u12 12) u76 76),(R Z7846 u104 104),(R u71 Z322 71)⟩,⟨Z1205,Z5484,Z1205,Z1205⟩,⟨Z2083,(R Z6717 u82 82),Z2083,Z2083⟩,⟨(R (R Z2904 u54 54) u64 64),Z7258,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R (R Z4865 u12 12) u76 76),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R u28 Z1403 28),(R (R Z5831 u63 63) u127 127),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u36 Z2247 36),Z6816,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3318,Z7435,Z3318,Z3318⟩⟩,⟨⟨(R Z780 u12 12),Z5047,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1703 65),Z6124,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2461,Z6900,Z2461,Z2461⟩,⟨Z3522,(R (R Z7560 u82 82) u104 104),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3818,Z7780,(R u1 Z38 1)⟩,⟨(R (R Z1022 u82 82) u92 92),(R (R Z5284 u63 63) u127 127),(R (R Z1022 u82 82) u92 92),(R (R Z1022 u82 82) u92 92)⟩,⟨(R Z1923 u69 69),Z6484,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2719,Z7114,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4777 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1232 u87 87),(R (R Z5616 u63 63) u127 127),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2145,(R Z6750 u82 82),Z2145,Z2145⟩,⟨(R u121 Z2949 121),Z7276,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R (R Z4895 u12 12) u76 76),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R (R u29 Z1470 29) u61 61),Z5863,(R (R u29 Z1470 29) u61 61),(R (R u29 Z1470 29) u61 61)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6848,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3357,Z7476,Z3357,Z3357⟩⟩,⟨⟨(R u1 Z814 1),Z5081,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6204,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u57 Z2518 57),Z6939,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3581,Z7606,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),Z3859,Z7800,(R (R Z188 u67 67) u76 76)⟩,⟨Z1079,(R (R Z5326 u63 63) u127 127),Z1079,Z1079⟩,⟨(R Z1974 u104 104),Z6588,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2771,(R Z7165 u104 104),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R (R Z4798 u12 12) u63 63) u76 76) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1302 28),Z5736,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2186,(R Z6774 u104 104),Z2186,Z2186⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7317 u82 82),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z696,Z4919,Z696,Z696⟩,⟨(R u29 Z1565 29),Z5980,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u126 Z2380 126),Z6865,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3418,(R Z7508 u82 82),Z3418,Z3418⟩⟩,⟨⟨Z885,Z5153,Z885,Z885⟩,⟨(R (R Z1816 u67 67) u100 100),Z6272,(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨Z2623,Z6976,Z2623,Z2623⟩,⟨Z3644,Z7639,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z291,(R (R Z4734 u12 12) u76 76),Z7819,Z291⟩,⟨(R (R Z1128 u82 82) u94 94),(R (R Z5414 u63 63) u127 127),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R u71 Z2019 71),Z6660,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2851 u63 63),(R Z7206 u82 82),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4835 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1381,(R (R Z5785 u63 63) u127 127),Z1381,Z1381⟩,⟨Z2225,(R Z6799 u82 82),Z2225,Z2225⟩,⟨(R u28 Z3091 28),Z7385,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u7 Z725 7),Z4982,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1653 u92 92) u94 94),Z6044,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R Z2425 u63 63),Z6883,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3472,(R Z7539 u82 82),Z3472,Z3472⟩⟩,⟨⟨(R (R Z968 u67 67) u87 87),(R (R Z5189 u63 63) u127 127),(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,⟨(R u36 Z1833 36),Z6348,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2651,Z7015,Z2651,Z2651⟩,⟨Z3691,Z7669,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3763,Z7722,(R u1 Z17 1)⟩,⟨(R u28 Z988 28),Z5258,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1899,(R Z6432 u104 104),Z1899,Z1899⟩,⟨(R u50 (R u36 Z2678 36) 50),Z7078,(R u50 (R u36 Z2678 36) 50),(R u50 (R u36 Z2678 36) 50)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4760 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1219,Z5499,Z1219,Z1219⟩,⟨(R u57 Z2095 57),Z6722,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2917,Z7264,Z2917,Z2917⟩⟩,⟨⟨(R u29 Z605 29),(R (R Z4873 u12 12) u76 76),(R u29 Z605 29),(R u29 Z605 29)⟩,⟨(R u28 Z1412 28),(R (R Z5836 u63 63) u127 127),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2254,Z6821,Z2254,Z2254⟩,⟨Z3322,Z7453,Z3322,Z3322⟩⟩,⟨⟨Z788,(R (R Z5053 u63 63) u127 127),Z788,Z788⟩,⟨Z1717,Z6148,Z1717,Z1717⟩,⟨(R (R Z2477 u46 46) u64 64),Z6906,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3534,Z7572,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3825,Z7784,(R u1 Z42 1)⟩,⟨(R u29 Z1032 29),Z5295,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z1931,Z6508,Z1931,Z1931⟩,⟨(R (R Z2740 u54 54) u61 61),Z7139,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4782 u12 12) u76 76),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u57 (R u29 Z1242 29) 57),(R (R Z5646 u63 63) u127 127),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨(R Z2160 u58 58),Z6757,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z2954 121),(R Z7283 u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z654,(R (R Z4899 u12 12) u76 76),Z654,Z654⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5867 u63 63) u127 127),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6852,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3376,(R Z7489 u82 82),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z849 65),Z5091,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1773 36),(R Z6216 u104 104),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u121 Z2548 121),(R Z6947 u82 82),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3586,Z7612,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u100 100),Z3863,Z7804,(R (R (R Z192 u67 67) u76 76) u100 100)⟩,⟨Z1088,Z5375,Z1088,Z1088⟩,⟨(R u7 Z1981 7),Z6604,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2812 126),Z7175,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z459,(R (R Z4804 u12 12) u76 76),Z459,Z459⟩,⟨(R (R (R Z1340 u82 82) u92 92) u94 94),(R (R Z5746 u63 63) u127 127),(R (R (R Z1340 u82 82) u92 92) u94 94),(R (R (R Z1340 u82 82) u92 92) u94 94)⟩,⟨Z2196,Z6780,Z2196,Z2196⟩,⟨(R u57 Z3021 57),(R Z7327 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z703 u94 94),Z4924,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z6000,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R u126 Z2388 126),(R Z6869 u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3427,(R Z7514 u82 82),Z3427,Z3427⟩⟩,⟨⟨(R Z938 u3 3),Z5162,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u36 Z1821 36),Z6292,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2631,Z6983,Z2631,Z2631⟩,⟨Z3651,(R Z7655 u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z4741 u12 12) u76 76),(R Z7824 u104 104),(R Z295 u69 69)⟩,⟨(R u7 Z1139 7),Z5434,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2024 u104 104),Z6672,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2873 u87 87) u127 127),Z7215,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4850 u12 12) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1387,Z5792,Z1387,Z1387⟩,⟨Z2234,(R Z6803 u82 82),Z2234,Z2234⟩,⟨(R (R Z3120 u92 92) u128 128),(R Z7390 u104 104),(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u71 Z740 71),Z5005,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z6060,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2431,(R Z6887 u82 82),Z2431,Z2431⟩,⟨Z3489,(R Z7545 u82 82),Z3489,Z3489⟩⟩,⟨⟨(R u28 Z972 28),Z5195,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u36 Z1837 36),(R Z6368 u82 82),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2657,Z7023,Z2657,Z2657⟩,⟨Z3710,Z7676,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3780,(R Z7771 u104 104),(R u65 Z23 65)⟩,⟨Z1003,(R (R Z5267 u63 63) u127 127),Z1003,Z1003⟩,⟨Z1905,Z6452,Z1905,Z1905⟩,⟨Z2699,(R Z7089 u82 82),Z2699,Z2699⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4765 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1223,(R (R Z5507 u63 63) u127 127),Z1223,Z1223⟩,⟨(R u121 Z2117 121),Z6727,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z2929 u104 104) u128 128),Z7268,(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩⟩,⟨⟨(R u29 Z618 29),(R (R Z4879 u12 12) u76 76),(R u29 Z618 29),(R u29 Z618 29)⟩,⟨(R u28 (R Z1419 u12 12) 28),Z5845,(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨Z2271,Z6825,Z2271,Z2271⟩,⟨Z3328,Z7458,Z3328,Z3328⟩⟩,⟨⟨Z800,Z5058,Z800,Z800⟩,⟨(R u50 (R u36 Z1726 36) 50),Z6168,(R u50 (R u36 Z1726 36) 50),(R u50 (R u36 Z1726 36) 50)⟩,⟨Z2493,(R Z6918 u82 82),Z2493,Z2493⟩,⟨Z3548,Z7587,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3829,(R Z7789 u104 104),(R u65 Z65 65)⟩,⟨(R (R (R Z1070 u69 69) u87 87) u93 93),Z5305,(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨Z1955,Z6524,Z1955,Z1955⟩,⟨Z2757,Z7149,Z2757,Z2757⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4789 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1271 121),(R (R Z5652 u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2164,Z6761,Z2164,Z2164⟩,⟨(R u121 Z2958 121),Z7289,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z678 u46 46),(R (R (R (R Z4903 u12 12) u63 63) u76 76) u127 127),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u62 Z1516 62),(R (R Z5871 u63 63) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2336,Z6857,Z2336,Z2336⟩,⟨Z3385,(R Z7495 u82 82),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z856 65),Z5138,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1791 u3 3),Z6236,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u50 Z2576 50),(R Z6953 u82 82),(R u50 Z2576 50),(R u50 Z2576 50)⟩,⟨Z3596,Z7620,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3874,(R Z7810 u104 104),(R Z268 u5 5)⟩,⟨(R Z1102 u54 54),(R (R Z5381 u63 63) u127 127),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u7 Z1990 7),Z6620,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2825,Z7185,Z2825,Z2825⟩⟩,⟨⟨Z472,(R (R Z4810 u12 12) u76 76),Z472,Z472⟩,⟨(R u28 Z1347 28),(R (R Z5760 u63 63) u127 127),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2207,Z6787,Z2207,Z2207⟩,⟨(R u57 Z3034 57),Z7367,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z710 7),Z4942,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1606,Z6016,Z1606,Z1606⟩,⟨(R u126 Z2394 126),Z6873,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3445,(R Z7518 u82 82),Z3445,Z3445⟩⟩,⟨⟨(R Z943 u3 3),Z5170,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u36 Z1825 36),Z6308,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2640,Z7001,Z2640,Z2640⟩,⟨Z3661,Z7659,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z4746 u12 12) u76 76),Z7829,(R u7 Z304 7)⟩,⟨(R u7 Z1146 7),Z5455,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u36 Z2036 36),Z6700,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R (R Z2877 u87 87) u127 127),Z7223,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R (R Z4856 u12 12) u76 76),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨(R Z1391 u92 92),(R (R Z5810 u63 63) u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2238,Z6807,Z2238,Z2238⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7403 u82 82),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5011 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1680,(R Z6084 u104 104),Z1680,Z1680⟩,⟨Z2440,Z6892,Z2440,Z2440⟩,⟨Z3500,(R Z7549 u82 82),Z3500,Z3500⟩⟩,⟨⟨Z976,Z5206,Z976,Z976⟩,⟨(R u36 Z1843 36),(R Z6380 u82 82),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨Z2661,(R Z7030 u104 104),Z2661,Z2661⟩,⟨Z3722,Z7683,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3801,Z7775,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1018 u82 82) u92 92),Z5273,(R (R Z1018 u82 82) u92 92),(R (R Z1018 u82 82) u92 92)⟩,⟨(R Z1919 u69 69),Z6470,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R Z2715 u100 100) u114 114),Z7101,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4769 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1227,Z5604,Z1227,Z1227⟩,⟨(R u121 Z2125 121),Z6741,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2945 57),Z7272,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z632,(R (R Z4886 u12 12) u76 76),Z632,Z632⟩,⟨(R u29 Z1459 29),(R (R Z5849 u63 63) u127 127),(R u29 Z1459 29),(R u29 Z1459 29)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6833,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3351,Z7467,Z3351,Z3351⟩⟩,⟨⟨(R Z807 u76 76),Z5069,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6184,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z6932 u82 82),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3564,Z7601,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3835,Z7793,(R Z87 u82 82)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u93 93),(R (R Z5309 u63 63) u127 127),(R (R (R Z1075 u69 69) u87 87) u93 93),(R (R (R Z1075 u69 69) u87 87) u93 93)⟩,⟨Z1969,Z6576,Z1969,Z1969⟩,⟨Z2766,Z7155,Z2766,Z2766⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4794 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1288,(R (R Z5716 u63 63) u127 127),Z1288,Z1288⟩,⟨Z2177,Z6766,Z2177,Z2177⟩,⟨(R u121 Z2962 121),Z7301,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z685,Z4910,Z685,Z685⟩,⟨Z1553,Z5964,Z1553,Z1553⟩,⟨Z2345,Z6861,Z2345,Z2345⟩,⟨Z3412,(R Z7500 u82 82),Z3412,Z3412⟩⟩,⟨⟨(R u50 Z879 50),Z5145,(R u50 Z879 50),(R u50 Z879 50)⟩,⟨Z1808,Z6252,Z1808,Z1808⟩,⟨(R (R (R u50 Z2585 50) u54 54) u58 58),Z6963,(R (R (R u50 Z2585 50) u54 54) u58 58),(R (R (R u50 Z2585 50) u54 54) u58 58)⟩,⟨Z3613,(R Z7625 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z287,Z3878,Z7814,Z287⟩,⟨(R (R Z1123 u82 82) u94 94),Z5401,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R u7 Z1996 7),Z6644,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2832,Z7196,Z2832,Z2832⟩⟩,⟨⟨Z484,(R (R Z4829 u12 12) u76 76),Z484,Z484⟩,⟨Z1359,Z5779,Z1359,Z1359⟩,⟨Z2220,(R Z6794 u82 82),Z2220,Z2220⟩,⟨(R u121 Z3058 121),Z7377,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z719 7),Z4955,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1614,Z6030,Z1614,Z1614⟩,⟨Z2403,(R Z6877 u104 104),Z2403,Z2403⟩,⟨Z3458,(R Z7533 u82 82),Z3458,Z3458⟩⟩,⟨⟨Z958,(R (R Z5177 u63 63) u127 127),Z958,Z958⟩,⟨(R u36 Z1829 36),Z6328,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2645,Z7008,Z2645,Z2645⟩,⟨Z3670,Z7663,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R (R (R Z4750 u12 12) u63 63) u76 76) u127 127),Z7837,(R u7 Z315 7)⟩,⟨Z1197,(R (R Z5472 u63 63) u127 127),Z1197,Z1197⟩,⟨Z2044,Z6713,Z2044,Z2044⟩,⟨Z2888,Z7229,Z2888,Z2888⟩⟩,⟨⟨Z538,(R (R Z4860 u12 12) u76 76),Z538,Z538⟩,⟨(R u28 Z1396 28),(R (R Z5822 u63 63) u127 127),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2242,Z6812,Z2242,Z2242⟩,⟨(R u126 Z3204 126),Z7417,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z758,Z5032,Z758,Z758⟩,⟨(R u65 Z1695 65),Z6108,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2452 u127 127),(R Z6896 u104 104),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3506,(R Z7555 u82 82),Z3506,Z3506⟩⟩,⟨⟨Z980,Z5236,Z980,Z980⟩,⟨Z1879,(R Z6400 u82 82),Z1879,Z1879⟩,⟨Z2665,Z7055,Z2665,Z2665⟩,⟨Z3739,Z7705,Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3759,Z7714,(R u1 Z6 1)⟩,⟨(R u28 Z985 28),Z5243,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R Z1895 u5 5),Z6424,(R Z1895 u5 5),(R Z1895 u5 5)⟩,⟨(R u36 Z2672 36),Z7069,(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4757 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1206,Z5485,Z1206,Z1206⟩,⟨(R u57 Z2086 57),Z6718,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2905,Z7259,Z2905,Z2905⟩⟩,⟨⟨(R Z545 u67 67),(R (R Z4866 u12 12) u76 76),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u28 Z1405 28),Z5832,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2248,Z6817,Z2248,Z2248⟩,⟨Z3319,Z7437,Z3319,Z3319⟩⟩,⟨⟨Z782,Z5049,Z782,Z782⟩,⟨(R u65 Z1704 65),Z6128,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2463,Z6902,Z2463,Z2463⟩,⟨Z3524,(R Z7562 u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3821,Z7781,(R u1 Z39 1)⟩,⟨Z1023,Z5288,Z1023,Z1023⟩,⟨Z1924,Z6488,Z1924,Z1924⟩,⟨Z2731,Z7120,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4779 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1233 u87 87),Z5625,(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨Z2151,Z6751,Z2151,Z2151⟩,⟨(R u121 Z2950 121),(R Z7278 u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R (R Z651 u69 69) u93 93),(R (R Z4896 u12 12) u76 76),(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨(R (R u29 Z1472 29) u61 61),Z5864,(R (R u29 Z1472 29) u61 61),(R (R u29 Z1472 29) u61 61)⟩,⟨Z2295,Z6849,Z2295,Z2295⟩,⟨Z3372,Z7477,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z817 1),Z5083,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1765,Z6208,Z1765,Z1765⟩,⟨(R u57 Z2521 57),Z6940,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3582,(R Z7607 u104 104),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u76 76) u100 100),Z3860,Z7801,(R (R (R Z189 u67 67) u76 76) u100 100)⟩,⟨Z1081,Z5363,Z1081,Z1081⟩,⟨Z1975,Z6592,Z1975,Z1975⟩,⟨(R u126 Z2800 126),Z7167,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4800 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1313 u58 58),(R (R Z5737 u63 63) u127 127),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2187,Z6775,Z2187,Z2187⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7323,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4920 u63 63) u127 127),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1578 u63 63),Z5984,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u126 Z2382 126),Z6866,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3422,(R Z7509 u82 82),Z3422,Z3422⟩⟩,⟨⟨Z917,Z5154,Z917,Z917⟩,⟨(R Z1817 u67 67),(R Z6276 u104 104),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2625,(R Z6977 u104 104),Z2625,Z2625⟩,⟨Z3645,Z7641,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z292,(R (R Z4735 u12 12) u76 76),Z7820,Z292⟩,⟨(R u7 Z1132 7),Z5415,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2021 71),Z6662,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2852,(R Z7207 u82 82),Z2852,Z2852⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4836 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1384,Z5786,Z1384,Z1384⟩,⟨Z2226,(R Z6800 u82 82),Z2226,Z2226⟩,⟨(R (R Z3092 u58 58) u64 64),Z7386,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z733 71),Z4983,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z6048 u82 82),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R Z2427 u63 63),Z6884,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3473,(R (R Z7541 u82 82) u104 104),Z3473,Z3473⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5190,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u36 Z1834 36),(R Z6352 u82 82),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2652,Z7016,Z2652,Z2652⟩,⟨Z3696,(R Z7673 u104 104),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3775,(R Z7724 u104 104),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z989,Z5261,Z989,Z989⟩,⟨Z1900,Z6440,Z1900,Z1900⟩,⟨(R u50 (R u36 Z2680 36) 50),(R Z7084 u82 82),(R u50 (R u36 Z2680 36) 50),(R u50 (R u36 Z2680 36) 50)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4761 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1220,Z5500,Z1220,Z1220⟩,⟨(R u57 Z2100 57),Z6723,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z2925 u104 104) u128 128),Z7265,(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩⟩,⟨⟨Z606,(R (R Z4874 u12 12) u76 76),Z606,Z606⟩,⟨(R u28 (R Z1415 u12 12) 28),(R (R Z5837 u63 63) u127 127),(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨(R u36 Z2256 36),Z6822,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3324,Z7455,Z3324,Z3324⟩⟩,⟨⟨Z794,(R (R Z5055 u63 63) u127 127),Z794,Z794⟩,⟨(R u50 Z1720 50),(R Z6152 u104 104),(R u50 Z1720 50),(R u50 Z1720 50)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6909,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3545,Z7576,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3826,Z7785,(R u1 Z43 1)⟩,⟨(R u29 Z1038 29),Z5296,(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨Z1937,Z6512,Z1937,Z1937⟩,⟨(R (R Z2741 u54 54) u61 61),Z7145,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z387,(R (R (R (R Z4783 u12 12) u63 63) u76 76) u127 127),Z387,Z387⟩,⟨(R u57 (R u29 Z1248 29) 57),Z5647,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6758,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2955 121),(R Z7285 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z657,(R (R (R (R Z4900 u12 12) u63 63) u76 76) u127 127),Z657,Z657⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5868 u63 63) u127 127),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6853,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3378,(R Z7490 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z851 65),Z5093,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1777,Z6224,Z1777,Z1777⟩,⟨(R u121 Z2550 121),(R Z6950 u82 82),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3589,(R Z7613 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3866,Z7806,(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1098 u54 54),Z5377,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u7 Z1984 7),Z6608,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2813 126),Z7176,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4805 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1341,Z5748,Z1341,Z1341⟩,⟨Z2198,Z6784,Z2198,Z2198⟩,⟨(R u57 Z3022 57),Z7337,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z704 u94 94),Z4929,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),Z6004,(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R u126 Z2390 126),Z6870,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3428,(R Z7515 u82 82),Z3428,Z3428⟩⟩,⟨⟨(R Z940 u3 3),Z5163,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u36 Z1822 36),(R Z6296 u82 82),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2632,Z6986,Z2632,Z2632⟩,⟨Z3653,Z7656,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z4742 u12 12) u76 76),(R Z7825 u104 104),(R Z296 u69 69)⟩,⟨(R u7 Z1141 7),Z5435,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2032,(R Z6680 u104 104),Z2032,Z2032⟩,⟨(R Z2874 u87 87),Z7220,(R Z2874 u87 87),(R Z2874 u87 87)⟩⟩,⟨⟨Z493,(R (R Z4852 u12 12) u76 76),Z493,Z493⟩,⟨(R Z1388 u92 92),(R (R Z5795 u63 63) u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2235,(R Z6804 u82 82),Z2235,Z2235⟩,⟨(R Z3121 u92 92),Z7396,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u71 Z742 71),Z5007,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1659,Z6068,Z1659,Z1659⟩,⟨Z2432,Z6888,Z2432,Z2432⟩,⟨Z3491,(R Z7546 u82 82),Z3491,Z3491⟩⟩,⟨⟨Z973,Z5198,Z973,Z973⟩,⟨(R u36 Z1838 36),(R Z6372 u82 82),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2658,Z7024,Z2658,Z2658⟩,⟨Z3712,Z7677,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3782,Z7772,(R u65 Z31 65)⟩,⟨Z1006,Z5268,Z1006,Z1006⟩,⟨Z1909,Z6460,Z1909,Z1909⟩,⟨Z2701,(R (R Z7090 u82 82) u104 104),Z2701,Z2701⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4766 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1224,(R (R Z5508 u63 63) u127 127),Z1224,Z1224⟩,⟨(R u121 Z2119 121),Z6732,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z2930 u104 104) u128 128),Z7269,(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩⟩,⟨⟨(R Z621 u5 5),(R (R Z4881 u12 12) u76 76),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u28 (R Z1420 u12 12) 28),(R (R Z5846 u63 63) u127 127),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨Z2274,Z6827,Z2274,Z2274⟩,⟨Z3331,Z7460,Z3331,Z3331⟩⟩,⟨⟨Z804,Z5063,Z804,Z804⟩,⟨(R u50 Z1729 50),Z6172,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R (R Z2501 u104 104) u128 128),Z6919,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3550,Z7597,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,(R Z7790 u104 104),(R u65 Z66 65)⟩,⟨(R (R Z1072 u69 69) u87 87),(R (R Z5306 u63 63) u127 127),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z1957,Z6528,Z1957,Z1957⟩,⟨Z2758,Z7151,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4790 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),Z5712,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2166,Z6762,Z2166,Z2166⟩,⟨(R u121 Z2959 121),(R Z7293 u82 82),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z679,Z4904,Z679,Z679⟩,⟨(R u62 Z1518 62),(R (R Z5872 u63 63) u127 127),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2339,(R Z6858 u104 104),Z2339,Z2339⟩,⟨Z3386,(R (R Z7496 u82 82) u104 104),Z3386,Z3386⟩⟩,⟨⟨(R Z859 u82 82),Z5140,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1802,(R Z6240 u82 82),Z1802,Z1802⟩,⟨(R (R (R u50 Z2581 50) u54 54) u58 58),(R (R Z6954 u82 82) u104 104),(R (R (R u50 Z2581 50) u54 54) u58 58),(R (R (R u50 Z2581 50) u54 54) u58 58)⟩,⟨Z3606,Z7621,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3875,(R Z7811 u104 104),(R Z269 u5 5)⟩,⟨Z1105,(R (R Z5389 u63 63) u127 127),Z1105,Z1105⟩,⟨(R u7 Z1992 7),Z6628,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2826,(R Z7188 u82 82),Z2826,Z2826⟩⟩,⟨⟨Z473,(R (R Z4811 u12 12) u76 76),Z473,Z473⟩,⟨(R u28 Z1349 28),(R (R Z5767 u63 63) u127 127),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2210,(R Z6788 u104 104),Z2210,Z2210⟩,⟨(R u121 Z3046 121),(R Z7372 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z713 7),Z4943,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u28 Z1607 28),Z6020,(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨Z2396,(R Z6874 u104 104),Z2396,Z2396⟩,⟨Z3446,(R Z7520 u82 82),Z3446,Z3446⟩⟩,⟨⟨Z945,(R (R Z5171 u63 63) u127 127),Z945,Z945⟩,⟨(R u36 Z1826 36),Z6316,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2642,Z7003,Z2642,Z2642⟩,⟨Z3663,Z7660,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z4747 u12 12) u76 76),(R Z7833 u104 104),(R u7 Z305 7)⟩,⟨(R u7 Z1148 7),Z5456,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2038,Z6704,Z2038,Z2038⟩,⟨Z2878,Z7224,Z2878,Z2878⟩⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R (R Z4857 u12 12) u76 76),(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨(R Z1392 u92 92),(R (R Z5815 u63 63) u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2239,Z6809,Z2239,Z2239⟩,⟨(R (R u62 (R (R (R (R Z3194 u46 46) u54 54) u58 58) u61 61) 62) u64 64),(R Z7405 u82 82),(R (R u62 (R (R (R (R Z3194 u46 46) u54 54) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u46 46) u54 54) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z749 71),Z5019,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1689 65),Z6092,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2448 u127 127),Z6893,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3501,(R Z7551 u82 82),Z3501,Z3501⟩⟩,⟨⟨Z977,(R (R Z5207 u63 63) u127 127),Z977,Z977⟩,⟨Z1871,(R (R Z6384 u82 82) u104 104),Z1871,Z1871⟩,⟨Z2662,Z7047,Z2662,Z2662⟩,⟨Z3733,Z7697,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3803,Z7776,Z35⟩,⟨(R Z1019 u82 82),Z5274,(R Z1019 u82 82),(R Z1019 u82 82)⟩,⟨(R Z1920 u69 69),Z6472,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R (R Z2716 u100 100) u114 114),Z7103,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4774 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1228,(R (R Z5607 u63 63) u127 127),Z1228,Z1228⟩,⟨(R u121 Z2126 121),Z6742,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2946 57),(R Z7273 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R (R Z4887 u12 12) u76 76),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨(R u29 Z1461 29),Z5850,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R Z2291 u76 76),(R Z6834 u104 104),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3352,Z7468,Z3352,Z3352⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z5072 u63 63) u127 127),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1760 u100 100),Z6188,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2507,Z6933,Z2507,Z2507⟩,⟨Z3566,Z7602,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z141,Z3839,Z7796,Z141⟩,⟨Z1076,Z5310,Z1076,Z1076⟩,⟨(R Z1971 u104 104),Z6578,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2767,(R Z7158 u104 104),Z2767,Z2767⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4795 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1290 28),Z5717,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2180,Z6767,Z2180,Z2180⟩,⟨(R u121 Z2963 121),(R Z7307 u82 82),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z689,Z4913,Z689,Z689⟩,⟨(R u29 Z1554 29),Z5968,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2346,Z6862,Z2346,Z2346⟩,⟨Z3413,(R Z7504 u82 82),Z3413,Z3413⟩⟩,⟨⟨Z881,Z5146,Z881,Z881⟩,⟨(R (R Z1813 u67 67) u100 100),Z6260,(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨(R (R (R u50 Z2586 50) u54 54) u58 58),Z6965,(R (R (R u50 Z2586 50) u54 54) u58 58),(R (R (R u50 Z2586 50) u54 54) u58 58)⟩,⟨Z3620,Z7628,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z288,Z3879,Z7816,Z288⟩,⟨(R (R Z1124 u82 82) u94 94),(R (R Z5402 u63 63) u127 127),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨(R u7 Z1997 7),Z6648,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2837,(R Z7202 u82 82),Z2837,Z2837⟩⟩,⟨⟨Z485,(R (R Z4831 u12 12) u76 76),Z485,Z485⟩,⟨Z1360,Z5781,Z1360,Z1360⟩,⟨Z2222,(R Z6795 u82 82),Z2222,Z2222⟩,⟨(R u121 Z3059 121),Z7380,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4962,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1620,Z6032,Z1620,Z1620⟩,⟨Z2405,Z6878,Z2405,Z2405⟩,⟨Z3469,(R (R Z7534 u82 82) u104 104),Z3469,Z3469⟩⟩,⟨⟨(R (R Z964 u67 67) u87 87),Z5185,(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨(R u36 Z1830 36),(R Z6332 u104 104),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2646,Z7010,Z2646,Z2646⟩,⟨Z3672,Z7665,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z4751 u12 12) u76 76),(R Z7843 u104 104),(R u7 Z316 7)⟩,⟨Z1198,Z5473,Z1198,Z1198⟩,⟨(R u36 Z2047 36),Z6714,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2897,Z7232,Z2897,Z2897⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R Z4861 u12 12) u76 76),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R u28 Z1398 28),Z5828,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2243,(R Z6813 u104 104),Z2243,Z2243⟩,⟨(R u126 Z3207 126),(R Z7418 u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z762,Z5034,Z762,Z762⟩,⟨(R u65 Z1698 65),Z6112,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2453 u127 127),Z6897,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3517,(R Z7556 u82 82),Z3517,Z3517⟩⟩,⟨⟨(R u28 Z981 28),Z5237,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1885,Z6404,Z1885,Z1885⟩,⟨Z2666,Z7060,Z2666,Z2666⟩,⟨Z3750,(R Z7707 u104 104),Z3750,Z3750⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3760,(R Z7718 u104 104),(R u1 Z7 1)⟩,⟨Z986,Z5244,Z986,Z986⟩,⟨(R Z1897 u5 5),Z6426,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨(R u36 Z2674 36),Z7074,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),(R (R Z4758 u12 12) u76 76),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87)⟩,⟨Z1207,(R (R Z5487 u63 63) u127 127),Z1207,Z1207⟩,⟨(R u57 Z2089 57),Z6719,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2908,Z7261,Z2908,Z2908⟩⟩,⟨⟨Z599,(R (R (R (R Z4867 u12 12) u63 63) u76 76) u127 127),Z599,Z599⟩,⟨(R u28 Z1407 28),Z5833,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u36 Z2250 36),Z6818,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3320,Z7438,Z3320,Z3320⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z5050 u63 63) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1706,Z6136,Z1706,Z1706⟩,⟨Z2472,(R Z6903 u82 82),Z2472,Z2472⟩,⟨Z3527,(R Z7565 u82 82),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R Z7782 u104 104),(R u1 Z40 1)⟩,⟨(R u29 Z1025 29),Z5290,(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨Z1925,Z6492,Z1925,Z1925⟩,⟨Z2735,Z7122,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4780 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1235,Z5628,Z1235,Z1235⟩,⟨(R (R Z2157 u46 46) u58 58),Z6752,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2951 121),Z7279,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z652,(R (R (R (R Z4897 u12 12) u63 63) u76 76) u127 127),Z652,Z652⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5865 u63 63) u127 127),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2310,Z6850,Z2310,Z2310⟩,⟨Z3373,Z7478,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5087 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1768 36),Z6210,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R u121 Z2544 121),(R Z6941 u104 104),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3583,Z7608,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z3861,Z7802,(R (R Z190 u67 67) u100 100)⟩,⟨Z1082,Z5371,Z1082,Z1082⟩,⟨(R Z1976 u104 104),Z6596,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u126 Z2806 126),Z7168,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z436,(R (R Z4802 u12 12) u76 76),Z436,Z436⟩,⟨(R (R (R Z1336 u82 82) u92 92) u94 94),Z5744,(R (R (R Z1336 u82 82) u92 92) u94 94),(R (R (R Z1336 u82 82) u92 92) u94 94)⟩,⟨Z2188,Z6776,Z2188,Z2188⟩,⟨Z3018,Z7324,Z3018,Z3018⟩⟩,⟨⟨(R Z701 u94 94),Z4921,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1585,Z5988,Z1585,Z1585⟩,⟨(R u126 Z2384 126),Z6867,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3424,(R Z7510 u82 82),Z3424,Z3424⟩⟩,⟨⟨Z919,(R (R Z5156 u63 63) u127 127),Z919,Z919⟩,⟨(R u36 Z1819 36),Z6284,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2626,Z6978,Z2626,Z2626⟩,⟨Z3647,Z7652,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z293,(R (R Z4736 u12 12) u76 76),Z7822,Z293⟩,⟨(R u7 Z1135 7),(R (R Z5416 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2022 71),Z6664,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2854,(R Z7209 u82 82),Z2854,Z2854⟩⟩,⟨⟨(R Z490 u76 76),(R (R (R (R Z4837 u12 12) u63 63) u76 76) u127 127),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1385,(R (R Z5787 u63 63) u127 127),Z1385,Z1385⟩,⟨Z2232,(R (R Z6801 u82 82) u104 104),Z2232,Z2232⟩,⟨Z3105,Z7387,Z3105,Z3105⟩⟩,⟨⟨(R u71 Z736 71),Z4988,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z6052,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2428,Z6885,Z2428,Z2428⟩,⟨Z3475,(R Z7542 u82 82),Z3475,Z3475⟩⟩,⟨⟨Z970,(R (R Z5191 u63 63) u127 127),Z970,Z970⟩,⟨(R u36 Z1835 36),(R Z6356 u82 82),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2655,(R Z7017 u104 104),Z2655,Z2655⟩,⟨Z3707,Z7674,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3776,Z7769,(R u65 Z21 65)⟩,⟨(R u28 Z990 28),Z5264,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1902,Z6444,Z1902,Z1902⟩,⟨(R u50 (R u36 Z2682 36) 50),(R Z7087 u82 82),(R u50 (R u36 Z2682 36) 50),(R u50 (R u36 Z2682 36) 50)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4763 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1221,(R (R Z5502 u63 63) u127 127),Z1221,Z1221⟩,⟨(R u121 Z2112 121),Z6725,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2926 u128 128),Z7266,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u29 Z609 29),(R (R (R (R Z4875 u12 12) u63 63) u76 76) u127 127),(R u29 Z609 29),(R u29 Z609 29)⟩,⟨(R u28 Z1416 28),Z5843,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R u36 Z2259 36),Z6823,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3325,(R Z7456 u104 104),Z3325,Z3325⟩⟩,⟨⟨Z798,(R (R Z5056 u63 63) u127 127),Z798,Z798⟩,⟨(R u36 Z1723 36),Z6154,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2481,Z6911,Z2481,Z2481⟩,⟨Z3546,Z7582,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3827,(R Z7787 u104 104),(R u65 Z62 65)⟩,⟨(R Z1046 u5 5),Z5303,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6516 u104 104),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7147 u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4786 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1265 121),(R (R Z5649 u63 63) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6759 u104 104),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2956 121),(R Z7286 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z663,(R (R Z4901 u12 12) u76 76),Z663,Z663⟩,⟨(R u62 Z1513 62),Z5869,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6855,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3382,(R Z7492 u82 82),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5101 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1779,Z6228,Z1779,Z1779⟩,⟨(R u121 Z2551 121),(R Z6951 u82 82),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3591,Z7614,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z247,Z3868,(R Z7808 u104 104),Z247⟩,⟨(R Z1100 u54 54),Z5379,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u7 Z1986 7),(R Z6612 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2818 126),Z7179,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4806 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u28 Z1343 28),Z5750,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2200,Z6785,Z2200,Z2200⟩,⟨(R u57 Z3032 57),Z7347,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z705,Z4935,Z705,Z705⟩,⟨(R (R Z1604 u87 87) u127 127),Z6008,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u126 Z2391 126),Z6871,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3441,(R Z7516 u82 82),Z3441,Z3441⟩⟩,⟨⟨(R Z941 u3 3),(R (R Z5164 u63 63) u127 127),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R u36 Z1823 36),Z6300,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2634,Z6988,Z2634,Z2634⟩,⟨Z3654,Z7657,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z4743 u12 12) u76 76),(R Z7826 u104 104),(R Z297 u69 69)⟩,⟨(R u7 Z1143 7),(R (R Z5442 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2033,(R Z6684 u104 104),Z2033,Z2033⟩,⟨(R (R Z2875 u87 87) u127 127),Z7221,(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R (R Z4854 u12 12) u76 76),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R Z1389 u92 92),Z5800,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2236,(R Z6805 u82 82),Z2236,Z2236⟩,⟨(R (R Z3123 u92 92) u128 128),(R Z7398 u82 82),(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u71 Z745 71),Z5008,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1666 1),Z6076,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2434,Z6889,Z2434,Z2434⟩,⟨Z3495,(R (R Z7547 u82 82) u104 104),Z3495,Z3495⟩⟩,⟨⟨Z974,Z5200,Z974,Z974⟩,⟨(R u36 Z1839 36),(R Z6376 u82 82),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2659,Z7026,Z2659,Z2659⟩,⟨Z3713,(R Z7678 u104 104),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3783,Z7773,(R u65 Z32 65)⟩,⟨Z1015,Z5270,Z1015,Z1015⟩,⟨Z1911,Z6464,Z1911,Z1911⟩,⟨Z2710,(R Z7091 u82 82),Z2710,Z2710⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R (R Z4767 u12 12) u63 63) u76 76) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1225,Z5598,Z1225,Z1225⟩,⟨(R u121 Z2121 121),Z6733,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2939 57),Z7270,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z626,(R (R (R (R Z4882 u12 12) u63 63) u76 76) u127 127),Z626,Z626⟩,⟨(R u29 Z1450 29),Z5847,(R u29 Z1450 29),(R u29 Z1450 29)⟩,⟨Z2280,Z6828,Z2280,Z2280⟩,⟨Z3335,(R Z7463 u104 104),Z3335,Z3335⟩⟩,⟨⟨(R Z805 u76 76),Z5066,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1743,Z6176,Z1743,Z1743⟩,⟨(R (R Z2504 u104 104) u128 128),Z6924,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3551,Z7598,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3831,Z7791,(R u65 Z68 65)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u93 93),Z5307,(R (R (R Z1073 u69 69) u87 87) u93 93),(R (R (R Z1073 u69 69) u87 87) u93 93)⟩,⟨Z1960,Z6532,Z1960,Z1960⟩,⟨Z2761,(R Z7153 u104 104),Z2761,Z2761⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4791 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),Z5713,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2173,Z6764,Z2173,Z2173⟩,⟨(R u121 Z2960 121),Z7294,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z680,Z4905,Z680,Z680⟩,⟨(R u62 Z1519 62),Z5956,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2342,Z6859,Z2342,Z2342⟩,⟨Z3388,(R Z7498 u82 82),Z3388,Z3388⟩⟩,⟨⟨Z869,Z5141,Z869,Z869⟩,⟨Z1803,Z6244,Z1803,Z1803⟩,⟨(R (R (R u50 Z2582 50) u54 54) u58 58),(R Z6955 u82 82),(R (R (R u50 Z2582 50) u54 54) u58 58),(R (R (R u50 Z2582 50) u54 54) u58 58)⟩,⟨Z3609,Z7622,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3876,Z7812,(R Z270 u5 5)⟩,⟨Z1106,Z5395,Z1106,Z1106⟩,⟨(R u7 Z1993 7),Z6632,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2828,Z7189,Z2828,Z2828⟩⟩,⟨⟨Z476,(R (R (R (R Z4812 u12 12) u63 63) u76 76) u127 127),Z476,Z476⟩,⟨Z1353,Z5770,Z1353,Z1353⟩,⟨Z2217,Z6789,Z2217,Z2217⟩,⟨(R u121 Z3047 121),Z7374,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z714 7),Z4948,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u28 Z1611 28),Z6024,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2401,(R Z6875 u104 104),Z2401,Z2401⟩,⟨Z3449,(R Z7531 u82 82),Z3449,Z3449⟩⟩,⟨⟨Z947,Z5174,Z947,Z947⟩,⟨(R u36 Z1827 36),Z6324,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2643,(R Z7004 u104 104),Z2643,Z2643⟩,⟨Z3665,Z7661,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z4748 u12 12) u76 76),(R Z7834 u104 104),(R u7 Z306 7)⟩,⟨(R u7 Z1149 7),Z5459,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u36 Z2041 36),Z6708,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2884,Z7226,Z2884,Z2884⟩⟩,⟨⟨(R Z519 u3 3),(R (R (R (R Z4858 u12 12) u63 63) u76 76) u127 127),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1393,(R (R Z5816 u63 63) u127 127),Z1393,Z1393⟩,⟨Z2240,Z6810,Z2240,Z2240⟩,⟨(R u126 Z3197 126),(R Z7408 u82 82),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5020 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1692 65),Z6100,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2450 u127 127),Z6894,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3503,(R (R Z7552 u82 82) u104 104),Z3503,Z3503⟩⟩,⟨⟨(R u28 Z978 28),Z5209,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1876,(R Z6392 u82 82),Z1876,Z1876⟩,⟨Z2663,Z7050,Z2663,Z2663⟩,⟨Z3737,Z7699,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3805,(R Z7777 u104 104),(R u1 Z36 1)⟩,⟨(R (R Z1020 u82 82) u92 92),Z5275,(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨(R Z1921 u69 69),(R Z6476 u104 104),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R Z2717 u100 100),Z7107,(R Z2717 u100 100),(R Z2717 u100 100)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4775 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1229 u87 87),Z5608,(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨(R u121 Z2128 121),Z6748,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2947 57),Z7274,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z647 u69 69),(R (R (R (R Z4888 u12 12) u63 63) u76 76) u127 127),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u29 Z1464 29),(R (R Z5851 u63 63) u127 127),(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6835,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3353,(R Z7469 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R Z810 u76 76),Z5073,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6192,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u57 (R u50 Z2509 50) 57),Z6937,(R u57 (R u50 Z2509 50) 57),(R u57 (R u50 Z2509 50) 57)⟩,⟨Z3568,Z7604,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u12 12),Z3840,(R Z7798 u104 104),(R (R Z162 u3 3) u12 12)⟩,⟨Z1077,(R (R Z5311 u63 63) u127 127),Z1077,Z1077⟩,⟨(R Z1972 u104 104),Z6580,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2769,(R Z7163 u104 104),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4796 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1291 28),Z5730,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2183,Z6771,Z2183,Z2183⟩,⟨(R u121 Z2964 121),(R Z7312 u82 82),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z691,Z4914,Z691,Z691⟩,⟨(R u29 Z1555 29),Z5972,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2347,Z6863,Z2347,Z2347⟩,⟨Z3415,(R Z7506 u82 82),Z3415,Z3415⟩⟩,⟨⟨(R u50 Z882 50),(R (R Z5147 u63 63) u127 127),(R u50 Z882 50),(R u50 Z882 50)⟩,⟨(R (R Z1814 u67 67) u100 100),Z6264,(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨Z2613,(R Z6966 u104 104),Z2613,Z2613⟩,⟨Z3627,Z7632,Z3627,Z3627⟩⟩⟩,⟨⟨⟨Z289,Z3881,Z7817,Z289⟩,⟨(R Z1126 u94 94),Z5410,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2016 71),Z6652,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2848,(R Z7203 u82 82),Z2848,Z2848⟩⟩,⟨⟨Z486,(R (R Z4833 u12 12) u76 76),Z486,Z486⟩,⟨Z1378,(R (R Z5782 u63 63) u127 127),Z1378,Z1378⟩,⟨Z2223,(R Z6797 u82 82),Z2223,Z2223⟩,⟨(R u121 Z3060 121),(R Z7383 u104 104),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4965 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u28 Z1623 28),Z6036,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2406,Z6879,Z2406,Z2406⟩,⟨Z3470,(R Z7536 u82 82),Z3470,Z3470⟩⟩,⟨⟨(R (R Z966 u67 67) u87 87),(R (R Z5186 u63 63) u127 127),(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨(R u36 Z1831 36),Z6340,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2647,(R Z7011 u104 104),Z2647,Z2647⟩,⟨Z3677,Z7667,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z4752 u12 12) u76 76),(R Z7844 u104 104),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1203,(R (R Z5480 u63 63) u127 127),Z1203,Z1203⟩,⟨(R u36 Z2048 36),Z6715,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7239,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R Z4863 u12 12) u76 76),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R u28 Z1399 28),Z5829,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u36 Z2244 36),Z6814,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z7425,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z774,(R (R Z5035 u63 63) u127 127),Z774,Z774⟩,⟨(R u65 Z1700 65),(R Z6116 u82 82),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2454,Z6898,Z2454,Z2454⟩,⟨Z3519,(R (R Z7557 u82 82) u104 104),Z3519,Z3519⟩⟩,⟨⟨Z982,Z5238,Z982,Z982⟩,⟨Z1888,Z6408,Z1888,Z1888⟩,⟨(R u50 Z2667 50),Z7062,(R u50 Z2667 50),(R u50 Z2667 50)⟩,⟨Z3752,Z7708,Z3752,Z3752⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3762,Z7720,(R u1 Z15 1)⟩,⟨(R u28 Z987 28),(R (R Z5246 u63 63) u127 127),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1898,Z6428,Z1898,Z1898⟩,⟨(R u50 Z2677 50),Z7076,(R u50 Z2677 50),(R u50 Z2677 50)⟩⟩,⟨⟨Z334,(R (R Z4759 u12 12) u76 76),Z334,Z334⟩,⟨Z1208,(R (R Z5493 u63 63) u127 127),Z1208,Z1208⟩,⟨(R u57 Z2091 57),Z6720,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2911,Z7262,Z2911,Z2911⟩⟩,⟨⟨(R u29 Z602 29),(R (R Z4869 u12 12) u76 76),(R u29 Z602 29),(R u29 Z602 29)⟩,⟨(R u28 Z1409 28),(R (R Z5834 u63 63) u127 127),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u36 Z2253 36),Z6820,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3321,Z7440,Z3321,Z3321⟩⟩,⟨⟨Z787,Z5052,Z787,Z787⟩,⟨Z1712,Z6144,Z1712,Z1712⟩,⟨(R (R Z2475 u46 46) u64 64),Z6905,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3531,Z7569,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3824,Z7783,(R u1 Z41 1)⟩,⟨Z1027,Z5294,Z1027,Z1027⟩,⟨Z1928,Z6500,Z1928,Z1928⟩,⟨Z2738,Z7124,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4781 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1239 57),(R (R Z5631 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6756,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2953 121),Z7280,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z653,(R (R Z4898 u12 12) u76 76),Z653,Z653⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5866,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨Z2313,(R Z6851 u104 104),Z2313,Z2313⟩,⟨Z3375,(R Z7480 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z827 1),Z5089,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u36 Z1771 36),Z6212,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u121 Z2547 121),(R Z6946 u82 82),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3585,Z7610,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u100 100),Z3862,(R Z7803 u104 104),(R (R (R Z191 u67 67) u76 76) u100 100)⟩,⟨Z1087,(R (R Z5372 u63 63) u127 127),Z1087,Z1087⟩,⟨Z1977,Z6600,Z1977,Z1977⟩,⟨(R u126 Z2807 126),(R Z7174 u82 82),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z440,(R (R Z4803 u12 12) u76 76),Z440,Z440⟩,⟨(R (R Z1337 u92 92) u94 94),Z5745,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2189,(R Z6779 u82 82),Z2189,Z2189⟩,⟨(R u57 Z3020 57),Z7326,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z702 u94 94),Z4922,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1600 u87 87) u93 93),Z5996,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u126 Z2386 126),Z6868,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3425,(R Z7513 u82 82),Z3425,Z3425⟩⟩,⟨⟨Z926,Z5157,Z926,Z926⟩,⟨(R u36 Z1820 36),Z6288,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2630,Z6980,Z2630,Z2630⟩,⟨Z3649,Z7654,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z4738 u12 12) u76 76),(R Z7823 u104 104),(R Z294 u69 69)⟩,⟨(R u7 Z1137 7),(R (R Z5417 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2023 71),Z6668,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2863,(R Z7212 u82 82),Z2863,Z2863⟩⟩,⟨⟨Z491,(R (R Z4849 u12 12) u76 76),Z491,Z491⟩,⟨Z1386,(R (R Z5788 u63 63) u127 127),Z1386,Z1386⟩,⟨Z2233,(R Z6802 u82 82),Z2233,Z2233⟩,⟨(R (R Z3119 u92 92) u128 128),(R Z7389 u104 104),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4990 u63 63) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6056,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2429,Z6886,Z2429,Z2429⟩,⟨Z3488,(R Z7543 u82 82),Z3488,Z3488⟩⟩,⟨⟨Z971,Z5193,Z971,Z971⟩,⟨(R u36 Z1836 36),(R Z6360 u82 82),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2656,(R Z7022 u104 104),Z2656,Z2656⟩,⟨Z3708,Z7675,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3778,Z7770,(R u65 Z22 65)⟩,⟨Z1002,Z5266,Z1002,Z1002⟩,⟨Z1903,Z6448,Z1903,Z1903⟩,⟨Z2697,(R Z7088 u82 82),Z2697,Z2697⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4764 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1222,(R (R Z5505 u63 63) u127 127),Z1222,Z1222⟩,⟨(R u121 Z2115 121),(R Z6726 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z7267 u104 104),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u29 Z615 29),(R (R Z4876 u12 12) u76 76),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R u28 (R Z1418 u12 12) 28),Z5844,(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨Z2269,(R Z6824 u104 104),Z2269,Z2269⟩,⟨Z3326,Z7457,Z3326,Z3326⟩⟩,⟨⟨Z799,Z5057,Z799,Z799⟩,⟨(R u50 (R u36 Z1724 36) 50),Z6156,(R u50 (R u36 Z1724 36) 50),(R u50 (R u36 Z1724 36) 50)⟩,⟨Z2487,(R Z6912 u104 104),Z2487,Z2487⟩,⟨Z3547,Z7584,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3828,(R Z7788 u104 104),(R u65 Z63 65)⟩,⟨Z1056,Z5304,Z1056,Z1056⟩,⟨(R (R Z1950 u46 46) u54 54),Z6520,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2748,Z7148,Z2748,Z2748⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4788 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),(R (R Z5651 u63 63) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2163,Z6760,Z2163,Z2163⟩,⟨(R u121 Z2957 121),Z7288,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z675 u46 46),(R (R (R (R Z4902 u12 12) u63 63) u76 76) u127 127),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u62 Z1515 62),(R (R Z5870 u63 63) u127 127),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2334,Z6856,Z2334,Z2334⟩,⟨Z3384,(R Z7493 u82 82),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5126 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1782,Z6232,Z1782,Z1782⟩,⟨(R Z2556 u114 114),(R Z6952 u82 82),(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3593,(R Z7618 u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z267,Z3873,(R Z7809 u104 104),Z267⟩,⟨(R Z1101 u54 54),Z5380,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u7 Z1987 7),Z6616,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2821 u114 114),Z7182,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4809 u12 12) u76 76),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u28 Z1346 28),Z5754,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2206,Z6786,Z2206,Z2206⟩,⟨(R u57 Z3033 57),Z7364,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z707 7),Z4941,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R Z6012 u104 104),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R u126 Z2393 126),Z6872,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3443,(R (R Z7517 u82 82) u104 104),Z3443,Z3443⟩⟩,⟨⟨(R Z942 u3 3),Z5165,(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u36 Z1824 36),Z6304,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2637,Z6990,Z2637,Z2637⟩,⟨Z3658,Z7658,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z4744 u12 12) u76 76),Z7828,(R Z298 u69 69)⟩,⟨(R u7 Z1145 7),Z5454,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u36 Z2035 36),(R Z6688 u104 104),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R (R Z2876 u87 87) u127 127),(R Z7222 u104 104),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R (R Z4855 u12 12) u76 76),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨(R Z1390 u92 92),(R (R Z5801 u63 63) u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2237,Z6806,Z2237,Z2237⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7402 u82 82),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z746 71),Z5010,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1672 1),Z6080,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2438,Z6890,Z2438,Z2438⟩,⟨Z3498,(R Z7548 u82 82),Z3498,Z3498⟩⟩,⟨⟨(R u28 Z975 28),Z5201,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u36 Z1842 36),(R Z6378 u82 82),(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨Z2660,(R Z7028 u104 104),Z2660,Z2660⟩,⟨Z3715,(R Z7680 u104 104),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3784,Z7774,(R u65 Z33 65)⟩,⟨(R (R Z1017 u82 82) u92 92),Z5272,(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,⟨Z1914,Z6468,Z1914,Z1914⟩,⟨(R (R Z2713 u100 100) u114 114),(R Z7092 u82 82),(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4768 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1226,Z5601,Z1226,Z1226⟩,⟨(R u121 Z2123 121),Z6737,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2940 57),Z7271,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z629,(R (R Z4884 u12 12) u76 76),Z629,Z629⟩,⟨(R u29 Z1455 29),Z5848,(R u29 Z1455 29),(R u29 Z1455 29)⟩,⟨(R Z2289 u100 100),Z6832,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3341,Z7466,Z3341,Z3341⟩⟩,⟨⟨(R Z806 u76 76),Z5068,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1756,(R Z6180 u82 82),Z1756,Z1756⟩,⟨(R (R Z2505 u104 104) u128 128),Z6926,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3563,Z7599,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3833,Z7792,(R u65 Z70 65)⟩,⟨(R (R Z1074 u69 69) u93 93),Z5308,(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,⟨Z1968,Z6572,Z1968,Z1968⟩,⟨Z2764,Z7154,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4792 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1282 u93 93),Z5715,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2175,(R Z6765 u82 82),Z2175,Z2175⟩,⟨(R u121 Z2961 121),Z7299,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z683,Z4908,Z683,Z683⟩,⟨(R u62 Z1520 62),Z5960,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2344,Z6860,Z2344,Z2344⟩,⟨Z3390,(R Z7499 u82 82),Z3390,Z3390⟩⟩,⟨⟨(R u50 Z877 50),Z5144,(R u50 Z877 50),(R u50 Z877 50)⟩,⟨Z1805,Z6248,Z1805,Z1805⟩,⟨(R (R u50 Z2584 50) u58 58),(R Z6957 u82 82),(R (R u50 Z2584 50) u58 58),(R (R u50 Z2584 50) u58 58)⟩,⟨Z3611,(R Z7623 u104 104),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R Z271 u5 5),Z3877,Z7813,(R Z271 u5 5)⟩,⟨Z1118,(R (R Z5396 u63 63) u127 127),Z1118,Z1118⟩,⟨(R u7 Z1995 7),(R Z6636 u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2829,Z7193,Z2829,Z2829⟩⟩,⟨⟨Z483,(R (R Z4828 u12 12) u76 76),Z483,Z483⟩,⟨Z1358,Z5772,Z1358,Z1358⟩,⟨Z2219,(R Z6793 u82 82),Z2219,Z2219⟩,⟨(R u121 Z3048 121),Z7375,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4950,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u28 Z1612 28),Z6028,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2402,(R Z6876 u104 104),Z2402,Z2402⟩,⟨Z3456,(R Z7532 u82 82),Z3456,Z3456⟩⟩,⟨⟨Z952,Z5175,Z952,Z952⟩,⟨(R u36 Z1828 36),Z6326,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2644,Z7006,Z2644,Z2644⟩,⟨Z3668,(R Z7662 u104 104),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z4749 u12 12) u76 76),(R Z7836 u104 104),(R u7 Z314 7)⟩,⟨Z1182,(R (R Z5463 u63 63) u127 127),Z1182,Z1182⟩,⟨(R u36 Z2042 36),Z6712,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2885,Z7227,Z2885,Z2885⟩⟩,⟨⟨Z535,(R (R Z4859 u12 12) u76 76),Z535,Z535⟩,⟨(R u28 Z1395 28),Z5819,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2241,Z6811,Z2241,Z2241⟩,⟨(R u126 Z3198 126),Z7415,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z754,Z5031,Z754,Z754⟩,⟨(R u65 Z1694 65),Z6104,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2451 u127 127),Z6895,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3505,(R Z7554 u82 82),Z3505,Z3505⟩⟩,⟨⟨(R u28 Z979 28),(R (R Z5221 u63 63) u127 127),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1877,(R Z6396 u82 82),Z1877,Z1877⟩,⟨Z2664,(R Z7054 u82 82),Z2664,Z2664⟩,⟨Z3738,Z7701,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3806,Z7778,(R u1 Z37 1)⟩,⟨(R Z1021 u92 92),(R (R Z5276 u63 63) u127 127),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R Z1922 u69 69),Z6480,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R (R Z2718 u100 100) u114 114),Z7112,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4776 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1231 u87 87),Z5613,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2136,Z6749,Z2136,Z2136⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7275,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R Z649 u69 69) u93 93),(R (R Z4894 u12 12) u76 76),(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,⟨(R (R u29 Z1469 29) u61 61),(R (R Z5852 u63 63) u127 127),(R (R u29 Z1469 29) u61 61),(R (R u29 Z1469 29) u61 61)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6838,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3355,(R Z7474 u104 104),Z3355,Z3355⟩⟩,⟨⟨Z811,Z5078,Z811,Z811⟩,⟨(R (R Z1762 u100 100) u114 114),Z6200,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u57 (R u50 Z2512 50) 57),Z6938,(R u57 (R u50 Z2512 50) 57),(R u57 (R u50 Z2512 50) 57)⟩,⟨Z3570,Z7605,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z179,Z3854,Z7799,Z179⟩,⟨Z1078,(R (R Z5312 u63 63) u127 127),Z1078,Z1078⟩,⟨(R Z1973 u104 104),(R Z6584 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2770,(R Z7164 u104 104),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4797 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1300 28),(R (R Z5731 u63 63) u127 127),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2185,Z6773,Z2185,Z2185⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7314 u82 82),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z693,Z4918,Z693,Z693⟩,⟨Z1558,(R Z5976 u82 82),Z1558,Z1558⟩,⟨(R u126 Z2377 126),(R Z6864 u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3417,(R (R Z7507 u82 82) u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u50 Z883 50),Z5149,(R u50 Z883 50),(R u50 Z883 50)⟩,⟨(R (R Z1815 u67 67) u100 100),Z6268,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2620,Z6974,Z2620,Z2620⟩,⟨Z3642,Z7637,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z290,(R (R Z4733 u12 12) u76 76),(R Z7818 u104 104),Z290⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R Z5411 u63 63) u127 127),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u71 Z2018 71),(R Z6656 u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2850 u63 63),(R Z7204 u82 82),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4834 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1379,Z5784,Z1379,Z1379⟩,⟨Z2224,(R Z6798 u82 82),Z2224,Z2224⟩,⟨Z3071,Z7384,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z723 7),Z4981,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1640,Z6040,Z1640,Z1640⟩,⟨Z2423,Z6880,Z2423,Z2423⟩,⟨Z3471,(R Z7538 u82 82),Z3471,Z3471⟩⟩,⟨⟨(R Z967 u67 67),Z5188,(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R u36 Z1832 36),Z6344,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2649,Z7014,Z2649,Z2649⟩,⟨Z3689,(R Z7668 u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z4753 u12 12) u76 76),(R Z7845 u104 104),(R u71 Z320 71)⟩,⟨Z1204,Z5483,Z1204,Z1204⟩,⟨Z2054,Z6716,Z2054,Z2054⟩,⟨(R (R Z2900 u54 54) u64 64),Z7242,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z4864 u12 12) u76 76),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u28 Z1401 28),Z5830,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2245,Z6815,Z2245,Z2245⟩,⟨Z3317,Z7428,Z3317,Z3317⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5041 u63 63) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1701 65),Z6120,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2459,Z6899,Z2459,Z2459⟩,⟨Z3521,(R (R Z7558 u82 82) u104 104),Z3521,Z3521⟩⟩,⟨⟨Z983,Z5239,Z983,Z983⟩,⟨(R Z1893 u5 5),Z6416,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R u50 Z2668 50),Z7065,(R u50 Z2668 50),(R u50 Z2668 50)⟩,⟨Z3754,Z7712,Z3754,Z3754⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41799 ok41799)
