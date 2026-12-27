import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s22903 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 9150593950447406153752) (lf 548871) (lf 548871)) (node (lf 105015777091751) (lf 954863183674900534) (lf 105015777091751) (lf 105015777091751)) (lf 53332689952801) (lf 3391829)) (node (node (lf 1695889) (lf 112157300195368) (lf 1695889) (lf 1695889)) (node (lf 13624729795) (lf 1117009263874179144) (lf 13624729795) (lf 13624729795)) (lf 17114718383) (lf 3506559)) (node (node (lf 120956615032972) (lf 981879282807144492) (lf 120956615032972) (lf 120956615032972)) (node (lf 6376005711) (lf 9371972930014716657754) (lf 6376005711) (lf 6376005711)) (lf 208914994790492) (lf 136347495333899)) (node (node (lf 3020251149) (lf 112155286896692) (lf 3020251149) (lf 3020251149)) (node (lf 16711852185) (lf 6272586616372495335436) (lf 16711852185) (lf 16711852185)) (lf 3293463) (lf 126450951569419))) (node (node (node (lf 1597603) (lf 1116987273641295912) (lf 1597603) (lf 1597603)) (node (lf 4228210715) (lf 1144014369366818870) (lf 4228210715) (lf 4228210715)) (lf 1035953273856082082) (lf 3408225)) (node (node (lf 11879456909) (lf 1026943867054456872) (lf 11879456909) (lf 11879456909)) (node (lf 117111747289221) (lf 1144040757645852744) (lf 117111747289221) (lf 117111747289221)) (lf 811059) (lf 123151745089543)) (node (node (lf 35736342749209) (lf 8265096202707324796972) (lf 35736342749209) (lf 35736342749209)) (node (lf 53331750412361) (lf 1117019159479009382) (lf 53331750412361) (lf 53331750412361)) (lf 1720444884026638398) (lf 1116998270033264704)) (node (node (lf 4228243495) (lf 1144026463994478644) (lf 4228243495) (lf 4228243495)) (node (lf 120410684874907) (lf 882806691430170636) (lf 120410684874907) (lf 120410684874907)) (lf 3309863) (lf 1008889885857480728))) (node (node (node (lf 10201727108) (lf 918834384642424872) (lf 10201727108) (lf 10201727108)) (node (lf 106115691372719) (lf 8486457142587358347328) (lf 106115691372719) (lf 106115691372719)) (lf 16577781959) (lf 3539307)) (node (node (lf 46732801155093) (lf 94562832252972) (lf 46732801155093) (lf 46732801155093)) (node (lf 1663051) (lf 1008918473831350348) (lf 1663051) (lf 1663051)) (lf 991349) (lf 981879282806915079)) (node (node (lf 3557138467) (lf 9371954890327439704108) (lf 3557138467) (lf 3557138467)) (node (lf 1745107) (lf 16443179040) (lf 1745107) (lf 1745107)) (lf 2105569) (lf 1144026463994478603)) (node (node (lf 35737416605737) (lf 123152416636980) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832853197) (lf 828753601236353050) (lf 14832853197) (lf 14832853197)) (lf 3424567) (lf 954846689523826712))) (node (node (node (lf 81000834017446539126980612) (lf 105560230330408) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 175926223028256) (lf 9150620994035402981440) (lf 175926223028256) (lf 175926223028256)) (lf 13355938164155175485482) (lf 3506553)) (node (node (lf 1253525) (lf 8486322023603420708908) (lf 1253525) (lf 1253525)) (node (lf 59928551710789) (lf 1008922871877861460) (lf 59928551710789) (lf 59928551710789)) (lf 16712130743) (lf 4832264203)) (node (node (lf 127005875298467) (lf 1008906378532012084) (lf 127005875298467) (lf 127005875298467)) (node (lf 14295802005) (lf 666609712141336588) (lf 14295802005) (lf 14295802005)) (lf 3244301) (lf 1035947770391609434)) (node (node (lf 3691421747) (lf 864791191127326774) (lf 3691421747) (lf 3691421747)) (node (lf 123710025195679) (lf 999900283486847014) (lf 123710025195679) (lf 123710025195679)) (lf 3227975) (lf 918817891968155672)))) (node (node (node (node (lf 286739) (lf 9372062965723380514840) (lf 286739) (lf 286739)) (node (lf 1107986675685277862) (lf 981884781439172662) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 1585320401323032608) (lf 3539285)) (node (node (lf 1433759) (lf 1008922871206674472) (lf 1433759) (lf 1433759)) (node (lf 8338874188302428700867) (lf 119853881704520) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1958065) (lf 83572212269080)) (node (node (lf 120958896734348) (lf 94565114118188) (lf 120958896734348) (lf 120958896734348)) (node (lf 7449731143) (lf 9372063002007264231514) (lf 7449731143) (lf 7449731143)) (lf 2105589) (lf 100064886849590)) (node (node (lf 103365905588394) (lf 125351037042740) (lf 103365905588394) (lf 103365905588394)) (node (lf 52233044189259) (lf 8781343810401557757964) (lf 52233044189259) (lf 52233044189259)) (lf 3195163) (lf 136347495776267))) (node (node (node (lf 4630618117) (lf 4832264232) (lf 4630618117) (lf 4630618117)) (node (lf 172627486654490) (lf 1116998268757803072) (lf 172627486654490) (lf 172627486654490)) (lf 15369789637) (lf 3375461)) (node (node (lf 14027202705) (lf 1144037459110920232) (lf 14027202705) (lf 14027202705)) (node (lf 954875284410613892) (lf 8043735291414593568844) (lf 954875284410613892) (lf 954875284410613892)) (lf 2007251) (lf 126453166161960)) (node (node (lf 53330676293649) (lf 9150539918246993887276) (lf 53330676293649) (lf 53330676293649)) (node (lf 12396644407632502292496) (lf 1130484879725854732) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 9445881521099734106334) (lf 119856096297032)) (node (node (lf 11879702695) (lf 1035944469373550644) (lf 11879702695) (lf 11879702695)) (node (lf 9224362949183415074970) (lf 7453376395475658784780) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3244331) (lf 1116976278524985368))) (node (node (node (lf 1138699) (lf 1026920777309929512) (lf 1138699) (lf 1138699)) (node (lf 140200686117023) (lf 8265123235300205346880) (lf 140200686117023) (lf 140200686117023)) (lf 1892581) (lf 3482023)) (node (node (lf 14295408787) (lf 1008900880973856812) (lf 14295408787) (lf 14295408787)) (node (lf 120410282221763) (lf 9371972922318135263308) (lf 120410282221763) (lf 120410282221763)) (lf 2040053) (lf 1008900883859898412)) (node (node (lf 6778363945) (lf 9371972904725949218860) (lf 6778363945) (lf 6778363945)) (node (lf 1728707) (lf 1130514568553513002) (lf 1728707) (lf 1728707)) (lf 3219847) (lf 1008922874092453972)) (node (node (lf 11215841098488869093392) (lf 1117018059967332404) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1843421) (lf 909828290133966874) (lf 1843421) (lf 1843421)) (lf 3440955) (lf 1035911484024455192))) (node (node (node (lf 11610988677) (lf 116553870278696) (lf 11610988677) (lf 11610988677)) (node (lf 9445602264933595545776) (lf 9372062987713613070400) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 7315693645) (lf 3375485)) (node (node (lf 10404368998033136959498) (lf 864785691287486508) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 100344827939107644646129676) (lf 9150611997831264501844) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 2023655) (lf 116553870114823)) (node (node (lf 126456052433063) (lf 1116992771199516724) (lf 126456052433063) (lf 126456052433063)) (node (lf 1827015) (lf 6272559594774731063308) (lf 1827015) (lf 1827015)) (lf 3211535) (lf 1144034160575987723)) (node (node (lf 417811) (lf 100062672257078) (lf 417811) (lf 417811)) (node (lf 140202833862863) (lf 855785096081817648) (lf 140202833862863) (lf 140202833862863)) (lf 3490121) (lf 83569997840408)))) (node (node (node (node (lf 1204357) (lf 94562832187432) (lf 1204357) (lf 1204357)) (node (lf 136902151184567) (lf 9150593966940080570422) (lf 136902151184567) (lf 136902151184567)) (lf 6913040483) (lf 3473755)) (node (node (lf 1187857) (lf 1117009263874179112) (lf 1187857) (lf 1187857)) (node (lf 46734412161093) (lf 123152416637000) (lf 46734412161093) (lf 46734412161093)) (lf 17248690353) (lf 1116976279800709144)) (node (node (lf 6375612447) (lf 8043699245025388494892) (lf 6375612447) (lf 6375612447)) (node (lf 14966989007) (lf 9371972933313251541088) (lf 14966989007) (lf 14966989007)) (lf 2007229) (lf 1008906381418037302)) (node (node (lf 103365905588364) (lf 139646433034292) (lf 103365905588364) (lf 103365905588364)) (node (lf 52232909840411) (lf 7453232280287582666764) (lf 52232909840411) (lf 52232909840411)) (lf 3326235) (lf 1144050653250650123))) (node (node (node (lf 1220741) (lf 123151745187880) (lf 1220741) (lf 1220741)) (node (lf 1548461) (lf 8412634137495366893632) (lf 1548461) (lf 1548461)) (lf 13208400242012121219110) (lf 3506533)) (node (node (lf 1812127763) (lf 126450951569448) (lf 1812127763) (lf 1812127763)) (node (lf 12027628456416746422278) (lf 954875278302806092) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 2023603) (lf 139646432772107)) (node (node (lf 352291) (lf 8486484153190006341676) (lf 352291) (lf 352291)) (node (lf 15101206733) (lf 1130514566540247052) (lf 15101206733) (lf 15101206733)) (lf 9408965512754617893054) (lf 954875280517398604)) (node (node (lf 12819226795) (lf 1008926169741606964) (lf 12819226795) (lf 12819226795)) (node (lf 6241869909) (lf 828753600833699860) (lf 6241869909) (lf 6241869909)) (lf 3260721) (lf 774702703623634968))) (node (node (node (lf 614411) (lf 1144014369366392872) (lf 614411) (lf 614411)) (node (lf 1144019871287656622) (lf 8412724209487914467392) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 16644882660) (lf 3473779)) (node (node (lf 954846693886673028) (lf 1116987273641361452) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 981897982156300426) (lf 9372062994310682837068) (lf 981897982156300426) (lf 981897982156300426)) (lf 8523817079) (lf 1035922481624170540)) (node (node (lf 6778363909) (lf 1116987273641803820) (lf 6778363909) (lf 6778363909)) (node (lf 1744981) (lf 134702926594110) (lf 1744981) (lf 1744981)) (lf 3318163) (lf 1117009263874179083)) (node (node (lf 11879702701) (lf 1144040757645852724) (lf 11879702701) (lf 11879702701)) (node (lf 1826911) (lf 828755801064947750) (lf 1826911) (lf 1826911)) (lf 3350935) (lf 7527091320773662916632))) (node (node (node (lf 139275) (lf 126450682888232) (lf 139275) (lf 139275)) (node (lf 1597507) (lf 1035940071326974024) (lf 1597507) (lf 1597507)) (lf 69826438324327) (lf 3473789)) (node (node (lf 10403094669) (lf 8265006130714777223212) (lf 10403094669) (lf 10403094669)) (node (lf 112713566560397) (lf 1144030862041235540) (lf 112713566560397) (lf 112713566560397)) (lf 206716307161204) (lf 119856096297012)) (node (node (lf 7181017131) (lf 954868679756480564) (lf 7181017131) (lf 7181017131)) (node (lf 1843413) (lf 7231790286609372577804) (lf 1843413) (lf 1843413)) (lf 3326223) (lf 123154631311456)) (node (node (lf 1387172460461703188) (lf 8265060179407863906358) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14967070879) (lf 936853188446388286) (lf 14967070879) (lf 14967070879)) (lf 3457357) (lf 8412634115505134338072)))) (node (node (node (node (lf 1335435) (lf 1008900880973791272) (lf 1335435) (lf 1335435)) (node (lf 136352328261814) (lf 9371972910223507357750) (lf 136352328261814) (lf 136352328261814)) (lf 15369789635) (lf 3162463)) (node (node (lf 3288604689) (lf 1035947767908483112) (lf 3288604689) (lf 3288604689)) (node (lf 117111747289283) (lf 1117018059967332424) (lf 117111747289283) (lf 117111747289283)) (lf 974947) (lf 105557411561483)) (node (node (lf 6375596055) (lf 918828889097732140) (lf 6375596055) (lf 6375596055)) (node (lf 14966972615) (lf 9150621013826612281444) (lf 14966972615) (lf 14966972615)) (lf 69826438225983) (lf 1144014369366392843)) (node (node (lf 4228259887) (lf 1026932871938015284) (lf 4228259887) (lf 4228259887)) (node (lf 12765561280206010400794) (lf 8191120057635816423436) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3277089) (lf 83567715876888))) (node (node (node (lf 188423) (lf 136347495333928) (lf 188423) (lf 188423)) (node (lf 8523358271) (lf 9371864829330008408128) (lf 8523358271) (lf 8523358271)) (lf 15504007335) (lf 3359083)) (node (node (lf 12013756563) (lf 139646433312808) (lf 12013756563) (lf 12013756563)) (node (lf 15503777987) (lf 8412697194487219961932) (lf 15503777987) (lf 15503777987)) (lf 1859795) (lf 94562832187399)) (node (node (lf 15235080355) (lf 8412724198492798189612) (lf 15235080355) (lf 15235080355)) (node (lf 1008921229322190992) (lf 1130496975293464602) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 17249067201) (lf 1035940071326973963)) (node (node (lf 16040583343) (lf 1117012562409111604) (lf 16040583343) (lf 16040583343)) (node (lf 6241820749) (lf 101166210138134) (lf 6241820749) (lf 6241820749)) (lf 3506485) (lf 819738698689445912))) (node (node (node (lf 1663115) (lf 981890277923356712) (lf 1663115) (lf 1663115)) (node (lf 1144019320927797406) (lf 9371954901322555981888) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 13355938164705535475786) (lf 3408249)) (node (node (lf 1253401) (lf 7822239236948668891180) (lf 1253401) (lf 1253401)) (node (lf 44535388921925) (lf 9150566961834990714964) (lf 44535388921925) (lf 44535388921925)) (lf 8523800631) (lf 1116987274916986924)) (node (node (lf 30239724216359) (lf 100060390408244) (lf 30239724216359) (lf 30239724216359)) (node (lf 12544308438262509879364) (lf 138002266783818) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3547567) (lf 1008926172627337306)) (node (node (lf 11879686289) (lf 7822284278442500816950) (lf 11879686289) (lf 11879686289)) (node (lf 12913288357932668928030) (lf 882806693175001126) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3522881) (lf 8265006119719660945432))) (node (node (node (lf 81605370723245044590002182) (lf 954875276826345512) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 13356277955) (lf 1008922871206674504) (lf 13356277955) (lf 13356277955)) (lf 13503516619794991923246) (lf 3383707)) (node (node (lf 14832328845) (lf 9150449846254446313516) (lf 14832328845) (lf 14832328845)) (node (lf 990904631520952460) (lf 9371954915616207143002) (lf 990904631520952460) (lf 990904631520952460)) (lf 2039993) (lf 126450682724363)) (node (node (lf 94569476931722) (lf 1035933474257109044) (lf 94569476931722) (lf 94569476931722)) (node (lf 1843353) (lf 8191020978444014092300) (lf 1843353) (lf 1843353)) (lf 3162391) (lf 1035953265466703883)) (node (node (lf 11437512784544503578646) (lf 9150503894947532996662) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 17114587295) (lf 1071971072872398928) (lf 17114587295) (lf 17114587295)) (lf 3342673) (lf 9150539907251877609496))))) (node (node (node (node (node (lf 155659) (lf 9150611964845915668504) (lf 155659) (lf 155659)) (node (lf 855785096552530086) (lf 9150539923744552026166) (lf 855785096552530086) (lf 855785096552530086)) (lf 53332555735073) (lf 3424597)) (node (node (lf 1302667) (lf 1117004865827602472) (lf 1302667) (lf 1302667)) (node (lf 15235342531) (lf 1144030862041055304) (lf 15235342531) (lf 15235342531)) (lf 1144045712428351662) (lf 3539327)) (node (node (lf 120958896783508) (lf 1008900880974020652) (lf 120958896783508) (lf 120958896783508)) (node (lf 7449747535) (lf 9150621008329054142554) (lf 7449747535) (lf 7449747535)) (lf 2105595) (lf 136348770959412)) (node (node (lf 7315234859) (lf 116553870278708) (lf 7315234859) (lf 7315234859)) (node (lf 16711950489) (lf 7010456379322219577356) (lf 16711950489) (lf 16711950489)) (lf 3408153) (lf 1117019159478976523))) (node (node (node (lf 873787397950750852) (lf 1144008871808172072) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 3422904347) (lf 954868679756546112) (lf 3422904347) (lf 3422904347)) (lf 1876069) (lf 3440993)) (node (node (lf 14026940557) (lf 1035951066443415592) (lf 14026940557) (lf 14026940557)) (node (lf 125907840311429) (lf 136347495776328) (lf 125907840311429) (lf 125907840311429)) (lf 679987) (lf 123151745089547)) (node (node (lf 53330676293663) (lf 8412670155297269645356) (lf 53330676293663) (lf 53330676293663)) (node (lf 53331750395977) (lf 9372063008604333998182) (lf 53331750395977) (lf 53331750395977)) (lf 140204310388959) (lf 1144019866924613643)) (node (node (lf 7449468967) (lf 981901273039798324) (lf 7449468967) (lf 7449468967)) (node (lf 9224371956933029675210) (lf 909828289194442764) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3326247) (lf 1026904284635398168))) (node (node (node (lf 1179780) (lf 954863182198259752) (lf 1179780) (lf 1179780)) (node (lf 106115691372703) (lf 954868681233039424) (lf 106115691372703) (lf 106115691372703)) (lf 15503777959) (lf 3285391)) (node (node (lf 10182836929063844724740) (lf 918828887084269612) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 58829979623499) (lf 9150593979034708475980) (lf 58829979623499) (lf 58829979623499)) (lf 958565) (lf 981879286095626284)) (node (node (lf 6778363939) (lf 8486529189186280128556) (lf 6778363939) (lf 6778363939)) (node (lf 14698586323) (lf 138002265882656) (lf 14698586323) (lf 14698586323)) (lf 2105537) (lf 1144026464867303500)) (node (node (lf 35737416605713) (lf 1117015860944044084) (lf 35737416605713) (lf 35737416605713)) (node (lf 1810651) (lf 7453250302382673575962) (lf 1810651) (lf 1810651)) (lf 3522871) (lf 981868287690702872))) (node (node (node (lf 9887797121270329483268) (lf 1116998268757737512) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 175926222913568) (lf 9371981922920320254016) (lf 175926222913568) (lf 175926222913568)) (lf 7315742821) (lf 3539321)) (node (node (lf 12416393365) (lf 819749697295401004) (lf 12416393365) (lf 12416393365)) (node (lf 42336231399437) (lf 9150593983432754987092) (lf 42336231399437) (lf 42336231399437)) (lf 17114783975) (lf 112155286732807)) (node (node (lf 100067236438178) (lf 1026920777309929524) (lf 100067236438178) (lf 100067236438178)) (node (lf 9003002017000365523092) (lf 5682263784414951669772) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3260685) (lf 119856096428122)) (node (node (lf 434227) (lf 9150449851752004452406) (lf 434227) (lf 434227)) (node (lf 15101321423) (lf 1071957877524906022) (lf 15101321423) (lf 15101321423)) (lf 3260743) (lf 954846689523990552)))) (node (node (node (node (lf 548883) (lf 94561490010152) (lf 548883) (lf 548883)) (node (lf 1107989974287311014) (lf 9150566945342316298294) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 15101321425) (lf 3359067)) (node (node (lf 1695903) (lf 1026937269984591912) (lf 1695903) (lf 1695903)) (node (lf 1613893) (lf 1117012562409111624) (lf 1613893) (lf 1613893)) (lf 16040730801) (lf 981868287690473483)) (node (node (lf 2214846491) (lf 1116987273641525292) (lf 2214846491) (lf 2214846491)) (node (lf 7449862223) (lf 8486529217773582450784) (lf 7449862223) (lf 7449862223)) (lf 2105565) (lf 918834388870463542)) (node (node (lf 96768634470540) (lf 126450682888244) (lf 96768634470540) (lf 96768634470540)) (node (lf 52233044189211) (lf 765688905285763084) (lf 52233044189211) (lf 52233044189211)) (lf 3244315) (lf 136348770959466))) (node (node (node (lf 172037) (lf 112155286732840) (lf 172037) (lf 172037)) (node (lf 172626681348122) (lf 7822338327135587500096) (lf 172626681348122) (lf 172626681348122)) (lf 134155788370116) (lf 3391845)) (node (node (lf 1543675923) (lf 125351439925288) (lf 1543675923) (lf 1543675923)) (node (lf 1026932878448541828) (lf 8265096220299510841420) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 2007219) (lf 9329000488)) (node (node (lf 10625756950164884619280) (lf 9371900847131911159852) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12396644407632502259728) (lf 1130496974353940492) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 9445881521099734106302) (lf 123154631229512)) (node (node (lf 12819243183) (lf 116555346772020) (lf 12819243183) (lf 12819243183)) (node (lf 9224371956382669815962) (lf 7674755338759085572108) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3178801) (lf 1143997876691861528))) (node (node (node (lf 106507) (lf 1035927976698888232) (lf 106507) (lf 106507)) (node (lf 140200551833775) (lf 8412697187890150195264) (lf 140200551833775) (lf 140200551833775)) (lf 16711999717) (lf 3359091)) (node (node (lf 10268876933) (lf 1026915279751774252) (lf 10268876933) (lf 10268876933)) (node (lf 120410416439491) (lf 9150621000632472748108) (lf 120410416439491) (lf 120410416439491)) (lf 2007269) (lf 1026915279751708679)) (node (node (lf 6778429481) (lf 1035922479409578028) (lf 6778429481) (lf 6778429481)) (node (lf 1728659) (lf 1130525563669954602) (lf 1728659) (lf 1728659)) (lf 3252619) (lf 1026937269984591883)) (node (node (lf 11215908654132681342992) (lf 1144039658134208564) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14832804045) (lf 7453340374375221149722) (lf 14832804045) (lf 14832804045)) (lf 3473723) (lf 83569997676568))) (node (node (node (lf 13758472325) (lf 119852807815208) (lf 13758472325) (lf 13758472325)) (node (lf 1153027620231151800) (lf 954875276826345544) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7315693613) (lf 3391869)) (node (node (lf 14698143899) (lf 7527136367765052981292) (lf 14698143899) (lf 14698143899)) (node (lf 100344827939109294114897932) (lf 9371972926716181774420) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16577781943) (lf 116553870114827)) (node (node (lf 3288670247) (lf 1144014369366392884) (lf 3288670247) (lf 3288670247)) (node (lf 2023647) (lf 6493920523659648335884) (lf 2023647) (lf 2023647)) (lf 3244303) (lf 1144034161448697946)) (node (node (lf 12282388643) (lf 1116992771199664182) (lf 12282388643) (lf 12282388643)) (node (lf 140202833862815) (lf 7674755358550294872112) (lf 140202833862815) (lf 140202833862815)) (lf 3162443) (lf 1116976278525247512)))) (node (node (node (node (lf 1335429) (lf 918828887084204072) (lf 1335429) (lf 1335429)) (node (lf 136901614297241) (lf 8486529194683838267446) (lf 136901614297241) (lf 136901614297241)) (lf 7181475939) (lf 3490139)) (node (node (lf 2214731789) (lf 1144030862041055272) (lf 2214731789) (lf 2214731789)) (node (lf 55530505183301) (lf 1144037459110920264) (lf 55530505183301) (lf 55530505183301)) (lf 140753461969072) (lf 94560953106443)) (node (node (lf 2080595991) (lf 8265060173910305767468) (lf 2080595991) (lf 2080595991)) (node (lf 13893198023) (lf 9150621011627589025888) (lf 13893198023) (lf 13893198023)) (lf 1810621) (lf 1035927976698888203)) (node (node (lf 1433647) (lf 954875276826345524) (lf 1433647) (lf 1433647)) (node (lf 12765570287955625001034) (lf 828755799320117260) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3178785) (lf 774702701744554008))) (node (node (node (lf 1613957) (lf 125351036878888) (lf 1613957) (lf 1613957)) (node (lf 1564735) (lf 8486421113790339317824) (lf 1564735) (lf 1564735)) (lf 13208400238163494748198) (lf 3408231)) (node (node (lf 3422773267) (lf 1117019159478976552) (lf 3422773267) (lf 3422773267)) (node (lf 98531217785703672605851654) (lf 9150539935839179931724) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2056419) (lf 94567328546860)) (node (node (lf 3422904355) (lf 981879283881033772) (lf 3422904355) (lf 3422904355)) (node (lf 123709085556881) (lf 134702523645972) (lf 123709085556881) (lf 123709085556881)) (lf 17249067257) (lf 981896874993221643)) (node (node (lf 16040452267) (lf 1026940568519524404) (lf 16040452267) (lf 16040452267)) (node (lf 6241869901) (lf 882806691967041556) (lf 6241869901) (lf 6241869901)) (lf 3375413) (lf 8412490000317058220056))) (node (node (node (lf 1155211) (lf 105557948629032) (lf 1155211) (lf 1155211)) (node (lf 1144019871287656606) (lf 8486511185782886891584) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 61030211084331) (lf 3506547)) (node (node (lf 84022336846697872777953286) (lf 1144008871808237612) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 981896882577490058) (lf 8265123246295321624660) (lf 981896882577490058) (lf 981896882577490058)) (lf 8121147495) (lf 94565113888775)) (node (node (lf 10773348923201055637508) (lf 1144008871808679980) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 51132995625029) (lf 134703329247300) (lf 51132995625029) (lf 51132995625029)) (lf 3326211) (lf 1117009265149542484)) (node (node (lf 12953460911) (lf 136347495776308) (lf 12953460911) (lf 12953460911)) (node (lf 69825498701915) (lf 7674611237864660615206) (lf 69825498701915) (lf 69825498701915)) (lf 3375425) (lf 8412535036313332006936))) (node (node (node (lf 253963) (lf 7114129448) (lf 253963) (lf 253963)) (node (lf 4765294659) (lf 112157300195400) (lf 4765294659) (lf 4765294659)) (lf 69826438324271) (lf 3506557)) (node (node (lf 12684845205) (lf 8412580083304722071596) (lf 12684845205) (lf 12684845205)) (node (lf 114912724033677) (lf 9372062998708729348180) (lf 114912724033677) (lf 114912724033677)) (lf 206716307161204) (lf 123154631229492)) (node (node (lf 90068884478223274941366282) (lf 981890277923356724) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 2040021) (lf 7305577262904345001996) (lf 2040021) (lf 2040021)) (lf 3178773) (lf 1117015860944044043)) (node (node (lf 1499191) (lf 8412634131997808754742) (lf 1499191) (lf 1499191)) (node (lf 140202699612367) (lf 909834889216999492) (lf 140202699612367) (lf 140202699612367)) (lf 3178833) (lf 9150503878454858579992)))) (node (node (node (node (lf 1597579) (lf 1026915279751708712) (lf 1597579) (lf 1597579)) (node (lf 136351858475160) (lf 1035927976967716918) (lf 136351858475160) (lf 136351858475160)) (lf 15369789603) (lf 3277151)) (node (node (lf 5436088337) (lf 119853881704488) (lf 5436088337) (lf 5436088337)) (node (lf 125907840311491) (lf 1144039658134208584) (lf 125907840311491) (lf 125907840311491)) (lf 974931) (lf 4832165899)) (node (node (lf 12819095707) (lf 9150503889449974857772) (lf 12819095707) (lf 12819095707)) (node (lf 16040714439) (lf 1117018059967381604) (lf 16040714439) (lf 16040714439)) (lf 1720444884563640414) (lf 981890277923356683)) (node (node (lf 7449485359) (lf 1035940071326974004) (lf 7449485359) (lf 7449485359)) (node (lf 122610245066955) (lf 828759097855049740) (lf 122610245066955) (lf 122610245066955)) (lf 3260709) (lf 918817891967893528))) (node (node (node (lf 319495) (lf 139646432870440) (lf 319495) (lf 319495)) (node (lf 69823350956087) (lf 8043735284817523802176) (lf 69823350956087) (lf 69823350956087)) (lf 16577847527) (lf 3391851)) (node (node (lf 14161240211) (lf 1144050653250650152) (lf 14161240211) (lf 14161240211)) (node (lf 126457663250626) (lf 981896876067078220) (lf 126457663250626) (lf 126457663250626)) (lf 1859763) (lf 94567328710700)) (node (node (lf 12013887651) (lf 8486511174787770613804) (lf 12013887651) (lf 12013887651)) (node (lf 1728595) (lf 1130512368456482842) (lf 1728595) (lf 1728595)) (lf 2105593) (lf 112159515033676)) (node (node (lf 1450033) (lf 1144034160575987764) (lf 1450033) (lf 1450033)) (node (lf 12839366271999406669900) (lf 111063023042582) (lf 12839366271999406669900) (lf 12839366271999406669900)) (lf 3522869) (lf 864774695634239512))) (node (node (node (lf 1155085) (lf 1008911876090232872) (lf 1155085) (lf 1155085)) (node (lf 1581121) (lf 1026926275271098432) (lf 1581121) (lf 1581121)) (lf 13355938164705535475754) (lf 3424633)) (node (node (lf 18143619768341) (lf 8043600165833586163756) (lf 18143619768341) (lf 18143619768341)) (node (lf 59928820162635) (lf 9371927890719907987540) (lf 59928820162635) (lf 59928820162635)) (lf 7986798647) (lf 1144008871808172043)) (node (node (lf 56628540153895) (lf 918834384642424884) (lf 56628540153895) (lf 56628540153895)) (node (lf 12544308438262509879316) (lf 114361558278224) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3383707) (lf 1026940568519524363)) (node (node (lf 12953460881) (lf 8043645207327418089526) (lf 12953460881) (lf 12953460881)) (node (lf 15101321435) (lf 891813892429758502) (lf 15101321435) (lf 15101321435)) (lf 3547567) (lf 8412580072309605793816))) (node (node (node (lf 1187979) (lf 981896874993221672) (lf 1187979) (lf 1187979)) (node (lf 13624713411) (lf 1026937269984591944) (lf 13624713411) (lf 13624713411)) (lf 13503584176538449985582) (lf 3408255)) (node (node (lf 12684796045) (lf 9371810775139363586092) (lf 12684796045) (lf 12684796045)) (node (lf 990906280989720716) (lf 8486529214475047567450) (lf 990906280989720716) (lf 990906280989720716)) (lf 2089211) (lf 7113965575)) (node (node (lf 95668988559498) (lf 105560230330420) (lf 95668988559498) (lf 95668988559498)) (node (lf 2039961) (lf 8781316788803793485836) (lf 2039961) (lf 2039961)) (lf 3211543) (lf 1117018059967332363)) (node (node (lf 11437512780695877238806) (lf 8043735279319965663286) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9371954918371161129118) (lf 7674755369545411149892) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3277139) (lf 8412697165899917639704))))) (node (node (node (node (node (lf 286731) (lf 9371972893730832941080) (lf 286731) (lf 286731)) (node (lf 9076653869361651925158) (lf 8265123229802647207990) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1585320401457348688) (lf 3473749)) (node (node (lf 1433739) (lf 1144026463994478632) (lf 1433739) (lf 1433739)) (node (lf 14161633475) (lf 1026940568519524424) (lf 14161633475) (lf 14161633475)) (lf 2105583) (lf 83565568262155)) (node (node (lf 120958896783500) (lf 1026915279751938092) (lf 120958896783500) (lf 120958896783500)) (node (lf 5302214727) (lf 1117012562409242714) (lf 5302214727) (lf 5302214727)) (lf 2056413) (lf 139646432870411)) (node (node (lf 3288702989) (lf 119852807815220) (lf 3288702989) (lf 3288702989)) (node (lf 136354475966616) (lf 7453178237092054122508) (lf 136354475966616) (lf 136354475966616)) (lf 3490073) (lf 1117019160754192486))) (node (node (node (lf 1409392645) (lf 100059182432296) (lf 1409392645) (lf 1409392645)) (node (lf 172627486720042) (lf 1026926274868215872) (lf 172627486720042) (lf 172627486720042)) (lf 6778806341) (lf 3490145)) (node (node (lf 1450129) (lf 123152416636968) (lf 1450129) (lf 1450129)) (node (lf 125908377182341) (lf 139646433312840) (lf 125908377182341) (lf 125908377182341)) (lf 13651122103079349665842) (lf 125353654517800)) (node (node (lf 35736342700049) (lf 8486457131592242069548) (lf 35736342700049) (lf 35736342700049)) (node (lf 101553310987325458780586000) (lf 1144050653250650218) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 140204310388927) (lf 112159514787912)) (node (node (lf 7449600047) (lf 1008922871206674484) (lf 7449600047) (lf 7449600047)) (node (lf 9224371956933029675162) (lf 936849886958714892) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3457321) (lf 1035911484024356888))) (node (node (node (lf 1245316) (lf 981884780365135912) (lf 1245316) (lf 1245316)) (node (lf 140200686117047) (lf 9150539929242110165056) (lf 140200686117047) (lf 140200686117047)) (lf 131407143297191) (lf 3309935)) (node (node (lf 10182981044251920580612) (lf 954857684640104492) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 99739700883462732043010058) (lf 1026932872340865100) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 958549) (lf 1008900880973791239)) (node (node (lf 6778429475) (lf 1026915280154820652) (lf 6778429475) (lf 6778429475)) (node (lf 14295916739) (lf 134702523793446) (lf 14295916739) (lf 14295916739)) (lf 17248821441) (lf 981901273039798283)) (node (node (lf 35737416572945) (lf 1144037459110920244) (lf 35737416572945) (lf 35737416572945)) (node (lf 15101305045) (lf 7674611231267590848538) (lf 15101305045) (lf 15101305045)) (lf 3359035) (lf 1008889885857579032))) (node (node (node (lf 11611021453) (lf 1144019866924613672) (lf 11611021453) (lf 11611021453)) (node (lf 106115691421873) (lf 1116998268758081600) (lf 106115691421873) (lf 106115691421873)) (lf 7315742797) (lf 3187075)) (node (node (lf 1515673) (lf 9150404810258172526636) (lf 1515673) (lf 1515673)) (node (lf 44535388872717) (lf 9371954912317672259668) (lf 44535388872717) (lf 44535388872717)) (lf 2089207) (lf 112155286732811)) (node (node (lf 126455515504802) (lf 1035927976698888244) (lf 126455515504802) (lf 126455515504802)) (node (lf 1827027) (lf 666609712812425228) (lf 1827027) (lf 1827027)) (lf 3326221) (lf 1117012562409111563)) (node (node (lf 450611) (lf 918834384642572342) (lf 450611) (lf 450611)) (node (lf 17114603743) (lf 7674755353052736733222) (lf 17114603743) (lf 17114603743)) (lf 3342663) (lf 1026904284635660312)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819749693805658152) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1107989974220161190) (lf 8412724203990356328502) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1153045214564942032) (lf 3391835)) (node (node (lf 1695919) (lf 1035944469373550632) (lf 1695919) (lf 1695919)) (node (lf 55530236715075) (lf 1026943867054456904) (lf 55530236715075) (lf 55530236715075)) (lf 2105521) (lf 1008889885857349643)) (node (node (lf 2214846487) (lf 1144008871808401452) (lf 2214846487) (lf 2214846487)) (node (lf 14027448523) (lf 1026943867457142880) (lf 14027448523) (lf 14027448523)) (lf 2105533) (lf 954863185889493046)) (node (node (lf 846773498580123788) (lf 7114129460) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 51133398278171) (lf 909804095509102604) (lf 51133398278171) (lf 51133398278171)) (lf 3277083) (lf 139646433312779))) (node (node (node (lf 565253) (lf 116553870114856) (lf 565253) (lf 565253)) (node (lf 12953559213) (lf 8043699256020504772672) (lf 12953559213) (lf 12953559213)) (lf 1892455) (lf 3424613)) (node (node (lf 1812111379) (lf 1117018059967332392) (lf 1812111379) (lf 1812111379)) (node (lf 1026937276495052932) (lf 8412670172889455689804) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2056439) (lf 136347495235595)) (node (node (lf 10625756967207516225552) (lf 8265123224305089069100) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14027448525) (lf 134702523580428) (lf 14027448525) (lf 14027448525)) (lf 9445881521099733975230) (lf 136348770959432)) (node (node (lf 16040468655) (lf 1117009263874179124) (lf 16040468655) (lf 16040468655)) (node (lf 1810525) (lf 8191264172823892541452) (lf 1810525) (lf 1810525)) (lf 3211569) (lf 774702702281457688))) (node (node (node (lf 221195) (lf 100062672109608) (lf 221195) (lf 221195)) (node (lf 140200551833759) (lf 981890278997311552) (lf 140200551833759) (lf 140200551833759)) (lf 2040039) (lf 3391859)) (node (node (lf 14295441557) (lf 1035922479140732972) (lf 14295441557) (lf 14295441557)) (node (lf 8043708269824413548682) (lf 1117004865827848268) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2007253) (lf 1026915282369413164)) (node (node (lf 3557138437) (lf 9150620983040286703660) (lf 3557138437) (lf 3557138437)) (node (lf 14698569923) (lf 134702523875376) (lf 14698569923) (lf 14698569923)) (lf 3260675) (lf 1035944469373550603)) (node (node (lf 11215908654132681310224) (lf 126450951569460) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1810645) (lf 101166210138144) (lf 1810645) (lf 1810645)) (lf 3506491) (lf 1116976278525083672))) (node (node (node (lf 13758734477) (lf 123151745351720) (lf 13758734477) (lf 13758734477)) (node (lf 1153027620231151792) (lf 981896874993221704) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 7315497005) (lf 3416479)) (node (node (lf 14698111123) (lf 7822284272944942678060) (lf 14698111123) (lf 14698111123)) (node (lf 114912724082885) (lf 9150621005030519259220) (lf 114912724082885) (lf 114912724082885)) (lf 2023607) (lf 116557561364532)) (node (node (lf 162730942472230) (lf 105557948629044) (lf 162730942472230) (lf 162730942472230)) (node (lf 2023623) (lf 828743704692031500) (lf 2023623) (lf 2023623)) (lf 3260687) (lf 1026943869671735392)) (node (node (lf 12282388627) (lf 7822338321638029361206) (lf 12282388627) (lf 12282388627)) (node (lf 14967070927) (lf 891817192172601406) (lf 14967070927) (lf 14967070927)) (lf 3195211) (lf 1143997876692123672)))) (node (node (node (node (lf 1597573) (lf 954857684640038952) (lf 1597573) (lf 1597573)) (node (lf 136902151184537) (lf 1026920777712959542) (lf 136902151184537) (lf 136902151184537)) (lf 7181492323) (lf 3539291)) (node (node (lf 3288473613) (lf 1008926169741606952) (lf 3288473613) (lf 3288473613)) (node (lf 55531042054213) (lf 1035953265466703944) (lf 55531042054213) (lf 55531042054213)) (lf 974965) (lf 94567328481320)) (node (node (lf 4228112411) (lf 8412634126500250615852) (lf 4228112411) (lf 4228112411)) (node (lf 14966972619) (lf 1117015860944126048) (lf 14966972619) (lf 14966972619)) (lf 1153058959936684220) (lf 100064887128118)) (node (node (lf 3288719403) (lf 981896874993221684) (lf 3288719403) (lf 3288719403)) (node (lf 12765570287955625000986) (lf 7010528436916257636364) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3211553) (lf 83566373699608))) (node (node (node (lf 13221601413) (lf 126450682724392) (lf 13221601413) (lf 13221601413)) (node (lf 4362592311) (lf 918839884214009920) (lf 4362592311) (lf 4362592311)) (lf 16040911075) (lf 3424615)) (node (node (lf 5570256915) (lf 1144040757645852712) (lf 5570256915) (lf 5570256915)) (node (lf 12027736546106405347334) (lf 9371900864724097204300) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 2056403) (lf 819749699509993516)) (node (node (lf 11476983971) (lf 9150566939844758159404) (lf 11476983971) (lf 11476983971)) (node (lf 14027432081) (lf 16443179030) (lf 14027432081) (lf 14027432081)) (lf 2105599) (lf 981896878281670732)) (node (node (lf 12819226791) (lf 1035947767908483124) (lf 12819226791) (lf 12819226791)) (node (lf 6510321749) (lf 891813891221798932) (lf 6510321749) (lf 6510321749)) (lf 3391797) (lf 774702705905336344))) (node (node (node (lf 1269899) (lf 918839882200645672) (lf 1269899) (lf 1269899)) (node (lf 1144019871287591070) (lf 1008911876761583680) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 59930565173291) (lf 3252619)) (node (node (lf 10256524826167014998022) (lf 7084369473998944649260) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 981897982089117834) (lf 8412697198885266473044) (lf 981897982089117834) (lf 981897982089117834)) (lf 8121147447) (lf 94567328989228)) (node (node (lf 1368103) (lf 9372062976718496792620) (lf 1368103) (lf 1368103)) (node (lf 46734814781461) (lf 138001864130628) (lf 46734814781461) (lf 46734814781461)) (lf 3449251) (lf 1144030862041055243)) (node (node (lf 106114751766673) (lf 139646433312820) (lf 106114751766673) (lf 106114751766673)) (node (lf 69825498701903) (lf 828759099599880230) (lf 69825498701903) (lf 69825498701903)) (lf 3408193) (lf 819738702179123224))) (node (node (node (lf 385035) (lf 136347495497768) (lf 385035) (lf 385035)) (node (lf 5570601027) (lf 1117004865827602504) (lf 5570601027) (lf 5570601027)) (lf 69826438291535) (lf 3539325)) (node (node (lf 14832328853) (lf 8486367059599694495788) (lf 14832328853) (lf 14832328853)) (node (lf 990906280989769924) (lf 8412724223781565628506) (lf 990906280989769924) (lf 990906280989769924)) (lf 206716307161204) (lf 125351036878859)) (node (node (lf 783720904639398026) (lf 1008911876090232884) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1745049) (lf 7453151215494289850380) (lf 1745049) (lf 1745049)) (lf 3195157) (lf 1117015862219309152)) (node (node (lf 34638307581975) (lf 8486421108292781178934) (lf 34638307581975) (lf 34638307581975)) (node (lf 140202699612319) (lf 936856486981271620) (lf 140202699612319) (lf 140202699612319)) (lf 3211601) (lf 8043735262827291246616)))) (node (node (node (node (lf 1335443) (lf 1035922479140667432) (lf 1335443) (lf 1335443)) (node (lf 1116998273120780440) (lf 9150620988537844842550) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 15504007363) (lf 3318163)) (node (node (lf 5436219409) (lf 1117012562409111592) (lf 5436219409) (lf 5436219409)) (node (lf 125908377182403) (lf 126450951569480) (lf 125908377182403) (lf 125908377182403)) (lf 974899) (lf 116557561364520)) (node (node (lf 14966579355) (lf 9371864818334892130348) (lf 14966579355) (lf 14966579355)) (node (lf 16040845519) (lf 1144039658134257764) (lf 16040845519) (lf 16040845519)) (lf 1720444884563640382) (lf 1008911876090232843)) (node (node (lf 4228243499) (lf 112157300195380) (lf 4228243499) (lf 4228243499)) (node (lf 122610245066907) (lf 7010555458514021908492) (lf 122610245066907) (lf 122610245066907)) (lf 3227943) (lf 954846689523728408))) (node (node (node (lf 581639) (lf 864791188308672552) (lf 581639) (lf 581639)) (node (lf 4228309039) (lf 8265096213702441074752) (lf 4228309039) (lf 4228309039)) (lf 16040911047) (lf 3441003)) (node (node (lf 945853788618653843) (lf 819749693805723692) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 44535120453701) (lf 9150566957436944203852) (lf 44535120453701) (lf 44535120453701)) (lf 1728691) (lf 918828891312324652)) (node (node (lf 15235113123) (lf 1008900881645305900) (lf 15235113123) (lf 15235113123)) (node (lf 6107603027) (lf 1130514567479771162) (lf 6107603027) (lf 6107603027)) (lf 17249018081) (lf 1117004865827602443)) (node (node (lf 35737416622125) (lf 1026943867054456884) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101305051) (lf 114361557975062) (lf 15101305051) (lf 15101305051)) (lf 3359031) (lf 83567715975192))) (node (node (node (lf 9887652990688889487364) (lf 1026926274868150312) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 35738356162593) (lf 9150611986836148224064) (lf 35738356162593) (lf 35738356162593)) (lf 13355938164705535279146) (lf 3449251)) (node (node (lf 153933775577108) (lf 8264961094718503436332) (lf 153933775577108) (lf 153933775577108)) (node (lf 44535388921869) (lf 8412724220483030745172) (lf 44535388921869) (lf 44535388921869)) (lf 17114800375) (lf 100059182432267)) (node (node (lf 88859811084653856798556166) (lf 954863182198259764) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 102762974726246480931749908) (lf 134704134553680) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3178765) (lf 1026940571136852058)) (node (node (lf 864788446912544912) (lf 8412580088802280210486) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123710025195727) (lf 909828290939273254) (lf 123710025195727) (lf 123710025195727)) (lf 3162439) (lf 864774698452910104))) (node (node (node (lf 1302673) (lf 1008918473160097832) (lf 1302673) (lf 1302673)) (node (lf 14161584323) (lf 1035944469373550664) (lf 14161584323) (lf 14161584323)) (lf 17114718439) (lf 3441023)) (node (node (lf 14832279693) (lf 918828887084433452) (lf 14832279693) (lf 14832279693)) (node (lf 5436465227) (lf 1026940568922259546) (lf 5436465227) (lf 5436465227)) (lf 2056411) (lf 7113965579)) (node (node (lf 1417261) (lf 1116998268757737524) (lf 1417261) (lf 1417261)) (node (lf 16711950549) (lf 765688905285681164) (lf 16711950549) (lf 16711950549)) (lf 3227927) (lf 1117018061242564708)) (node (node (lf 105015777091763) (lf 8265096208204882935862) (lf 105015777091763) (lf 105015777091763)) (lf 1843297) (lf 3342675) (lf 9150566928849641881624))))) (node (node (node (node (node (lf 548875) (lf 1116976278525526040) (lf 548875) (lf 548875)) (node (lf 1107989974287311026) (lf 8412697182392592056374) (lf 1107989974287311026) (lf 1107989974287311026)) (lf 1585320401457348640) (lf 3490133)) (node (node (lf 1695883) (lf 981901273039798312) (lf 1695883) (lf 1695883)) (node (lf 15235375299) (lf 1035947767908483144) (lf 15235375299) (lf 15235375299)) (lf 1958097) (lf 774702701744422923)) (node (node (lf 990895282450497676) (lf 1035922479140896812) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 7449731147) (lf 1144034160576118874) (lf 7449731147) (lf 7449731147)) (lf 2056381) (lf 864791188308672523)) (node (node (lf 97318390292621) (lf 123151745351732) (lf 97318390292621) (lf 97318390292621)) (node (lf 1794139) (lf 8191048000041778364428) (lf 1794139) (lf 1794139)) (lf 3162395) (lf 1144040757645852683))) (node (node (node (lf 106501) (lf 105557411659816) (lf 106501) (lf 106501)) (node (lf 172627486720026) (lf 105560230395968) (lf 172627486720026) (lf 172627486720026)) (lf 13134604257418382426180) (lf 3514795)) (node (node (lf 1712273) (lf 1117015860944044072) (lf 1712273) (lf 1712273)) (node (lf 1026937276964839618) (lf 1144050653250650184) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 2023669) (lf 126450682626059)) (node (node (lf 53330676293657) (lf 954857686116761644) (lf 53330676293657) (lf 53330676293657)) (node (lf 12396576851988690042896) (lf 1103463281961631756) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 140203773386943) (lf 116557561364552)) (node (node (lf 11879702699) (lf 1026937269984591924) (lf 11879702699) (lf 11879702699)) (node (lf 9224371956933029609626) (lf 7453340366678639755276) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3195179) (lf 83569997578264))) (node (node (node (lf 1245328) (lf 1008906378532012072) (lf 1245328) (lf 1245328)) (node (lf 140200686117039) (lf 9371900858127027437632) (lf 140200686117039) (lf 140200686117039)) (lf 9076870067985174806694) (lf 3342703)) (node (node (lf 10268876947) (lf 981879282806980652) (lf 10268876947) (lf 10268876947)) (node (lf 120410416455883) (lf 9150611993433217990732) (lf 120410416455883) (lf 120410416455883)) (lf 958517) (lf 1008900880973791243)) (node (node (lf 3557138473) (lf 9150611975841031946284) (lf 3557138473) (lf 3557138473)) (node (lf 1794259) (lf 138001058676774) (lf 1794259) (lf 1794259)) (lf 3195139) (lf 981901276328181844)) (node (node (lf 91880723694654925561987088) (lf 125351439925300) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 15101305037) (lf 8191120065332397817882) (lf 15101305037) (lf 15101305037)) (lf 3391803) (lf 1026904284635496472))) (node (node (node (lf 13758505101) (lf 112155286896680) (lf 13758505101) (lf 13758505101)) (node (lf 106115691389105) (lf 1144019866924957760) (lf 106115691389105) (lf 106115691389105)) (lf 7315742765) (lf 3219847)) (node (node (lf 1269787) (lf 9371765739143089799212) (lf 1269787) (lf 1269787)) (node (lf 100344827939109294114947140) (lf 1026937270387376212) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 17114783927) (lf 112159514787892)) (node (node (lf 126456052375714) (lf 100062672109620) (lf 126456052375714) (lf 126456052375714)) (node (lf 1728711) (lf 6124985642184786214924) (lf 1728711) (lf 1728711)) (lf 3162383) (lf 1117012563684425818)) (node (node (lf 417827) (lf 1026920777310076982) (lf 417827) (lf 417827)) (node (lf 15101321375) (lf 828759099868315690) (lf 15101321375) (lf 15101321375)) (lf 3457353) (lf 1035911484024619032)))) (node (node (node (node (lf 1138821) (lf 864785690750451752) (lf 1138821) (lf 1138821)) (node (lf 106115288719513) (lf 1008906379203444790) (lf 106115288719513) (lf 106115288719513)) (lf 1859683) (lf 3440987)) (node (node (lf 927837191354318986) (lf 116555346772008) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 55531042021443) (lf 1035951066443415624) (lf 55531042021443) (lf 55531042021443)) (lf 1712305) (lf 1035911484024225803)) (node (node (lf 4228128799) (lf 7822338316140471222316) (lf 4228128799) (lf 4228128799)) (node (lf 14027448519) (lf 9150612004428334268512) (lf 14027448519) (lf 14027448519)) (lf 2007261) (lf 981884783653765174)) (node (node (lf 103365704237196) (lf 136347495497780) (lf 103365704237196) (lf 103365704237196)) (node (lf 51133398212635) (lf 828753600296828940) (lf 51133398212635) (lf 51133398212635)) (lf 3293467) (lf 139647305891946))) (node (node (node (lf 1155205) (lf 119852807651368) (lf 1155205) (lf 1155205)) (node (lf 1581245) (lf 8265060184905422045248) (lf 1581245) (lf 1581245)) (lf 61029808136231) (lf 3457381)) (node (node (lf 5570207763) (lf 1144039658134208552) (lf 5570207763) (lf 5570207763)) (node (lf 1026937276964839556) (lf 8486457149184428113996) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 2023651) (lf 136348770959400)) (node (node (lf 319523) (lf 8412697176895033917484) (lf 319523) (lf 319523)) (node (lf 15101206735) (lf 909804098395127820) (lf 15101206735) (lf 15101206735)) (lf 9445881521099197104318) (lf 954875276826345483)) (node (node (lf 11745452199) (lf 1144030862041055284) (lf 11745452199) (lf 11745452199)) (node (lf 6510321755) (lf 8781559983183671934988) (lf 6510321755) (lf 6510321755)) (lf 3244337) (lf 6715389545532692463640))) (node (node (node (lf 352267) (lf 1116992771199516712) (lf 352267) (lf 352267)) (node (lf 864796144030826654) (lf 9150566950839874437184) (lf 864796144030826654) (lf 864796144030826654)) (lf 2040037) (lf 3424627)) (node (node (lf 14295408773) (lf 94565113954348) (lf 14295408773) (lf 14295408773)) (node (lf 927853687049044106) (lf 1144026463994724428) (lf 927853687049044106) (lf 927853687049044106)) (lf 2023543) (lf 1035922479140667403)) (node (node (lf 6778429485) (lf 9371981911925203976236) (lf 6778429485) (lf 6778429485)) (node (lf 14698569875) (lf 1130514568956166192) (lf 14698569875) (lf 14698569875)) (lf 3285391) (lf 116555346771979)) (node (node (lf 106114751783085) (lf 1117019159478976564) (lf 106114751783085) (lf 106114751783085)) (node (lf 1810637) (lf 114361557975072) (lf 1810637) (lf 1810637)) (lf 3522875) (lf 1143997876691959832))) (node (node (node (lf 7527046280383705464964) (lf 125351037042728) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1153027620096901296) (lf 1026932871938015304) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 1957999) (lf 3441021)) (node (node (lf 981871590588432522) (lf 8043645201829859950636) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 114912724082829) (lf 1117009263874359380) (lf 114912724082829) (lf 114912724082829)) (lf 2039929) (lf 119852807651339)) (node (node (lf 1400875) (lf 918839882200645684) (lf 1400875) (lf 1400875)) (node (lf 135254830104774) (lf 7010429357724455305228) (lf 135254830104774) (lf 135254830104774)) (lf 3293455) (lf 1035951066443415563)) (node (node (lf 100067571941522) (lf 8043699250522946633782) (lf 100067571941522) (lf 100067571941522)) (node (lf 17114587355) (lf 909831590682116158) (lf 17114587355) (lf 17114587355)) (lf 3260747) (lf 7822338305145354944536)))) (node (node (node (node (lf 1204363) (lf 981879282806915112) (lf 1204363) (lf 1204363)) (node (lf 105565532897432) (lf 9150611981338590085174) (lf 105565532897432) (lf 105565532897432)) (lf 15504023779) (lf 3342685)) (node (node (lf 5435957261) (lf 1026940568519524392) (lf 5435957261) (lf 5435957261)) (node (lf 55531042086981) (lf 125351439925320) (lf 55531042086981) (lf 55531042086981)) (lf 958547) (lf 9328558120)) (node (node (lf 4228112407) (lf 8486421102795223040044) (lf 4228112407) (lf 4228112407)) (node (lf 16040714443) (lf 9372063005305799114848) (lf 16040714443) (lf 16040714443)) (lf 2089087) (lf 1116992772475125814)) (node (node (lf 3288719399) (lf 1008918473160097844) (lf 3288719399) (lf 3288719399)) (node (lf 12765570287955624935450) (lf 7453250294686092181516) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3244321) (lf 819738698689347608))) (node (node (node (lf 13221666949) (lf 7113965608) (lf 13221666949) (lf 13221666949)) (node (lf 4362592287) (lf 9150503900445091135552) (lf 4362592287) (lf 4362592287)) (lf 15504007367) (lf 3457383)) (node (node (lf 10403094675) (lf 136347495776296) (lf 10403094675) (lf 10403094675)) (node (lf 12027736546106338197510) (lf 8265123241897275113548) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2056371) (lf 864785690750451723)) (node (node (lf 12013854883) (lf 9371927868729675431980) (lf 12013854883) (lf 12013854883)) (node (lf 15101206673) (lf 1130494776270176282) (lf 15101206673) (lf 15101206673)) (lf 17249067233) (lf 1008918476045942860)) (node (node (lf 16040452263) (lf 119853881704500) (lf 16040452263) (lf 16040452263)) (node (lf 6510321741) (lf 936849887495585812) (lf 6510321741) (lf 6510321741)) (lf 3424565) (lf 9150359763266782461976))) (node (node (node (lf 1400971) (lf 954868679756480552) (lf 1400971) (lf 1400971)) (node (lf 9371810785588483047582) (lf 9150593972437638709312) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 61030076604459) (lf 3375481)) (node (node (lf 10256632915856606773254) (lf 7527091331768779194412) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1679437) (lf 8486484175180238897236) (lf 1679437) (lf 1679437)) (lf 8523800679) (lf 1116987273641295883)) (node (node (lf 30239321546787) (lf 864791188308672564) (lf 30239321546787) (lf 30239321546787)) (node (lf 51132995510293) (lf 134703463465030) (lf 51132995510293) (lf 51132995510293)) (lf 3514795) (lf 1008926169741606923)) (node (node (lf 12953460909) (lf 1144050653250650164) (lf 12953460909) (lf 12953460909)) (node (lf 12913153249393756454942) (lf 855785095410728998) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3440961) (lf 9150404799263056248856))) (node (node (node (lf 647179) (lf 139646433034280) (lf 647179) (lf 647179)) (node (lf 5033746499) (lf 981901273039798344) (lf 5033746499) (lf 5033746499)) (lf 69826438291503) (lf 3359103)) (node (node (lf 12684845197) (lf 864785693569187884) (lf 12684845197) (lf 12684845197)) (node (lf 990906280989769868) (lf 9150593986731289870426) (lf 990906280989769868) (lf 990906280989769868)) (lf 25233924212) (lf 125353654517812)) (node (node (lf 95669055742090) (lf 1026926274868150324) (lf 95669055742090) (lf 95669055742090)) (node (lf 2040033) (lf 7674512144379207122956) (lf 2040033) (lf 2040033)) (lf 3277077) (lf 1144037459110920203)) (node (node (lf 11437512784544503578662) (lf 918834386655871030) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 17114587343) (lf 936859785516154954) (lf 17114587343) (lf 17114587343)) (lf 3244369) (lf 8412670144302153367576)))) (node (node (node (node (lf 1597587) (lf 94565113888808) (lf 1597587) (lf 1597587)) (node (lf 136352328261784) (lf 1116992771199942710) (lf 136352328261784) (lf 136352328261784)) (lf 15504007331) (lf 3342687)) (node (node (lf 1187981) (lf 1144034160575987752) (lf 1187981) (lf 1187981)) (node (lf 125908377247941) (lf 1117019159478976584) (lf 125908377247941) (lf 125908377247941)) (lf 811091) (lf 119856096297000)) (node (node (lf 14966841503) (lf 8043735273822407524396) (lf 14966841503) (lf 14966841503)) (node (lf 1712209) (lf 9372063007504822370404) (lf 1712209) (lf 1712209)) (lf 1720444884563509310) (lf 105562445267008)) (node (node (lf 7449468971) (lf 1117004865827602484) (lf 7449468971) (lf 7449468971)) (node (lf 122610245001371) (lf 855785093665898508) (lf 122610245001371) (lf 122610245001371)) (lf 3260711) (lf 981868287690604568))) (node (node (node (lf 10201727108) (lf 100060390408232) (lf 10201727108) (lf 10201727108)) (node (lf 8523341879) (lf 8412670166292385923136) (lf 8523341879) (lf 8523341879)) (lf 16040911015) (lf 3457387)) (node (node (lf 1220629) (lf 864785690750517292) (lf 1220629) (lf 1220629)) (node (lf 180325276262468) (lf 8412724216084984234060) (lf 180325276262468) (lf 180325276262468)) (lf 9224480056518695862450) (lf 954857688331354156)) (node (node (lf 1017911383730471075) (lf 9150593961442522431532) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 12470404363979179180050) (lf 1130534358689366042) (lf 12470404363979179180050) (lf 12470404363979179180050)) (lf 17249018049) (lf 1117004867103031372)) (node (node (lf 35737416622121) (lf 1035951066443415604) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832853205) (lf 765696601867157530) (lf 14832853205) (lf 14832853205)) (lf 3408183) (lf 918817891967991832))) (node (node (node (lf 9887797105876965343236) (lf 1035933474257109032) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 175926223028272) (lf 1035933474525855808) (lf 175926223028272) (lf 175926223028272)) (lf 13355929156955920744490) (lf 3473785)) (node (node (lf 12416393365) (lf 8412535047308448284716) (lf 12416393365) (lf 12416393365)) (node (lf 51132458688581) (lf 8486511196778003169364) (lf 51132458688581) (lf 51132458688581)) (lf 2040055) (lf 105557411659787)) (node (node (lf 88859811120685952352403462) (lf 981884780365135924) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12544308438262509764628) (lf 134705074077790) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3195149) (lf 1035947767908483083)) (node (node (lf 1466419) (lf 8486367065097252634678) (lf 1466419) (lf 1466419)) (node (lf 140202833862875) (lf 936849888703545382) (lf 140202833862875) (lf 140202833862875)) (lf 3211591) (lf 9150449835259330035736))) (node (node (node (lf 1433745) (lf 1026932871938015272) (lf 1433745) (lf 1433745)) (node (lf 15235326147) (lf 116555346772040) (lf 15235326147) (lf 15235326147)) (lf 17114718415) (lf 3473791)) (node (node (lf 103364428988556) (lf 954857684640268332) (lf 103364428988556) (lf 103364428988556)) (node (lf 5436465223) (lf 9150612001129799385178) (lf 5436465223) (lf 5436465223)) (lf 893021) (lf 9329000500)) (node (node (lf 3288703019) (lf 1144019866924613684) (lf 3288703019) (lf 3288703019)) (node (lf 15101239449) (lf 909804095509020684) (lf 15101239449) (lf 15101239449)) (lf 3277079) (lf 1144039658134208523)) (node (node (lf 101717107957927) (lf 8412670160794827784246) (lf 101717107957927) (lf 101717107957927)) (lf 53332690051105) (lf 3375445) (lf 8412724187497681911832))))))
set_option maxRecDepth 524288 in
private def p22903 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x176c2e745bb8bb616ea312c6270c49184e31386128c0f189c30345e98c4e17a231cc6490c7d18de32486368be319242f845e78c92179a317c6490c5d17ee33c85fa8ba319e431c43bb8ba20eea19fc5d1067d190e2e886468c3f174430f45f98ba217e230ec61d0c89154e32185528b33190c2cc45478cce151a280c6750a01194e33985008ca319ac280464b8ce2140230bc66f0a01129632984a48bfb194425245fb8c9612921ddc61707750cfe2fe833e8aa717ec19f400d8aa600322a6c54d0019151e2a3800c99eb06c40bd403f813e00bc01f45c389f6170a166c059059901be029806e859f016416742d380b20b4a0bdc05702f505d602b817482ef015c0bb417980ae05e2298c4fb0a6114be27d852e8a5713ec295452989f614a2296c4fb0a590e9627e83a4874f13f41d343a989fa0ea21d1c4fd074510ae265842a86c713341b143ab89fa0eaa679c5370a2933c611681888203121428a40ff8202144c07f45a9816200e42d44cd58be60ca263ac3fb068e0ea25ddcbdd03ea2eea2c3c6650b0d03be30d80ef00fa010a077ccd50c360154283850509fa03bc05b8c750211034e05580db01a533be02a811d19c9186e01885070a0a32e22b6c43f02c901e603c856d0c86186c1eb4c0f80ae303a60fc033183d33b60d9848280c706140314cd58caa3352675c311092533a62b6807899cf004c0214ce581523366188808e80c3326403045778c8615da64ac055192a03ba2b3c07919b2159a2f6c17f0b55177e2ef86670bd9338e02b81a7011d0b4602c82d099c307640474cdf811e014c0824cdd89fa0b5602c82d499b706a40474c2987fa30a266cc6650be60c9a66bc057036605ec01084fd062e0b522b8c57100f133562838505020930962008c2499a7159c03c464d8cda19342524c8389fa12b425a804f00a2320c5a44cd184ba0732667c40106553336036818e999715f42c54549801a01e42a485468bcb17442f24c99993201e22b4c56900f1309603c832b184a159a65ec0571979332665f826298b3130462c4cc78382098a662c23904bd330e33d85c78cda171a660c5f90ba2159265fc65b0bad32f609a81af02f513ce2798cbb8a021964336866a8b4b19242d24cb9805e042265bc0e304d532d603e8c9289eb130427a4c8592ce051c47145a9990a16a2306c66d0c1932ce22689cc8cb7197432d456f8ade01e227ac4f5067a0ec432c835b0c0319b43004cb1898e078c0f84caf83c6089a62bc25f0b8b315c2e24cad8662124a654c055195132ae08d8258995305e40bb801d011231b2653c1e5047e089a33bc6790cee318a634c4c103c631a263fc0b718fd329608d8102994700ec2b6859f00f211d40af45a782e601e42a485a69943029c0234655805e31d22cec6550b39327e018804481ab00e406a454b8072152a2d6c6790b8907262d385ad0391157e333855e8b5716ac0e44c11894a1404608864a993b31bc28f455b8ab619dc28f4c9b821601e402f8c998ace19942ae4c97805e00c4083456b8ad601e22f0c6550bc1325600e817a8b5b199c2d64c93806200fa2bec6550af9152e03c856b0a9615f406b4c9188e223322bcc6650af11636321858c991f00bc0214c8d823604122c4c6670b11322e28381908bdf07542eec09f0321153e33285dc8a93199c2b4400181d216242c685490a9e15a42f7807900020b12644c07d03b9321e03c856b190b152c2be80d498ff046c63645958b2a15d63338574985f015c63f45a180b230ba2a8c5510b41320e61d836e990319ec31dc66d0c7531fe0d88176838f071c2d5c0790b5619942b34c7d81be040a281c5070a0613ec022804301ca01f403f80a504de095263dc0a50066010a63cc4d118be147263bc033184131d604f804298e7135c638c51d18df19dc2ad86698cd21402636c4fd180b0154077425389a23012128c253011209422e1c53508fa14aa2acc5590b8531a61138c690b8931ae09b8139097d310e11783cf1885317e33b855b18bd31a62ad865709e9319e03382fa98cb134c2784c6389a2147a623cc470b89318632c85b58cda16d22aac65b0aaa175c12f4c5f8cae13c262ec31f0925316e0f5802298b3134427a4c578ab6174a62ac4d90a3d314e093826098a309840fc85d30b7b19e42de4c4f880a1804336862098630f3428a45b783e2140461885b685130ae4144464f8c9e1292626c3350925180e32e86028b0b13ec26e852a8aaf155c2c24c4b8c26189c2e64c498bfe182e33c860a988f19e432b4c458cba16da0e9c1db03a6023a621c067020931061178514987f101432d865d0c4530f626c823b03ed308e1408c2298770164189828105a930e627d8539186f08b428a457f8bc61106321857e886f0aec21b8441097d30d60438022986714043168c318cba19ba617c31505a930b618e808e98570f1c17b4c2985fa0ca230cc6650c31309e1e382fa984b19942f94c2380b20c4c166430f861e09e415d4c21814e010a60fc0a700813076280825f0cd619b42ea4c1b879e08c428a4c19896a12a41178c17879e145260ac3b305861194609c3930a02182c608c6790cd1303e0d98176981b1964315c66d0c55302e1e3851498130ecc1618398980f0ebc1ca4c0589e6147432b8c038cf219da27bc4c109ed30062608bff89aa13d25fec1e5046a0892278c4c109e1) (q (ReplayFast.packedGroup 6 0x360c6d586c90d7e36c61da84f10cb218040298055020a03fc1e180bf1b421b0a6d7c4650da936b60f081f09b57014c02a83cd020e033410d4d83845e360a6d4c61d0add16e610a85b91b35094e260823f04a52e760c0817f1739369e6d38147029e1a926d3c69702921bda6d2c05900a60cc417b4da380b201541ef83a68e77119c39d45b9845e021c042808300a6015410d80ff020a337c05f80cd075a0f0c3768cb10b7216ec3038da30e62368439a4da38982368a376c4c10dce1bb4378846d1a75085610a822f1a09368e23685009b430cf41ad4d9f86b60cf4387445d82e211726cac05900aa0efc6ca4d9b9b221b646cd86ae9b3b02fc07f4d9b828e1c0a6ccc35b1b2f07c4304c5bb0c1134160298017001e015468280fe9b2b0d0c1d44d938a7214b221ac435097d36461168d8f80a6015c0c74d8d8c9618bc2134d8b8ed608fc3874d259a4a116a1d5c05900aa0d1c1f783aa9b131acc23386fe8ab313542ac4d7b8b7635ea2acc1f909e21564331471588ce1c521cac3d30729361e02c80551b0b0d1c1d44d8380a601541e481049b0308b40eb826e9a770cf469d86169ab7356c1ac4d7f8a2609ba6bec4c109e535ee33184f09af306bc09a81649aef222c43c829310d131ce233847118e504f623381710cd216b4112413b827604f425f4d75859e0b541e087389ae7135c28e46778cee195a606cc0d09e135c616e82d916e12fee14982c317f535be2608cbb180135b618d85289ad718943294d6980ae06c404740b981723012643c039190d359e29b85289acb0f941284ce7883a13ac25f4783811a020467381648edf0c4c6b2475f823606c4127474d879e01b408446f983560962353c53f0a291a3e1e2851480931a9c3af80490f061d343b78d67075e01243c18d3d06f61be4347474d80921e0c353875f07060df4347874d076234f437cc0c10df1359e1b9874c8d4f1a9c1e184fd00921e0c6b0c4c91ac1359614082ba9ac718b431e42af80da0642153c2a7002a0aba6b0c53b0a29357e051806e9abb00d4178827b0551356e30386528f0f17c417446cf8cb23162024c6cf0cb2012462c87869a3b118c68e4d598c0218ac213849f06b1355e1a183629aab08e41144d53853e0d8a6a8c4670cd2174422e4d4f89da0dba6a6c1e1047607e26a5c64b0c72117a367c5c70d9d352614f842a988b17246228cb09a8f150428a4d458c4210126a1c3d3072d350668c86229a7f181c33084f09a7b01340288d15067a183c69dc60306b534e6251822a9a6f119c22f4d3583620952699c65909e1348e2a18514809314d40244d21819e0d8a670c41b0832008a3c0c31f08091de61ad80bf02111ce61a383a48d9f01340278d2080931b3c3b783e5009119760e88ce08093012432e87808093012430a85cf0a5e08cc691465d8092184431c86150b9e0134028804f08de1184250822a80931b3c3b7804d0ef20f94024833b0f0219743af8c090e721c4e198840c8cbb0d1c024c6cf0ede0f943bc8049009a0144389874d1a2a1d7c1d2865d01d634c42974d158762345232ec6cf0ede0f943bc8049074a03ac698865d0a5134c6240847f011e0cdc2064d2f8902023a696ccbf04c11c4e36783710edd197626e87830df2139c389804d04661972695c4e50a59349631c864a8ef3013402883ad077a0f143bc46cf8d9e34941e7873908ca1e023bcc75f1a2a1d32367cd250d9e1de423187808d9f349427d84cb0a2a08c436784670f01349627d8d25075a0ed43a684cd0a2a1a9e11886f90d9e051c3534d259a4a013402786f91a5319a40f185ad0455349e1f7852c9a4b131c37c4d23809a013c1144d218df2347e0f1822a9a3b01440278d169a37183c68cc65b09e1345e209845e9a2b0cf41cc4cab836232aa298c4e50a61337e1e78c43045e337a689c3c10751309e16882d504f6309a069c0250072024c02e80d31a2315e42ae4d0f879204225d4cbaf085e2ea21f6c3ed1a1b0d1c1d14d0b89ca14aa684c347077a0f6c1d141c982fe0722683c4e70a512fbe1e382f497772eec5f7427d84fa0aa2682c0d11a070f340824d018c7e183c1c94cff88fe14a267ec33d072533ee18085ea99f3139429b83e50a5933de1d7861699a714e42954cd187961452248c4910a29333e08f85a8999709cc1584ca38462063a616c3b90a0116a60dc8c2c82e716a40b945878b0e03a264dc1e30449320e172805e98d3149c2414c1184f20aa233cc0d5199603a223dc61d08f519c6338824e8ceb088c608467384a2093c2728671837214a2337c273056519b627285288cd7009402e46678c160e4a0e4c195026207240b9427f8a021764130427d84fe09f425f46658a6e13941f285288b3f194c3128404841b167c22080d6841713b41064203840612c4105400180a20002030c04b00c1197626a8c688ca3068c651464f8126326a324c301199d191e1e88c828c8b066466840d3821a034a0b9c04f02e503a602680e8856700f4159405d80960172158c03d05610ade01e82b6856b00f415a415f8076057a0aec03b02b9035e01c80d6858b0144162405f8096017a0f8c4c703e10d7e262835e86bb13141ae435b898a0d6a1acc4c506b1109e26184268c7f197432746358cba18d22e0c65d0b8118b632e862c8c4f19b432845eb8cca334a2edc6650bd517662ed85d88b9f) (ReplayFast.packedGroup 6 0x7c2724c0c103e1345e2318d16999333242784e478ef213da722c4d904761472721c0bf01ce041a3bcc3cf0cb218043bc4e418a7214a271fc4e9088d38f620a84d31b99387e20a84d71c3d38ee11c8c59188e326a625cc4b1a29181e303863098c332c46308c589c730c5c0d98e369c2b11bc70a4e3782f6008416a4d8189e219642da86011b0134662688d190c7938d632c84f69c6710546a546b5867a1ad2718c97312e225d44be897f1a370cf435a84d11a3538be19e8d1518920d62716c34b1a9d38ae6ac86589c530d2c05e4e2787a619da712cb1507a62c12711c5410819129e25385148d4f13243534e1f9c3e388620a847108c1373e6e78c009a5b34b46004e1f8c7e18f270dc4c1098a26b2701c2a305f536fe26e852c9b0f330c28e4d8186b6350e25181f09a7b13442794cbb997613da66bc3c91b0d017604c805c839b02740e645a980a616a2031c02700c51d8e23187628f0b13343c24c83812e320a61dc3af1a85192604d86488c8b026432241ff826e07fa59fc11d1c052cf61e78dbe9677150c6c04b39876234f259bc04d09fa014459e8c3b1676013c59c8cbd166e335c59f84b3095a386a70bc5391c2d02ee08e80ba9b5f11b46d74bbb8a6a2eea2c2c5330b093876026804f1a3d386e217844700913866263864a9c2f09146d84e15846636c2669c4e519a507fe0ff81669c270c7408f852707f538461f787389c1f14dc296439d852e0a5443340bb81760e722d4c09f0b5138361a183a480c3025c18180609c17107c0114c5f89a2317a704c5430925381e21e831a9c0b02ec1d08c049a0f0954683824e9c070c541cf83fa9a8f0f241188d469c0308bc6ffc53904d537f605280469bf711a42134c3789a6104461b84f082bb10bc0ae4df9879e04226fbc3cd06c537d61d8833d06b137ae1d8833d1bd5317e62f851a9be7155427b4d6b9ad610226f8c4a9094e0dba6f7c3cf05f137b60258051172137ae30083589bd314d428a4de7821a035605580d480bb061402e4de58a1e04226f1c0250126017a6f0c3cb06820d8a6efc3cf06c5377632f84f69bb7176412f4dd98ae217e41944dd782e22ff26eac4bd09620dba33bc67718b135ee6bd8dac9ba70ec46d04dd19af632c26e7c6590b6a36b26e6c4f10bf6195a2f1c5e30bc211042b5800301a9193e026864e9b9710442134dc9821a2d826e3c39f05e203fa6e2c4cb0a29370e61b84f69aa70d041e58d529b83134428d4dbf80da0bea6dec4f70cae300c631c23918c50b1613b82c49a270f0468980f705ed16e62dc84f69b77150c6204549875e3272147c28f0a9136e6060835e9b6f0ed41ac420d841a057a6dac25f0bb21a0a3a6c2310e9931462da81f08c130f0c28a41158c1232c2089c113022a31420aec1a302b936ce019804486370c6c15d4cff8a6a33fa634c08100fe31a26d8c4e70a550e761ce8c049b530d2414384be87db0f0416383ec9b4b044c05880db0cf1190e32184789b3336a423c4d93824e362e69684f69b0f08c40828d0f1a7702dc6024d038c9618e422c4c378cb218ac2134bbb88fa2d6e27185288f1f11b4173478586821dc627684be8e2b11a438a476b8a8a30da3b1c2950ec3104c213474389da1c9a39dc49b093a3662395c3c908191ca627382451b251c9e1a383a30ede0dba38ac293084d1c3622c8c810a351b2614a8d5885d7192c2f882ea8d6b0ebc1e983928bff08c4036818c842b36440b1cd830d9217fc35a821502c5170e27185c28e1708cc29546bb876a13140f2823f0279058e36c808500321e2c0b8816300ae1abc35d84490f0a056c5e84709830a2e4a35dc6af0db205243be45ff842a021c03d80530036003c38683730e121c2c19c82a90d761d2439587590e6e0ec419e829106b22e842ff860b07260b745fa46bb842a14fc38683730036003c38582a9010e01ec19c8709045e132407787270d761c5435e873b0e861cd235dc6bb0e521d843a1c33d0e851c9e35f87270e8e1cc43b08323075e10143108b5b0c4d1d8660b8d9e8e870ed4262805300aa194c30380ff017e0d6a386c7091a060f3c1e683ad045e085429f84df07a21c3435a844d0e8614a4244826e8e870214041805904b22eec3b187430d861dac6c587470ec21314639474385861cdc1e987428ec71dc43b183d30f1d340e117853f09921c4607785148e1f016402a83c3074d1c2e1e7870a8e1b021400c81628e170164029801b001e113c15682f88d6b1b2410a87171b061ad438787098786361a35ac3730d691bb66b584068d6b1ad4386822f0e22021c03d801b001e1c2437683cf0e160ce4154871586460a445fa46ed898a0ebc38a805300aa041c05f8d3a8d9303bc3648d030dd9368e1e38da48ddb360c3888da30dd912962528dab8c0e0d6200bc053002e003c02a80d1020d340e36480ef1a06368e1e6822f1b65340e3768d0299bf0f3c17b46ed83ca130404380850106014c02a822f020a03fc66f83ad078602fc37681f10b7614046cfc46d0e75340e260805300aa1c541178d030e1a0ed43298607020a03fc1e180bf1b3d340e1178bff80a6015468146c98d6a2ffc36486be9b370ef46d146c989aa08bc6c18db10d912ffe35a83cd0982014c02a822f020e02fc5ff86b30b7319642da8cb0842b08546cd85b91b2236aa6d9c4cd1a4536ae35a84d5045e))) (q (ReplayFast.packedGroup 6 0x298e2698a629f470d3c1d2418d80ca06327d0c23b18f13e7e14a8eb49f3b25b47cdc4130e293e664db8f9113393e5e4d083b313753e560b782c108bd3e4e20984589bb707046ed4f91876613ca12bc1ab04ad3e3e11d825e9f1b0f945dd4f8b99820ca256ccad907620ecc5594ad995b20ee455e4f8987a2388a7c2c2971f093e1e1f4852e9f0b0a545364d318a6e0f2469885289f07105422d4f818a8609b2502c3b114090a2614c82889e1b150c0e9826e9c170ecc786441d883a382a7bdc4c31ef53dfe1ba89aa9efb026c2b34f7b88d634f2443c3b5110d3de6235846312a13dde1e987fc9eeb0ed42618cba9ee702741934f718a6a14b27b7c5350a5537763178ddc9edb14d46d84f6b813a066c2d54dcd89aa373274dc46b08c6249a333c6670c512be657c8ae480d701ac6fc4e4983c2392256dc14f1d35205e0a588168c5b0ed41d78ada8c4718b43114e9b9d36234a7b4c3b51d993d9e23888f49ecb104c22d4f63876a0ebc56a4f61876a0ebc4d14f5f82921e527aec2951be93d6e0ad84309eb30dd43e54f57828e21ba48cce8312311e1e3c3861086bf03041af4f5581160ce27a9c46f07a23a42669c1b319a53d462608d3c9d2b049c74a85009e9f0c541684349869212fa1c4c3891a313d36160828b05e93d2e2248aec8ddb049c3764c4f85220c8c6278df48c1f183c3018df49e9300d40834d978182365c6e94d6b864635aa604c2c318120e5c24f8f4787a211642378e909e8b0f0c6b04f438522356a7a0c1c3037a33a279fc3cf1ac13cf61db83b513253cee18a82ce9e73039c0814f378182374a79ac147113935167818d3c872b18341ca4ab787a214b2131c12704c52aa655b8aa885cf0cf4148832305ce37d416186011e2a3512799c33d05860b9e148832306b20b9c798c5f10c093cbe1e88bba9e5b3cb4236846511c53cb64fb846711ad34fe69f8df4987f30fc2784f119e2211b423289269e232ac4233890e9d0b3a1478888ce95a70cf46044aa995a60edc1d78aa895a72aac1d98ad29bd737ac7814f2b8936356a781cf0308ca119c4884395867a0e52794cf2908ca119c4894f29958211b449e4f2787a623ba701c3cf00d6380a792c1e109aa07da791c889028e2482790c1c104bd3c7e57b833d15c53c761da8f1b87622922749c9c1138a270c7498c5e9c5f0ec47174f19866a0bda78bc41908553c564ea83d3136d3c4e18a83171d213c46236899c8b6f131c2db4e5f9cbe0be2787c3b312251656062859502553c36334860b18113c2e2658de89e130a7c783c27b059d2b3e567846508ce2472567c95308da2b3a782cf0508ca119c48d4f0592a211b45664f03926611b455d4e4b8676128c7254db59b6a14721c4cc591a7a195c60183891d51392e72583629e03039c1cc4eff8296207a77ec4d51cd1252e61b894a9d2314cc7484efb817e378277cc4d31af93bde23486529deb11a46be4ef388d630da778c3b7075e2ae2777c14f02962062776ceed07660ebc5614eed95ee0edc55e4eeb89d6107c25f4ee9829e052c4104ee7898232ea772c5430e553b8e0a5881c9dc30c8c2024edf9dbe28bc1d98a489dbf0ebc1db8a2c9dbb2afc1d98af4902f053c40b4edb88ce24ba76cc14910553b5e4a0814711513b560a388a09d3f118c74f4ed386ea200a768c23b1802395432b83ff1806315256bcb11076e2b22557cad707662aba640c4711d0e32046b94ecf88ca118c55649fb93f60ebc4fe4ecd923e0ebc4904ecb898e189a2aac55509e13afe2338ebe9d93134c2794ec788de3b160dd84929d8730fc62c4ec188c630343b04ebf9d0e32047544ebd88d6189a747c2951d1d3aee14a87631b5736ac318480f829e052c4074eb9866a319e1e78c669d6f0ec41dc8ab89d6b30cc3b04eb387620ee44ca435b81820d6a758c41b08553abe14a83589a3334647434ead88ce194a755c4d31cd13aa623884d70a353a9e19e8d5a9b9b07846e64ea5852e3562747ce8f0c0a0d62751c3b1076a26c255bc3b107720ed455b4af987620ed457c4ea18182360274fc46711e53a760a3888a86bf365c1af4e9b8296208a74cc1e109b617ea74bc46308ce232a4b2c4d312c935ae0938d6a9d2b17646634d5b898a356a73ac9d708e2273a4bfce7512fd324664888d29d27271423889be9d2313742944d0388de340a746c2871d193a3e31787609d1b39fc1674e8b863e11bc2494e898c9618e47434e8388c63a0a73fc08d010239fa743c41508e21162742c46708ca230a562c6170c5a37ea054c0a903b92466562846b08d22462562c94508da2b12741c46708ca2452740c0bf1b0139fe0ee8e6c850f0a1c73ec27b085539ee154842a9cf306ec0c44d818e76360273bc16b04bd39d623889789ce711942318abe9ce311942318ac69cdf35643674e6d861a0c5c2494e6b861a0b3a6a1cd4306b939a626384f29c671194719431385020c4c1674e67906a20ec41b84711ae5399623186269cc70cf471e4e618826118c6814e5d89f6397272fc2d5065a0bea6a0cd41080d397627284be9a43007c16a42a187960a846904e5b845a1a9a72cc4c109862722695c5351a5534b611a8d2c9caf14cc6df4e55847634b2729c01d003e05ec04682d49c6f02240458e369ca3039c68f4e4f803e00540684e4d899601b411883cf0a2a12340c84e4b817e) (q (ReplayFast.packedGroup 6 0x39c6a28a5894730e5417383a7145219541438c9d1cda143479d8d37147210ac20d8c350212032c1c24d379a6e0aa26b5cd6b1b3a32c2740c92b1bea24da69bc0370211077603d808503b932264e889d511a610540b88d36874f32241d383950e22327422482e71c3e13ce7e584f31f860f447494e1f9b7a35161e88fc2991328a432a848f18f60bea63ace2d0ee128e60768fa28ee30d1c3b843a7872a1c440448a2905ce13f464e8a3918ea0e9a51cc395089228e464482e6993b0a1c1674711811a1c42644c0e714b20f4464483471f520c4c6a74c89868e094a173caa905cd320e0b88224967f2cfc07f4be980fa3d520c2cbe9030a2e7a044c089191128a61e6839507920f3c1e183ad05cf11247548a2904720b9a58bc92b1a2a24da388c08103b90e562a1839507921c421cac3950a860f343884b09850e0b52582c02919051c46265822f0e212bde07180fe954f046c60243958a8608bc26583950e21282e13d8022872b0f3c1e183ad0caa08bc56884490a860e54135823305cf386c5538e1b05ce3ca469e8b15127e2bdc4e142e79c362c147828fc1193a282c1734af79e3e2b0c5898af702e2078c70f43958caa0e541178ad107860f3c70d83ad154f2b3c65d8af3154e2c5a1cacfdb07290b9e4d6899f13720b9c4c74b058cee0f4c6a249eb8026008473d43958caa08bc56883cf1c360eb42248b05075a0f0c1e789eb1c360e5469e80e71e223a1474080fe960b3f747ef43959c3627ac62c8d3d0cb23c441ca8f0293d7386c7e089eb193a26e4505cfd1160927ae50583d3047e27aa505c23f14152b460eb8190954f2c945538ad11e662c2270fc2c31c3d32767828fc107a6327424e84d7027a2c827f0c5c719353f6e10783849f83246c49a89291f823f6a7efc93f114e051c4e14fdd9e5234f25fccbf911a13f6e627890a9f4b24cc23889309ccf3f144aa4e1b898e386a637cc590cc6176412f865718063c840bf8e6694b30b6c0c1cc6f018e05c453240c798be29640c140bd81da12ec25c8385018e02f257ccaf91385399e71d8e669a9b13646a64a29955228a47d284d115260b6c0a38d7d08da2152549ca93028e3c9e79388f09fb312ec25c80bd00453aa63168fcb159e3b9c7e249e191da23c468d88ee93bf08e4130445d91a23c8441c425387863164754865907a2171c7d483a50582039c1298ca713bd094e62c86590c76094c79689e108ba23527ebc2c905e93afe2338d18940723e45018a651d7e298278ac3c31e293f561e88dbc9e2b0d3c0768f151fa73cec1d44f1587863ea41d282cf01da30d2583c0eb07490b4673682d095f33c541e9847113692a9643a88a70646220a549c85b07a62162541c4eb1c5a12fa279ca83154a2a845498991076a119c7558aa6892f18b457c8497093613cc579833d161113ce27b84f30cb2119c3008af11bea2c1a510c23502e228826b5c9af1bea26ea508c3b71ad5171611c8f210b8a08a24f1ca11047236dc4f18a570d762992508cea907a214647e18fb114213f460f1813c9f9f0d0c7d44fcd828e215a7e4c4d1047238ec0bf85549f8f356c2338fbb93a63c8e0a388b69b6f08e45224c078a32301c11c8a52980f301c6db4a4989ee19643008c7918be3eec7918df504722922791cf2313493eee1e98db79b6e08e451d4af98c5a2be45928fbb15e52be626084f71f8e1962316c62d15f13f1e30083590c4e119c5784fc593ae051c45d4fbf80fe01f412a4fbb88ce356a7b3cbf9028e05c445b4bf982e2274a0c1c4c118be36f4529897f17f2060c0a38d3d076e2152749c17d159e130427b86590cc218947498ed7028e3eec202832311093a4e7498fbb0c4d398e2608e628d031a0462f4ea99b7a3aa2716c1eb1f7d1216242871098b738b462d87848d0336f4340470d9f8a3f24252868109a213c432c85c70c0208e433b82271f8e078c46442db9f960b6c3408dbd12a211c44a646819ece23da16dcc5f12a2246c4a68681127e3c1420a84d705b61c327e5c94112aa253c5678fbb1df13f2625284d118be13c463c86590c023f1c11c88f09f8f3da41e98359123d12964a8894d11a224fc494841509ae078c2638f690949120e03f808109053f164aa895311a6253c0f18e3d898238f27e1c3471f513f0649f83d312693efe0f6802294d30c4419c4a63836e0592340c51b0a42135c11c8a6085b71a043128c03076e101419182db150213143344a399472298c5344409824e0edc191840894a729542388a5298df31bc52c8c5f03c625f252cc1e312fd28e65348a3914b2299c7dec4c1076e11942794cc38472147c66182289d53317c33b823f13bf278423889de98df2fe4532897d14ae298451b84c71d520edc2328c6e97f331645fc865892ff25fc4bd4bf98b8e08aa5f8cbf90a322fc27ddc3b5076e2ad2799c4651e653ee619182be9a3f2ff468f896a9f6f08e46c94d5d86ea35727dac4ed069607b425f4fad9f5a2192514caa91452295a7d9c06d19bd361e11c8d87045134a62638d289f6308e463c4a29940628a2508ca1118b219643008df504a6276a7d7c23904493eb65fe88509423094c4ec4a03949e0f4c52b49eb941627e450189eb189e28427d5cc0501fd3ea61e183a2987b07940ad8c3c945328dc5278a45189e28a27d3c2391ae53e964ba896d12e625bc4b883d3189d) (ReplayFast.packedGroup 6 0x12141438182890b134427886590c02171c242849798c2078c35d8a52892b24a448d8291121512164768df511dd0a1e11c8e3b04a705fc12f41838b8201844b883b912dd01867e683b9028e2152013c061004e28a432a82530306399c5678485098224741438940890b13040c28cbb076e121222ec1471169094e030802705160a7c1298fc504a6061422e84859dae271222ec4c108da0a1e1db8cba84a7255448e8941121a13dc191865f0bce0afa0c2c9a1028e2212030c449004e28a432a8061053e060e17c82fb050e0cd472f83430542010a030c027072a28a40308183061e125c7ef845d06860d8c05f8239090a17542e985b5180632c44e789d31cea35ca0c1c061004e0e545148c590cae300c0c28d9506860d8c06480cf030612547e783d118c5060e2578a2900c2009c1ca818506860d8c06780c91b2a13f40c1828706263cec01182530836316a0c1c3431f9e0ea41e880e7030512be5148061004e0e540c2834306c6033c0648d950d020f447e78495850e3ac40114185830a1c342608edf0b8106163848f270d010186013839514521954030830f092e11747ef8239068606147e783a907a2039c24285d50ba6171c6018227093a147a242c2391e42031c1db8882830b10a46ca82a5053a132c7848711030911767828eed0472031c2ea85d30c4e300c24a84c70a3a2be428f40c78472117479084c703c61212030c02705160e5451484af0b8a0d0c7e783a907a2039c6de8c590cbe179c06380608b8b1714386870890cb05fc64d470d847231ba384c4c10d0208e463c8fa507a63c3c7ee45c598b2197c2f384c11dbe01842e0cd3d0a4311b42338a34895f0e540138a290caa3c243888e6d0a1a0d8408444a588de0f44290418584720dd4386821f04a2061224bc36b11f10b9e0678108817b05bc64d406191d623a47dc88f0804f009c73380611452195422482e705f20a1c72f8059085612bc20d80bd00460e140658b3f0e4d0c3e47c8821129a254411c84d7082a11c428e867d0d0618d42ec8e7708610b9e2248061004e0e54265828b08520a8c14d82e7061e3f7c24b83b51122051c4d6449786d6386c24b84a31f8e36dc5778c731e95125e2428147092d121624288b6892f274c242c23902790c3e36c88f9104225344a8823909ae11c428e867d0b821c3461e88e485cf0a2c03080271c3628a432a82e705ee0c7c1878fdf090a0f4c1d784050c4218943008ead1bea2bba242cf3513710dae4be814710c50c3e4948935067a1292173c28b004e0e54514865505822c24501808d01161c4473682550a1a04140738497090a08e45ce85c480c3009c0308e6685a708e4790406180c2009c1ca844914520b9c16984b9061e10aa169c2d31e0a386c16d86690b5a3ea41d483d101ce29647b38d54861f0e54013844900c20b9c51484cb085213f47828e1b05b619a42d683471f8636141e8836b01ce12fc52c81df14a50b6e16d8ae3076e2aca16dc3b507722b0a169cd4505b5018614382d314523cec22480610caa0e545148c9d062e0c3438884930a1a10a418781088d77039c6ce44f38e122f9a24bc8911c5e2272242c9291c5e24d2187c42b006e0c3a1d3c05914150c3e73e8e7a804f28a432a84f3004e0be463b82f6804f11241ca84f70cb216d4300860d09e6009c24286610c4a18ec2e383a7145219541608c89092e1aec1e8830f05f60c7c76b8147080a1c3e1da8892861f0a1c02c82ed061e094410c870f03091c3627e8c748d770e5427b86590b6a009c31d84490582322432a8a290b8e180430684f3090a125c35d876f074e1c32387c6bb1442051c7d6470d868e1ce46a780e704a2086468f8a2103091aee0a38864892f23ec65881e3017e2cfc39c874301ce239c11a8226890b28a432a848505f20a2c24b8e80890b28a432a82c1050e397c1458d6b092e039c58b40278d763f54013430f89fa132c17d8e03085231d2013c30f1f860c3c2248a29004e018621584af0e4d009e279830f08921dbc1438a290e1e13f435d8395074e195426582a305da10a40138c7504a2086411c8184804f009c286849308de3ec2013c4fd05ae121463a868104a208645f882390d0213dc33185d904c231e412f8b9f17da04440cd8027007a0182187c6bb09e60e542248a290caa278417c82f705160c3c524870d01ce278c6374a4989ee195c60186590c021a0452489311f4a3e9a524cdf507a62482386c4f70cb2171c3868a9309ee196430686011492301c637470d89ee19642e3870d1527128c529c239044d278e11989e309da0e146a784bd15ee081a4f0c4f3074e28a432a828705aa022c736850d020a25fe60280b71bf11aee279839509ee19843128449145219544f086bb05ee0c7c7e183d118be1a04529897e8d770e5422482c115260f4435d4a9398be1a044bf814714711aee224876f0caa0e5451484f313c213dc32c83470e72039c6a785c70d7528e64308ebf10bd1aee51c8a93028e25ec4b889750d76255a549c86110b6215c35d883c9473329c46a49e189ee1964300844913c20b0417c82f705160c7c51c84f70cc218945498c5f0d02294e5298147080a0ed442b4a3992e237d44b949e19c6227840a3885b10ae346c42c44f3872a11241738a39186a13ca69bc8ed076a23c261aca39072a0b9c70f8395089228e451482e71b0a)))) (q (q (ReplayFast.packedGroup 6 0x2d922a5c2bd19950d9e03e8dc116d908366f58b6c83eb04ec0bd415f8026059208bc117007207d4002856b0a961674004815e800b000c002820c82730da45bc4137826e04e45948b2706cd30961808c248f07110c3c182ba9cc3029404742fd821e06642f540859cb2026c01e82fd00a237345b58135010a37242b54dcd9b9a2db209ac193032a065c0cd8b6916ce04d45bd4e59857a2dc40198e31987a011270fc09d06550ad618482b499d70c541424c3d81ca2db2176c2ed187910ee6228cae886b10ec21a42eb876e11b41754065846201940844c8f8a6a023c35a8ceb19fd321e235846912390c6e1a0831a86db08e452e436786da0d9c25f43f187e22c1a59ac3cf05f52c1e1e18b06966714d41fc4b2d879e0bd22cdc0990391034e64384cd0b36075c26480d303e60864599817d191e2cb459a866b1c1b15842be89e2991f07646474cb9990e13342cd850f0a22076465c804281a7075c264865501a6039410f40d3990e13340be8b2d166a034c599859b81c203422bbc5770b35382e264821f16a5330654c88750296263a643c01103b2010a193ccc1064d002e64385e300160ac26f7c96111ba053c5064deb81ca3282413c827101e21726f3c149105137360528dc181ca011a679c01300420ab2623c4651c151db6231846b0da91d766008c4717f91b9e37886e7075e368c37947599b461d1c3b683af0eb91d1e1e5829f0b811cde1e48cf28e6b1d1c39b83af0e691d1e1d983b70eb11b9e37883b30dcd1cc602980571945125e24b874707661cc26dfc4c31cc102162f08276810702140418163049d36de118830e99c70f341178760831f063c671819099e713ec6794c8b80da075c2a18c8b1835224e118806d01d606440e78893058e0e8c67282f69b3b0b1c1ee83a28cdb0fbc3364d85852e16a26b5c831137a0524464433f9dde3b5449c400d84ea0cfc0064d59882236326a8c4631d6934be1fb8cfe9a3f1f340a7880286370c6c1b74d1b83c605c41154d0f89b63d6a618c23517fa097c0b78e78873713341188c30850b0a141cd82d499b302fc2dc470b88de1c2a65dcd591a650fe627283f90a59324614883b908d239ba646c4cd09fa0efc28a4c8987a637022cac0ab021a1652257c02f095d199e1d8833d08260a5c6fd82c30ccd30366068762990308fc0f2822497df0cc45f74c77821e026c2b84c75836605ea639c4db02b6280a62bcbfd046a315a637c8ad1072053c4104c5b828e05244e445b18b62258c0a388de8b63052c0a488bc8b3316642d8456d845e041209ac1350ad930f61868f06986b0b041d1422783ca089a5c0c04f009a2e020e3c04f032a05fc0e340d1806203420fdc039007607ea615c3bd07be0e92613c1b702d1301e1df8e1097e3131c6e6451b89a611c428d4bed89fa3d125f3c315059919fe31b867e93d718e44f54b9f845a075c7c04b9d87de3f0a59fcb1b08d22b3258bcc6b02cd2be608c80d495ef029c08f8cd8835f015c0d7808e84ef0c1413b82b095b302b408580e8959f029c2058a68949329242ea4ac3877e383255bc233156d2abe1db8ef495270ed46c04a5985ae0b3a527c3b70c4d29262e38cae947305c422f4a29879a3102510c1e30bf5282e2da81e30bf6189c1d68e4a9407079411a81f693d723c40b7818880bb009402e41cd833607324f1c0db1bcd27860368dee926f118c7c948f188c63d923b0c4fb1e1516a62318760812b047c2d44063812a018a335c0930cd51c262998708818f0ef406348e7898e3962089c10b0225178e01c85e2916b130c75e489383aa073c04746bb87921aec442c53707ca1032386c3b30c2d174e29b83bd0ba51c2626e8529037236fa35dc4870cc914be67c83370c1d122e245852e8d6b11fc6974681858e0e8a1f4c3e919fd183e1248247011d174e1ef840c8b8b00d401b80fe8b83014c02c82f88a3b015402c83a8895f027c037449787620ee439a449587623a9a242c22f1a1d0d7619e835c883719646f58f1083a3047c12a4027804e08c432a841b03a111766468d348837009c1cac2310caa0e2663d819086d7106c4f541d1831e064421581d1083605ea1a4c4ed06910c3e0c7819103a205ea0c2c60f0d69060e0b88d54818f0f6c39c40619d66268c1d98992804f1124013854114520e5432a8061066230ac73f8c2707b6388a030c02700c22b3c2a083951d1a399c68480c7098206140c18f971975060e0c183b3028e227a0c1ceab08b9031e260891d129e24dc2698f9080c30e5401385411d1a0184782830f1a12031c11c836b028e26e44e7899f0306274a1b5c883116622dc44e818385863202063ca6512fa298451b8a4f02e2131c23882c307663542030c395004e150474680610caa031c684870d0982148469e8183028e25cc1d9896e830728e442a885905862182063cc590cb2171c26884c10d020f447e78485098223d447788f711d611941c44061804e15041ca80611d1a3422030c183072a195403080c70929018670d836b0e1a148469e80611d6625c21b5c4d109e219642e38e1b06d6121611c8c79092e3a146488f9886d723b4474829111d5060e1ca8183061e031e70d8ad91e0a0dac28085d9018d060e01383950caa15047468d0903050a1e0f18a528307134426081831d0a34f47cc8eb3155e0e244d1418389a213c433185d90982) (q (ReplayFast.packedGroup 6 0xfcc67f44838d9238d20aac3d113aa13440aa4403845e150c64643d784623582190c22f07ad05b606389c1076a3dfa0afc543045e031c4e083b5075e26ac64689b682ab27540aa816d13a6113c4e38837064208cc201815f047225ea0afc21102be0524467440393aa08fc4b3432193aa05544e6816d13a6113c4e38411106e263429d84c90a3e19ec31581490e2a233c4ce80ef18350afe4ea8dbd12f505b6277802708a1055606389c10df61bf437f842d089a11244c689d3106e271c62f8c5908de197c33085a50bce1894241899d06420ed44d5816d02aa17b41458149057e233c20185e3055d0c8662c86610c4a19dc62f81a51d860c84203864318ed05b60b681bb0292233c157c231055d05860b0813e8bdb0d041508ddf01920da420e8e3e8bcb02fc79c43e787723a921f1c3b91e850df66c5897a818f031c1b889aa818f031c1bb89d2818f17b44ce898d05220f8c1be8bbb139a1bfc26984e509e219643008df5136e031c0758d3086fb17b44ce898d13aa0df43e585e513a60dfc1f389aa8bcb0df43e585ed133a179434d898c8a5f13e459d437d8c1225ec347852f13a617b41be899c8d37113c22689c70ce22732347c60912f614bc4e98cb30c1225ec29789d30bda26744c686710cdf113c4e346098c1219ba338c4c3082211a461987148cdf273433789d3139a113c2f6899d131a271c261841108d21c54317864b06fb0ee41be89aa8cdf27542f6899d131a13bc62c8659004e18ac4e3864588221c52304c42d0c8a1822326cbed136d19164ea82390df61bf4268867718f213c418586630bb2362c66281250242066c6cc461f8472362a304c44d13a517b61f185ae8a5f14bc2f689d48a5f14bc1f185af133a26345dd89cd09a60f141de89ab136e0a4469f452f87c61bfc711832f0a5d17b662c865f0bce145c277898d07c6009c77289c70b5e0c7c4ce8293057d17961db83b913820dfc4d54269899a09a22f1c1bb03ae178a2d7c541078e1c4a1f3cc91004e271a1f1c3e3066226741bb89d307b60f944db89d5076613440138ef5138d0f8e1f183e706ee274c2a085e50b5e198c2ec849303761bfc0e9897b07ca33144ea45e588de0ddc4e983d107ca317c4ea45e3999225ea2d7cc5907ca27520afc22d0a86057a2d3cc370516319432c8a0b0cad168e231846b11ed167626184c514f515c620f817a8ad7013c2d344e189fa1822103c4631211080e27082111c2e09142268207040607ac5314201882208022a8c1e50c99148e11c8f5118b219dc33183ff0bb2277a221c1d3087f150c09741d197d605ac5f24055863a06e4293843f023e110c0e8822f0212148c02a8f0d099a02dc12c820f01a1148e0dc811f0a4e10fc22181d1045e042463f8d2289070edc77041d18372149c0e844438ada095221fc3c30792384a217c4631f3d0c8619083d51d850f663078b330d690e761ce83d910fd0f864c0829713050f666bb839d052221ba1cec39d1aed0f5e107826a86cf19c429642e185b20b842cf434988d2119458e42b7845a3232159c4e51edd0a161f08b068507047c2e142738a82302a134c5410d1d09762638c1c841b05244634201852e37ea0ffc16f0449073658089bb0296227a0dbc2fb05ee09ec16a415f83ae09a20aec34309a20d8c1458ec08273009c1e184e51c220fbc29a866d0a5a03ac3a18481049d04de0b88c80826b0a646fb412f845e09b208bc2ef1abe005473540e5813633ea042c40107b100ee6358164800b00145bd803b16e6381c00a8e30807700145bd8dcd16d604d41068b770b3a2d945b0810d00720bfc04280d91b662dc415e80e50ad6178410081cd16ce05ac01d40e5809e1a6c5b4816b02bd02165b28b61041a2ddc2ce8dcd16d604d417f810d010a396400540859b9a2dac09a8b61041a2ddc17f8b65021a16740038e59056100166e68b6b000a2dcc1068b77010a2d9c0b5812e800b08345bb830308de37345b581350b3a2d945b0810d16da04dc5b380e5009e01440268b6916ea2d8c3b7842d000a045c5b7836903e606da072c139041a2ddc2ce830316c200e46e68b6b026a2d9408685710c3e2db42008dd905ae03940ae8b7481cb08345bb8d7101ca36ca09bcb29164e110c3c181ff026e0a0c1a48166810b30f404241cd85fe0af4337408596ca02145ba82ff1bfa011c6d9804504022dac0408b71002a178415e85f714b23dca097cb73025e07342d785e1187a080617f80471b66011403f8b7100260af41398165085a0aca0e6cb65039a191412d8b6f16da080427c80e50439071e13c8e06836f1d7c655853916b506ce0f68e28835f00740bd41a3822230920afcb67087e35e20aecc23070e0f5a01dc59d00762d946d98b7102be0af45bc869b184904be5b3812f16e605742d185510bca0c240d1842f00762d9415b8007041a2ddc2ce8dc90add057e5b2808516ea0c5402c836702be2dac0528cdb09122d9c2178b7a82bf10b40d7816b16da2d9c0728047008a01fc0af41af96ca372409a842d16ca02145ba82ff0b3a00f45948b27035e178c5b481b316f610bc6bc8b66836701fc18a8483050a148c0fa41af862a016417f859d007a0d9c04781af16ce10bc5bd8ccf03662dbc5b4825d038d06be1b381af036e2da45bd804f02fe3daa2f1c04f0bd90ac62f182b09b83068408b459d8136) (ReplayFast.packedGroup 6 0xe4c22b849d930a053c4804457840e0ec419e83310a6a356c1458b2d0582304c1e8872a87272a1454c898907623a841bc87e4840f11ac103418d831a048a111c3d10819063629a833100da1cac1f58cd68247167427d853502461324267818d14e629b45358a6f0446279410882451bfe144c620422387620cf4111844d14e1088e1c984630826127426d822308de16141198456831b0634294ca7b10d2052c4c1449d882a1272267c4cf14de2dbc43344cf824616740c68a7714f629fc2948a23058611a41d9837b0fc6133c1f28a79024e192c3348e3304fe18e430582210d9114a62268a7c899f133c748449d83ca136c31f8d010c7a3d1a0c6c1230b3a063424e8b6b1511127614b846907722db46ac844d15390636542833d031a2eec1e88c15152d0636542833d07722a5454b8415031a2734748418d8586119468141238b3a048c0c68a6a88af104c31f85c90446115c64d89808727078c4c042238c7e18f4478816f02e21bfc47e418d94da0ec4537872514ea11445dd85c30466047c53984630cd216b46be849d09aa089409e89e502de23f412586fd046219740c6808e824716740918a8514ee3e141dc8d511511048e2ce83b30cea11a40918a7f15020b0c32986131d9229f45dd83d10726126c6be412384462eec1e884690cce2eec1e883b31546048c7c68a908447167429a8222899f11bc6df4223867a0a5c23483b316e20b0c20986670b522b441e886290c5e11bc294860b0ba2133c569845f044617f25b8cd5915392b461618ad08ceb0ecc2ce8a7b15320cf454b84650586311c60a83d117762a5426984150cea38ca5b7c14b13012db614b82c30cce3d4c5684b6b852e0ee46a84b6987ce38d25b3c14f12052d961ef8d6696c709147004b6188d21c3211ec22f04dd05660f28159047a07da5adc6ff19ea2e7a599c3bf1aad094e11a825317f92ca62328d7c825311a40944ac588d210445624037806e3d22258c1b109612c9e1268b3287b30f6430782b295a316a46b18936867f0cfc6b54ab784620622158c5111bc9002e1188190800f002c00382b0869f012c0288b84869b13f425f834f069a008a18bc4691a510b3e18b82ce94c713346684a5995b6292641d8a418292052c46945df858a177c13b49d5823a0c54636801f19b9274e7bc894708ce2c6a4e6c3d11829271e07389668c130f4c30449c182de08a24dbc4c31aa106de28981b69357030408a499d89ca09e43e582ba931b127462844078c421754093840718a525ee1e98dbc880f2adc20349679492098212ac053031506e60dc82549213098465f8c588ce735943394115822a374a467c235044d224e56e846315c120de01f8db319420bea0d0ca4108e2290a0cec1a1033a2f42258c4b1095612dc25e81f48f970fdc6b643e788d20f9a3c1c3b51d5d1dc61818f728d1f007434745ef845e17ba162c30505890ade2a182b68a970bfc2a5475f81c2324a389c3bd1b391bfe0eb8cf08dfb139469746fb80962e02364c3b318111a6e1da8e8e8d1f004478a467b848e334a304c3b5189d16961e08fd6890713f43b843d5845a2b421d2c3fd1ed10df61d88f3285e307ac77542e19aba00fa15fc03504f60bc4155415f823635a20aac0cf0192107209cc1b502d104a61db82971975048e260833d01a7194c24a861305c20e4a063c5a513a6031c11980d302be0df2063c12313aa139429a80d30b4a274c06389c10b8614b44e683d107de134c4db83af1a81048e0af897b0472057c4bd85a513a6362c069c5a513a6057c06982bf01a627542d289d318b219642e38155018e270430489ab076a04e44e3815f12f6048c09486fb07aa0f4c4db834707860e9445a80e70472294c6aa8c7903ce067c2b540d3931a031c4e0860913560ed409c89c70b4a274c33d80d3133a11a4241467b8272271c30489ab052a16944e980c71382233c235867a81a714d427d823100da306c06981908cf70ed4326cf2b1af918260af897b018e27040938f588bdb13040b6c3b708d2189a09cc6090c1a18040af897b018e270409387cb0b4a05b41ba89ab089227342f686610cc618942ec864d0a6a13944c68139136e0cf46fa8da105160a4405f899d0e9a233c33783d10a5a08cc79088368cdf10141c9831f05822cb2326c5a5004d182632c85ed089227322f6c5a518ca274a2f1ce2b09ed169629d898d0b4a267406389c1076e1a6a2d2c67b131a113c4e383cf0992031c4e083b5052a169423588cf046201b460d8bed09f626dc4ea8df5030a0f4c30082c10c421e0417b45a5889e271c4c68295018e27041da84c30c96356c317849f084d057e2d283d1045e150c0af80c713821bfc30489d30bc627541e989b709fa0d1c1e183a51b8a271c2f688cf0c9a11a4449899c8c9b057c7a845ed9b8a271c7bd89d48bc718244e985a507a208bc0af86ff0bce178c5dd85ec8c13169411786ff106e18242f3866f119d182606389c113aa0f4c32645a58b4a233c30489d3106e19be0a4866e8cf70dcc4d546098b4a233c117815f098218244e3846b116a196469e8d7d18ca275426a89cd12ce190e23e8e168c1313bc01385e3089217b677c89cc8b4b1bfc2f3815f0b4a274c264898d19161a6c4ce45a58b4a08cc5cf45e7845e13946978b9f0bde183a2f1c8cf1d0a11ac1e78761138d169633b89d48a3f))) (q (q (ReplayFast.packedGroup 6 0x135427886570b7a196431d85c70b6a18ac2d482751bae231253cc4d509e2198c2ec86590b8e29e46804d039bae232a680c371199b33346eb87b2999b1c9c11a8c53127129e61e684d509e219642e38a79199a0dc45518dd71191154e6eb88c2871b0b045ce4275805a347420984d503c236b40a28bf103f609d4057854d0aa60e344674cff88c6336a67dc3b905221932678c95d13fe053c46c4cdd88ce119446b4cdb88263b0466bc28b13c1333e1db8d6e9537105466744259ade0eb42124a7793c2256a212c28b084a29da510c4c71441021618080848f9713943e5468f803e1a3a1f5c12315350d3e29b83ea868b01341a74135868a04d2337c3af0cdd282e2638a0a99a70ed47234779876a1de2668c3b51af90bf604c82fc81cb04440724085822202123accd950eb1333e2638e988d37118c34d4ccd9bae1eb2664ca15029e238a4f0c8ff1f2a278253cc4f70cb216d4315841314f216a265fcc0d09363aea636cd09062631b265dcef11db932ce5548ee68fdf0a5414987ee8e6b1cd477345fb8982104c76083530bf5323657583b5162128364ff83b51419281649c83b512450e3e0f28dd702e208ac1c78a3a93f727ec1da8a04991705fc4784c819ec62b721c9c28b072531fe500895d1a3623625d2c07d174921f643e8889076e21e263bc9bf076a26a2578caf1148e375c4954c7588e23e82636c3db14e104de09b8a468917122c1364a1389aa134c5094c6b9ce62c32628c22f0dfa0f6403e8f0c955b3adc55683b315a9313e52883b5147d31361f8836787de0d9a4b2c4d512c9074e29381d298830edc7a84be597022f9455f4a8f899636ea4fecf3d134a0ee44cb49f1951e27c41dc89fc987f283c1da8a00951f0edc1da89ec94e30d1c1b7425980fe01f40408259088504de09b88ec91bf29c446f846311c529c6233846b142904de09b8a4294bf168c74f8a5a91633a6c491846715cd0ba679882e890972a3c1db8a70903b22c4425881d0e4e217a3b0c761004d23d652f846711e930f61d98a84986f26041d98984986b0edc77e4c3387963c6250cc9dd141a28647db87d2984b031c23388c48e4f05c43ae43a5874a3b341d8892c89030fbc1df87268497092c2408f6c98270fbc68648a39d0e0f4461a488d91460ed44464c0b88ca031a0dcc11b03713026716878497fb13bc0134bf7866a0cb404743eb89ce09341f5852c97e711941618e8897d73edc3e34aaf89a22aba1dec3bd0a292f961dc8adc974b08bc1e180eb192e01bc2b643f1868e0fc243ec3b5077221f25c2c817105d2a5e26684fd068612fa1a4c349159119ce5c28673152d022665c808897433a5c0634b858ce611945374b6389a20ebc1e98c3e8e271ca418e8e1687bb083c5b142cb87ba0e8c3898ee5059639aa5c0c3b7076a2ab25bdc243011d2de67228ec71f1d2dde4c183b113092dd603482aa8b2b036c2ca45ab861616aa5b9c16f0dfd2dc643b814b1321156e2ad85b296df08c45b5c06d079e04125b3c3d10b5d15261e98548965b15140974ad187723d421c9c3cf07252a3609d81788637130c6c6412382460dcc18d4a6d83b63132514c53514471334514431b863614d409184cd09f628a24f3c5c308a1169e20884d30982169a4e6c4fb0a6a0e6a18dc9cd063623f63f287bd02961e622fec4e51a4d0c6e47e85fd02460c6c4f3490388de199e0b888f0863714d427d839b0cce053c29a84e5144627945ce866d07de0b2423e831a8ccf139447488c11206049c1d786671201279e09188fd0bfa14d45128a8d1312049c1d78a8515a2279c273866787de301c536852c871f0e3c68b45fd91fa14d409184fb073617f43338ad108d623a44858aa312052b465128a99151a2a8e0938d2c8ccf17f427d81230a6a0e6c4738aa30c4e19646008666954735bc54c45fd89f6048c29a839b1546081c2fe89049547048c4738aa309f614d41cd84e5165a2b440a78ee7131d2cb6474814f12d92b4653a8902954714d451289e7151a139c53a4a9d82e2345a54aca9505b32a7416e82d917412a765f982e517452a565d28bf705c62fd2041c2450106183a539ca7310512a2655383f918092a066d68a7b817e1d3253cc28b14ef392c5f84a758c4e101a539c14f102129b6073823312cd29ae48183af1201288e4c383af130927964c383b7130127361ba812291ff08c466648fd86e2048a0e9c53907d609b40ed853903a51cae0ed83d98dfa0f620e9c1d30d6a3e1a392c23305651b2614b87e08ceb21bc0a389048247048c1e184e507de2eec393467388d2118c53945298a52346a31fc4e71c1e093469846299b360f7c1a384e5050a34c22e8c34719f20a14339452981ce384224cc25f02de06ec2ff412987720a5c0948499093636ac6fd449d87ce34ca0c6c22f1e7d048e294818d0992048c29a84fb1836174424e8629029e078c6cb837b0f6118a66f388c08ba324147ab89888b3b08cc657418d831a29ec2e888ff029e260a0c6c5d1031a1274542418d824617440c6859d0c52081c31f8667931e053c485463f87620cf424a86690c2e194c145860b0cb61894632863f1eea2d9a31fc98713163cbc337462987622a644828ee70bfb119c54b45d18246172629a851389f6133e60d8cb9055d115e0bd8c75036214aa1c9c23100da278408382c11e010636091859d031a) (ReplayFast.packedGroup 6 0x28fc19e81588ba718ec67f45878462363c1f883ed0cba0aba2b9c41508e2343a2acc4cb0e6e009a006c00d0aa70de4089436788ca28c20a9cdd71241003608983750b0e003460086590b8e16d406c84ef0ae6108c0a9855303c236b42ac8d6f19660eb41f88761004e143427283668ab3300432c85c71e2208d44678d2d08aa15642bbc33d1b49054e23281531ade00ac4fe4573923215dc2b94595846634aa2c3c231001a300433185d90cb2171c618457782a613546b78cd113fa09d455f45739d9e35bc4fe82750b2900360898375001a34bc26a84f10ae615dc32c400d82260dd4118800d09aa13bc278865903ca15cc2bb84650ec20f0c2248a2d1cc628ca2bbc4c10c4e33441dc8a2e8ae728f47de8a2a83f70edc6be41458e6219742ee808e815f08c4392400d8aae13540068c4f165228c2006c4d509e21964315841308c6109c016863b1a3a195c2de8d7d1dbe27f41c381e11b9e05145f881fb0bf602bc006455786ea044a22ac4d50982115225acc811ec60ec457a44558eba11542a8415388ca0ee46b741318772244a058c8c5076a2322015c4d509e219642da8dad0056078432b85bd0b8e1c9c11a88cf0eba155c0fc80b10262054c2bb80c4870b135427886590c76195c4fe8cff03ca1c9c2fd88c4843b13047324159846205620b9c5870ae505660368cd282af0d0c7e98ac282270874089884d190a0874063821d02261f5442684ef029634f450a84b51401044e10e83850f4e044c3cb87b4822708741c287dd0f4e05f426a84f10cae16f432c85c703ca08d44678a030eba05640fc811302ae05ca1c2c3850ba6135427886630bb2195c2de86590b8e087406383c5878a08d42ab43c584a6207a1c2c21d018e174c26a84f10cc2189432c85b5043a13bc5408e49078a0e1425a8ae114fe102455843c589aa13c432c85b50ba6392410e83c515ce052c44743c589aa13c432c85b5150208c432b85bd139a0f143d78557029608ec58e47af917222944558aaf1101174e10e88610ba623dc3cbc147018d169614d85a48ba7087426a84f10cb216d427785d314b612d40638e491485174e10e886109eb052c063421d843a13d43cb85d30f5e051c3dc45d3843a13d43cb84ef0462174c3e985d11dce119440287d08ba7052c3dc44f589ea08742d884f70cb216d42e9846708ca203445e88d7107a0f3c14f81e30892392c71e88e08ba71ffc77384f70cc6176440e8825107a22f44ae81c1076a0ee41d88cc512c2256c4af896b0662174a41ec1471a7a2362412c8251a7a210a40ec5b10ffe13dc33185d9103a20f445e81c1198e3c846628127046625ac67c8960907b0dc477384f70cb2195c0a3844911c223742698415076e282c14f88d6903b3b9c27b86590b8e16d432d84c1101a20940f18cb11f92346c05f885101ce354c2248841103a1c341db8e3d108a211c19d8c2a8fff20f44ab814711a916c62d88849101a053c41244f589ea087427784b50ba21ffc232883f12b63a844f6483f846220161e787608fff13bc27a8ee70ba308c41d6876089eb08742e884f50ffe258c69e89fe8fff13dc32c863b0c56118c209814b0b52257414583e714ed13d610e84f50ba208c44e683c50ffe052c50c47ff939a25847db896a8ba313dc32c863b0c56212423184130b520a2c4f088411f3620fa27ac21d046213bc2e889dd096a255c4ec84f7018219644c684f513b61c961e187608ba320f40a589568aaf13542aa816b1e490ace01f8c9f02110876277821d056613a635d8026870b0f241188760856713bc15983848193033c0648ce085670d0464f8db31bed06d60dd84890e4a097a0b4c169184e06d415944b5846210961e68760878b0f146d984b485730ae42284353967a0e9c7d9421d86a623cc26a84f10cb2171c21284e91a061f1c277821d154626f42ab83311b662cf22abc989134e2664153829116aa382c6a344e9884a0d4c47984d509e2198c2ec8657180619642e385b509de155c666854109d20cc45bc85d1100a2baa2e8cf8d08a113a626a8e831cd22ab42e88c6d0e4e13a463a459597022b72212c35311e6135427886590b8e109468189cd06e2272c5f589bc884b0d441a988f309aa13c433185d90cae16f432c85b51b5a00ac1b88a79139a2a042128efd08ca39cc3f88ac90476314a212cad71a9a3b4472a8595024a1ffa1a9c4d509e2196431585a90826118c47984c1084a34347738d0106a61542686c8f3186b135427886590cc617642e38557846230c2212c4d509e2196431585a90516118c479863b0b6a0d041b884251bee29e405f8cff186a155c3df8f9b0f79155e3308557024e037261ac9871f36265a13ac4d509e2196431585a90c76118c32b85bd0b8e16d47348d2304e923ce4798d0d147e34fc5188465186934fe1a082a1008930d6479837114a230d44bb48f389aa13c432c862b101e18ec23184130b520a2c4f088f302963e744b748f390aa3e6c429480f901e2174413c8f3028e25da407c80f104e052445f44b584d212d464f836291e305c423888f09a7b03042dc4d33876a37ba697c46711d711944754d279afa334478d4c75928631d44a44805939639244024d2388c6300432b84d503c217ec7344d0d89aa13c432c85b50fb639244bb41378c76171c476813702e222d468b83ad071e0b046094d019ade)) (q (ReplayFast.packedGroup 6 0x1e5c0a7882d07ce20aa3cbc813101620541dc8eca8e4b21fc44583b90e491c9e3938a410e4e02d43bcc9cb028e2522393c371016a1c9c0a487358a4211b47a885210772051c4d347278e4e109c0a58f51118a0ee4461472792461c7e48a83b90b0324647a8422b829e08ac4184577914221fc2acc3b70e4914860a389988a3f208c457814f107510de5f2814b13f9109e23584690837052c46143e587ca109a202c7270e3d0a9611784e083eb08c40fa40b5889202d214ec3c30e6902d65fe80b509f614d41cd836b0462195418740b58ef2101405a842b0836032205ac405054a0a745fe8779016a106c71684fb0b01106e2178576880b0dac3bc855917fa02d412584cb0a3e106c2158165083212ec25c84fb0dfa082c21b8d4f0a4e0f44554853509ee32cc33086631e52148431285d9080a06d462e441b8a3e1de414584f7083632ca28fcbfd016a139c28f8c9d17391de605a8bfd06f209d4007807b00811d0e0dd8df287bf366c1ef8d308a43148447588f68e6b0fbc3a1467b845e083c13740c9897203246fb41a7854a0a740d34559816a2ff42ac84891c2d0b9e1e682e68aef365439a416183d605822acc0b509de150c0138245025d13561228dfe8457293c41540b589de02d4006817b845e109205ac00d09de0dac05a86ff02f6009a05ac0b50ab227c47968ee6816b13bc05a8231084a003405a836b16b502d600680b5045e13bc21240b5845619ec2ac8aa909aa13042788ee71af6196478886010aee0a2c1aa80b48457156426a8e85045519ee1e1800d09fa2a3a115c9fd1af907960f2822a8ab313bc2ac822f001905ee33d817a87270cbc1c9475d814a06421dec541077915de2bb8f111bea244423289328b0310a43c2447b88f61602393c46908d6204a392c4d118b235f432c871f116a11a4409471f903611b443f470b90320ed440a434d84663db209fcce1027e0d32364c7fd05861fca33cc4fb1bd118fe5638aff05862c6a2eec3b7076a243a09ec171027a1c2c69245d38c4e16fc63945d19ce22cfa09dc4fb0276115a2dec297158915de788846d08ce37d455d4347868e39721b6c36d163d0c4e1898a708aaf303c617852a87eb0fd4583455397ee0bd2245cc87091504de1d581368aa31044218448b959211b44a444558fc61b243f2442f9b3e36bc35e43bd89fa0ef2213cadd05222afa1f6c293052a243a1f2c293052a2aaa1e2c01f05590e4e307848a85f30f2c17c438f898610ba1c2c4c50c9618bc14a8427093e356a13ac3e50c7d07d627e83c31b89069e6708c0882e71efc1d987c282b318ac31d85a91e9a24da0abc34302ae09ec1d4415399ce1074541414d855e23fc0d381f4826f304c70882c901da008a089c4e71ee100362a9800d026e044c2778375187e05344fb8153004e172406388e3028e21320a9c00d026e044c1ba8a01018e054c664414d801a04dc507811306ea28042778129142a27a401382910a6a112450d8c650cb218046fa8587141104de089837902b2003409b8275070a044c1c789fb070e13dc32c85c70b6a03640a683b512c223740a38846829b23644ec895d18fe05340f18cb102e208940568172871f13bc2e84385822603346a9427584ea0564006811306ea34cc6784173818a08dc0b9427582b204dc006811306ea13dc32c863b0c5613fc50681ff8826335c2d441598aae05640ff8ee7026e0034277846711b222f4402850d004e078c224858711c2398c46d41ff8462056409b84ef100905662ab8137001a130427b86590c4e118c46f896313fe054e53d8d80826f00340898153001a04dc2ab84ef1dce119466e89ed12b608c43b08449078627d44f781e31cc504de0068113026e054e1ba89f0826f0034773846308ca27ca05ac0b50aa100360068137018e135427886590cc6176432b85bd0b8e0f1447b814710c104de61a811306f20034089837514861c7c11884d514aa13c432c85c7026e28d403685c90ef2299c251833d149a0fc41f6865d0bfe08fc0ff413789aa0034277811306ea290c27886590c0208c424e8a5b144e1d8414883c31bea293205ac40f085500ae6e98df5017e0e4a006c159022600340a9837509aa04dc27886570b7a19642e380d909de0de4402802b0a1a009c2c382751afa171c11a88cf1a5a042c05a402b82b2044c006815306ea0de426a813709e219642e3842301b213bc402850d004e161c13a8d7d0056309213acdd707490566006815902a502d62e384d503ca233c22a81f9016a0cf433c415989de20fa0a9c11306ea04dc0ac84d509e2195c2de86590b8e16d40a98ba1116207846d68235119e34b422a857703f1054e089813702b20de41ba84d509e219642e38d6f02a6334413a8dd7127109d613a838482a7044c1bc8375026e056426a84f10cb218ec2e381531da20ebc57885350b0e247c1c78ad482b3003409b811309aa13c432c85b506ea0de454081590b92135427886571806269c4de89cb19a21d742298e4482b3118c27886590c76336a09bc113001a04dc1ba815909de0de440280270a1a11242c381e509aa174c693846711ea398c47745d391da28f451d8467075e35ba2c3c4e5189904de0ac8a5f09aa044c1ba837909e207946be86590cae313c2fd813682b313bc0ac883f00190566006811309aa0dd41bc858709e219642e98a511496) (ReplayFast.packedGroup 6 0x6cc211852d1dce0edc1d9833f041a0d0c0ae828507be29620d9c1b31db2230a0d9c14f083503360668c9e82ab13340ef84fd0686100c6ca82a1001a055454182c9051105560ef8d95080600341a182a1083a0554076c0ed0365077e0ef84b9081e0c4c0aa8ddf05161d3418d846b1b850c6e6ee85a91dfe031a189c3cd1b4617045ff828b04621db4189831a83bf0d040ef82a1066a010a0efc0ef079a129c1a082a1084609b43d784cd097e2a0c0ef81ed053204d41a982fb017e03ec139867909ee19642da81f117420e4c10683af067d1f2e2f18a728f5f133407782f0894f014c02c82f686270c4c253479788c6130c4db864b051618e44f0473587662fca393c48f05f51c9603f807d049d0f1600883c48e3f36a41664713807e1d74023470f8272309c2c246f99a3e1eda37bc50b1afd1bce26484fb0a66306a337c28b0cdd1ace26284c713050a8e5fb82fa85370a6c1518e2c8d2b052c459416d898605b2340c8a7076a22420c2cb3d1f660a2c16081848bc7052c0a488c08bbb177444483b1112917761d788868b7b08c45f644d5845a13522cec857076a216a2c0cee3119914b6063814b0a591566211833f076a15dc0a485588aef1c2c0a580b0841b2e1440b820c8ab3053c416452d818e053c40f452b8f360a5c3ce444388861e4c0a587ac806f0f3406780371bed149658983b71595148614a89928a3f130c1dc85bc89c7270c1da89ac895b29141da8a56826317740988920894f1bcc1d786f08887053c7af43938726110a248c70f115110de4a083b51255076e78e81da87ef124417b43f3849a2fda173c06905cd09be21b887c84ab0a541498a2a80af015c12a426d80d6003212cc0330559086e2da85c70901076e51d83af147906b67518f611349038e1a183f30d01020e6908c0480d704a40358083045e0f3c29c8d91187201b415781d50e9a15b405b826d0c1e06b2041c06b0a7204a41e784fb045e145427781db04de086c12c826d0106019c0718df884db0fdc3e58df083b701ac12c81db0dfa020a12cc06b0a7204a41e7822f04da032c244852a835b032c296852b023a06b46728c05073e0bda035c12900d601b41e7856d03ae2e7c65585fe819712b4253406b845e04a427783cf0a86032c035816304b2010a065c22f043609ac13786f9196a3292035c0cb00d5120665885e5195d1156119811288873d44524441f981626621c9cf5115b50cde3f887f705221f92197c7ef08a9055e1df8156864313ec5144161883e0582121c54314d9074e1e4810282bb0efc0ae41a38136068a0d8c47f0885054e2728480825f13947204129825204bc1228b9f016a04a409787130a72091419081b102a6074c1218b270885090e12183138296053c34a42439b4e1aca0e9c0b512320cfc7788ee682a708bc5d283c30886365400b412f816a04a429c84ef02a6075c6c885ef025e09241238c8f09c611420a9c1b1016a04a40e98243062611f410a891909de314410d83751552054c4b28d7c848704a40e980b50362246423e8a1304860c4e23e821508fe2e941e186b5088631a429283131825054e48c814b029e054a121c33f1de235f20e9c0b509de04a40d881d302c62464628821b06ea32ca0e9c1290a7219b20d8c1290cca360c11781d31b0608bc29c8ee5066e0e4a0a9cd6f101904a609481530a86075c37f816f09ee04bc32c82331fc104a60d88153016a272c4d08243138a04a44d78375063f00fc1ea4243836202d44e589a116d20dc44d7422b935e0a5c1dc85e28363054c1158c590cb218ac26881b1018e0c7c1218993181a2602121cf9b1b0a260a0fecc891d162d8a0d8c6ff03ae08b40fe8b2d046606c41218677028a0f441978ee4863f316432c863b0c56197c116854303ae1bfc15b89eb02de11bc68b8493063e147c4cb8b631329147e7cd82c3130912762378f82884f0a447dc422b816a266405a822b137a302c620422b816a26641b880b518162b444d341fd879208b427786ff173e2cec6558c7d0435054e0a981fd15b6054c52481fd82a607f4115814f083602d41b8814f0296156440c441b8296204a165c8b50cb108ae0a982cb1db2316432c862b083608ac414441b82920b2e4618c590cb218ac460822b9f36031a0fecc590cb2054c05a81fd029e052c202879683fb07f40a487ae83fb1344461849d1189054e05a815303f725244e58147115d054e0fd80b50456147c0a981fd028e15da0fec0b506e2109a0a9c51f084e106c29089990dee0f342668c590cb2171c7a883b313660d0c5d282cb09fa08bc2218f0d018e1a3c11981fd02e2054c11480e7192d106e20d84048a3f232c38f89231232245428f8c411271147e62c86590b8e16d432d84c1045e0f3448c86cd122a1c34658892f017e0d0c5d281030596039c2ce8442845702d411580b50a3e24641b88577028e14864cc8c411379147e05a84278e6a1c9220dc46d0a4108ae4a189151232251462c86571806146c68c83d105820b0c7e1892e83f71c9c05a84c10b0207ec202851f18b2196411588191026333c40641fb816a1c9c2c08a41016a1c9c2c08149016a1c9c2c0841b016a1c9c2c0842709a207ea2c0c5810aee147a2c0c7790b021ed629089148b0313442c0846d03f707ec19f458192720edc2c047278e4e02d41b8851f0f5f101462c86590e4a))))) (q (q (q (ReplayFast.packedGroup 6 0x2f8c16782d700c502860538bdf060202842fa855f016602945ea40b3814e2f7c0cd8be3013e2e3c58280b2814301740538bdf01220c9416e8b8f0142387c5ea40b1816203ae04f8b8e81cb01740538bdf01220caa058c0a717be2f84180805d0122012c5dc8039023202c2059c1c717b102c62f580790be60e1c19282d705ba308c5ee405d8162029c5ef808100ba071c21e83690ede2ee45f080a5013e0b646f6803917aa2e3c5e680630aba18640728085032a145c6768bd080bb2f8c0598be101d62f645dc80390232029c5ef83030122029404f8bd5171e2f340cd804b19320172075c0b317c2029c5ef83030122029404f8bd5171e2f34172806308023e2a059c3690163029c5ef809117b6029404f803d05fe0af45ea8b8f179a2f64025805d0abe02c45f1819b022502c60528bd5007a029c5ef82ff179a027c5c7804b00ba157417e8bd70aca17e42ed855f012202c40758be101662f7416283871852384a059c0a517aa2f3404f8b8f00960bf45eb8091168a2d1c0598bd1032a044e016856881d702945ea809f171e029c5ef8bcd00ba02c42b285f905fe02442008328816712c4675843518d102c60538bdf01020b5c16e8f0717b90176019806305ae0b745ee827b00ba0aa41b08bb0805b04345dc4001800202c401680b302e2315c0e0811301d502c605881da81d700040f9818f001a1a02059c0c7016306cc00081f3031e00340584001800200b409881470c59000600080eb0226009c059802d027e0524646413f831e00b409f818318b205243318c4f0bb20b4a0c1c18f047212b209fc13f031e00b462c81490cc6376c627413f805a052409f40b3805a0e1c0c784910d02167411c8c590c3e19dc63c86590cc60ffc18581110b8e176435186a1198a22947a08171030616347d780b301d1044e22781b2800300040d98113089e138a089c1b30163113c01681470d01000605885dd000222341f78bba8003134c27886590b8e00b405885dd0002063c2ce835304660fbc0894001818e13dc32c86630c76173c2ec81d5005a06b40b8838703b60b5c27f826f0466097c1308225045206f408584a103d2116c22f830703860002137c02d02e213fc13740b1805a13fc05881db038213dc32c86630c76176412f8233018e05c4137c5c31eda127463b41db831e158a0eac02d10fa051c4fe418f831e06ce016817d0ab20cfc1da81b2839f132c60b418f81d613f41d68a8e826325841da895c81d717740d680b1828e00b601681310162142c28e84b4805b00b409880b100da076c254800b00da08bc0ea81cf16d603ac1d182c7031d076e142802c81630e9427e802d075a1c2c058814b151e2812098c02d02620eb455484fd07ae04a416d402d83b600b41374107820e05bc728426f85b602d4137402d83b600b4147806d04620eb46c782af1972147427e83f7058e0fc432e451d835a052c2ee44738462316411c86590cc6171c2ec8b6b08e6097a147c50b027e0a3c21b89bc88e706ec07389c10bfd10de53d85b8851f0ed42e48796827f2ba41da8b0e81db08d424c403b8496023a016c1db0f5e003401684e7075a076c1d281310f5e15dc50280b103c6112439b85b9017e132c27e85350496155c34d8e3d067614741fa803b17ee16947018e2d01da04fa016c1db0f5e34dc21b823909a21f4463c830b18b2242432b866307fe044434d85d90e161b1c362892108e6097c0e28027140a17ec76081e903ce00b414747d183b61ebc6de8d368f5f24a41da893e8f2f142c11883ad189e323434a89a68c5b210c1da884683b7132429d87970f5e0eb41eb84fd035a0eb41eb84fb09fa18b40ed823909322aa23d7c4e107491e5e11880b1089e1c2c0a58a048e6f24ec1da89248d3724f41da89268cd713f46b0451b875a13fc451851a8ac725c41da8974849309241fc43a3879e3ecc67783a28a4b00345328235143d142e227883e894f01b41ea44a3867a1a6a23fc4130f2d111e335825c86b7111c39b83fd06b629844e7844708fe287411a84990a4a2b2c251876c88ff111c2b18b230b9211fa032c50b00c911fe5908acb08ca111c11885631646273c1ad8a61094e092c292876d04663db423f8b2702891db626385010b9e097464d81bb0b5512663a680bf196216cc2da85ad0baa126464d4737894e2c4a34ac23900da1a542ea85b50b8e32c47218cae8d2b3314335c1bb055d16ae0b78ab6894f08c41e4876108a10d6e22384a70ac62c8c1908aed045a132c39b8b130a7207d4581835b15962a7c1be8b208ac7145c01384a796321a544e74447929a111c4e74109807e0422251c4651641111e0a388b2883b113c0914309873e2f9a166c025015a013401e8309033633a42b4858d0abe03a402f838705ae0b320a0c563028219aa02ac09500a9101e2038c6e88373ba41c944078726316c77488d087bf3ddc4044393915a316c4a3435b845e132c27d8539182d0d4e432855486370ed4060840703e316d430081f109460d6a0cfc2390296187c71d814f18f219dc2aa80990222067c2d543138986131c4c442e7889e009a164c4f118b2134c5504289847225b2142c5430549077e4318239117502de0848105016e03420d9c9231d3a269a0aec26d09d60dd40664035806a0c3a0aac447091a32f40c440cd819a08c41738044819b108c0aa8919019a) (q (ReplayFast.packedGroup 6 0x1f2208fc4710ae619fc7224119889e13a2089c6c9100d043e2338f508217242c083c98f028e21d2075ce6b05da3c5a072c5990395038652c81fa804b110c01240b7807e02da06acec1018d03261998c66818b05743e040c38a22141c2868c1b088502ce1988158813713ec063809b0f7a113c3e380ab1ac208c422140ab87960f041e387c10f86128c3e240a5849602ca04dc0a50d12026c058847d0f9211bc3e684d3015502ce5938bf68163092c29a849307e636c2055c7cd014a13c432c84e70d12026c12580c70dfa2c9c5fb8c8f079e019c633815905ee1f1c13d84cb053610a41a382d4814b02943dc8689089a1f2426d809b0f7a113c3ca870f0f8e056c2088007042e02ac23784870862031c319862b02b21d8c1e587c0815738242c28243065a183a04dc48901361ee4055844d0b0a1f243ca870f02b6001c13382168157026c052c26d0f9902860ad8006813712240dd85350136385c6d887cd0f7608cc6f9409b81361f140dd84e70d1212242278e170b0a025c3e387bb0466093412f85d5116a1eb437e865c81370f1c1988884812f0ff400089cd012e1f342218084812f025c04d8e1704d9026e1d787c307fa000426684fb06862a3415083ad001a026c3e3809309a61f240b0813681371a241fe8001053e03246a440978f7e05cc1db8b650f89024e27886590c76031c20984630f5a28e4063800d1d8213c432c863b0f5a22d4333846f075a0a2c34482c105be1efc048c24b1eda09342a94085889e1f1a015c33d005501be62c86590b8e017e1e7823100da041c47f4039934a00b601c8add089e2b8c1368029934a00b451e8ae115c600040148ae51ea238ec02ac4531f6100a60148ae1005a28f4571874900aa224c2328aab0496112429a8f6d15be08cc12684d30aaa2fdc762405595c600046be84d315be112402a4029805a28f4571800108de3ec457289a5005235f4269847d15bd00a60f18fb115ca139c57080291242224c26584490a6a2b7c2698e3d09e20cec331813b0bb208c40da818880ab2b7401cc14b111100b65718029124200040178ae51ea200a40168920805f09145cf402d95c2224c232850b155500a64d28147111100963d987c7028e1e8a003cbcd01422ec404280250222001c5ef809b080204ac2cb857d0149001e0148bd9004a001c5ee80a1176219545c782e301aa378a014c0291782001c5ee8c1f00722e3c17980f901ee0dd41bd8761054d00a6012800717ba02845d8839115b2162c2be806e804b00a4012802e80532f840038bdd06d22f6c182803d00a202845d880290622102c19c82d7005a123c2438bd517c602640cd85690abe378c017c655171d001e0038b8f179a0094049802e800f025c1778bdf179a001c5f084010602026c16b805f19a9001e02a8bcd000e2f04085804d0156024404b82ef17be0b5c0588bd900b200a459e80b30326023c08f8bd7034a06746078be281670af417f803d1ef9001e0558091012e0bbc5ef80b117b20af417f8bcd013601640428029023a023c0c98bb9021a001a055c09705de2f7c0588bd9057a0bfc5e6809b05ae2f8420080b28123025c1778bdf179a026c04283150121025e0178bdf179a02c45ec80a11762025c1b48bdb17720bfc15e8ccb0afe278a04bcbcd005e2f7c04d808501232f8408884010256164c02fc0b117b2153c2bc854b17b60da40618be0804b2f7c04b80a1176200940558bdb01222f640588bcd17ba2ee416e89e31a22017a048c2ff012102ae04b80a117620094042836917c22ee406180ab0af6157c2ba8b0500be03145ec82d706a200cc608409185ca0af404840d58ac215f4061c0a11762021405240b184f602845d8803305c236cc1ba82a9171e2f3416b8de31c1a2ee201ccbb901422ec40558039004a014404289e30af611042af85751bc6031406182d705c60d445ec8033055209c40a0854c812702c42b0857d01422ec4037c9e3177100be1868029168a2d1c567833917c2024c5c7802f00dd02c60508bb105ae0bbc6f18b8e81270ff45e680a11762021408880930256165c2be80d51771029657c8bb880df351c03740a180521d7a042c0851799024604b832700bd021606c80291772036c6498bb080c70dcc228405d81c2327a02ac36917b500a604280a117b6027c5c780b117b2029c5ef82e5014a2f5402e802917c61dc42fa855f00c500a601e80a717be0bfc172805517ae017404880291c260ff4059c0b3064901565e680a517aa012c02e80a717be02440cc810f0acd00a60538bdf05ca0bfc01e805d070e00a45e0839f0bbe2f72014c029014e2f7c1728bcd014a2f54327819900aa2f5a058cbcd014a2f5404f8b8f014e2f7c0508bdb010a0244040803301ca0b5c16e8bdd04f60c241548bc106c2042c5d882cd01622f8a072c0a517aa027c5c780a717be02845ed82ff00ba02441938062816717dc2f0854a81430da4042c085014e2f7c5f08401179902165f080a117b6027c5c78085014e2f7c180805d014a2f5407285f70bea17842af80b304ee2f72059c0a717be018c058c2d705ca0b3c13d8bd8810b2f8c5e6803d00ba029c5ef80b10c9217dc2f980b30c3211dc04240b380ba178415a40b1979a012c0538bdf00ba068a050c0eb17c2029c5ef8301014215942fc80e481432f8405880a117ba0a040528bd50336) (ReplayFast.packedGroup 6 0x8b64418821154a0baa02ecb2700ba3eaa104c0190a6a092c224822d0412087421582430972353c29384930dfa2c9c7304243885612ec1258449041608b675881648413139c1168deb041108b625d842a843b112437e8535133a3c5c15d41d1803200ec03381d0842f26b40a3892883a300641258b2717ee00ec37e853509f6132c0e78c6708520a6c24181b68033074400c80c70d5617240a386d4803307441d5821700321bc434f85b9028e02fc3a686c28033074410b84490e8e00643a3800109f63b9c7268d888033014c00c821d0d3a051c6db86be843b078c19e8e3d0d52051c2e486d0842f113c27d87030d5e051c72686d883a30eac03d86fd0672087422781d1042e02d439087030eea1d9c39f872d098e0df4508875306ea1a420e8c24b003211240b2844f00b2385c24480b50eea1d9c3c5873f0e5a1abc161832303a10876398842e842f02d43c541fb810a052c3f841db98d639cc2348ac083ab0d0c59982bf0751072e53d8d4280771bf4593803a836b132c118853509c1068e0d187e8817b131c12e85010376173c05e81888363113c0b741a391fa113c04287eb034606c4091816f0fda06ce2318f5083631fac22487e709a635f423384650f62142c3f041a3834604640138001139a1ec40a38092834705bc0a58093829a0dcc0d2879d07721e6c049814d0992000429e83b10f3e13f460d8024829b1ea40a687ab18b2196431d862b09a2069427f80930f4602ac01287a71f36336c3cd414d834a024c27d81a3099a00940d883430c521e841db84e5029a1e6a0d8c1a309f606943cf83af076608c43d0879b0a6e298a0d1c1a50f3a00041d881a2834b06c41b981a50f36024c3d180ab08d20e143ce41b18f52069404987a30f3611a47a887ab004a13ec29a839b0f3a14ac32641ad847212620d2c093004a024c3d1847f0f4d024e08c844f0f52069404980850f52374405f8d530169024e26987a5082e024a0d2c7a9016a1ea400080850a161e4c22487a51d56119c3d341a38c521e7a0cec3b119f9064e1d8835c81c70f04071414584620512055c19301561e620c9c37b032502ae0c98377033a214c055886d034608e443b41a3833a214c0c984df105214cc18d81a2833b20a40c984c90a7e08bc1bd879906e621a40f18d97033906661fc81b08157064c055837b0f3102ae0c981a31052066443680c1076a069443583c301560fbc1e8887719621cec2ad41a5935620a2055c82901561ce20d1c37310d10676270886a83330ddc0c9c19310ce21cc2328875016a048c0b788770826134462c8ec10cb2195c145839d141620a20cac11902dd064e0c9886d032a21dc08c812283270ff4414887503320f2c0ce8449053e21c426984f10cb2195c2da8e4b0325066643a80011dce06640cec16f029e10dc40841998a1620442338872832b145c0ca802702dd065643a882918b2196431d84d1029e204467f887283272884207809282df26240b78193144905be437816f07d608e40a38905093219cc3b6419390de051c482818f8caa0f520b7c3eb031e289411c81931532134471d855502de06ec0bf8ab71209064e33a83eb031e289411c8499046229bc5f68c3c831f0eb433a822d031e358427e8a850766129c537418f8cea2a641f5898909a213c46308659017e171c02f8128830717bc6c883d905cd05ce23880c682c3058406c8131063e03120b0c7c5027e270c0b0806b02610586062813103ae150c33d413784221352015c6010c1a00aa098c0c7130e04dc4e18161132e11940988cfb007104c609889bf02e611244de4173826e270c098815d137d058609b89c3018e04c44df8987018a142c4de815d000232fc01c4137826211344df4131827e04c44e189c512ea04dc063413f889e26f40638373130e00041c780388263031409f86f3027e113c0638997027e26f4098803916da26c42de80c4827f270c26084d3026200042788659027e265c063814188ca189a09fc5350a260312098c9cd018b03144e1844f1ad5031646480c508ce031a062c33f027e0eb409884fb018a26fc26988c9018e105427886590cc605c431d85d908b611bc5478975001a3db41198f21106104fe0628ef9137d04c62778027067d0316224833e818713bc06184a708460cfa061c129138502ae073843a8137052c44e409782961ea2049cd4901690216042809b0f7e025c3e3808501261f3406287c5076e04c43de40978f7e04643e283b7089e1f3427b865b0982031c2328616810b030c055808501261f3404b809306ee1f3209dc6070c89030e1b980ab8f9a009c04987c6812f031c3e2844f0f8e025c04987cd0f7a030c3e287c1094602ac33587c2812f1f1c04b87bc82570dcc00040978f7e0edc21180970f8e024c22687cc812713bc04940c582561ef427d87bf0c8a18bc32f813b099203146a387ac827731943e64131852626dc06340c5823205f401240978ce21f22049c0c50f9e024c3e4847d04da13ac71a8097043a031a04bc0970cca1f12062c7cd01261f2426880d50f7a0a540624093818e1f3409887bb01261f3c09bc4711f61024e26980d50126026c3df8297139a1f02098c7cd018e104c231826d18ca196431d81310f9e385c237845b02de199c37f87ac82631f3463286590c76031c2098463026211c45b9845a82633d7c3d6412b889a))) (q (ReplayFast.packedGroup 6 0x12c027807d172a094408d8e050ede353a03ec0030a3201f411c86b680fb01f411c869880fb01340278d87028e1b7a03bc005000601d636d8705028e1ac2039c01d0006132465481090742137c546401d800600740bb8179011a00846ba401d809a013c5e38003003a113c19f401d809a013c37d8003022e00745e2407189ae007e2268048803b10045df4005800a000c00e86fb06f600fa00ec53309ba155a002c53309ba000c2ab801d003e3c4c001812b000a0e7c08e8082800b3c4c29984c90096013c72b87090236093c0c88b7d0106138407980051716036c3438085028e069200ec0030a6613740268051009e00742ab8bc2803b000c00e801f8a6613ec26480f701f2145200ec53309ba0144025804f0aae2e5a001c0510096013c08585bd003a01f45cb83450006395c38481af154d000e045810b00fa0d140258051009e2e5c0018ba71f7e057a001c05100fa012c085801f175e02e42de8b7f003a2eb4597800300ee01cc03a804d0a320dcc39187690e821d5411a833d01ae311c23d401f8172022c2de810b00fa0d1400e805100962eb40dc8ba709be0dcc00f836f069630145f48b8d175610040d38776803f0144025834516fe2eb4598823100e2358407a82bb000a2e3400f80db180a2fa41bd8bab08021a32038c07100ee0144025842d088a37045c840b980a201f4025810b166202ea045c5bd021601f41a280510096013c5cb808d0116325203ec07d017102ee1188f3e8173012c085804f003a1bec59585bd04623cfc0c4407d803a16f471c8e9100fa34d4084801d1d2216f4085804d00a2012c5c38b89170614641b981d080fb16f471b401d8216007403e811d0ebe03fa00ec5bd021607b47a784df09920144025804f16622e5c1a28c05017202ec00e84bf02ca0fec299845682cb012c028804f172e023418e83190ae2059402441ed8de60fec18a831119bd0646025804f04262e4a0b2cba902ca2e42085c10b166e06441e183d683230644299810b166e01b40f6839b000201340278209040a1ccc18b86ee840b013402882051a290826026804f0e5e0c5c37542058986184c0aa8ef70dc907b60c8853302162cdc0268051089e1d6c37a8e1d0b9a0e6c3098d150e9506461188bed02162cdc29d839b009a01440c881d18ed21d5468a86150b9e3874382419184622fb40858b370a760e6c000806d034e06440e887330e8a13143348469089e1d6a0e8c04d00a230ec30a85cf03a2076670e86de83a301340288c3b0c2a173c0278d54834f0134028804f0e3a1d5c01c8c4b1aa90646026804f0b5a064438d8d550ed106462d6860b009a01440278d390731062661184c909be37541b7871f01163812085c0f901de0f5a084ce371ca63012080cb3700a2013c5a4864713aa2d2a016c02d06ee1e2438081010ef6347408586408203046401640c382321dea016c051009a030c01681010eca04243a88d150c2a173c097ce1d0e010426061802d02020424061802d02021c043b2804d00a2055461d410986421e42080c109031204041d78051009a05541cb8399093e30ec1e88051009e0dcc3aa812f08de38742e5863908c21d3a0c4c04d00a2013c68a86110c72062411781910dca0f3c35380c709f6347438286f51c42112c024419180a2013471782910dc10626028804d1a2a055630a810b8b9e3872084c37b0dde1a2c1b98745018203c66228e1c805b030c3b9875706e60dec09f802d0d1a030459c40c381e2030a082c37b010904061b986ea81e308bc29f84c909c1030e27e83c30e021e2470e85cb0c723474547877a8123030c048817d14b1030e268846b1afa0414080814f01e2030c62c86590c76031c1d788f102ba26d2082c101080603c2080c0f10202053c62c86590cae18ec6018f7b02620ebc4b98343018e146c0ae8978820311ac0a7852302c103c600081088123053c07884f70cb2198c31585c70c76176408483ad00020edc080809104a60dd44ad808504c6364c1198f6d08de0412048c26d018e16a414580910582345c49b817f08de0d3412f40918b82240c048410181e20ebc0808973018e05c41c68d1682130b2c27b41059916031a080c4f70cb222d4190800081e3053c0b0409f84822dea020c4090c46191201bccb102c1002e11883cd06ea002c1a080370082027c082400b82020dd400581d91925002e08080f10015040611883cd06ea0422067c2310dfa042a031c6af01421c5a02ec21906b62a5444180a113f1008e1ba805d04620d04011850506c600fc1c4402380c6008c1a084cd19ce08c402e8101019e328c0c4815516ea37da0aac231091a298a067c06300461e1421c8341099a0bc41b98cf509da055410240638202018a02ec0cf04620172080c3cd04620dcc3b0402380460dc401ac01905cd008e1b98023099a12dc2768231079a12ec080402384620dd468281eb03da0d0401a8df7019e0ae40114155973e087a01ac373006a07ac0f6819100a6008c25b81a704f212ec2768231099a0f34080c39b08a204040aa419183d636da01ac1eb046200d2085c65d0321017601f875d008100660e886fd04123c1c5ce8b2704961bf40a281d1016a0744104844f003213ec26584291f6a069c70d8f051dda0a2c10e853509ce2a247ef810b0b8a09f425e8d4f07a2017402d822d042e12542cf83231579) (q (ReplayFast.packedGroup 6 0x3dc44880ab06b6227419e84e501e2220c03483e281e303dc08c80010a6a131c285882101e222da031c96902b620e201ac50b00c6046401a40699106119445b4063872a0404224844f016a0d6c7588167030610ac20c821900c608c43b0806901f203f47ec41019d6236da07bc9cd00b903d60808a3f089e006600c800d1489006607a81030202006451f40f581ea0b9c07b40f5820600e452380f507a628ec27e8109148a040451f8e4d016903d60848a45148e03d40d08c5e8213113c51f81018202215a081c857023228fc080c14b12e103de51f88ed0292215a07ac971089228fc0a5885681e7131c53a40f1882a01ca02ec44f02320064671800d01e2139427d83410996112458b86fd193a0dd42578ca11b660172078c44909f614d4531829f0dfa37840a98b0901f60be2001c003033d037600182fc80f3000c03c40d78006151a068c00319d1030e00185688177000c2b740b380061942046c423024602cc05c8991018e3164268865901aa0a2c3e580bb02ba023205dc63b0826118c4f040b387920dc405c842302460b2432c89911306031c4c58b6908e202cc4c040b9829602aa04dc11908a1025e0c386f6811b0f84045c2930a4101f603e820c81070a0c5dd407d86f601d6118871280b7014402d807480ef026c57f4075883a2a2a039c46703c604f2038c16307b1016e02d80b50245016e091850b130a24040a380aa80a3227c02d80511601016e013844f039901460a589ba809b049c060804d0b060372026c0c103e1012e0c084f2805f2c7c3148b0e804304642e8401d80961fcc0108801100e0214263804d1006104c02d8809003a1ff408983df076e11943348d4b182a182c24d8c3b0442152200ec04d100600bc00e87df010a0adc028405b809a00bc4e686f8809b00bc00e817b0fbd012e026804b010a00743ef814f094e1eda026c01d0fbe00bc29c84fb045e298a017c04d0ff202140a6802f0296200a017c01d0fbe150c0108801100e07d428587fd0fe60df43f5402182320dc401080bf100600743ef83c9005e1fcc40387f9052e01c402d856d01ce01cc3fe819318922b4a039c01d0fbe00bc0108e4f07b634247358ee480e3008401788030fe61fe414b80bf00e21a3c06840718fe60ee440384650ffa044c17481928043201c401801d0fbe0f24117802f0fe61214081805b01ce1be400587f9077200843fe811300e1008600e87df005e0f6c6848ee51cd600845ad407188ca0a5c3c38ad280a3053c3db402f805e201c00e87df094e1edc233822f0a8a132c0e784e109661ff46a4842b0ff20a2c24a402f803a1f7c25386f8803b021400e804d005e142c3f9402f805e1ff408c8801075e01344038085098e119416186530cd2184c11884250ff20cf40ce83df089200641ad8a9b0fad01363db804d010900be0288803005e2024042807100e602fc65885b30b5a02144038c07139a039c68d87b680e718a44008085077e2ccc145829f03461fcc60989cd06460edc16087b70f1e11b42f88e1880e30144401808500e2142c02687b680e30f0c017880900a2200c3f9880700e206d43db4071810a00bc40486290002131c23285010b9e14a2028c0970109013e05f805e809b051c3d4402f8f52021411c81470f6e00bc24c87f2805f145c017846900970b9c401402f810a051c3db804b077200bc26687f8809708e43b68084805f0edc4008231077900ae2628c2c803f00ac0c286210f01007604b88028007007c001801d1a3a18f4016c65b09ed00760168659003900b62e3802c803f000c017804b0efe1b3c038801e80972ff4001402f805e000c00f825b001a012608c8018805f007432c85c70099007e001801f00d6012c00f800318b2013c01780490e09013e001804b18b2013c00f877f0093190c024402f8296053c001804b18b2007c358802f0d25013e02580030892012663280488097007c02586590c76171c0268d1d0059013670e86f4809719642e3804b099618ec028804f0232013470b864308de00b4024841508c1013632c85c71c3a05842a1860d009a01443828c3b054a1bba025c5c7009a013c70e81e50db900b670e80c6803f007432c85c703b1007627b80038006007c00e86d6803f000c09785cb0c72007c39e850b0ef634743c4401f8006007c09785ad00161d4426283b90cd211a4061401f80061dcc00f86d70e0200b43b28155009a014468a8c3b0ea227343c8402d8786000c380801f0dae08c43b9804d009e03c405f874d0e7a0edc69484690ec21dea00fc003003b1c040a386ac800700b41bb8002800b030401c4003803e01cc00e800500060134027804b042601d46aa82390b8e175412f89df00ee070436381270d0d01de3518c530d09012e026805100962d645d18077179101ce002801d00e60944077804d00a2012c03e8719046a089c5e58ba70b9603dc07c86390a7637143bf8d1d0f1901f6002801d00e60944077804d00a2012c11c8bcb174e01de07b80f91ac101ce02680510e461c74383823f194e17342e786130d0630ec62a8d450e35007600e801f800601f435b401d80ee00741e8804d009e007a038c04d009e171c6aa401f80e2330a00ec04f00e6007c00e804b173203e45a5808280fb1b7c0a38698803f007c00e807d01f201cc080808381ee358203ec01d00e601dc26b842d000a) (ReplayFast.packedGroup 6 0x105464d8e1508b500f6001807700a202c44e680f7007a0dc404e403d800601dc02880b1139a03dc0a7805a801b000c028807701622734006815d1262053c4da400d8006014403b80b1139a03dc05589b3149624bc57d84f70b86196433182330b8e1764432825e801301dc05581f30019000e03b80ab001a01dc004803d0122000c27b86590c5616a4145817d0c76043c54e82c105be2fbc091403d8a2e0b9c004800302e201dc0558a4b1c7626ca004c03d001208c403b84f70cb2171c2da80ab012a32c405f874d016a292c02f83c90225025601e8009000601dc05589b312e6142c08c899502621194291403d801208c4001807709ee196431d862b09a233fc01e89951f36023201ec00300ee13dc32c862b0b520a2c23184130b8e16d432b84d11d96282c1d681130171002605588ef000601dc28b80090a46009c04a4009925a0464106892e800701dc27b86630bb2195c601865f0c6e19642e381f309a202ac059800311de1b0430f8cc51f62318c088819b01320c2c01e80c30ad61624004813301d2294a001c07709ee02cc28b80270256000c32b8c030cb202ac048814f12e622d46318b6700c1000e09780b30156000c477814f12e5000e03b812f0166134409e86c10006231a09ec077025e057427b86630bb2195c601865f0c6e19642e381f309a2053c048837f136a0214169861f198a3ec46318475024a072408881bd007904be28b8027016601dc27b812b815624bc52589b3028e078c08340d18d2a031a059c07709ee198c2ec86571806197c31b86590b8e07cc26880b30c3e33147d88c63013204440dd819b061616ac01e40b38156293201ec2391f5e08a425081e903ce03a42c7858d0c3a02cc0688479007a10ca02dc93300ee13dc32c862b125e16a414584130b6a145c058805b0e2a244477d8cb0824724440a4887a817302ac03b80f516d228b2055c077025202e403b80ab09ee196431d801700a2134467f84f5113502e610680ab80ee005c0138077002e014411780ab079202e462c8659173e08cc10d89b2815726cc44b80ab00ee005c028805f80ee2bf462c8c610cb202fc2e3805f157232ec2328eca8213316432c85c718c2179468d40779372042403b411f85260232084c03513723cd449a41078cc6176432c85c713be33142cd8fae81bf113c52540dd889e281a05bc3d108a9029e66c8d52813b231c04889b2812b13fc0d98eda8113113c4d940439616024449d40318112029c32a804300620ac2044c0950112142424940958caa025404e80df056102762878511099a02da04ac0950a1e132c266808d090e2d7404e8b57038e10f45a9876f06d20bd45af83e508022d0204ecb5d011a027415e8b52813b143c26584cd00660a9c156827b0caa0bda04ac4870a1e142404a8b5706d2103204ac089011a2d345ae809d07fa143c26584cd007a0bfc15e8b53054e00cc15682d71c462d0413d832905ee17cc04a80dd16a10226044850f0996132463d81d70caa101c39381288173225c4d980ab828e24ba044c0ab19720224264821909961334203880f0b6202c412b80e104762d42055c089095602ac0d581a9041502ae65c81dd0e223982046c1070119007e1e9801e811b02e405581a306f60232055c0ab02122a1c53e89ab13150426046844f02de02ac0468109089a262a084c08d0156132429d844d09c2053c11889068173113404640ab82560234227816f015602e423884f4817304bc05c808d089e05bc055812b09ae04240a5808d089e0c4c0b780c708c6048c59d811e8247023422783130422047e1448c70817302ac0918959018e02e409580ab023e25b205cc12f02560234264853f054a02e4063898501de288c60d86b30e6a2602095c08d036204ac5b8412f815604bc2f1816e8247048c046412f889e0232095c41d011904260558109011a107404689910247052c0d84109817204241d6808d1182048c72d84fd16ee30dc1c08836824702e4055808d12da113c0b7828902e6135c6b98db50cfa05ac31a855082130234227816f029202aa05cc08d089e02e40b7410786e602360838109011a065208dc1e30bf5042608d816f0212041c0b78071004d046e08384c109ee196c095811b0c2e081c2318a91018e13dc32c86010b6a01b4118812f14fe2a4c0918cd2823700040838091084604f45358403023504f60008107025f008c136412b820e13dc32c8423098219cc313800113ca05742d3884a82470d540e5411d867a0f4c3378df4823705bc09181070d72230448688e9022f1344001411384721202085c3710161041e6608107006a242a084c049004d04060588ae906f6222c4d38075028e248a07ec04900e102c603880f9016103c61b38a5a8163130400b80f1000213dc32c80fd0092189c48c8a5f11620404058810388c614b2058c6cd128a040c2e1847d04661d0c058410383c6250c71e833d053a24ba080c0f10122119c0a388aa81fb189c0248ba081f3092c37e8b27028903c603884f70cb203c4125834f09ca0fa40a240f18c52130413a8da3092e10bc3134071802e0032025c4f3009605fc5cd40178a72092409480f101f203f400b807081fb08bc621806712fd03e609480f116de34ec3a6401786420f7470b8245045e14e409483cf002e0662078c3ef0e5201aa034c25b1072009c29a8587004e)))) (q (q (ReplayFast.packedGroup 6 0x3400b842301c2003427b86590c5616a4145863b0252002402980908013002400184f708c6196c21184c1009a003403584f70cb218ac09485a905160f3c2e0822f0a86032c02d800906623b945f780c902b2168418a89d5013e11c40e98cb70b020334727400980120032016c28718c6039c1e8838b1586000a006c4231c6a13dc32b800d006e026c05c802d08c62e844a981e30296041a016c0371c6a003404d84c10c4e000427b8657017216d4315802d008602b4658895312560d5c2d4402d9c6a13dc32b800d006e026c05c862b0662023401683ed0b52026205cc4c10b4623ec45f88f701ea189c268811a8137024471a814f001a18ec315802d018e16a4145805397de0b0454e403789de057401b809b012100de1b880368087003405c88d2806f00340ae84f70cb638d42118037117e234c5d080ba806f108c2608053006e000c67b85a70085014e211846314be254c3698116806f18ac01b828b19b22cca006c4f70cb638d43158423098202c41e6800d1b2a000c02989190c4e2d84373814f0d79014e029801b1b46397c048828b0b521b52006c26d001a38d408180c2818b019c61940c384ea0244058815d0c5600dc1458eb9007501961e6809d06862ccc1fa80fb054500de2d4894a801b13dc32d8e350b6a108c27784c1123200340b6870d000618a40328036801b108c48c80b102ba00342d388c306e2024205dc523018902e606e80ad117d026621184c103c6052c083848b0132169c0ae894e8133122c04c8626805b00b41ba815d010a030c05c88bf12de02ec4bc40c39342234c4e880bb823e3bca05cc0b909a2023414980d48173230c371899b0472319477981490c3e19dc63c815102860484092830b08e211dc046810701860a340f480d6805b0374016896f134208e405c882a805b08ac01680f519220232016c0bb005a175a05dc0bb1ea20ee446240ad847202b205dc4f71ea2196432b83b90c56300c3748c63198a3ec430f830b038606f408880bb011a18743228f9b08f10376234846b118611ac27b865718060f242a08331117e234c1118c628173316433185d91e42230a056cf510cee0eb47c44099923a0ee44954061800613dc32d84c10e1a3b9c55680610762052c43c40658c5203140f180bf098e0e1c04c8017016213dc1a88b330cb20a2c31585c7017224e45868a5108ce346c64182370c4e039c05680e900ca164416b83ba8173053c2d4893c8133031449f8077829e00ba032c157166500be017806514ba01dc1c9402f880e27240f1802f01ca0072017c02f0006019452e808d01722c3c4e48b1f045e0dd45748609022a2b1c05f86551bf101964e480b901322c7c06e8064813302e412d836d098e00bc00183c901be02641d8812a81bf02e412d836d01be0192086c003046614d42fe40b9872602e400e89c903c6039601780031b2e04ba05cc37515d200bc0018379161e02e45638b1b06fa023205cc9c90b92019605c8946805f0f0c0048a5d11ce2724072810d158e00bc1b683930132002c1dc8ae8805f043456380e507e2002452e89c911ce0f0c3be85170c520fbc708802f01ce0edc0f18393024616dc11980bf0bfa14c403286b4821b03940048a5d1392239c1e1810d0a2e18a41f78e11005e039c2ca81238132259c00081271da504364e4800914ba0db424c839281cb274c0048a5d09fa08c404b8535163e022406e40b9828e22b204cc1e3183a048c28085ad0b760894240817f0462251a04ac22f00b7150c02d407784b604c450b89c903c2129c0be8545045e0f241fe8077012a2e7c0eb80b9163e08cc168863f09b2086c5a78b430b7e02640fc81f7021a065c072812c826329741c98b3b07aa083c01f412f80162ba2095c37115d1037611c82310016000406e89c90ba202f206ec23901b9048e263866881a70cf41da80d281ff13f404440df8932008206ec499139102e6118809681670f0c0ea80fe809f013c658403180620a92055c031077902760188678812f00c42704095806230e2044c0311a8d01f6018827280ef00c43b5405b80621452028c031097d013667b833e807b004c00a8420801b245c0a7899a801300c414240038006113c0068009149600240068859001200340a58972801b0134046800d00060dcc0008051007a113c02d8ad501ba26cc14881e106bd016e106852f00050146001837b00a2000c1b987f480a301341dc805b00a2069202dc003089e0144042814b0ff50136001837b009a08bc1e782b2809b000c2278ab9132a052c43d403d8006113c01e800300b601dc046818d00fa26cc4ca86450c6217a402689a306ee109c09f407d8006016c03b818d011a078c03e8ab9009a2b54556829106be0dec3fd407d8006016c03b8211102e1bfc1ea80971cb500f6001803d089a2bec4da814b113101de108853f045e186c281826a80b700244b9800310b2052c06f40098012000c02d808880bf00041ac405b80060024417805b0706052403a88c680b7083400480c7001602344d18001071d01461bd80028013000c03e8008809b0dcc0014009801200361bb800280130024006803d000624bc005837b00022b5402687fa807b113c001400d925a00d457a40098006113c0a38896800701dc004800300a202c407b803d140e13dc32c863b0b8e273449789b3001a14d457e817108ce) (q (ReplayFast.packedGroup 6 0x22010c09b076213140118043013a015411c82310792008433485010b5a16ec24080c68043008c02a8043013a08e40108499018d0026004802e80c700240314069801201a2010c00900410076004801c81af002420d40d580120d6a069c009080d033600481de819700245fc40c980121742062c00913a5030e004873e817f00243ba40bb80122aca05cc00913f102d6004891a816700244cf40b180122b32056c009146d02ae004897c814f00244b4409f801226b204ec00914c9026e0048aee8133002458a40958012229a048c0090d5d023e00489288117002449f407d801223e203cc00912a101de004895480e3002436c406f80122bca036c00913ad01ae00488e480cf002444140618012234202dc009104101560048b2480a7002441c40518012218a027c009109d013600488908087063c01b403b80460b9a014c009098a008c58a8b250006389406940238012031c0118049005e053c07c89508047002401d80c70a4a008c01a802880470024011803b14ca031c017814f12a217242e8876c80470024063802300533c8c4a84023801200a401d8a65162a031c01183b7143e03b4566403b801200dc3c585e6806f00247dd8950806308bc016c3cf013900a608c8009018e00a403b8950805313ec0444023801200a458a8023075e0432014c0090f1609d2011c009162a031c011802901f2002402489d280530024063876d12a2012403b402380120eb400083af06ea000c00e8e11024e271a00bc1ef00a1002600b82e7001204a4004822f006203bc03e4009806e13dc32c85c70b6a00c400b8023001200a4016804f0086272a016c009002e00c401b8023005208c427b86590b8e16d41e4802d083e0d2408980f0805b002400b800309ee195c60186590b8e196c26086270e1a01845188ac9005a2662014c00909ee198c2ec86590ef200ec1698029128a232c19883711d062ab476540378012008c00b803109fa022401b822f0ef20e1c27b86630bb2195c60183fd001200ec6628fb113be318c16981bf038a0c2c08886cb00f100ee0048826806f02ac018c0310462005c00484f70cb216d42e3803716220584027803b02520eb40898a50808713dc32c85c70b6a0024027847312ed00de27b86590062005c00484c1009a04a401b8042809b09b40188231002e01b447f83cf07aa0c3c65e845d03d6082a021c04314b60504518404389ee196400484c10c4e0d2427b86590b8e16d411880090472389c00183c30226107a01bc00909fe00da01dc01700122c4426881db1af900c600b8023098200ec000803109ee19640218626806300ec00080170252150c018800309ee3b9c32c8661116218043068625067e0474070403b8012005c01184c109ee196432b865b0b6a300c19f803b0252150c2018c19000633dc5d081471962252405f81fd18f637da01dc33f002e008c01d80439742297c27b86590b8e00240a381e31292251402a8fae8077005c011880f0012148c3bc4037876e2b5c2918a30802f02c400b80fd139a042c19f4017816227340118037002e2e840a380370046005c5d080b1008601c400485b9017e04d4029803b0102013416a403b80121b3401d40538d9a031401d404d816213dc32c85c709de013411989e6809b32bc07380b2802f02c40218071049614d400b84f70cb218ec32d84e70012130467b862700061d641a183f501c60194150808f053238b40338c33152e0b04207804d128a232c22c85b908de02fc7b68dc71a0d013627b86590c76051c51c80c6808713dc32c80090982246431383b70f6900de02e80b0804700dc1fe8009009a010c01180b10002222c4578d8118b202fc32c86610c0218343128053079e01bc08e881b00063f2427e809510b9014e0218009004602c4457804d006e0ff40008f5118b2078c43f812908ca041c42e4023809a00240218037004622bc029887f076e016c7658e3480b7273420240538086002401188af009a00dc26084f7086e196432d881b0b8e22ac2338d1b19ee039c603800280470024021803709de09b41ba8023029a206c7db885d00a60ebc201800280a70024021810f1155010e02184ef00b50136277804d00a6016e07b802680a70024419404d801220cc021c0b117f900de1368009006e0134419805310ba002435284f70cb2171c45580430462206c0f181711f5e09d44574043801222ac27b865b0982010c43f84650c2e1c341dc8003111613f413440438a820f240048331013a010c45740538012013441980370792005c117818f115e206c08488aa809b046401bc4f700120584450803710b6013440c805303c6029c05880011152043c0834053801202d4450404d801200d44504037802e002417388a08053150402140098052002c004402984da013427b86590c0202c401b84ef011a014c0018f5d01ea016c014806b12f62ad2035c4f70bda196202dc04d09ee1964300808d00a6000c7ae80f50162002401b82310b8e16d432d84c107922d844c981131569014e04680370846014c045814b0739014e01b805309ee196431585a909de002411880ab005213dc32c85ed1561014e01b808d09ee1964315876307ce031c0a58880809b04a401bc009086e00da021c4f70cc617646628ec71f6100de27b86590c7618ac00480c708c607fa004c0090a59003601880028013) (ReplayFast.packedGroup 5 0xdec0fd400d80221aec00c84dd089e14d419f800d06360dec012400d8032023435d8011089e0d44000833f070a131400688cb1d2a041200cc017000e0124069401781f2001a008c011002e006c06a853509f600b401a84cf139a0024056851f003100b60038011002e02ac03e8049005d005e00382451c2e122421f40118022005c09b8006802f00444e684fb0a6a133c046801704aa08c404b800301ea0cf41eb83ad00361aec016897912de04ec02f402d805a1e0c6dc837b0fb100b6302862f0296217c1008854802f00444e680f50a6a08c404b8003089e25dc1bd89ab0fb500460038203089e203a006c053089e20ca003c00d005a001c1b28d2b0e4a011a003c00709ba00b400d844f09f601140098011002d00b61bd8006802f00f400b400d801a001c29a84f90479003610a872a800f006c29a8007184e04e46854007800e17240064007801a006c06a803100c600b40034031803e00c402e80d68063131c00d80d5082a1aec29a800109ca00c4039805a8063003400d80d5028e01ac050802d80620862006c01b01aa00340598067017200b40508219031e051c05a402d803605a2006c02d006a023435d805d003e006c29a836b02ce00dc01d8043028e022c006808e8087006c06a802d006a01741b58167011a14d42728557003e1aec0b080630196027c1918bd306fa03ac5ce8002807700b401a808d00ba007c35d8535012a0134006c37d001900de01a801b01aa08640038063006e01a40284037828e0284035402d8036035400488e708d2034c0c7803b005a052c05385d3015500b60c78053009e014411a876c803700b429a847d0036112401b849317761aec53480a300f6020c067403b8d7614d427d839b000100de22680d280371bf400d8449089a020c32e80d28037023401686bb001e006c02c807b010e0ce41d58003089a112405f801f01860024155832317f500b629a84fb099e170c01b81ab0caa11f429a802d04ca1c44054866d036d00de29a847d089a11240048083092600dc5fb809100ae052403840378a6a11f4226808309260cb42e183351ad211240048655048e092c10c804b031601840a5805a80470c8c04640218296014200fc0370016008c010801f05ce031200fc021003e000c021809d004601541e18231015e0344064402981fe000a010c0370136031c01180550086027411c849901620ee43b6401f8136008400f83b1098a008c021809d00aa00a403c86690b5a031c11c8865183900a60118055070e0ec4021809d018e08e4021809d088e00a4058401f80460154010809901360ec401d80c5003e0322010c0c7004201e408c802f829e))) (q (q (ReplayFast.packedGroup 4 0x51c0264031802e034a00fc00f0012118c00f400b80160dcc0698373001d00be006811901a500460088336805b2ef406d8bce804f00240a5800d01a5006e15e808c800713f400140198a8232b2008c423065d003600f800d00320b9c473864b0c5e0b9c004800b013e1d8c046400d802213f40068002802305f40448011000100361d8800c8033007c233846508c60184059850b0011005e00382e68023002c030400f800e009a006c00b013d001e00c8007049600342438c210b0a3a440078af6801b006400b8655001a113c48c83cf106e0bec66f838104f60962006c0070032113c35d853509f60034008803907360cfa008c00d0032113c008801b0a6a13ec01684cf07ae27341d6810106f6023426e802f029602144c98041135100be04980f3105900b600c800d089e00b41b98100805b00b40a5802d098600440068019011a052446283cd070202145088837118500b62618011001a092c00c808d003600b4416880b106a1a5c1c08085024e284441580a5005e000c1d786ed016e09fa017c4fb00323cfc1a180651a260a2c06382c11b96358c54e402d89860064008800d011a053c40a83cd0702024c50888371025003600c808d0a6a1aec22784fb001a133c1188bed00060cf41a88001098a185c1c2849507c6180c1ce89991e6e) (ReplayFast.packedGroup 3 0x3284023804517662edc040801500360aec5da4009889a0002003c377000100161bd8000800700140b040018016003c000818f01a5000601080030012001c006806100da386c00f80010c4e175400c40098062007c01080030002001c11880bd019a00d401340038042000c04f80090052023a004c003006e027a001c0030011006616980528013001c01740038042386c00f801d0b6616ec2da8c030baa0464004802b0a020ec40018089007208e466281bb029e02d42d784a5003100e608c8009000e053c03b401d996203041bc801c804302ac0078021001100a6003806f0472007c0d6876d017600041d98028806f)) (q (ReplayFast.packedGroup 2 0x1d2001c011000a01d40028ca1001e002c64f800d0006008c023807f008a004c6fe803f002a05d40254011802e00140058ca1007e004200ac8c30182243a000c4f90001003e000837b001d004659a8033078a33cc1d38cde801f36cc0058bf50002003c01f8b35089e0042007c0d9193e00b45db400d9b66) (ReplayFast.packedGroup 0 0x40038009002e00140018025000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22903 : (runProg 6 (evenMask 217) (s22903,get4 s22903 0) p22903).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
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
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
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
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  intro h18 h28 h29 h30 h64 h68 h75 h78 h80 h84 h90 h93 h107 h108 h116 h117 h118 h120
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u82 := (R u18 Z864 18)
  have u100 := (R u116 (R u108 (R u68 Z1864 68) 108) 116)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s22903 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4887,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1372,(R Z5469 u117 117),Z1372,Z1372⟩,Z2463,Z3708⟩,⟨⟨(R u71 Z322 71),(R (R Z5144 u84 84) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u65 Z1698 65),(R Z5670 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u120 Z2860 120),Z3885⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z5250 u100 100),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R u7 Z1986 7),Z5827,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R Z4307 u90 90)⟩,⟨⟨(R u18 Z1082 18),(R (R Z5352 u90 90) u100 100),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u108 Z2284 108),Z6920,(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3428,(R Z4695 u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5071 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u29 Z1461 29),(R Z5505 u117 117),(R u29 Z1461 29),(R u29 Z1461 29)⟩,(R Z2556 u117 117),Z3759⟩,⟨⟨(R u71 Z363 71),(R Z5172 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1756,(R Z5701 u100 100),Z1756,Z1756⟩,(R u57 Z2946 57),(R Z4161 u84 84)⟩,⟨⟨Z764,Z5270,Z764,Z764⟩,⟨Z2035,(R Z5864 u117 117),Z2035,Z2035⟩,(R (R Z3235 u61 61) u64 64),Z4464⟩,⟨⟨(R u7 Z1146 7),(R Z5372 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2339,(R Z6993 u28 28),Z2339,Z2339⟩,Z3505,(R Z4761 u84 84)⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u100 100),(R Z5091 u84 84),(R (R u68 (R Z189 u67 67) 68) u100 100),(R (R u68 (R Z189 u67 67) 68) u100 100)⟩,⟨Z1584,Z5612,Z1584,Z1584⟩,(R u116 Z2647 116),Z3809⟩,⟨⟨Z456,(R (R Z5196 u90 90) u100 100),Z456,Z456⟩,⟨Z1871,(R Z5734 u117 117),Z1871,Z1871⟩,(R u62 (R u57 Z2966 57) 62),Z4221⟩,⟨⟨(R u18 Z869 18),Z5297,(R u18 Z869 18),(R u18 Z869 18)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z6310 u28 28) u80 80),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u126 (R u120 Z3304 120) 126),Z4551⟩,⟨⟨Z1193,(R (R Z5399 u90 90) u117 117),Z1193,Z1193⟩,⟨(R u126 Z2382 126),(R Z7322 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3575,(R Z4789 u90 90)⟩⟩,⟨⟨⟨Z270,(R (R Z5123 u84 84) u117 117),Z270,Z270⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5645,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R Z2745 u61 61),Z3863⟩,⟨⟨(R u108 (R u68 Z587 68) 108),Z5217,(R u108 (R u68 Z587 68) 108),(R u108 (R u68 Z587 68) 108)⟩,⟨Z1930,(R Z5770 u117 117),Z1930,Z1930⟩,(R u121 Z3048 121),(R (R Z4267 u90 90) u100 100)⟩,⟨⟨Z958,(R Z5320 u90 90),Z958,Z958⟩,⟨(R u108 Z2177 108),(R Z6884 u75 75),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3375,Z4632⟩,⟨⟨(R u57 Z1239 57),(R Z5439 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2431,(R Z7594 u28 28),Z2431,Z2431⟩,Z3645,(R Z4838 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4903,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1391 u75 75),(R Z5484 u117 117),(R Z1391 u75 75),(R Z1391 u75 75)⟩,(R (R Z2480 u44 44) u64 64),Z3715⟩,⟨⟨(R u71 Z330 71),(R Z5150 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1706,(R (R Z5683 u100 100) u117 117),Z1706,Z1706⟩,(R u120 (R u116 Z2911 116) 120),(R Z3988 u90 90)⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R (R Z5254 u100 100) u117 117),(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨(R u7 Z1996 7),Z5837,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3200 126),(R Z4324 u100 100)⟩,⟨⟨(R (R Z1124 u82 82) u118 118),(R (R Z5357 u90 90) u100 100),(R (R Z1124 u82 82) u118 118),(R (R Z1124 u82 82) u118 118)⟩,⟨Z2297,Z6931,Z2297,Z2297⟩,Z3443,(R Z4715 u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R Z5596 u100 100),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,(R u116 Z2589 116),Z3775⟩,⟨⟨(R u71 Z370 71),(R Z5177 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1760 u100 100),Z5709,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u121 Z2952 121),(R Z4172 u84 84)⟩,⟨⟨Z778,Z5275,Z778,Z778⟩,⟨(R Z2054 u56 56),Z6032,(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3258,(R Z4484 u100 100)⟩,⟨⟨(R u71 Z1161 71),(R Z5377 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2346,Z7016,Z2346,Z2346⟩,Z3521,(R Z4766 u84 84)⟩⟩,⟨⟨⟨Z194,(R Z5096 u84 84),Z194,Z194⟩,⟨Z1589,Z5625,Z1589,Z1589⟩,(R u120 (R u116 Z2693 116) 120),Z3830⟩,⟨⟨(R u78 Z473 78),(R Z5201 u90 90),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1902,Z5742,Z1902,Z1902⟩,(R u126 (R u121 Z2992 121) 126),Z4228⟩,⟨⟨(R u18 Z877 18),Z5302,(R u18 Z877 18),(R u18 Z877 18)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6472,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3320,Z4564⟩,⟨⟨(R Z1205 u56 56),(R Z5406 u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z7356 u28 28),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3593,(R Z4794 u90 90)⟩⟩,⟨⟨⟨(R u78 Z290 78),(R (R Z5128 u84 84) u100 100),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1654,Z5652,Z1654,Z1654⟩,(R u62 Z2789 62),Z3873⟩,⟨⟨(R Z621 u14 14),(R Z5235 u100 100),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1949,Z5777,Z1949,Z1949⟩,(R u121 (R u107 Z3058 107) 121),(R Z4273 u90 90)⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z5325 u90 90),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6889,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3384,Z4647⟩,⟨⟨(R u57 (R u29 Z1254 29) 57),(R (R Z5450 u100 100) u117 117),(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨Z2435,(R Z7688 u28 28),Z2435,Z2435⟩,Z3658,(R (R Z4845 u100 100) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5061 u84 84) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1427,Z5492,Z1427,Z1427⟩,(R u57 Z2509 57),Z3738⟩,⟨⟨Z334,(R Z5155 u84 84),Z334,Z334⟩,⟨Z1723,(R (R Z5689 u100 100) u117 117),Z1723,Z1723⟩,(R u120 Z2924 120),Z4044⟩,⟨⟨(R u7 Z714 7),Z5260,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u71 Z2012 71),Z5842,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z3206 126),Z4344⟩,⟨⟨(R (R Z1128 u82 82) u118 118),(R (R Z5362 u90 90) u100 100),(R (R Z1128 u82 82) u118 118),(R (R Z1128 u82 82) u118 118)⟩,⟨Z2310,Z6965,Z2310,Z2310⟩,Z3449,Z4731⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5081 u84 84) u90 90),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5602,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,(R Z2635 u52 52),Z3782⟩,⟨⟨(R u1 Z398 1),(R (R Z5183 u84 84) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1787 u43 43),(R Z5713 u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u121 Z2957 121),(R Z4187 u84 84)⟩,⟨⟨(R u18 (R u1 Z817 1) 18),Z5287,(R u18 (R u1 Z817 1) 18),(R u18 (R u1 Z817 1) 18)⟩,⟨(R u120 Z2070 120),Z6080,(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z3263,Z4516⟩,⟨⟨(R u71 Z1169 71),(R Z5390 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u62 Z2354 62),(R Z7097 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3548,(R Z4772 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5101 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1601 u93 93),Z5632,(R Z1601 u93 93),(R Z1601 u93 93)⟩,(R u116 (R (R Z2716 u84 84) u100 100) 116),Z3839⟩,⟨⟨(R Z490 u90 90),(R Z5206 u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1921 u117 117),Z5752,(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u57 Z3019 57),Z4236⟩,⟨⟨(R u18 Z883 18),(R Z5308 u117 117),(R u18 Z883 18),(R u18 Z883 18)⟩,⟨Z2136,(R Z6534 u28 28),Z2136,Z2136⟩,Z3326,Z4583⟩,⟨⟨(R u120 Z1212 120),(R Z5411 u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2401,(R Z7568 u28 28),Z2401,Z2401⟩,Z3613,Z4802⟩⟩,⟨⟨⟨(R u7 Z302 7),(R (R Z5133 u84 84) u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1659,(R Z5658 u100 100),Z1659,Z1659⟩,Z2836,Z3877⟩,⟨⟨(R u78 Z683 78),Z5240,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1957,(R Z5785 u117 117),Z1957,Z1957⟩,(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z4284 u90 90)⟩,⟨⟨(R u29 Z1032 29),(R Z5342 u90 90),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6893,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3390,(R Z4660 u117 117)⟩,⟨⟨(R (R Z1311 u28 28) u30 30),Z5457,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 Z2440 107),(R Z7736 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3675,Z4853⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5066 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5498,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u121 Z2541 121),Z3750⟩,⟨⟨(R u7 Z342 7),(R Z5167 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1743,(R Z5696 u100 100),Z1743,Z1743⟩,(R u57 Z2939 57),(R Z4139 u84 84)⟩,⟨⟨(R u7 Z723 7),(R Z5264 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u71 Z2021 71),Z5855,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3231,Z4367⟩,⟨⟨(R u7 Z1137 7),(R Z5367 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2320 u61 61),Z6979,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3472,(R (R Z4756 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5086 u84 84) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u29 Z1557 29),Z5607,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u116 Z2643 116),Z3801⟩,⟨⟨(R u65 Z430 65),(R (R Z5189 u84 84) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u107 Z1805 107),Z5726,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u121 Z2961 121),(R Z4205 u100 100)⟩,⟨⟨(R u65 Z853 65),Z5292,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z2078 u100 100),Z6248,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u126 Z3294 126),Z4535⟩,⟨⟨(R u71 Z1175 71),(R Z5395 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u62 Z2365 62),(R (R Z7217 u28 28) u75 75),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3569,(R Z4784 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5119 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1605 u93 93),Z5637,(R Z1605 u93 93),(R Z1605 u93 93)⟩,(R Z2740 u61 61),Z3859⟩,⟨⟨Z546,Z5212,Z546,Z546⟩,⟨Z1925,Z5766,Z1925,Z1925⟩,(R u57 Z3031 57),Z4248⟩,⟨⟨Z922,(R (R Z5315 u90 90) u100 100),Z922,Z922⟩,⟨(R Z2157 u44 44),(R Z6548 u28 28),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3339,Z4624⟩,⟨⟨(R u120 Z1224 120),Z5433,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2426 u43 43),(R Z7589 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3619,Z4831⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z5138 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u65 Z1689 65),(R Z5665 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2848 u56 56),Z3881⟩,⟨⟨(R u78 Z687 78),Z5245,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1975 u118 118),Z5822,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u116 (R u108 Z3117 108) 116),(R Z4295 u90 90)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z5347 u90 90),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6898,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,Z3422,Z4675⟩,⟨⟨(R Z1364 u28 28),Z5462,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2446 107),(R Z7762 u28 28),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3696,Z4866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4892,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1388 u75 75),Z5471,(R Z1388 u75 75),(R Z1388 u75 75)⟩,Z2469,Z3710⟩,⟨⟨(R u71 Z324 71),(R Z5146 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u65 Z1701 65),(R Z5671 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2877 u117 117),Z3886⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R Z5251 u100 100),(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨(R u7 Z1987 7),Z5830,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3195 126),(R Z4308 u90 90)⟩,⟨⟨(R u18 Z1083 18),(R (R Z5353 u90 90) u100 100),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u108 Z2287 108),Z6923,(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3433,Z4703⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z5072 u84 84),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u29 Z1464 29),(R Z5588 u100 100),(R u29 Z1464 29),(R u29 Z1464 29)⟩,Z2560,Z3760⟩,⟨⟨(R u71 Z364 71),(R Z5173 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1757,(R (R Z5703 u100 100) u117 117),Z1757,Z1757⟩,(R u57 Z2947 57),(R Z4163 u84 84)⟩,⟨⟨Z768,Z5271,Z768,Z768⟩,⟨Z2041,Z5868,Z2041,Z2041⟩,Z3254,Z4467⟩,⟨⟨(R u7 Z1148 7),(R Z5374 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2342,(R Z6995 u28 28),Z2342,Z2342⟩,Z3506,(R Z4762 u84 84)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z190 u67 67) 68) u84 84) u100 100),(R Z5092 u84 84),(R (R (R u68 (R Z190 u67 67) 68) u84 84) u100 100),(R (R (R u68 (R Z190 u67 67) 68) u84 84) u100 100)⟩,⟨Z1585,(R Z5613 u117 117),Z1585,Z1585⟩,(R u116 Z2649 116),Z3823⟩,⟨⟨(R Z461 u14 14),(R Z5197 u90 90),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1879,Z5736,Z1879,Z1879⟩,(R u62 (R u57 Z2970 57) 62),Z4224⟩,⟨⟨(R u18 Z871 18),Z5298,(R u18 Z871 18),(R u18 Z871 18)⟩,⟨(R u121 Z2115 121),(R Z6328 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 (R u120 Z3305 120) 126),Z4552⟩,⟨⟨Z1196,(R Z5401 u90 90),Z1196,Z1196⟩,⟨(R u126 (R u78 Z2384 78) 126),Z7337,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3579,(R Z4791 u90 90)⟩⟩,⟨⟨⟨(R Z273 u14 14),(R Z5125 u84 84),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5646,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u62 Z2777 62),Z3864⟩,⟨⟨(R u108 Z588 108),(R Z5218 u117 117),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1931,Z5772,Z1931,Z1931⟩,(R u121 Z3055 121),(R Z4269 u90 90)⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5321 u90 90),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z2187,Z6885,Z2187,Z2187⟩,Z3376,(R Z4636 u117 117)⟩,⟨⟨(R u57 (R u29 Z1242 29) 57),Z5441,(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨(R u107 Z2432 107),(R Z7596 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3647,(R Z4839 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5057 u84 84) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1392 u75 75),Z5486,(R Z1392 u75 75),(R Z1392 u75 75)⟩,(R u108 Z2485 108),Z3733⟩,⟨⟨(R u71 Z331 71),(R Z5151 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1712,(R Z5685 u100 100),Z1712,Z1712⟩,(R u120 Z2914 120),Z4019⟩,⟨⟨(R u7 Z707 7),(R Z5256 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u7 Z1997 7),Z5838,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3202 126),Z4328⟩,⟨⟨(R (R Z1125 u82 82) u118 118),(R (R Z5358 u90 90) u100 100),(R (R Z1125 u82 82) u118 118),(R (R Z1125 u82 82) u118 118)⟩,⟨Z2299,(R Z6934 u80 80),Z2299,Z2299⟩,Z3445,(R Z4716 u117 117)⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R (R Z5077 u84 84) u90 90),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),Z5598,(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,(R (R Z2611 u82 82) u118 118),Z3776⟩,⟨⟨(R u1 Z389 1),(R (R Z5179 u84 84) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1761 u100 100),Z5710,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u121 Z2953 121),(R (R Z4176 u84 84) u117 117)⟩,⟨⟨(R Z780 u14 14),Z5276,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R Z2055 u56 56),Z6056,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3259,(R Z4488 u100 100)⟩,⟨⟨(R u71 Z1163 71),(R (R Z5378 u90 90) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2347,Z7022,Z2347,Z2347⟩,Z3545,(R Z4767 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5097 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1597,Z5626,Z1597,Z1597⟩,(R u116 Z2694 116),Z3833⟩,⟨⟨(R u78 Z477 78),(R Z5202 u90 90),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1908,Z5745,Z1908,Z1908⟩,(R u126 (R u121 Z2996 121) 126),Z4229⟩,⟨⟨(R u18 Z879 18),(R Z5303 u117 117),(R u18 Z879 18),(R u18 Z879 18)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6484,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3322,Z4567⟩,⟨⟨(R Z1206 u56 56),(R Z5407 u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u126 Z2391 126),Z7364,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3594,(R (R Z4795 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u78 Z291 78),(R (R Z5130 u84 84) u100 100),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1655 u80 80),(R Z5653 u100 100),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u62 Z2790 62),Z3874⟩,⟨⟨(R u78 Z629 78),Z5236,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1950,Z5778,Z1950,Z1950⟩,(R u121 Z3059 121),(R Z4275 u90 90)⟩,⟨⟨(R u18 Z971 18),(R Z5326 u90 90),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6890,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,Z3385,Z4648⟩,⟨⟨(R u121 Z1276 121),(R Z5452 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2437,Z7718,Z2437,Z2437⟩,Z3661,(R Z4847 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5062 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1430,Z5494,Z1430,Z1430⟩,(R u57 Z2512 57),Z3739⟩,⟨⟨(R u7 Z336 7),(R Z5156 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1724,(R Z5692 u100 100),Z1724,Z1724⟩,(R u120 (R Z2928 u118 118) 120),(R Z4123 u84 84)⟩,⟨⟨(R u7 Z716 7),Z5261,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u71 Z2016 71),Z5845,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3209 126),Z4351⟩,⟨⟨Z1129,(R Z5363 u90 90),Z1129,Z1129⟩,⟨(R Z2316 u61 61),(R Z6972 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3469,(R Z4751 u84 84)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5082 u84 84) u90 90),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1553,Z5603,Z1553,Z1553⟩,(R Z2637 u52 52),Z3786⟩,⟨⟨(R u1 Z404 1),(R Z5185 u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1788,Z5715,Z1788,Z1788⟩,(R u121 Z2958 121),(R Z4192 u90 90)⟩,⟨⟨(R u1 Z828 1),(R Z5288 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z2071,(R Z6130 u28 28),Z2071,Z2071⟩,(R u126 Z3291 126),Z4523⟩,⟨⟨(R u71 Z1171 71),(R Z5391 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u62 Z2356 62),(R Z7129 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3563,Z4778⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5115 u84 84) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1602 u93 93),Z5633,(R Z1602 u93 93),(R Z1602 u93 93)⟩,Z2723,Z3840⟩,⟨⟨Z514,(R Z5207 u90 90),Z514,Z514⟩,⟨(R Z1922 u117 117),Z5761,(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u57 Z3020 57),(R Z4237 u117 117)⟩,⟨⟨(R u18 Z887 18),(R Z5309 u117 117),(R u18 Z887 18),(R u18 Z887 18)⟩,⟨Z2141,(R Z6538 u28 28),Z2141,Z2141⟩,Z3327,Z4584⟩,⟨⟨(R u120 Z1217 120),(R (R Z5413 u90 90) u117 117),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2404,Z7573,Z2404,Z2404⟩,Z3614,Z4807⟩⟩,⟨⟨⟨(R u7 Z308 7),(R (R (R Z5134 u84 84) u100 100) u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u1 Z1663 1),(R (R Z5659 u100 100) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2840,Z3878⟩,⟨⟨(R u78 Z684 78),Z5241,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1963,Z5788,Z1963,Z1963⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z4288 u90 90)⟩,⟨⟨Z1046,(R Z5344 u90 90),Z1046,Z1046⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6894,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3412,Z4667⟩,⟨⟨Z1341,Z5458,Z1341,Z1341⟩,⟨Z2441,(R Z7742 u28 28),Z2441,Z2441⟩,Z3689,Z4857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5067 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5499 u117 117),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,(R u121 Z2542 121),Z3754⟩,⟨⟨(R u7 Z343 7),(R (R Z5168 u84 84) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1744,(R Z5697 u100 100),Z1744,Z1744⟩,(R u57 Z2940 57),(R (R Z4143 u84 84) u100 100)⟩,⟨⟨(R u71 Z745 71),Z5266,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u71 Z2022 71),(R Z5858 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R Z3232 u61 61) u64 64),Z4439⟩,⟨⟨(R u7 Z1139 7),(R Z5368 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2332,(R Z6982 u28 28),Z2332,Z2332⟩,Z3493,(R Z4757 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5087 u84 84) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1560,Z5609,Z1560,Z1560⟩,(R u116 Z2644 116),Z3803⟩,⟨⟨(R u65 Z431 65),(R Z5192 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1814 u67 67) u100 100),(R Z5728 u117 117),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,(R u121 Z2962 121),(R Z4208 u100 100)⟩,⟨⟨(R u65 Z854 65),Z5293,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2083,Z6268,Z2083,Z2083⟩,(R u126 (R u120 Z3301 120) 126),(R Z4540 u117 117)⟩,⟨⟨Z1182,(R Z5396 u90 90),Z1182,Z1182⟩,⟨(R Z2370 u14 14),(R (R Z7251 u28 28) u75 75),(R Z2370 u14 14),(R Z2370 u14 14)⟩,Z3570,(R Z4786 u90 90)⟩⟩,⟨⟨⟨Z247,(R Z5120 u84 84),Z247,Z247⟩,⟨Z1606,(R Z5639 u117 117),Z1606,Z1606⟩,(R Z2741 u61 61),Z3860⟩,⟨⟨Z547,Z5214,Z547,Z547⟩,⟨Z1927,Z5767,Z1927,Z1927⟩,(R u57 Z3033 57),Z4251⟩,⟨⟨Z926,(R Z5316 u90 90),Z926,Z926⟩,⟨(R Z2159 u44 44),(R Z6549 u28 28),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3341,Z4627⟩,⟨⟨(R u120 Z1228 120),Z5435,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u107 Z2428 107),(R Z7590 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3620,Z4832⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z5140 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u65 Z1692 65),(R Z5666 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2849 u56 56),Z3882⟩,⟨⟨(R u78 Z695 78),Z5246,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1976 u118 118),Z5823,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u126 (R u121 Z3151 121) 126),(R (R Z4297 u90 90) u117 117)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R (R Z5348 u90 90) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6900,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,Z3424,Z4687⟩,⟨⟨(R Z1365 u28 28),Z5465,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2451,Z7803,Z2451,Z2451⟩,Z3703,Z4877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4893,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1389,Z5481,Z1389,Z1389⟩,(R (R Z2475 u44 44) u64 64),Z3712⟩,⟨⟨(R u71 Z325 71),(R Z5147 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u65 Z1703 65),(R Z5681 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u120 (R u116 Z2909 116) 120),(R Z3979 u84 84)⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R Z5252 u100 100),(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨(R u7 Z1990 7),(R Z5833 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3198 126),(R Z4311 u90 90)⟩,⟨⟨(R u18 Z1088 18),(R (R Z5355 u90 90) u100 100),(R u18 Z1088 18),(R u18 Z1088 18)⟩,⟨(R u108 (R Z2294 u100 100) 108),Z6926,(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,Z3437,Z4704⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5073 u84 84) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),(R Z5592 u100 100),(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,(R u18 Z2570 18),Z3762⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R (R Z5174 u84 84) u117 117),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨Z1758,(R (R Z5704 u100 100) u117 117),Z1758,Z1758⟩,(R (R u57 Z2948 57) u61 61),(R Z4168 u84 84)⟩,⟨⟨Z775,Z5272,Z775,Z775⟩,⟨Z2052,(R Z5871 u117 117),Z2052,Z2052⟩,Z3255,(R Z4472 u100 100)⟩,⟨⟨(R u7 Z1149 7),(R Z5375 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2344,(R Z6996 u28 28),Z2344,Z2344⟩,Z3512,(R Z4763 u84 84)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u84 84) u100 100),(R Z5094 u84 84),(R (R (R u68 (R Z191 u67 67) 68) u84 84) u100 100),(R (R (R u68 (R Z191 u67 67) 68) u84 84) u100 100)⟩,⟨Z1586,Z5615,Z1586,Z1586⟩,Z2658,Z3824⟩,⟨⟨(R Z462 u14 14),(R Z5198 u90 90),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1893,(R Z5739 u117 117),Z1893,Z1893⟩,(R u62 (R u57 Z2971 57) 62),Z4225⟩,⟨⟨(R u18 Z873 18),(R Z5299 u117 117),(R u18 Z873 18),(R u18 Z873 18)⟩,⟨(R u121 Z2117 121),(R Z6410 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3306 126),Z4559⟩,⟨⟨Z1199,(R Z5402 u90 90),Z1199,Z1199⟩,⟨(R u126 Z2386 126),Z7338,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3589,(R Z4792 u90 90)⟩⟩,⟨⟨⟨(R u78 Z287 78),(R Z5126 u84 84),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1634,(R Z5648 u117 117),Z1634,Z1634⟩,(R u62 Z2780 62),Z3866⟩,⟨⟨(R u108 (R u68 Z592 68) 108),Z5220,(R u108 (R u68 Z592 68) 108),(R u108 (R u68 Z592 68) 108)⟩,⟨Z1937,Z5773,Z1937,Z1937⟩,(R u121 (R u107 Z3056 107) 121),(R Z4271 u90 90)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5322 u90 90),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z6886 u80 80),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,Z3380,Z4643⟩,⟨⟨(R u57 (R u29 Z1248 29) 57),(R Z5443 u100 100),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R u107 Z2433 107),Z7618,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3651,(R Z4843 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5058 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1393 u75 75),Z5488,(R Z1393 u75 75),(R Z1393 u75 75)⟩,(R Z2504 u80 80),Z3735⟩,⟨⟨(R u71 Z332 71),(R Z5152 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1715,(R Z5687 u100 100),Z1715,Z1715⟩,(R u120 (R u116 Z2922 116) 120),Z4023⟩,⟨⟨(R u7 Z710 7),(R Z5257 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u71 Z2007 71),(R Z5839 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z3203 126),Z4332⟩,⟨⟨(R Z1126 u118 118),(R (R (R Z5359 u90 90) u100 100) u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2302,(R Z6940 u80 80),Z2302,Z2302⟩,Z3446,(R Z4719 u117 117)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R (R Z5078 u84 84) u90 90),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u126 Z1541 126),Z5600,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2613,Z3778⟩,⟨⟨(R u1 Z392 1),(R Z5181 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1762 u100 100),Z5711,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u121 Z2954 121),(R Z4183 u84 84)⟩,⟨⟨(R Z782 u14 14),Z5285,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u120 Z2059 120),(R Z6062 u28 28),(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3260,(R Z4508 u100 100)⟩,⟨⟨(R u71 Z1165 71),(R Z5380 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2348,Z7024,Z2348,Z2348⟩,Z3546,(R Z4768 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5098 u84 84) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1598,(R Z5628 u117 117),Z1598,Z1598⟩,(R u120 (R u116 Z2697 116) 120),Z3835⟩,⟨⟨(R u78 Z479 78),(R Z5203 u90 90),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1919,(R Z5748 u117 117),Z1919,Z1919⟩,(R u126 (R u121 Z2997 121) 126),Z4232⟩,⟨⟨(R u18 Z881 18),Z5305,(R u18 Z881 18),(R u18 Z881 18)⟩,⟨(R u121 Z2126 121),(R Z6494 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3323,Z4571⟩,⟨⟨(R Z1207 u56 56),(R (R Z5408 u90 90) u117 117),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R (R Z7413 u28 28) u80 80),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3595,(R Z4797 u90 90)⟩⟩,⟨⟨⟨(R u78 Z293 78),(R (R Z5131 u84 84) u100 100),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R Z1656 u80 80),(R Z5655 u100 100),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u62 Z2792 62),Z3875⟩,⟨⟨(R u78 Z632 78),Z5237,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1951,Z5781,Z1951,Z1951⟩,(R u121 (R u107 Z3060 107) 121),(R Z4276 u90 90)⟩,⟨⟨(R (R (R Z995 u4 4) u28 28) u52 52),(R (R Z5340 u90 90) u100 100),(R (R (R Z995 u4 4) u28 28) u52 52),(R (R (R Z995 u4 4) u28 28) u52 52)⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z6891 u28 28),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3386,Z4652⟩,⟨⟨(R u121 Z1277 121),Z5454,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2438 107),(R Z7734 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3663,(R Z4848 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5063 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1439,(R Z5495 u117 117),Z1439,Z1439⟩,(R u57 Z2518 57),Z3741⟩,⟨⟨(R u7 Z337 7),(R Z5165 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1726,(R Z5693 u100 100),Z1726,Z1726⟩,(R u57 Z2933 57),(R Z4124 u84 84)⟩,⟨⟨(R u7 Z719 7),Z5262,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u71 Z2018 71),(R Z5848 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 (R Z3210 u118 118) 126),(R Z4356 u117 117)⟩,⟨⟨(R u7 Z1132 7),(R Z5365 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2318 u61 61),Z6973,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3470,(R (R Z4752 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5083 u84 84) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1554 29),(R Z5604 u117 117),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u116 Z2640 116),Z3787⟩,⟨⟨(R u1 Z405 1),(R Z5186 u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1790 u43 43),Z5716,(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u121 Z2959 121),Z4196⟩,⟨⟨(R u65 Z849 65),Z5290,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u120 Z2072 120),(R (R Z6194 u28 28) u75 75),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u126 (R u120 Z3292 120) 126),Z4524⟩,⟨⟨(R u71 Z1172 71),(R Z5392 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u62 Z2360 62),(R Z7130 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3564,(R Z4780 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5116 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1603 u93 93),(R Z5634 u117 117),(R Z1603 u93 93),(R Z1603 u93 93)⟩,Z2726,Z3854⟩,⟨⟨(R Z515 u43 43),Z5209,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1923 u117 117),Z5762,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u57 Z3022 57),(R Z4240 u117 117)⟩,⟨⟨Z917,Z5312,Z917,Z917⟩,⟨Z2145,(R Z6540 u28 28),Z2145,Z2145⟩,Z3333,Z4587⟩,⟨⟨Z1222,(R (R Z5414 u90 90) u117 117),Z1222,Z1222⟩,⟨Z2409,(R Z7578 u28 28),Z2409,Z2409⟩,Z3615,(R Z4809 u117 117)⟩⟩,⟨⟨⟨(R u7 Z309 7),(R (R Z5136 u84 84) u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u1 Z1668 1),(R Z5661 u100 100),(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2842,Z3879⟩,⟨⟨(R u78 Z685 78),Z5242,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1971 u118 118),Z5817,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z4291 u90 90)⟩,⟨⟨(R Z1072 u117 117),(R Z5345 u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u108 (R u107 Z2272 107) 108),Z6895,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,Z3413,Z4668⟩,⟨⟨Z1358,Z5459,Z1358,Z1358⟩,⟨Z2443,(R Z7743 u28 28),Z2443,Z2443⟩,Z3690,Z4860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5068 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1445 u84 84),Z5501,(R Z1445 u84 84),(R Z1445 u84 84)⟩,(R u121 Z2547 121),Z3756⟩,⟨⟨(R u7 Z344 7),(R Z5170 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1746,(R (R Z5698 u100 100) u117 117),Z1746,Z1746⟩,(R u57 Z2941 57),(R Z4152 u84 84)⟩,⟨⟨(R u71 Z746 71),Z5267,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u71 Z2023 71),(R Z5859 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z3233 u61 61) u64 64),Z4443⟩,⟨⟨(R u7 Z1143 7),(R (R Z5369 u90 90) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2334,Z6983,Z2334,Z2334⟩,Z3501,(R Z4758 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5089 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u29 Z1564 29),Z5610,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u116 Z2645 116),Z3805⟩,⟨⟨(R Z436 u75 75),(R Z5193 u90 90),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1819,Z5730,Z1819,Z1819⟩,(R u121 Z2963 121),Z4212⟩,⟨⟨(R u65 Z856 65),(R Z5294 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u57 Z2089 57),Z6272,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3302 126),Z4547⟩,⟨⟨Z1184,(R Z5397 u90 90),Z1184,Z1184⟩,⟨(R u126 Z2377 126),(R (R Z7252 u28 28) u75 75),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3572,(R (R Z4787 u90 90) u100 100)⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z5121 u84 84),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1614,Z5641,Z1614,Z1614⟩,(R Z2743 u61 61),Z3861⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),Z5215,(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z572 u4 4) u28 28) u44 44)⟩,⟨Z1928,Z5768,Z1928,Z1928⟩,(R u121 Z3045 121),(R Z4255 u90 90)⟩,⟨⟨Z940,(R Z5317 u90 90),Z940,Z940⟩,⟨Z2161,(R Z6550 u28 28),Z2161,Z2161⟩,Z3372,Z4628⟩,⟨⟨(R Z1229 u84 84),Z5437,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2429,(R Z7591 u28 28),Z2429,Z2429⟩,Z3642,(R Z4834 u117 117)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z5141 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u65 Z1694 65),(R Z5667 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u120 Z2856 120),Z3883⟩,⟨⟨(R u78 Z696 78),(R Z5247 u100 100),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u7 Z1981 7),(R Z5824 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z4299 u90 90) u117 117)⟩,⟨⟨Z1076,(R Z5350 u90 90),Z1076,Z1076⟩,⟨(R u108 Z2280 108),(R Z6905 u75 75),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3425,Z4688⟩,⟨⟨Z1368,Z5466,Z1368,Z1368⟩,Z2454,Z3706,Z4881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4899 u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1390 u75 75),Z5482,(R Z1390 u75 75),(R Z1390 u75 75)⟩,(R (R Z2477 u44 44) u64 64),Z3713⟩,⟨⟨(R u71 Z326 71),(R Z5149 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u65 Z1704 65),(R Z5682 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u120 (R u116 Z2910 116) 120),Z3983⟩,⟨⟨(R u78 Z703 78),(R Z5253 u100 100),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u7 Z1993 7),(R Z5834 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3199 126),Z4319⟩,⟨⟨Z1105,(R (R Z5356 u90 90) u100 100),Z1105,Z1105⟩,⟨Z2295,Z6929,Z2295,Z2295⟩,Z3441,Z4707⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R (R Z5075 u84 84) u90 90),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R Z5594 u100 100) u117 117),(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,(R Z2581 u52 52),Z3763⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R Z5176 u84 84),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R Z1759 u100 100),(R Z5707 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u121 Z2949 121),(R Z4171 u84 84)⟩,⟨⟨Z777,(R Z5273 u117 117),Z777,Z777⟩,⟨(R Z2053 u56 56),Z6030,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3257,(R Z4476 u100 100)⟩,⟨⟨(R u71 Z1158 71),(R Z5376 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2345,Z7003,Z2345,Z2345⟩,Z3519,(R (R Z4764 u84 84) u117 117)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u84 84) u100 100),(R Z5095 u84 84),(R (R (R u68 (R Z192 u67 67) 68) u84 84) u100 100),(R (R (R u68 (R Z192 u67 67) 68) u84 84) u100 100)⟩,⟨Z1588,Z5616,Z1588,Z1588⟩,Z2665,Z3825⟩,⟨⟨(R u78 Z467 78),(R Z5200 u90 90),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1899,Z5741,Z1899,Z1899⟩,(R u62 (R u57 Z2972 57) 62),Z4227⟩,⟨⟨(R u18 Z875 18),Z5301,(R u18 Z875 18),(R u18 Z875 18)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6412 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3319,Z4560⟩,⟨⟨Z1203,(R (R Z5404 u90 90) u117 117),Z1203,Z1203⟩,⟨(R u126 Z2388 126),Z7340,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3591,(R Z4793 u90 90)⟩⟩,⟨⟨⟨(R u78 Z288 78),(R (R Z5127 u84 84) u100 100),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1637,(R Z5649 u117 117),Z1637,Z1637⟩,(R u62 Z2781 62),Z3868⟩,⟨⟨Z599,Z5221,Z599,Z599⟩,⟨Z1945,(R Z5775 u117 117),Z1945,Z1945⟩,(R u121 Z3057 121),(R Z4272 u90 90)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5323 u90 90) u117 117),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6888,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3382,Z4644⟩,⟨⟨(R u57 (R u29 Z1253 29) 57),(R Z5448 u100 100),(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,⟨(R u107 Z2434 107),(R Z7633 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3656,(R Z4844 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5060 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1426,(R Z5490 u117 117),Z1426,Z1426⟩,Z2507,Z3737⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z5153 u84 84) u117 117),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1720,(R Z5688 u100 100),Z1720,Z1720⟩,(R u120 (R u116 Z2923 116) 120),Z4031⟩,⟨⟨(R u7 Z713 7),Z5258,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u71 Z2010 71),Z5841,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 Z3205 126),Z4340⟩,⟨⟨(R (R Z1127 u82 82) u118 118),(R (R Z5361 u90 90) u100 100),(R (R Z1127 u82 82) u118 118),(R (R Z1127 u82 82) u118 118)⟩,⟨Z2304,(R Z6961 u28 28),Z2304,Z2304⟩,Z3447,(R Z4720 u117 117)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5080 u84 84) u90 90),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5601,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,Z2632,Z3780⟩,⟨⟨(R u1 Z396 1),(R Z5182 u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1764 u100 100),Z5712,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u121 Z2955 121),(R Z4184 u84 84)⟩,⟨⟨(R u18 (R u1 Z814 1) 18),Z5286,(R u18 (R u1 Z814 1) 18),(R u18 (R u1 Z814 1) 18)⟩,⟨(R u120 Z2064 120),Z6077,(R u120 Z2064 120),(R u120 Z2064 120)⟩,Z3261,Z4515⟩,⟨⟨(R u71 Z1167 71),(R Z5381 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u62 Z2351 62),Z7026,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3547,Z4769⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5100 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1600 u93 93),Z5630,(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R u120 (R u116 Z2703 116) 120),Z3837⟩,⟨⟨(R u78 Z484 78),(R (R Z5204 u90 90) u117 117),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R Z1920 u117 117),(R Z5749 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3018,Z4235⟩,⟨⟨(R u18 Z882 18),Z5306,(R u18 Z882 18),(R u18 Z882 18)⟩,⟨(R u121 Z2128 121),Z6512,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3324,(R Z4575 u117 117)⟩,⟨⟨Z1210,(R Z5410 u90 90),Z1210,Z1210⟩,⟨(R u126 (R u78 Z2394 78) 126),(R (R Z7448 u28 28) u80 80),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3596,(R Z4798 u90 90)⟩⟩,⟨⟨⟨Z296,(R (R Z5132 u84 84) u100 100),Z296,Z296⟩,⟨(R Z1658 u80 80),(R Z5657 u100 100),(R Z1658 u80 80),(R Z1658 u80 80)⟩,Z2825,Z3876⟩,⟨⟨(R Z651 u93 93),Z5239,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1954,(R Z5784 u117 117),Z1954,Z1954⟩,Z3071,(R Z4283 u90 90)⟩,⟨⟨Z1023,(R Z5341 u90 90),Z1023,Z1023⟩,⟨(R u107 (R Z2241 u75 75) 107),Z6892,(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,Z3388,Z4655⟩,⟨⟨(R (R Z1282 u90 90) u93 93),Z5456,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u107 Z2439 107),(R Z7735 u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3666,Z4849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5065 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5497,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,(R u121 Z2535 121),Z3749⟩,⟨⟨(R u7 Z338 7),(R Z5166 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1729,(R (R Z5694 u100 100) u117 117),Z1729,Z1729⟩,(R u57 Z2936 57),(R (R Z4128 u84 84) u90 90)⟩,⟨⟨(R u7 Z722 7),Z5263,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u71 Z2019 71),Z5852,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3211,Z4364⟩,⟨⟨(R u7 Z1135 7),(R Z5366 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2319 u61 61),Z6976,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3471,(R Z4753 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1556 29),Z5606,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u116 Z2642 116),Z3789⟩,⟨⟨(R u65 Z418 65),(R (R Z5188 u84 84) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1791 u43 43),Z5725,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u121 Z2960 121),Z4203⟩,⟨⟨(R u65 Z851 65),Z5291,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u120 Z2076 120),Z6244,(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u126 Z3293 126),Z4528⟩,⟨⟨(R u71 Z1174 71),(R (R Z5393 u90 90) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u62 Z2362 62),(R Z7132 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3566,Z4782⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5117 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1604,Z5636,Z1604,Z1604⟩,Z2735,Z3858⟩,⟨⟨(R Z519 u43 43),Z5211,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1924,Z5763,Z1924,Z1924⟩,(R u57 Z3029 57),Z4247⟩,⟨⟨Z919,(R Z5314 u90 90),Z919,Z919⟩,⟨Z2154,(R Z6542 u28 28),Z2154,Z2154⟩,Z3337,Z4623⟩,⟨⟨(R u120 Z1223 120),(R Z5417 u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2423 u43 43),(R Z7588 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3616,Z4811⟩⟩,⟨⟨⟨(R u7 Z310 7),(R (R Z5137 u84 84) u100 100),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u1 Z1672 1),(R Z5664 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2843,Z3880⟩,⟨⟨(R u78 Z686 78),(R Z5243 u117 117),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1974 u118 118),Z5821,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z4292 u90 90)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R Z5346 u90 90),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6896,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3417,Z4671⟩,⟨⟨(R Z1363 u28 28),(R Z5460 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2444 107),(R Z7754 u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3691,Z4862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5069 u84 84) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5504 u117 117),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,(R u121 Z2548 121),Z3757⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z5171 u84 84),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨Z1755,(R Z5700 u100 100),Z1755,Z1755⟩,(R u57 Z2945 57),(R Z4160 u84 84)⟩,⟨⟨(R u71 Z751 71),Z5269,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z2030,Z5862,Z2030,Z2030⟩,(R (R Z3234 u61 61) u64 64),(R Z4456 u117 117)⟩,⟨⟨(R u7 Z1145 7),(R Z5371 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2336,(R Z6992 u28 28),Z2336,Z2336⟩,Z3503,(R Z4760 u84 84)⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u67 67) 68) u84 84),(R (R Z5090 u84 84) u100 100),(R (R u68 (R Z188 u67 67) 68) u84 84),(R (R u68 (R Z188 u67 67) 68) u84 84)⟩,⟨(R u29 Z1566 29),Z5611,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u116 Z2646 116),Z3806⟩,⟨⟨Z440,(R Z5195 u90 90),Z440,Z440⟩,⟨(R (R (R Z1844 u4 4) u44 44) u52 52),Z5732,(R (R (R Z1844 u4 4) u44 44) u52 52),(R (R (R Z1844 u4 4) u44 44) u52 52)⟩,(R u121 Z2964 121),Z4216⟩,⟨⟨(R Z859 u82 82),Z5296,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R Z2105 u43 43),Z6292,(R Z2105 u43 43),(R Z2105 u43 43)⟩,(R u126 Z3303 126),Z4548⟩,⟨⟨Z1187,(R Z5398 u90 90),Z1187,Z1187⟩,⟨(R u126 Z2380 126),(R Z7295 u80 80),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3574,(R Z4788 u90 90)⟩⟩,⟨⟨⟨(R Z269 u14 14),(R Z5122 u84 84),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5643 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R Z2744 u61 61),Z3862⟩,⟨⟨(R u68 Z586 68),Z5216,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1929,Z5769,Z1929,Z1929⟩,(R u121 (R u107 Z3047 107) 121),(R Z4263 u90 90)⟩,⟨⟨Z943,(R Z5319 u90 90),Z943,Z943⟩,⟨(R Z2162 u44 44),(R Z6558 u28 28),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3373,Z4631⟩,⟨⟨Z1235,Z5438,Z1235,Z1235⟩,⟨Z2430,(R Z7592 u28 28),Z2430,Z2430⟩,Z3644,Z4836⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z5142 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u65 Z1695 65),(R (R Z5668 u100 100) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u120 Z2859 120),Z3884⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R Z5248 u100 100),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R u7 Z1984 7),Z5826,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u62 Z3191 62),(R (R Z4300 u90 90) u117 117)⟩,⟨⟨(R u18 Z1077 18),(R Z5351 u90 90),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R u108 Z2281 108),(R Z6911 u75 75),(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3427,Z4691⟩,⟨⟨Z1369,Z5467,Z1369,Z1369⟩,Z2458,Z3707,Z4883⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22903 ok22903)
