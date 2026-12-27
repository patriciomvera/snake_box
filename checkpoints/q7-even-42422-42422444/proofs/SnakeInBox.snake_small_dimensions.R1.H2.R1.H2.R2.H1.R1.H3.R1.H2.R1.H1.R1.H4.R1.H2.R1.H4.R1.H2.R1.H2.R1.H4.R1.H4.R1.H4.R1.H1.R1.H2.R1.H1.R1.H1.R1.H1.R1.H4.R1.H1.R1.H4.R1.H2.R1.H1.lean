import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def s31690 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424613) (lf 90117) (lf 90117)) (node (lf 1335331) (lf 8855419025868775440412) (lf 1335331) (lf 1335331)) (node (lf 106115624206496) (lf 918839883811356736) (lf 106115624206496) (lf 106115624206496)) (node (lf 1585320401054597152) (lf 7305604288900155785236) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 352267) (lf 1008898684836642856) (lf 352267) (lf 352267)) (node (lf 128104984289445) (lf 981877085797302312) (lf 128104984289445) (lf 128104984289445)) (node (lf 50033081294923) (lf 1035951066443415624) (lf 50033081294923) (lf 50033081294923)) (node (lf 129207784521898) (lf 7969876236634862157862) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 7674638256168252833928) (lf 112155286896651) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 62126769446957) (lf 102266796015674) (lf 62126769446957) (lf 62126769446957)) (node (lf 1080987069898670284) (lf 8855473100950141190230) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3162371)) (node (node (lf 120409073885339) (lf 1080990361923141643) (lf 120409073885339) (lf 120409073885339)) (node (lf 8120705065) (lf 1080990366620844134) (lf 8120705065) (lf 8120705065)) (node (lf 66526426882133) (lf 7305631303900850290696) (lf 66526426882133) (lf 66526426882133)) (lf 3309873))) (node (node (node (lf 1204359) (lf 3408241) (lf 1204359) (lf 1204359)) (node (lf 3020234789) (lf 7895981175048344272936) (lf 3020234789) (lf 3020234789)) (node (lf 14161633475) (lf 8855401031261475225664) (lf 14161633475) (lf 14161633475)) (node (lf 15772442819) (lf 1044953870738587668) (lf 15772442819) (lf 15772442819))) (node (node (lf 112711552966797) (lf 94567328940076) (lf 112711552966797) (lf 112711552966797)) (node (lf 90068884532267569981440010) (lf 1008906383632629804) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388921925) (lf 954875279242330188) (lf 44535388921925) (lf 44535388921925)) (node (lf 24696987696) (lf 8191264192615101841456) (lf 24696987696) (lf 24696987696))) (node (node (lf 1220629) (lf 9060679752) (lf 1220629) (lf 1220629)) (node (lf 106114751766673) (lf 116560447045704) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698602707) (lf 1080983765390327898) (lf 14698602707) (lf 14698602707)) (lf 3293449)) (node (node (lf 10478020867438799962124) (lf 7822194192156302082076) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 105015911276715) (lf 963872580610621498) (lf 105015911276715) (lf 105015911276715)) (node (lf 12765696389844703002698) (lf 8191237149027105013768) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3522881))) (node (node (node (lf 4630618117) (lf 3187075) (lf 4630618117) (lf 4630618117)) (node (lf 10847144904496058220550) (lf 7527109343968265453608) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 954875284410613892) (lf 1035933475465379904) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 128108608643239) (lf 1044928582373425178) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1302673) (lf 12214952036) (lf 1302673) (lf 1302673)) (node (lf 26941055082509) (lf 8265006130714777223212) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465227) (lf 1053954471044661324) (lf 5436465227) (lf 5436465227)) (node (lf 811059) (lf 1044949475913236548) (lf 811059) (lf 811059))) (node (node (lf 12282159251) (lf 116557561659476) (lf 12282159251) (lf 12282159251)) (node (lf 3959840787) (lf 1080976072969683020) (lf 3959840787) (lf 3959840787)) (node (lf 972894631594852500) (lf 738667312957390860) (lf 972894631594852500) (lf 972894631594852500)) (lf 3293463)) (node (node (lf 6375596055) (lf 7084387479601361141788) (lf 6375596055) (lf 6375596055)) (node (lf 499757) (lf 8855401027962940342330) (lf 499757) (lf 499757)) (node (lf 1843413) (lf 7010429357724455305228) (lf 1843413) (lf 1843413)) (lf 3440973))) (node (node (node (lf 581639) (lf 864776899422322716) (lf 581639) (lf 581639)) (node (lf 2751782949) (lf 954855485617012776) (lf 2751782949) (lf 2751782949)) (node (lf 1035945575395639430) (lf 1053958868151468104) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16108036326) (lf 1044949473497317408) (lf 16108036326) (lf 16108036326))) (node (node (lf 2214731785) (lf 102263910498362) (lf 2214731785) (lf 2214731785)) (node (lf 4228243499) (lf 954857685714108460) (lf 4228243499) (lf 4228243499)) (node (lf 1712209) (lf 116556286427220) (lf 1712209) (lf 1712209)) (lf 2023607)) (node (node (lf 14563942537) (lf 1080983766665396314) (lf 14563942537) (lf 14563942537)) (node (lf 105015642841255) (lf 117659958968406) (lf 105015642841255) (lf 105015642841255)) (node (lf 122609976631495) (lf 999917872787210328) (lf 122609976631495) (lf 122609976631495)) (lf 3309861)) (node (node (lf 10625756967207516225552) (lf 963856087936204828) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 105015911309471) (lf 1053944575440011322) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101321423) (lf 7305604284502109274124) (lf 15101321423) (lf 15101321423)) (lf 3391835)))) (node (node (node (node (lf 155659) (lf 3359079) (lf 155659) (lf 155659)) (node (lf 11208532131) (lf 1008892086491807772) (lf 11208532131) (lf 11208532131)) (node (lf 12953452704) (lf 918839885153534016) (lf 12953452704) (lf 12953452704)) (node (lf 123710025113761) (lf 7674566191972782178324) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1400971) (lf 92368037412904) (lf 1400971) (lf 1400971)) (node (lf 1044931881915957412) (lf 1080956277062664232) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 58829979623499) (lf 126450683117640) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175161519) (lf 1044946175365038118) (lf 16175161519) (lf 16175161519))) (node (node (lf 5570224147) (lf 116557561364552) (lf 5570224147) (lf 5570224147)) (node (lf 91882494582086001678942224) (lf 105565330669632) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1080987069898670224) (lf 1080981566367072342) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3252619)) (node (node (lf 6862900449933387776138) (lf 131950724448368) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 34638710399003) (lf 131953610129520) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332287332425) (lf 7231871349203642138632) (lf 53332287332425) (lf 53332287332425)) (lf 3522869))) (node (node (node (lf 1335435) (lf 3359091) (lf 1335435) (lf 1335435)) (node (lf 95119098552483) (lf 837769597523804200) (lf 95119098552483) (lf 95119098552483)) (node (lf 55530236715075) (lf 8486484164185122619456) (lf 55530236715075) (lf 55530236715075)) (node (lf 195719848542244) (lf 7674755344256643710998) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 253969) (lf 105565331218496) (lf 253969) (lf 253969)) (node (lf 129205167038635) (lf 100067101835308) (lf 129205167038635) (lf 129205167038635)) (node (lf 1495239061920104516) (lf 8855401037858544992332) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16175145137) (lf 7969930293024530235454) (lf 16175145137) (lf 16175145137))) (node (node (lf 5704425477) (lf 1080976069815566412) (lf 5704425477) (lf 5704425477)) (node (lf 132504104607913) (lf 12214632520) (lf 132504104607913) (lf 132504104607913)) (node (lf 8043744303020015894674) (lf 123153356193888) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3244301)) (node (node (lf 86322065875085) (lf 774704905868115996) (lf 86322065875085) (lf 86322065875085)) (node (lf 104466155454634) (lf 1035930175722291258) (lf 104466155454634) (lf 104466155454634)) (node (lf 14967070923) (lf 1044943974328483848) (lf 14967070923) (lf 14967070923)) (lf 3211591))) (node (node (node (lf 11074084997) (lf 3416479) (lf 11074084997) (lf 11074084997)) (node (lf 127004935774371) (lf 837761896379007016) (lf 127004935774371) (lf 127004935774371)) (node (lf 1630279) (lf 963882476215304264) (lf 1630279) (lf 1630279)) (node (lf 135805324288199) (lf 1044943975536443418) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1433739) (lf 128655075369066) (lf 1433739) (lf 1433739)) (node (lf 97318390292645) (lf 981879282807144492) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 963886875201421396) (lf 6375989323) (lf 6375989323)) (node (lf 2023635) (lf 7674755370644922777670) (lf 2023635) (lf 2023635))) (node (node (lf 14429905047) (lf 117657073123414) (lf 14429905047) (lf 14429905047)) (node (lf 12550824099) (lf 1008922876978135124) (lf 12550824099) (lf 12550824099)) (node (lf 48934106488855) (lf 127554355683364) (lf 48934106488855) (lf 48934106488855)) (lf 3277083)) (node (node (lf 12819112095) (lf 864776895194464284) (lf 12819112095) (lf 12819112095)) (node (lf 11732417495893935505438) (lf 8855419042361449857082) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1745053) (lf 7674512144379207122956) (lf 1745053) (lf 1745053)) (lf 3211601))) (node (node (node (lf 1630343) (lf 1035913683047514123) (lf 1630343) (lf 1630343)) (node (lf 2751782921) (lf 8486421100596199784488) (lf 2751782921) (lf 2751782921)) (node (lf 48933166964805) (lf 1008923970718318664) (lf 48933166964805) (lf 48933166964805)) (node (lf 131957033582760) (lf 1044928583044513828) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 5436088337) (lf 954868683179196480) (lf 5436088337) (lf 5436088337)) (node (lf 12819243183) (lf 981879284820557868) (lf 12819243183) (lf 12819243183)) (node (lf 62127843418185) (lf 1080980466855444564) (lf 62127843418185) (lf 62127843418185)) (lf 8121147481)) (node (node (lf 118757323341960) (lf 1035951066443415563) (lf 118757323341960) (lf 118757323341960)) (node (lf 135802505322663) (lf 1053962171786805338) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976533143) (lf 5903588682303826657288) (lf 122609976533143) (lf 122609976533143)) (lf 3260711)) (node (node (lf 15100813471) (lf 1035913683047874588) (lf 15100813471) (lf 15100813471)) (node (lf 12819292335) (lf 963875879145504832) (lf 12819292335) (lf 12819292335)) (node (lf 14967070879) (lf 7305631306099873546252) (lf 14967070879) (lf 14967070879)) (lf 3162463)))) (node (node (node (node (lf 548883) (lf 3359083) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 1035913684256079900) (lf 11476983971) (lf 11476983971)) (node (lf 5570617411) (lf 8486457142587358347328) (lf 5570617411) (lf 5570617411)) (node (lf 1013431976446263456) (lf 7453367392674450538516) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 80999653353768227677749252) (lf 837764098019508268) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1044931881915941000) (lf 1053934679835361320) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 99740291179273090748661770) (lf 1053968763756265544) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1925351) (lf 1044949474168406058) (lf 1925351) (lf 1925351))) (node (node (lf 12013707411) (lf 123154631229512) (lf 12013707411) (lf 12013707411)) (node (lf 106114751783085) (lf 981890284097585216) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107603027) (lf 1035947767908565082) (lf 6107603027) (lf 6107603027)) (lf 3416479)) (node (node (lf 8043618172539877081226) (lf 756690504137375772) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 34638576115739) (lf 8043645209526441345082) (lf 34638576115739) (lf 34638576115739)) (node (lf 12691792317210438565960) (lf 7305703361494888349704) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3440955))) (node (node (node (lf 1597603) (lf 3539315) (lf 1597603) (lf 1597603)) (node (lf 774711505958748292) (lf 954863187835650088) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 55530505183301) (lf 8486511185782886891584) (lf 55530505183301) (lf 55530505183301)) (node (lf 56631493189671) (lf 7231844337501482516506) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 385035) (lf 116560447463508) (lf 385035) (lf 385035)) (node (lf 8633913991695816810634) (lf 8043618180232095678508) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 114912724082885) (lf 1008918473428697164) (lf 114912724082885) (lf 114912724082885)) (node (lf 1007735) (lf 8191246189211708604484) (lf 1007735) (lf 1007735))) (node (node (lf 14295408773) (lf 1008922874092453972) (lf 14295408773) (lf 14295408773)) (node (lf 8855301943827497320616) (lf 12214796360) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 48933972254741) (lf 1080990361923141732) (lf 48933972254741) (lf 48933972254741)) (lf 3260687)) (node (node (lf 2214846491) (lf 918834390011314204) (lf 2214846491) (lf 2214846491)) (node (lf 855786745484361882) (lf 8265060181606887161914) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245066907) (lf 1044953869933281288) (lf 122610245066907) (lf 122610245066907)) (lf 3342663))) (node (node (node (lf 13221601413) (lf 3539325) (lf 13221601413) (lf 13221601413)) (node (lf 100617059360931) (lf 7527136365566029725736) (lf 100617059360931) (lf 100617059360931)) (node (lf 98531217821735768226848774) (lf 1035940071326974024) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15504007335) (lf 1044949473094664218) (lf 15504007335) (lf 15504007335))) (node (node (lf 1433759) (lf 12214919288) (lf 1433759) (lf 1433759)) (node (lf 96768634470540) (lf 1053936877918814252) (lf 96768634470540) (lf 96768634470540)) (node (lf 14966989007) (lf 8486484175180238897236) (lf 14966989007) (lf 14966989007)) (node (lf 1728691) (lf 1044953874094030918) (lf 1728691) (lf 1728691))) (node (node (lf 10805764245) (lf 117657073287254) (lf 10805764245) (lf 10805764245)) (node (lf 417829) (lf 1080980471016194132) (lf 417829) (lf 417829)) (node (lf 103367511432038939215151174) (lf 127555160989744) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3440925)) (node (node (lf 14966579355) (lf 8043645193033766928412) (lf 14966579355) (lf 14966579355)) (node (lf 1432179320012783646) (lf 8855446063959214129210) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 53332690034775) (lf 5682272791614206427148) (lf 53332690034775) (lf 53332690034775)) (lf 3391829))) (node (node (node (lf 79791760605864921497911300) (lf 100066833522728) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288670217) (lf 954855486690852904) (lf 3288670217) (lf 3288670217)) (node (lf 48933166964745) (lf 117655797940296) (lf 48933166964745) (lf 48933166964745)) (node (lf 1630370142498865226) (lf 7969876235535350530084) (lf 1630370142498865226) (lf 1630370142498865226))) (node (node (lf 11879456909) (lf 1008911876090232839) (lf 11879456909) (lf 11879456909)) (node (lf 1433771) (lf 94566053871660) (lf 1433771) (lf 1433771)) (node (lf 101553310987325458780586000) (lf 981902374564741206) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1007675)) (node (node (lf 32437673631771) (lf 126452897726564) (lf 32437673631771) (lf 32437673631771)) (node (lf 1107989974220161190) (lf 1035951071812173920) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8191327264458147414166) (lf 7969624018563054534664) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3195179)) (node (node (lf 15100813469) (lf 8855355975473992138780) (lf 15100813469) (lf 15100813469)) (node (lf 4362592305) (lf 1035933474257174592) (lf 4362592305) (lf 4362592305)) (node (lf 1843297) (lf 7674638245168773726220) (lf 1843297) (lf 1843297)) (lf 3342687)))) (node (node (node (node (lf 1138821) (lf 3506539) (lf 1138821) (lf 1138821)) (node (lf 15235113123) (lf 819749701456068648) (lf 15235113123) (lf 15235113123)) (node (lf 15235326147) (lf 8265105220901695832128) (lf 15235326147) (lf 15235326147)) (node (lf 7181492323) (lf 7674737328758622568468) (lf 7181492323) (lf 7181492323))) (node (node (lf 95118293082253) (lf 918828891312324652) (lf 95118293082253) (lf 95118293082253)) (node (lf 58827831894059) (lf 100067101442092) (lf 58827831894059) (lf 58827831894059)) (node (lf 8634004080183119200394) (lf 131949449314376) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1892527) (lf 7969876242132420296752) (lf 1892527) (lf 1892527))) (node (node (lf 14161207443) (lf 126452897726536) (lf 14161207443) (lf 14161207443)) (node (lf 132504104607919) (lf 1053947878135644224) (lf 132504104607919) (lf 132504104607919)) (node (lf 6107586579) (lf 8855473103149164445786) (lf 6107586579) (lf 6107586579)) (lf 3178761)) (node (node (lf 33537319477275) (lf 6862963500321660567580) (lf 33537319477275) (lf 33537319477275)) (node (lf 94905178124558541550665754) (lf 8855301948771138011194) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123159866687700) (lf 7305793433487435923464) (lf 123159866687700) (lf 123159866687700)) (lf 3244351))) (node (node (node (lf 2483101701) (lf 3424633) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 1035927981128466472) (lf 1368103) (lf 1368103)) (node (lf 46734412128261) (lf 1053947873035321408) (lf 46734412128261) (lf 46734412128261)) (node (lf 13208400238163494748198) (lf 6272631660065350516762) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 647215) (lf 119858982346842) (lf 647215) (lf 647215)) (node (lf 33538393350187) (lf 864785691287486508) (lf 33538393350187) (lf 33538393350187)) (node (lf 14027432133) (lf 112158239916108) (lf 14027432133) (lf 14027432133)) (node (lf 1007715) (lf 8191264203610218119236) (lf 1007715) (lf 1007715))) (node (node (lf 10256777031044682629126) (lf 1035944469373550603) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8855301943827363070096) (lf 1008918478931624012) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1531270608053633044) (lf 1053968764695822438) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3162391)) (node (node (lf 2080595991) (lf 100066027929628) (lf 2080595991) (lf 2080595991)) (node (lf 4094124061) (lf 8043735281518988918842) (lf 4094124061) (lf 4094124061)) (node (lf 1843419) (lf 6051198665889813790732) (lf 1843419) (lf 1843419)) (lf 3162443))) (node (node (node (lf 7231862348606289805445) (lf 756690508365234204) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8486322024707362447494) (lf 864783494143279144) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 127008023044291) (lf 981901273039798344) (lf 127008023044291) (lf 127008023044291)) (node (lf 15503777959) (lf 7969876233336327274528) (lf 15503777959) (lf 15503777959))) (node (node (lf 1187857) (lf 1008908580441292858) (lf 1187857) (lf 1187857)) (node (lf 3288719403) (lf 8486421102795223040044) (lf 3288719403) (lf 3288719403)) (node (lf 1695947) (lf 1008922871475208276) (lf 1695947) (lf 1695947)) (node (lf 8121147479) (lf 1044957173300052048) (lf 8121147479) (lf 8121147479))) (node (node (lf 14563860617) (lf 1035947767908483083) (lf 14563860617) (lf 14563860617)) (node (lf 499733) (lf 117659958804566) (lf 499733) (lf 499733)) (node (lf 122610110881991) (lf 972886379418288198) (lf 122610110881991) (lf 122610110881991)) (lf 3178785)) (node (node (lf 8191210140627843104918) (lf 8633941003393546321948) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691372703) (lf 102262635266106) (lf 106115691372703) (lf 106115691372703)) (node (lf 12913148743045081579550) (lf 6051225687487578062860) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3539285))) (node (node (node (lf 756683911430455428) (lf 918826692289069096) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 97318121824393) (lf 8486466136592473571368) (lf 97318121824393) (lf 97318121824393)) (node (lf 48933703852041) (lf 1053962166686400584) (lf 48933703852041) (lf 48933703852041)) (node (lf 15772442827) (lf 1044957170347261988) (lf 15772442827) (lf 15772442827))) (node (node (lf 14026940553) (lf 1035933476740448320) (lf 14026940553) (lf 14026940553)) (node (lf 1450033) (lf 102266795786298) (lf 1450033) (lf 1450033)) (node (lf 132505178595533) (lf 1053959967663226966) (lf 132505178595533) (lf 132505178595533)) (lf 2023615)) (node (node (lf 50031738707987) (lf 131950724382820) (lf 50031738707987) (lf 50031738707987)) (node (lf 9076653868811560468630) (lf 126456051843172) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 7305577260705321746440) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3178801)) (node (node (lf 15100813457) (lf 954848890963263516) (lf 15100813457) (lf 15100813457)) (node (lf 4362575905) (lf 7822338327135587500096) (lf 4362575905) (lf 4362575905)) (node (lf 53332287299617) (lf 7969930265536739541004) (lf 53332287299617) (lf 53332287299617)) (lf 3490145))))) (node (node (node (node (node (lf 155653) (lf 3457381) (lf 155653) (lf 155653)) (node (lf 2617548835) (lf 981870488727535644) (lf 2617548835) (lf 2617548835)) (node (lf 12953567408) (lf 8486421113790339317824) (lf 12953567408) (lf 12953567408)) (node (lf 15101321377) (lf 6051252713483388846100) (lf 15101321377) (lf 15101321377))) (node (node (lf 614411) (lf 92368305684520) (lf 614411) (lf 614411)) (node (lf 128104447385737) (lf 1008898682219397160) (lf 128104447385737) (lf 128104447385737)) (node (lf 58829174317131) (lf 1053965465221333064) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175161575) (lf 8191237165519779430438) (lf 16175161575) (lf 16175161575))) (node (node (lf 1204243) (lf 112159514787912) (lf 1204243) (lf 1204243)) (node (lf 62126769446953) (lf 1053944579600760890) (lf 62126769446953) (lf 62126769446953)) (node (lf 1008921229322190992) (lf 1035945570093285462) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3187075)) (node (node (lf 102815008776339) (lf 126453166309478) (lf 102815008776339) (lf 102815008776339)) (node (lf 171531867521064) (lf 126456051990630) (lf 171531867521064) (lf 171531867521064)) (node (lf 53332287348809) (lf 7674566185375712411656) (lf 53332287348809) (lf 53332287348809)) (lf 3391797))) (node (node (node (lf 1335431) (lf 3441009) (lf 1335431) (lf 1335431)) (node (lf 6778331173) (lf 8264916056523206393896) (lf 6778331173) (lf 6778331173)) (node (lf 15235375299) (lf 963875881427320896) (lf 15235375299) (lf 15235375299)) (node (lf 15772442787) (lf 7453367393773962166294) (lf 15772442787) (lf 15772442787))) (node (node (lf 7526974222789667537028) (lf 94567329103916) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 102816082665643) (lf 100067101671468) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388921869) (lf 8043744298613848326220) (lf 44535388921869) (lf 44535388921869)) (node (lf 202317723467824) (lf 7969930285327948841008) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 46731190509587) (lf 9329115208) (lf 46731190509587) (lf 46731190509587)) (node (lf 132504104607917) (lf 117659958689864) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430134467) (lf 1035951066443448416) (lf 14430134467) (lf 14430134467)) (lf 3326217)) (node (node (lf 10478020865789331144716) (lf 8264916049926136627228) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 105015911276699) (lf 981886979388538938) (lf 105015911276699) (lf 105015911276699)) (node (lf 12765696389844703002650) (lf 1044942874816839688) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3547567))) (node (node (node (lf 4630683653) (lf 3219847) (lf 4630683653) (lf 4630683653)) (node (lf 10847144907794660253702) (lf 7822257249148155150376) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 112163408068740) (lf 1053947873974894656) (lf 112163408068740) (lf 112163408068740)) (node (lf 16577798375) (lf 7969786158045244817434) (lf 16577798375) (lf 16577798375))) (node (node (lf 1433745) (lf 126456052113510) (lf 1433745) (lf 1433745)) (node (lf 11068316686594672508964) (lf 864785693166534700) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 5436465223) (lf 1080976068808933452) (lf 5436465223) (lf 5436465223)) (node (lf 679987) (lf 8191327254005001420868) (lf 679987) (lf 679987))) (node (node (lf 14429642899) (lf 981902375571374166) (lf 14429642899) (lf 14429642899)) (node (lf 12550856883) (lf 112162400829516) (lf 12550856883) (lf 12550856883)) (node (lf 1761367) (lf 972859991139221526) (lf 1761367) (lf 1761367)) (lf 3326231)) (node (node (lf 6375858207) (lf 837755297430192156) (lf 6375858207) (lf 6375858207)) (node (lf 499741) (lf 963872582892437562) (lf 499741) (lf 499741)) (node (lf 1843405) (lf 7231790286609372577804) (lf 1843405) (lf 1843405)) (lf 3457357))) (node (node (node (lf 1122439) (lf 85771235688476) (lf 1122439) (lf 1122439)) (node (lf 22542605918217) (lf 1053934678895558696) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035945575865442438) (lf 1080980466318344264) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 131957033582760) (lf 1044953871543894048) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 3288473609) (lf 105562176553024) (lf 3288473609) (lf 3288473609)) (node (lf 4228243495) (lf 954857687056285740) (lf 4228243495) (lf 4228243495)) (node (lf 53331750412361) (lf 8634112170965712289876) (lf 53331750412361) (lf 53331750412361)) (lf 16577781975)) (node (node (lf 87970997764232) (lf 119855828107354) (lf 87970997764232) (lf 87970997764232)) (node (lf 105015642841239) (lf 1008926175513018458) (lf 105015642841239) (lf 105015642841239)) (node (lf 122609976631447) (lf 127557845344344) (lf 122609976631447) (lf 122609976631447)) (lf 3162407)) (node (node (lf 10805829789) (lf 981870486714122268) (lf 10805829789) (lf 10805829789)) (node (lf 12819325111) (lf 1080966173204283450) (lf 12819325111) (lf 12819325111)) (node (lf 15101321375) (lf 7969687071156861091852) (lf 15101321375) (lf 15101321375)) (lf 3440987)))) (node (node (node (node (lf 286731) (lf 3408231) (lf 286731) (lf 286731)) (node (lf 11476967587) (lf 1035913683048103964) (lf 11476967587) (lf 11476967587)) (node (lf 4765294659) (lf 7896161332227578953792) (lf 4765294659) (lf 4765294659)) (node (lf 15101272225) (lf 8191075026037589147668) (lf 15101272225) (lf 15101272225))) (node (node (lf 1663115) (lf 92368305848360) (lf 1663115) (lf 1663115)) (node (lf 8560081976655523119240) (lf 92367030616104) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 58829979639883) (lf 128649974808648) (lf 58829979639883) (lf 58829979639883)) (node (lf 1974503) (lf 7969930279830390702118) (lf 1974503) (lf 1974503))) (node (node (lf 82814444134824463330082835) (lf 117656804573256) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 91882494649641645491191824) (lf 918839889314283584) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1080987069898653840) (lf 8486511200076538052698) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3260675)) (node (node (lf 8043492070650799079562) (lf 819747501627473948) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 33539064487963) (lf 864793387868880954) (lf 33539064487963) (lf 33539064487963)) (node (lf 66526963769429) (lf 7674593206973476683784) (lf 66526963769429) (lf 66526963769429)) (lf 3277113))) (node (node (node (lf 1597579) (lf 3391859) (lf 1597579) (lf 1597579)) (node (lf 95119098552453) (lf 864791195288076328) (lf 95119098552453) (lf 95119098552453)) (node (lf 55530505150531) (lf 8634058116775067467840) (lf 55530505150531) (lf 55530505150531)) (node (lf 1603336999258325028) (lf 1044953870872805398) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 385041) (lf 12214919240) (lf 385041) (lf 385041)) (node (lf 129205167055019) (lf 7084387488397454164012) (lf 129205167055019) (lf 129205167055019)) (node (lf 1495239061920104460) (lf 963882478497087564) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16174948529) (lf 1044953873557159998) (lf 16174948529) (lf 16174948529))) (node (node (lf 14295408787) (lf 112159246712908) (lf 14295408787) (lf 14295408787)) (node (lf 132503030800529) (lf 126456051843144) (lf 132503030800529) (lf 132503030800529)) (node (lf 1744981) (lf 1035951067651424352) (lf 1744981) (lf 1744981)) (lf 3162383)) (node (node (lf 88521223348365) (lf 837769596718497820) (lf 88521223348365) (lf 88521223348365)) (node (lf 104466155454618) (lf 1053944574500208698) (lf 104466155454618) (lf 104466155454618)) (node (lf 14967070875) (lf 7674755336560062316552) (lf 14967070875) (lf 14967070875)) (lf 3227975))) (node (node (node (lf 13221568645) (lf 3441021) (lf 13221568645) (lf 13221568645)) (node (lf 100617059377319) (lf 8633913988392851816488) (lf 100617059377319) (lf 100617059377319)) (node (lf 56630687899719) (lf 981896874993221704) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805324288167) (lf 7674755346455666966554) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1695883) (lf 128655075401834) (lf 1695883) (lf 1695883)) (node (lf 97318390292621) (lf 1008900880974020652) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 8634040113371674230868) (lf 6375989319) (lf 6375989319)) (node (lf 2023603) (lf 1044946177512521798) (lf 2023603) (lf 2023603))) (node (node (lf 118209782145171) (lf 1080981567373705302) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550824083) (lf 116560447176788) (lf 12550824083) (lf 12550824083)) (node (lf 52232641470535) (lf 936839990213214246) (lf 52232641470535) (lf 52232641470535)) (lf 3293467)) (node (node (lf 14966595743) (lf 7527136358968959959068) (lf 14966595743) (lf 14966595743)) (node (lf 1432179870104240174) (lf 981886981401952314) (lf 1432179870104240174) (lf 1432179870104240174)) (node (lf 1679517) (lf 7969660049559096819724) (lf 1679517) (lf 1679517)) (lf 3244369))) (node (node (node (lf 1122313) (lf 85770967646236) (lf 1122313) (lf 1122313)) (node (lf 3288670245) (lf 918826691014000680) (lf 3288670245) (lf 3288670245)) (node (lf 40136939708425) (lf 117654455763016) (lf 40136939708425) (lf 40136939708425)) (node (lf 16108036264) (lf 1044931881579446308) (lf 16108036264) (lf 16108036264))) (node (node (lf 5436219409) (lf 954868683447631936) (lf 5436219409) (lf 5436219409)) (node (lf 1450159) (lf 1008900881242652716) (lf 1450159) (lf 1450159)) (node (lf 62128917192781) (lf 8265123247394833252438) (lf 62128917192781) (lf 62128917192781)) (lf 206716307161176)) (node (node (lf 118757994446984) (lf 123153356161031) (lf 118757994446984) (lf 118757994446984)) (node (lf 135802505322647) (lf 1080983769551077466) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804653068439) (lf 7231754255613330292744) (lf 135804653068439) (lf 135804653068439)) (lf 3309863)) (node (node (lf 123708011454623) (lf 1053928081825792028) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819292319) (lf 981890277923422272) (lf 12819292319) (lf 12819292319)) (node (lf 14967038159) (lf 7231862344203410636812) (lf 14967038159) (lf 14967038159)) (lf 3211615)))) (node (node (node (node (lf 548899) (lf 3391851) (lf 548899) (lf 548899)) (node (lf 12013854883) (lf 8855491083462813499420) (lf 12013854883) (lf 12013854883)) (node (lf 13356277955) (lf 8634031095177303195712) (lf 13356277955) (lf 13356277955)) (node (lf 1859683) (lf 7674728321559367811092) (lf 1859683) (lf 1859683))) (node (node (lf 81000834017446539126980612) (lf 864785695783780396) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1400875) (lf 1080956277599633448) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385788735498) (lf 1080990361923141704) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1925327) (lf 1044953872214982698) (lf 1925327) (lf 1925327))) (node (node (lf 14161191059) (lf 6711476231) (lf 14161191059) (lf 14161191059)) (node (lf 132503030849709) (lf 1008911881861857344) (lf 132503030849709) (lf 132503030849709)) (node (lf 6107619411) (lf 1053962166686482522) (lf 6107619411) (lf 6107619411)) (lf 3482023)) (node (node (lf 1286173) (lf 756690506016423964) (lf 1286173) (lf 1286173)) (node (lf 34638576050203) (lf 8265006138411358617658) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564384981) (lf 7674638242969750470664) (lf 14564384981) (lf 14564384981)) (lf 3473723))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 92370051022980) (lf 963870387090407464) (lf 92370051022980) (lf 92370051022980)) (node (lf 55531042054213) (lf 8634085138372831739968) (lf 55531042054213) (lf 55531042054213)) (node (lf 65427854647335) (lf 7305631313796454940698) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 385031) (lf 116560447496276) (lf 385031) (lf 385031)) (node (lf 8633913991695749628042) (lf 8264979109117012951084) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14027432139) (lf 8486511192379956658252) (lf 14027432139) (lf 14027432139)) (node (lf 974947) (lf 1044943978355015748) (lf 974947) (lf 974947))) (node (node (lf 954848892909928580) (lf 116557293060180) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8855234388183685070992) (lf 954875283403079756) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1531272257522516036) (lf 126451891093604) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3293455)) (node (node (lf 2214846487) (lf 954863187030343708) (lf 2214846487) (lf 2214846487)) (node (lf 4362575931) (lf 918836585276473402) (lf 4362575931) (lf 4362575931)) (node (lf 122610245001371) (lf 5534689831825006821388) (lf 122610245001371) (lf 122610245001371)) (lf 3408201))) (node (node (node (lf 11074183301) (lf 3383707) (lf 11074183301) (lf 11074183301)) (node (lf 127005875298467) (lf 7822284270745919422504) (lf 127005875298467) (lf 127005875298467)) (node (lf 98531217821735768159698950) (lf 1053954470104891464) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 127008828350631) (lf 1044953871141240858) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1695903) (lf 12214952056) (lf 1695903) (lf 1695903)) (node (lf 95119165653132) (lf 94566053642284) (lf 95119165653132) (lf 95119165653132)) (node (lf 1712335) (lf 8634058127770183745620) (lf 1712335) (lf 1712335)) (node (lf 135255098540210) (lf 7969930299621600002122) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10134659209) (lf 1008926172627337306) (lf 10134659209) (lf 10134659209)) (node (lf 417813) (lf 116560447340628) (lf 417813) (lf 417813)) (node (lf 122610110882003) (lf 891820486613844036) (lf 122610110882003) (lf 122610110882003)) (lf 3473693)) (node (node (lf 12819095703) (lf 8265006121918684200988) (lf 12819095703) (lf 12819095703)) (node (lf 106115691405495) (lf 1008908579166224442) (lf 106115691405495) (lf 106115691405495)) (node (lf 105784551419033653416149022) (lf 7231799293808627335180) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3424597))) (node (node (node (lf 9740205152083120300038) (lf 100066833555496) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 97318121824421) (lf 954855488033030184) (lf 97318121824421) (lf 97318121824421)) (node (lf 48933703852101) (lf 1008926169741606984) (lf 48933703852101) (lf 48933703852101)) (node (lf 1630370142498865194) (lf 8191237164420267802660) (lf 1630370142498865194) (lf 1630370142498865194))) (node (node (lf 14026940557) (lf 1008911878707740736) (lf 14026940557) (lf 14026940557)) (node (lf 12819226791) (lf 1035922480349102124) (lf 12819226791) (lf 12819226791)) (node (lf 101553901283135817486237712) (lf 1008923970986836054) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1007677)) (node (node (lf 32437539397651) (lf 126450683117579) (lf 32437539397651) (lf 32437539397651)) (node (lf 1107989974220161174) (lf 1053965470321688672) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9076798002144061571222) (lf 5682263782215928414216) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3309867)) (node (node (lf 106113677893777) (lf 918820093944234012) (lf 106113677893777) (lf 106113677893777)) (node (lf 4362592289) (lf 1053947873035092032) (lf 4362592289) (lf 4362592289)) (node (lf 53332690018385) (lf 7969876222341210996748) (lf 53332690018385) (lf 53332690018385)) (lf 3375457)))) (node (node (node (node (lf 1204357) (lf 3539307) (lf 1204357) (lf 1204357)) (node (lf 8338730055520019054755) (lf 6862963506918730334248) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624729795) (lf 963875880085143616) (lf 13624729795) (lf 13624729795)) (node (lf 15772475619) (lf 7674755343157132083220) (lf 15772475619) (lf 15772475619))) (node (node (lf 112711552868493) (lf 954857688062918700) (lf 112711552868493) (lf 112711552868493)) (node (lf 58827831861283) (lf 918834391085056044) (lf 58827831861283) (lf 58827831861283)) (node (lf 8634058124478226456714) (lf 7896161338824648720460) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1080992568866095278) (lf 8191237171017337569328) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 12013756563) (lf 126450682888203) (lf 12013756563) (lf 12013756563)) (node (lf 106114751766697) (lf 1080969475899916352) (lf 106114751766697) (lf 106114751766697)) (node (lf 14430150867) (lf 1035947769116541018) (lf 14430150867) (lf 14430150867)) (lf 3211529)) (node (node (lf 15944730714125) (lf 7084324429206577840156) (lf 15944730714125) (lf 15944730714125)) (node (lf 94905178124558541550600218) (lf 864793391090106426) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1794139) (lf 7453367386077380771848) (lf 1794139) (lf 1794139)) (lf 3277119))) (node (node (node (lf 4630585349) (lf 3449251) (lf 4630585349) (lf 4630585349)) (node (lf 56628003282983) (lf 1080963977402253352) (lf 56628003282983) (lf 56628003282983)) (node (lf 55530505150469) (lf 1080969471202197568) (lf 55530505150469) (lf 55530505150469)) (node (lf 1612353544697462822) (lf 6493992588950267789338) (lf 1612353544697462822) (lf 1612353544697462822))) (node (node (lf 81605370723245044590002182) (lf 119858982379610) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055131661) (lf 7527136367765052981292) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027432077) (lf 8634112166567665778764) (lf 14027432077) (lf 14027432077)) (node (lf 1007699) (lf 1044946177378304068) (lf 1007699) (lf 1007699))) (node (node (lf 1252047976952643590) (lf 116556286296071) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1466419) (lf 112162400665676) (lf 1466419) (lf 1466419)) (node (lf 1531272257522401300) (lf 1080990362460094566) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3211543)) (node (node (lf 4228112411) (lf 1053942378832674844) (lf 4228112411) (lf 4228112411)) (node (lf 532541) (lf 8265096210403906191418) (lf 532541) (lf 532541)) (node (lf 1794261) (lf 6124985642184786214924) (lf 1794261) (lf 1794261)) (lf 3195211))) (node (node (node (lf 73735) (lf 774704907143184412) (lf 73735) (lf 73735)) (node (lf 8486322024707295297670) (lf 8633941009990616088616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127008023109831) (lf 1008922871206674504) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805189808295) (lf 8191237162221244547104) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1140957193) (lf 102263910334522) (lf 1140957193) (lf 1140957193)) (node (lf 3288719399) (lf 8633995055385167888428) (lf 3288719399) (lf 3288719399)) (node (lf 14966972615) (lf 8486511196778003169364) (lf 14966972615) (lf 14966972615)) (node (lf 7986798679) (lf 1044957173836922968) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805747849) (lf 1080983764853276679) (lf 10805747849) (lf 10805747849)) (node (lf 303125) (lf 1035945574254035030) (lf 303125) (lf 303125)) (node (lf 122610110881943) (lf 127556637384774) (lf 122610110881943) (lf 122610110881943)) (lf 3244321)) (node (node (lf 1318945) (lf 8855301932278463594524) (lf 1318945) (lf 1318945)) (node (lf 12953575607) (lf 8855473085556978401338) (lf 12953575607) (lf 12953575607)) (node (lf 123710025195735) (lf 6272586616372495335436) (lf 123710025195735) (lf 123710025195735)) (lf 3359063))) (node (node (node (lf 1138699) (lf 954855489039663144) (lf 1138699) (lf 1138699)) (node (lf 128104984289447) (lf 963862687287787560) (lf 128104984289447) (lf 128104984289447)) (node (lf 12101460473106039095364) (lf 1080983764853276744) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15772442795) (lf 1044928583178731558) (lf 15772442795) (lf 15772442795))) (node (node (lf 11879587985) (lf 105562176946240) (lf 11879587985) (lf 11879587985)) (node (lf 62126769446959) (lf 963872587053187130) (lf 62126769446959) (lf 62126769446959)) (node (lf 123709085556881) (lf 1080981565830103126) (lf 123709085556881) (lf 123709085556881)) (lf 16577716415)) (node (node (lf 85232590957989897410068490) (lf 9060679780) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 532521) (lf 128655075131492) (lf 532521) (lf 532521)) (node (lf 1777753) (lf 7674512142180183867400) (lf 1777753) (lf 1777753)) (lf 3211569)) (node (node (lf 15101075617) (lf 8265105201110486532124) (lf 15101075617) (lf 15101075617)) (node (lf 4362477601) (lf 7896125303430559924288) (lf 4362477601) (lf 4362477601)) (node (lf 1585320401457315920) (lf 1044949472155140108) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3514795))))) (node (node (node (node (node (lf 286725) (lf 3506533) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 1008892085149630492) (lf 2885984291) (lf 2885984291)) (node (lf 12953567392) (lf 8633995066380284166208) (lf 12953567392) (lf 12953567392)) (node (lf 123710025179345) (lf 7231844334202947633172) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1155211) (lf 1035920282600914984) (lf 1155211) (lf 1155211)) (node (lf 128104984289417) (lf 8486511172588747358248) (lf 128104984289417) (lf 128104984289417)) (node (lf 50032947060803) (lf 1080987063388209224) (lf 50032947060803) (lf 50032947060803)) (node (lf 1974507) (lf 1044942876830105638) (lf 1974507) (lf 1974507))) (node (node (lf 1543675923) (lf 116553870278663) (lf 1543675923) (lf 1543675923)) (node (lf 91880723694654925561987088) (lf 1080966177365033018) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1080978823360118928) (lf 8855491115348650704982) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3195139)) (node (node (lf 120409073901723) (lf 1080992562758418538) (lf 120409073901723) (lf 120409073901723)) (node (lf 1531963) (lf 1080992565644099690) (lf 1531963) (lf 1531963)) (node (lf 66526963769431) (lf 7969714090555602108424) (lf 66526963769431) (lf 66526963769431)) (lf 3424565))) (node (node (node (lf 1597575) (lf 3457393) (lf 1597575) (lf 1597575)) (node (lf 6778363941) (lf 8855211866882985787432) (lf 6778363941) (lf 6778363941)) (node (lf 8338874188302428700867) (lf 8265123235300205346880) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1053968771877191842) (lf 7674728322658879438870) (lf 1053968771877191842) (lf 1053968771877191842))) (node (node (lf 7527046280383705464964) (lf 102266796335162) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 102815948431523) (lf 1053942379906416684) (lf 102815948431523) (lf 102815948431523)) (node (lf 42336231399437) (lf 8265105227498765598796) (lf 42336231399437) (lf 42336231399437)) (node (lf 202317723467824) (lf 7969876249829001691198) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 46731190509573) (lf 1008918476045942860) (lf 46731190509573) (lf 46731190509573)) (node (lf 132503030833297) (lf 119858981978184) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430134419) (lf 1053965465221365856) (lf 14430134419) (lf 14430134419)) (lf 3178765)) (node (node (lf 10478020867438799912972) (lf 774704904525938716) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 105015911211163) (lf 1008908577555415098) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765696389844702937114) (lf 7674737322161552801800) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3178821))) (node (node (node (lf 4630814725) (lf 3375485) (lf 4630814725) (lf 4630814725)) (node (lf 10847144907794593103878) (lf 8043618178033072422952) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 116561454579844) (lf 1080969471739166784) (lf 116561454579844) (lf 116561454579844)) (node (lf 15638257863) (lf 7453340374375221149722) (lf 15638257863) (lf 15638257863))) (node (node (lf 1695889) (lf 126456051843083) (lf 1695889) (lf 1695889)) (node (lf 11068316684945203691532) (lf 864785694508711980) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 6376005711) (lf 8043744303011894837332) (lf 6376005711) (lf 6376005711)) (node (lf 13651140118577370775602) (lf 1044953873959813188) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 12282224791) (lf 981902375839809622) (lf 12282224791) (lf 12282224791)) (node (lf 12282388643) (lf 963886880704348244) (lf 12282388643) (lf 12282388643)) (node (lf 52232775721031) (lf 909811795379175450) (lf 52232775721031) (lf 52232775721031)) (lf 3195163)) (node (node (lf 10805829787) (lf 837755299309240348) (lf 10805829787) (lf 10805829787)) (node (lf 4094009373) (lf 981886980059775034) (lf 4094009373) (lf 4094009373)) (node (lf 1843357) (lf 7305577262904345001996) (lf 1843357) (lf 1843357)) (lf 3490125))) (node (node (node (lf 1237127) (lf 1008892087766876188) (lf 1237127) (lf 1237127)) (node (lf 3288670247) (lf 92367030386728) (lf 3288670247) (lf 3288670247)) (node (lf 8486466157489704943750) (lf 116556286296136) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131957033582760) (lf 1044957170078826528) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 5435957257) (lf 105562444988480) (lf 5435957257) (lf 5435957257)) (node (lf 11879702699) (lf 8265105209906579554348) (lf 11879702699) (lf 11879702699)) (node (lf 62128917192783) (lf 1035944470581657684) (lf 62128917192783) (lf 62128917192783)) (lf 16577781943)) (node (node (lf 972865490509791368) (lf 119856096542810) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 100617327796375) (lf 119858982060122) (lf 100617327796375) (lf 100617327796375)) (node (lf 118211661586583) (lf 5460866824533992112136) (lf 118211661586583) (lf 118211661586583)) (lf 3211559)) (node (node (lf 106113677910173) (lf 1008892084880998428) (lf 106113677910173) (lf 106113677910173)) (node (lf 12819325103) (lf 918839882200711232) (lf 12819325103) (lf 12819325103)) (node (lf 14967070935) (lf 6051252709085342334988) (lf 14967070935) (lf 14967070935)) (lf 3473755)))) (node (node (node (node (lf 548875) (lf 3424615) (lf 548875) (lf 548875)) (node (lf 12013838499) (lf 85769960849436) (lf 12013838499) (lf 12013838499)) (node (lf 5033730115) (lf 8265096213702441074752) (lf 5033730115) (lf 5033730115)) (node (lf 15101206689) (lf 1044923084412551188) (lf 15101206689) (lf 15101206689))) (node (node (lf 1155085) (lf 100067101958188) (lf 1155085) (lf 1155085)) (node (lf 1044928033423917192) (lf 8855473075661373751336) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 58829979607107) (lf 131948912345160) (lf 58829979607107) (lf 58829979607107)) (node (lf 1974479) (lf 1044942877098541098) (lf 1974479) (lf 1974479))) (node (node (lf 10134659219) (lf 119855827861576) (lf 10134659219) (lf 10134659219)) (node (lf 91882494649641645491159056) (lf 954868686333313088) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1728595) (lf 8634085152666482901082) (lf 1728595) (lf 1728595)) (lf 3318163)) (node (node (lf 8043618172539944263818) (lf 6862945485923151052828) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 33539064422427) (lf 7527136375461634375738) (lf 33539064422427) (lf 33539064422427)) (node (lf 66526426865737) (lf 7969741112153366380552) (lf 66526426865737) (lf 66526426865737)) (lf 3359035))) (node (node (node (lf 1335443) (lf 3424627) (lf 1335443) (lf 1335443)) (node (lf 774711505958748292) (lf 100066833006632) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 55531042021443) (lf 981890279936835648) (lf 55531042021443) (lf 55531042021443)) (node (lf 195719848296484) (lf 6051252716781923729434) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 647185) (lf 12214952008) (lf 647185) (lf 647185)) (node (lf 6862972516324592599178) (lf 837764093523214380) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1495237412451287052) (lf 8855419052257054507084) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132506789224625) (lf 7674737355146901635140) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10537312389) (lf 112159515148364) (lf 10537312389) (lf 10537312389)) (node (lf 132504104607889) (lf 128655075131464) (lf 132504104607889) (lf 132504104607889)) (node (lf 48933972369477) (lf 1053965466160939104) (lf 48933972369477) (lf 48933972369477)) (lf 3211535)) (node (node (lf 720662262378037388) (lf 864791194482769948) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 104466155389082) (lf 1080966172667084858) (lf 104466155389082) (lf 104466155389082)) (node (lf 14698504347) (lf 7969930263337716285448) (lf 14698504347) (lf 14698504347)) (lf 3260743))) (node (node (node (lf 10000375941) (lf 3473789) (lf 10000375941) (lf 10000375941)) (node (lf 127005338443943) (lf 837761897721184296) (lf 127005338443943) (lf 127005338443943)) (node (lf 98530627489893313900199942) (lf 1008918473160097864) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608413863) (lf 7969903251635556663322) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1302663) (lf 131953610252400) (lf 1302663) (lf 1302663)) (node (lf 792728653582860428) (lf 94564711465004) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027448523) (lf 963886876543598676) (lf 14027448523) (lf 14027448523)) (node (lf 1859795) (lf 7969930297422576746566) (lf 1859795) (lf 1859795))) (node (node (lf 118209782210711) (lf 1080981567642140758) (lf 118209782210711) (lf 118209782210711)) (node (lf 837769598262853778) (lf 1035944474742407252) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 65427317907527) (lf 936842189236469802) (lf 65427317907527) (lf 65427317907527)) (lf 3326235)) (node (node (lf 10671579287) (lf 7822284264148849655836) (lf 10671579287) (lf 10671579287)) (node (lf 1432179870104240158) (lf 1008908577824047162) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 1008926177527169180) (lf 8191020978444014092300) (lf 1008926177527169180) (lf 1008926177527169180)) (lf 3342673))) (node (node (node (lf 9740061023700435124228) (lf 85771236081692) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26940786647049) (lf 7896161319033439420456) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933703852103) (lf 1035945568885194824) (lf 48933703852103) (lf 48933703852103)) (node (lf 1925227) (lf 7305793448880598712356) (lf 1925227) (lf 1925227))) (node (node (lf 9731940489) (lf 963875882433953856) (lf 9731940489) (lf 9731940489)) (node (lf 11745452199) (lf 8486511174787770613804) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192777) (lf 8486484176279750525014) (lf 62128917192777) (lf 62128917192777)) (lf 1007723)) (node (node (lf 118757994430600) (lf 123154362990688) (lf 118757994430600) (lf 118757994430600)) (node (lf 135801968320663) (lf 119858982223962) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 7453115184498247565320) (lf 135804116066455) (lf 135804116066455)) (lf 3326247)) (node (node (lf 10805813393) (lf 1080949679992668188) (lf 10805813393) (lf 10805813393)) (node (lf 7084410014100092207262) (lf 1008911876090298432) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14967038111) (lf 7969732107153134878732) (lf 14967038111) (lf 14967038111)) (lf 3277151)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441003) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235080355) (lf 1053928082765594652) (lf 15235080355) (lf 15235080355)) (node (lf 13624713411) (lf 954868682172563520) (lf 13624713411) (lf 13624713411)) (node (lf 6913040483) (lf 7969876226739257507860) (lf 6913040483) (lf 6913040483))) (node (node (lf 81000834017453136196747268) (lf 94562832187399) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 32438613270563) (lf 837769597792239660) (lf 32438613270563) (lf 32438613270563)) (node (lf 129206375243971) (lf 126451891093576) (lf 129206375243971) (lf 129206375243971)) (node (lf 1925295) (lf 7305793455477668479024) (lf 1925295) (lf 1925295))) (node (node (lf 10403111059) (lf 6711476235) (lf 10403111059) (lf 10403111059)) (node (lf 106114751783081) (lf 105565330899008) (lf 106114751783081) (lf 106114751783081)) (node (lf 5839151123) (lf 119854821310554) (lf 5839151123) (lf 5839151123)) (lf 3514795)) (node (node (lf 18143888236565) (lf 756690507358601244) (lf 18143888236565) (lf 18143888236565)) (node (lf 32439015923739) (lf 864793389747929146) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101272279) (lf 7969786148149640167432) (lf 15101272279) (lf 15101272279)) (lf 3522875))) (node (node (node (lf 1089541) (lf 3375481) (lf 1089541) (lf 1089541)) (node (lf 94569074278532) (lf 1008906383364194344) (lf 94569074278532) (lf 94569074278532)) (node (lf 55530236715013) (lf 1008911877701107776) (lf 55530236715013) (lf 55530236715013)) (node (lf 1612353544697692230) (lf 7453205266386399789082) (lf 1612353544697692230) (lf 1612353544697692230))) (node (node (lf 385055) (lf 117659959091286) (lf 385055) (lf 385055)) (node (lf 1417261) (lf 837764095402262572) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 1008918474770874444) (lf 112713566560397) (lf 112713566560397)) (node (lf 974931) (lf 7674755369545411149892) (lf 974931) (lf 974931))) (node (node (lf 1237015) (lf 116557561495636) (lf 1237015) (lf 1237015)) (node (lf 8855301943827497320592) (lf 963882482657837132) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1531272257522515988) (lf 128650914381924) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3326223)) (node (node (lf 4228128799) (lf 963870386285101084) (lf 4228128799) (lf 4228128799)) (node (lf 499771) (lf 8855355991966666555450) (lf 499771) (lf 499771)) (node (lf 120410684874907) (lf 5682263784414951669772) (lf 120410684874907) (lf 120410684874907)) (lf 3457353))) (node (node (node (lf 13221666949) (lf 12214951943) (lf 13221666949) (lf 13221666949)) (node (lf 6715398561535624495238) (lf 7896071247040891846696) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 118211393151171) (lf 112158239719496) (lf 118211393151171) (lf 118211393151171)) (node (lf 16577781959) (lf 7305793446681575456800) (lf 16577781959) (lf 16577781959))) (node (node (lf 1695919) (lf 864793392096739386) (lf 1695919) (lf 1695919)) (node (lf 96768634421388) (lf 7896125292435443646508) (lf 96768634421388) (lf 96768634421388)) (node (lf 13893198023) (lf 8855419056655101018196) (lf 13893198023) (lf 13893198023)) (node (lf 2023543) (lf 1044949476315889738) (lf 2023543) (lf 2023543))) (node (node (lf 10805764233) (lf 119855827943514) (lf 10805764233) (lf 10805764233)) (node (lf 4094058533) (lf 981902378725490774) (lf 4094058533) (lf 4094058533)) (node (lf 119311441748167) (lf 936856482887630916) (lf 119311441748167) (lf 119311441748167)) (lf 3490077)) (node (node (lf 14966579351) (lf 864776897073512476) (lf 14966579351) (lf 14966579351)) (node (lf 12953575611) (lf 1053944574500438074) (lf 12953575611) (lf 12953575611)) (node (lf 12913153249393756454942) (lf 7453160222693544607756) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3473749))) (node (node (node (lf 11342520453) (lf 864783491727163403) (lf 11342520453) (lf 11342520453)) (node (lf 92919941079177) (lf 8265105207707556298792) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120437257) (lf 119853479051336) (lf 44535120437257) (lf 44535120437257)) (node (lf 1630370142498668586) (lf 1044949473765752868) (lf 1630370142498668586) (lf 1630370142498668586))) (node (node (lf 10805715081) (lf 105562445217856) (lf 10805715081) (lf 10805715081)) (node (lf 1433767) (lf 1053936878858616876) (lf 1433767) (lf 1433767)) (node (lf 101553901350691461298454544) (lf 1008923972329013334) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 25502367804)) (node (node (lf 50031738724379) (lf 126453166162020) (lf 50031738724379) (lf 50031738724379)) (node (lf 1107986125593821334) (lf 1080987068085960800) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076770979996205891734) (lf 5903624711100845686792) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3457325)) (node (node (lf 123708011454621) (lf 7896161312436369653788) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738356162593) (lf 1080969471201968192) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690018337) (lf 8191237151226128269324) (lf 53332690018337) (lf 53332690018337)) (lf 3408225)))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 7084324435803647606824) (lf 1351717) (lf 1351717)) (node (lf 14161600707) (lf 8486466149786613104704) (lf 14161600707) (lf 14161600707)) (node (lf 15504007363) (lf 8191291198819703324692) (lf 15504007363) (lf 15504007363))) (node (node (lf 95118293049477) (lf 963864887586111532) (lf 95118293049477) (lf 95118293049477)) (node (lf 90067113590792198824411146) (lf 954863188104085548) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8634058124478159274122) (lf 8265096220299510841420) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974385) (lf 7674737344151785357360) (lf 1974385) (lf 1974385))) (node (node (lf 14161240211) (lf 128652189450312) (lf 14161240211) (lf 14161240211)) (node (lf 97318390276241) (lf 105565331062848) (lf 97318390276241) (lf 97318390276241)) (node (lf 14295916739) (lf 8855491117547673960538) (lf 14295916739) (lf 14295916739)) (lf 3227913)) (node (node (lf 18143888187405) (lf 774704902646890524) (lf 18143888187405) (lf 18143888187405)) (node (lf 94905178115550791936065562) (lf 918836583665827898) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 52232909840411) (lf 7674728314962298044424) (lf 52232909840411) (lf 52232909840411)) (lf 3309887))) (node (node (node (lf 1409392645) (lf 3473785) (lf 1409392645) (lf 1409392645)) (node (lf 10846892702916925472774) (lf 100066833399848) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 97926090784102505085681668) (lf 105561170149440) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638257891) (lf 1044926383350136858) (lf 15638257891) (lf 15638257891))) (node (node (lf 1187979) (lf 123157517230176) (lf 1187979) (lf 1187979)) (node (lf 33538124898341) (lf 7822284272944942678060) (lf 33538124898341) (lf 33538124898341)) (node (lf 936861435992506508) (lf 8855473095452583051340) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1007667) (lf 7969930296323065118788) (lf 1007667) (lf 1007667))) (node (node (lf 1252047977422446598) (lf 116557293224020) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 483379) (lf 1035940076695896140) (lf 483379) (lf 483379)) (node (lf 14564368533) (lf 1080992561483350122) (lf 14564368533) (lf 14564368533)) (lf 3227927)) (node (node (lf 6375596059) (lf 1080963976596946972) (lf 6375596059) (lf 6375596059)) (node (lf 4362575917) (lf 954865383637680186) (lf 4362575917) (lf 4362575917)) (node (lf 1794253) (lf 6272559594774731063308) (lf 1794253) (lf 1794253)) (lf 3342667))) (node (node (node (lf 188423) (lf 100066028216348) (lf 188423) (lf 188423)) (node (lf 1384489) (lf 864783495485456424) (lf 1384489) (lf 1384489)) (node (lf 963883583311200390) (lf 116554944118856) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9076843046387410583718) (lf 7674737335355692335136) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 2214731789) (lf 1035930175722176523) (lf 2214731789) (lf 2214731789)) (node (lf 4228259887) (lf 918828890037256236) (lf 4228259887) (lf 4228259887)) (node (lf 1695943) (lf 1008922872817385556) (lf 1695943) (lf 1695943)) (lf 2023655)) (node (node (lf 14563942549) (lf 1080983766396960858) (lf 14563942549) (lf 14563942549)) (node (lf 4093943829) (lf 1053959972763549782) (lf 4093943829) (lf 4093943829)) (node (lf 135804250415303) (lf 972891876976427088) (lf 135804250415303) (lf 135804250415303)) (lf 3277089)) (node (node (lf 53330676293661) (lf 864776898415689756) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953575599) (lf 1035930176930496570) (lf 12953575599) (lf 12953575599)) (node (lf 15101321435) (lf 6493947545257412608012) (lf 15101321435) (lf 15101321435)) (lf 3277145))) (node (node (node (lf 106507) (lf 963862688294420520) (lf 106507) (lf 106507)) (node (lf 128104447402121) (lf 8265123222106065813544) (lf 128104447402121) (lf 128104447402121)) (node (lf 12101460473106039078920) (lf 119854821228616) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15772246187) (lf 1044931881713664038) (lf 15772246187) (lf 15772246187))) (node (node (lf 14027071633) (lf 105562445381696) (lf 14027071633) (lf 14027071633)) (node (lf 35737416605737) (lf 981886985562701882) (lf 35737416605737) (lf 35737416605737)) (node (lf 132505178579089) (lf 117655798054998) (lf 132505178579089) (lf 132505178579089)) (lf 1827007)) (node (node (lf 102815008792731) (lf 9329115236) (lf 102815008792731) (lf 102815008792731)) (node (lf 991297) (lf 131953610063972) (lf 991297) (lf 991297)) (node (lf 53332287348821) (lf 5903651732698609958920) (lf 53332287348821) (lf 53332287348821)) (lf 3244337)) (node (node (lf 123708011454609) (lf 963856088875843612) (lf 123708011454609) (lf 123708011454609)) (node (lf 11806208975238779502624) (lf 8043699256020504772672) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1585320401457315872) (lf 6051225691885624573972) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3375461))))) (node (node (node (node (node (lf 548869) (lf 3539301) (lf 548869) (lf 548869)) (node (lf 2886000675) (lf 8486511165991677591580) (lf 2886000675) (lf 2886000675)) (node (lf 106115624206496) (lf 8855355995265201438784) (lf 106115624206496) (lf 106115624206496)) (node (lf 123710025179297) (lf 7305631310497920057364) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1269899) (lf 1080956278874701864) (lf 1269899) (lf 1269899)) (node (lf 792726454291169416) (lf 1008898683561574440) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 58829040083011) (lf 123153356161096) (lf 58829040083011) (lf 58829040083011)) (node (lf 16175161551) (lf 1044943976341749798) (lf 16175161551) (lf 16175161551))) (node (node (lf 1812127763) (lf 116553870278667) (lf 1812127763) (lf 1812127763)) (node (lf 91882494649641645491191848) (lf 102266796179514) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 8855446076609906966672) (lf 1053959968602800214) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3227907)) (node (node (lf 120409073868947) (lf 128652189565034) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638710399019) (lf 128655075246186) (lf 34638710399019) (lf 34638710399019)) (node (lf 66526426882121) (lf 7231862342004387381256) (lf 66526426882121) (lf 66526426882121)) (lf 3506485))) (node (node (node (lf 1204363) (lf 3482023) (lf 1204363) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 774711502937882664) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1613893) (lf 981890278594658368) (lf 1613893) (lf 1613893)) (node (lf 195719848542276) (lf 1044942875756363798) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 7527046286980976582794) (lf 105565331185728) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 129204227498147) (lf 1080963977670688812) (lf 129204227498147) (lf 129204227498147)) (node (lf 44535388872717) (lf 963882477154910284) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175145169) (lf 1044942878440718398) (lf 16175145169) (lf 16175145169))) (node (node (lf 5704491029) (lf 1035940071326973963) (lf 5704491029) (lf 5704491029)) (node (lf 106114751733905) (lf 123157516910664) (lf 106114751733905) (lf 106114751733905)) (node (lf 14698569875) (lf 1080987063388242016) (lf 14698569875) (lf 14698569875)) (lf 3195149)) (node (node (lf 88521223397517) (lf 8855211860285916020764) (lf 88521223397517) (lf 88521223397517)) (node (lf 102816351084699) (lf 102261292859450) (lf 102816351084699) (lf 102816351084699)) (node (lf 12765696388194831515674) (lf 7969885227341442498568) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3162439))) (node (node (node (lf 9463472261) (lf 3391869) (lf 9463472261) (lf 9463472261)) (node (lf 100616656707747) (lf 8264979106917989695528) (lf 100616656707747) (lf 100616656707747)) (node (lf 116561924366468) (lf 954875276826345544) (lf 116561924366468) (lf 116561924366468)) (node (lf 15638257831) (lf 1044942876024799258) (lf 15638257831) (lf 15638257831))) (node (node (lf 1302667) (lf 126456052146278) (lf 1302667) (lf 1302667)) (node (lf 11068316686594672459788) (lf 954857684640268332) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 5302214727) (lf 8265105231896812109908) (lf 5302214727) (lf 5302214727)) (node (lf 2023651) (lf 1044957172494745668) (lf 2023651) (lf 2023651))) (node (node (lf 14429708439) (lf 1008923973604081750) (lf 14429708439) (lf 14429708439)) (node (lf 12282388627) (lf 981901279213862996) (lf 12282388627) (lf 12282388627)) (node (lf 52232775720983) (lf 936836691678330912) (lf 52232775720983) (lf 52232775720983)) (lf 3244315)) (node (node (lf 10805829783) (lf 8855274910680699322396) (lf 10805829783) (lf 10805829783)) (node (lf 1564735) (lf 8634058113476532584506) (lf 1564735) (lf 1564735)) (node (lf 1745101) (lf 7453151215494289850380) (lf 1745101) (lf 1745101)) (lf 3178833))) (node (node (node (lf 1368199) (lf 85771235917852) (lf 1368199) (lf 1368199)) (node (lf 26940786663433) (lf 918826689671823400) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535120453701) (lf 981902372551442504) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638249640) (lf 1044926384021225508) (lf 15638249640) (lf 15638249640))) (node (node (lf 3288604689) (lf 918839886428602432) (lf 3288604689) (lf 3288604689)) (node (lf 11879702695) (lf 963864886311043116) (lf 11879702695) (lf 11879702695)) (node (lf 53331750395977) (lf 1053958869091172436) (lf 53331750395977) (lf 53331750395977)) (lf 16577650871)) (node (node (lf 118757994446996) (lf 123154631262304) (lf 118757994446996) (lf 118757994446996)) (node (lf 105015642742935) (lf 1035947773277290586) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653068487) (lf 5682227753418909384712) (lf 135804653068487) (lf 135804653068487)) (lf 3227943)) (node (node (lf 12953329823) (lf 85768618442780) (lf 12953329823) (lf 12953329823)) (node (lf 12819325087) (lf 954868679756546112) (lf 12819325087) (lf 12819325087)) (node (lf 14967070927) (lf 7231844329804901122060) (lf 14967070927) (lf 14967070927)) (lf 3490139)))) (node (node (node (node (lf 286739) (lf 3457383) (lf 286739) (lf 286739)) (node (lf 15235063971) (lf 8855473069064303984668) (lf 15235063971) (lf 15235063971)) (node (lf 5033746499) (lf 954868680830386240) (lf 5033746499) (lf 5033746499)) (node (lf 123709622460577) (lf 7305793440084505690132) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 42334217805837) (lf 100067101990956) (lf 42334217805837) (lf 42334217805837)) (node (lf 1044931881915957384) (lf 1035920281325846568) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 99739700883462732043010058) (lf 8053882952) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974447) (lf 7969930282029413957674) (lf 1974447) (lf 1974447))) (node (node (lf 10403094675) (lf 119856096297032) (lf 10403094675) (lf 10403094675)) (node (lf 97318524526761) (lf 963875885588070464) (lf 97318524526761) (lf 97318524526761)) (node (lf 5839167571) (lf 8855446081551400173658) (lf 5839167571) (lf 5839167571)) (lf 3326211)) (node (node (lf 8043618171440365453450) (lf 7084306414808068325404) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 34638576115755) (lf 7822284280641524072506) (lf 34638576115755) (lf 34638576115755)) (node (lf 66526963769417) (lf 7231916385199915925512) (lf 66526963769417) (lf 66526963769417)) (lf 3391803))) (node (node (node (lf 1597587) (lf 3473779) (lf 1597587) (lf 1597587)) (node (lf 94569275629730) (lf 918834390816620584) (lf 94569275629730) (lf 94569275629730)) (node (lf 46734412161093) (lf 1008911876358930496) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 6272613645666841002010) (lf 1892455) (lf 1892455))) (node (node (lf 253963) (lf 112162400985164) (lf 253963) (lf 253963)) (node (lf 8633859947400709554314) (lf 7527109346167288709164) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1495239061920055308) (lf 981896877006602316) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 132506722107568) (lf 7969885260326791331908) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 14295474325) (lf 963886877818667092) (lf 14295474325) (lf 14295474325)) (node (lf 7084346957107568115856) (lf 131953610063944) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 46734814781461) (lf 1080987063925211232) (lf 46734814781461) (lf 46734814781461)) (lf 3244303)) (node (node (lf 1302559) (lf 100066027700252) (lf 1302559) (lf 1302559)) (node (lf 102816283967642) (lf 102262635036730) (lf 102816283967642) (lf 102816283967642)) (node (lf 122610245066955) (lf 1044949471886704648) (lf 122610245066955) (lf 122610245066955)) (lf 3293511))) (node (node (node (lf 11074117765) (lf 3506557) (lf 11074117765) (lf 11074117765)) (node (lf 127005875314855) (lf 864783492264230952) (lf 127005875314855) (lf 127005875314855)) (node (lf 98531217785703672605851654) (lf 112156897542216) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504007367) (lf 1044946174559731738) (lf 15504007367) (lf 15504007367))) (node (node (lf 1695879) (lf 131953610285168) (lf 1695879) (lf 1695879)) (node (lf 96768634470564) (lf 1035922479140896812) (lf 96768634470564) (lf 96768634470564)) (node (lf 14027448519) (lf 981901273710936148) (lf 14027448519) (lf 14027448519)) (node (lf 1859763) (lf 1044949476047454278) (lf 1859763) (lf 1859763))) (node (node (lf 7896026205551422750854) (lf 117656804851798) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 499763) (lf 1053958873251922004) (lf 499763) (lf 499763)) (node (lf 52232641372183) (lf 936845487771353136) (lf 52232641372183) (lf 52232641372183)) (lf 3375389)) (node (node (lf 12819095707) (lf 7896071240443822080028) (lf 12819095707) (lf 12819095707)) (node (lf 1432179870104141854) (lf 8486511182484352008250) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 1826911) (lf 1044916486805815308) (lf 1826911) (lf 1826911)) (lf 3375445))) (node (node (node (lf 9740205138888510980100) (lf 774711504212951080) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 2751766537) (lf 8265096200508301541416) (lf 2751766537) (lf 2751766537)) (node (lf 44535120453641) (lf 1053959967663112264) (lf 44535120453641) (lf 44535120453641)) (node (lf 58830516477995) (lf 7674728330355460833316) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 10805715085) (lf 981890280943468608) (lf 10805715085) (lf 10805715085)) (node (lf 12819226795) (lf 1008900882584829996) (lf 12819226795) (lf 12819226795)) (node (lf 62128917192721) (lf 8855419057754612645974) (lf 62128917192721) (lf 62128917192721)) (lf 1007707)) (node (node (lf 1269787) (lf 123154631426144) (lf 1269787) (lf 1269787)) (node (lf 855784546461073558) (lf 123157516943456) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9076798002144061571270) (lf 7674476113383164837896) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3162411)) (node (node (lf 12953329821) (lf 85769960620060) (lf 12953329821) (lf 12953329821)) (node (lf 1581121) (lf 105559827742784) (lf 1581121) (lf 1581121)) (node (lf 8265145767599913156766) (lf 1044925282898968588) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3318163)))) (node (node (node (node (lf 1106053) (lf 3457387) (lf 1106053) (lf 1106053)) (node (lf 12013887651) (lf 1080949680529866780) (lf 12013887651) (lf 12013887651)) (node (lf 14161584323) (lf 8043744292016778559552) (lf 14161584323) (lf 14161584323)) (node (lf 7181475939) (lf 1044942875622146068) (lf 7181475939) (lf 7181475939))) (node (node (lf 95117487743109) (lf 94567328710700) (lf 95117487743109) (lf 95117487743109)) (node (lf 58827831877675) (lf 864791195556511788) (lf 58827831877675) (lf 58827831877675)) (node (lf 8043708269824413548682) (lf 128650914381896) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1892559) (lf 7674728336952530599984) (lf 1892559) (lf 1892559))) (node (node (lf 12013723795) (lf 9328951368) (lf 12013723795) (lf 12013723795)) (node (lf 132503030849705) (lf 1035933479626129472) (lf 132503030849705) (lf 132503030849705)) (node (lf 6107586627) (lf 8634112174264247173210) (lf 6107586627) (lf 6107586627)) (lf 3383707)) (node (node (lf 18143888236557) (lf 819749700650762268) (lf 18143888236557) (lf 18143888236557)) (node (lf 94905178124558541550665770) (lf 8633941019886220738618) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101272277) (lf 7969849198544423469064) (lf 15101272277) (lf 15101272277)) (lf 3162431))) (node (node (node (lf 872488965) (lf 3408249) (lf 872488965) (lf 872488965)) (node (lf 94569275629700) (lf 100066833236008) (lf 94569275629700) (lf 94569275629700)) (node (lf 55531042086981) (lf 1035933474257403968) (lf 55531042086981) (lf 55531042086981)) (node (lf 1612353544697692198) (lf 7969714100451206758426) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 647199) (lf 117659959124054) (lf 647199) (lf 647199)) (node (lf 26941055131685) (lf 837764096744439852) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758980237) (lf 1035940071327170636) (lf 13758980237) (lf 13758980237)) (node (lf 974899) (lf 7969903274725300846660) (lf 974899) (lf 974899))) (node (node (lf 1252017190627065862) (lf 1035944471588290644) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 8855301943827497287824) (lf 981896881167351884) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 12544182333624451366932) (lf 131949449314404) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3522835)) (node (node (lf 6375612447) (lf 1008906382558887964) (lf 6375612447) (lf 6375612447)) (node (lf 4094124077) (lf 918836586618650682) (lf 4094124077) (lf 4094124077)) (node (lf 999919527894007962) (lf 5903624713299868942348) (lf 999919527894007962) (lf 999919527894007962)) (lf 3490121))) (node (node (node (lf 13221798021) (lf 9060286475) (lf 13221798021) (lf 13221798021)) (node (lf 8486285992611741450374) (lf 8265006128515753967656) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127007486173379) (lf 963886874261880904) (lf 127007486173379) (lf 127007486173379)) (node (lf 16577781927) (lf 7674728328156437577760) (lf 16577781927) (lf 16577781927))) (node (node (lf 7600842271574581133446) (lf 102263910105146) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1433647) (lf 8265060173910305767468) (lf 1433647) (lf 1433647)) (node (lf 14966972619) (lf 981901275053113428) (lf 14966972619) (lf 14966972619)) (node (lf 8121147495) (lf 1044953874765119568) (lf 8121147495) (lf 8121147495))) (node (node (lf 14563942551) (lf 119856096378970) (lf 14563942551) (lf 14563942551)) (node (lf 499749) (lf 1008923976489762902) (lf 499749) (lf 499749)) (node (lf 119311441748119) (lf 127556503167044) (lf 119311441748119) (lf 119311441748119)) (lf 3522845)) (node (node (lf 14966841503) (lf 8486367050803601473564) (lf 14966841503) (lf 14966841503)) (node (lf 106115691372719) (lf 1080966172667314234) (lf 106115691372719) (lf 106115691372719)) (node (lf 12913153249393488019486) (lf 7674521151578461880332) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3490133))) (node (node (node (lf 11342585993) (lf 864783496760524840) (lf 11342585993) (lf 11342585993)) (node (lf 128104447402149) (lf 963862685945610280) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933166948361) (lf 1035947767908483144) (lf 48933166948361) (lf 48933166948361)) (node (lf 13355992207350703931434) (lf 1044953871812329508) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 11879456905) (lf 1035933474257109003) (lf 11879456905) (lf 11879456905)) (node (lf 1564847) (lf 1080958476622889004) (lf 1564847) (lf 1564847)) (node (lf 123709085573325) (lf 1035945568885309526) (lf 123709085573325) (lf 123709085573325)) (lf 2023647)) (node (node (lf 50031738740763) (lf 128652189450340) (lf 50031738740763) (lf 50031738740763)) (node (lf 1107989974220062870) (lf 123157517107296) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9076798002144061472918) (lf 7231790284410349322248) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3522861)) (node (node (lf 12953329809) (lf 8265096193911231774748) (lf 12953329809) (lf 12953329809)) (node (lf 4362575921) (lf 105561169920064) (lf 4362575921) (lf 4362575921)) (node (lf 53332689952801) (lf 1044942875085275148) (lf 53332689952801) (lf 53332689952801)) (lf 3440993)))) (node (node (node (node (lf 1597573) (lf 3375473) (lf 1597573) (lf 1597573)) (node (lf 6778298403) (lf 7527046293573482151976) (lf 6778298403) (lf 6778298403)) (node (lf 15235342531) (lf 8634040102376557953088) (lf 15235342531) (lf 15235342531)) (node (lf 15504007331) (lf 1044949472692011028) (lf 15504007331) (lf 15504007331))) (node (node (lf 112711552835717) (lf 1008900883859898412) (lf 112711552835717) (lf 112711552835717)) (node (lf 90068884478223274941366282) (lf 981884785868357676) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1679437) (lf 8855392030659290234956) (lf 1679437) (lf 1679437)) (node (lf 24696987728) (lf 1044943977012838448) (lf 24696987728) (lf 24696987728))) (node (node (lf 7748434236364146507923) (lf 131950724382792) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030833321) (lf 112162400469064) (lf 132503030833321) (lf 132503030833321)) (node (lf 14295916691) (lf 1053962167626055770) (lf 14295916691) (lf 14295916691)) (lf 3260681)) (node (node (lf 10478020867438799962132) (lf 7527046286976412385308) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 94905178124557991190806554) (lf 954865381221662778) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 50033349713947) (lf 7969876220142187741192) (lf 50033349713947) (lf 50033349713947)) (lf 3350935))) (node (node (node (lf 2483134469) (lf 3506553) (lf 2483134469) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 7084387486198430908456) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 116561924366530) (lf 8634112159970596012096) (lf 116561924366530) (lf 116561924366530)) (node (lf 128108608643271) (lf 7969759136447480545306) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1187975) (lf 123157517262944) (lf 1187975) (lf 1187975)) (node (lf 33538393350181) (lf 8043645201829859950636) (lf 33538393350181) (lf 33538393350181)) (node (lf 1695823) (lf 1035940072535146572) (lf 1695823) (lf 1695823)) (node (lf 811091) (lf 8191291225207982391364) (lf 811091) (lf 811091))) (node (node (lf 10256777031044682629126) (lf 116556286296075) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3959840803) (lf 1053954475205410892) (lf 3959840803) (lf 3959840803)) (node (lf 14295802005) (lf 666609718919331852) (lf 14295802005) (lf 14295802005)) (lf 3277079)) (node (node (lf 4228112407) (lf 100066028093468) (lf 4228112407) (lf 4228112407)) (node (lf 4362575901) (lf 963872581550260282) (lf 4362575901) (lf 4362575901)) (node (lf 1794205) (lf 6493920523659648335884) (lf 1794205) (lf 1794205)) (lf 3375437))) (node (node (node (lf 319495) (lf 100066028249116) (lf 319495) (lf 319495)) (node (lf 26940786663461) (lf 918826688061177896) (lf 26940786663461) (lf 26940786663461)) (node (lf 1035941177349128326) (lf 1035944469373550664) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 132506789404841) (lf 7969930276531855818784) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 3288473613) (lf 102263642062906) (lf 3288473613) (lf 3288473613)) (node (lf 3154468903) (lf 8265096202707324796972) (lf 3154468903) (lf 3154468903)) (node (lf 1827023) (lf 1035944469373681748) (lf 1827023) (lf 1827023)) (lf 2023639)) (node (node (lf 14563844233) (lf 1080983764853276683) (lf 14563844233) (lf 14563844233)) (node (lf 1387141673934684180) (lf 1080981570527821910) (lf 1387141673934684180) (lf 1387141673934684180)) (node (lf 119311441649815) (lf 127557308473424) (lf 119311441649815) (lf 119311441649815)) (lf 3293473)) (node (node (lf 10625612834976808796176) (lf 954848888547246108) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12953575583) (lf 8855491099955487916090) (lf 12953575583) (lf 12953575583)) (node (lf 15101321431) (lf 7231817308207136849932) (lf 15101321431) (lf 15101321431)) (lf 3359067))) (node (node (node (lf 221195) (lf 981877086803935272) (lf 221195) (lf 221195)) (node (lf 97318121808009) (lf 981877084455125032) (lf 97318121808009) (lf 97318121808009)) (node (lf 1663051) (lf 123152013983816) (lf 1663051) (lf 1663051)) (node (lf 129207851638955) (lf 7674728331454972461094) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14027202705) (lf 112155286896647) (lf 14027202705) (lf 14027202705)) (node (lf 62125695672361) (lf 1008908583326974010) (lf 62125695672361) (lf 62125695672361)) (node (lf 132506252353681) (lf 8634112172065223917654) (lf 132506252353681) (lf 132506252353681)) (lf 16510599358)) (node (node (lf 102814874558611) (lf 1053968763756265483) (lf 102814874558611) (lf 102814874558611)) (node (lf 991273) (lf 12214796388) (lf 991273) (lf 991273)) (node (lf 48934106603593) (lf 7231844327605877866504) (lf 48934106603593) (lf 48934106603593)) (lf 3260721)) (node (node (lf 8265006124671624773776) (lf 963856090218020892) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115691323553) (lf 8265060184905422045248) (lf 106115691323553) (lf 106115691323553)) (node (lf 1585320401457250336) (lf 7231817312605183361044) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3391845))))))
set_option maxRecDepth 524288 in
private def p31690 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20cc3cc47bd8f3e1ef209bc105026d3c3e017801b088901e6031807895d301247874abf95d20df455f501b838e035a80cc4df1ff5405e10482308ee31ab407b827905ce101419b47318ee20a82158c0890561167e2cf8ef481771cc405d501581fe404e26780d6a023143c77a500f81fe403626880d6a0170a1403c50098f4e1c623d4c7450f513cbe02d8f2e9f8f3f1c0f0407380b601ca803c05b04d201b4002823c9f373e6c05d500585be3dda801c5f703c1400607f8ffe8f77210c3dd4fff81120b9406b449b8116126a395c26900b602ec39588410e3201c400282369ffb0c9406b47ab80b63ff2397c0bb0e561cbc42088330e321eac7fec06f000e113224ec08b09393fee03382e701ad3fe60fd84069fef06ec03f8ff5820e04fa797c267061a3cbc7bb4ff18982016c2078ff09fe7016c7f8c46f089d3fbe05d872f0e3a01c239ac73501753fb602d81389fd705141b94f098bee3c227f4c71d0f953f9e15b83049fcb0e5477a4fe38e5602ea7f0c54d1093152c77a4237846e08fa415c84910561b127efc6ad066d3f7602d8263007201b27edc39307913f6638e877c9ee33dc40394fd781c2099c16d876a9f0717dc27a476b80b63eac3f7876b047a003c0028f829f57016c39087411f553e6e7cd82428f3720743cd4fd58d5a0cca7c2c0bb1f0a07827c5c01501763e2c38247738fde1dca3d8c79f0f613f4e3548336845b082c116472d8e5a02ea784c0bb09ea3c243954fd19f42077a394c71d0e513f3e0838136853b0e4c14e4fcd8a2617442d14f6f80ce3dba7e5c08105391e3e424878e9f93016c07081b303be04dc7e3cfa30eb53f160938c129f87076c2024fc185ce095238ac7150fad3dbe1738f6e9e5b142c2fe47e190921f8241cc83b10711cce39980ba8fa321243e8476f8ede3cb41824fbf84960dc23c6c3990e2f1c5c3c64fbd89a6035a3b8c0bb1f161dc27ddc8410edd3ee641987669f431d6c38ec8330e3904fe02e80bb1f4204fa7dbc8530f191c9e42187269ee73dcc1844ef58d8a1bd477a88289f6b18a47bec6c51efa1ff27d7cf1f0c51212e42586f49f3f210c3b84f9b9f3e1d9a0fac1f508111d8e02f8fae8e1b10c479047038ec61dac381870d0e321ebc7cd4fb38e5e02ea7cdcf9b00e13ec641987aa9f5f081c11f4fad881e153c2294f9d80ba3e7239ec05d01c609c4384c0bb0e561cbc38187090e321cf47d5c06d000604da786c0491e193ea604883050ef71c9c421877a9f4f022c26680d69f4b3e8405d4f9d9f3a02ea7d1c8330e793e8639e8f9f90661cba7cec7310c9204da3c0c70d0f013e6e003844e8e73210439c4f9980ba00e40708f9780da3dc605d8f710e311d2640e87489f2b07bc2044f7f9efe1d8a7c9c1b9026d3e461fd83049f1f21043b1474590861d123d3c8410f4d3e3605d87451f17210c3964f8980be09941fd823d03be1d8c42087589f0f077c05d8f859ee21d620c6c08703191cfe39f881d0ed13e0e09b806d1f031ce47bfc8410e313df642988289ef7017409b4f798e1a1daa409c849102508de3b580bb0e1a1cca117c22f003a08da0c8c08703213dde103823c832304540c84f75860a3dce05d87791ee321043954f6f841209527b6c06705e6082412b48258d421c4e38988249dff012c77f4f6b810e06427b4c1fb08113d9e3738149068a0dca7b2c58f09da3cea7b1c213042a1b4a38ac715107d3d860a483749ebf1b5c3754f5d82ea067a7adc6eb0e2220da3c1c8490f053d3607e81fe8e2f1c5c422c8450de9211e7ab85fa8aa31b6c22585508bff1bd42ff8f4d108d3d662fe8f578fea1c4638888470de93d5610680329ea71f4c29a4f518bf63d3e3e88f4d90921fd2416c82d0d891d463a887d390761f4a7a5c0fd08111f7e42987de9e9303ec1974f478aa21f3c3edc8530fb53d161d583ad06920aba7a1cf410da51e1641d878486330cb418c80d69e8300b401786249e7f086417882ae9e7b0bbc15647a585da0aba21ec5110a3210f400a87a510821c0279dc6eb0bf6142e41c883b0fed140628080c50a153ce62bf8f378a1e14ca79acdf305823a62799c3ab075e022410582ef055d3cc61ea83aa8aef106c2bb4f2f8ec63cb642087789e57030406285ef0dbe15d2794c4db03aa15a42f7479790821e5a793c46d1b513c963d68649903a1cfa31fc45f0c7e19243694f238196033c0194f218c5a3c7e37a88011076212a106c20d041e1b4a78ec06909aa117278dc6af05d63c6626f80d69e2f1b1c36685729e2b072c2f747e990821fa2789c0bf019a07fa788c0d103fd3c3e03180f704fe01e2786c063050601e2785c0fb06693c2642087c69e0f1b7433045778116135424b45718aee1b242b84f05899e3c0e034841308bd3c0626785089dff018c07c80789dfb133c22e4efb8dde122477cc5a11def1bd43ef8ef590a62112158c2f105613bce10882ac8ceb1bbc24486749de320dc3ffc8490ffd0b0e1618eef8dea1dd4413884c9ddb1b44364824f06e93bae37784890b4d3ba632c8ee6938f04740c5451f8a3e0ecc1df89c68a3f276c1dc8b988a3b147428f80329dcf0844176825a88f7160c273847a9dcb3b942c2858717d93b965f4858f18312d5e7718b230b1e2d5a771c5850b0e2c9a770cc23186a160c5fb4edf86020b0a76ec4e909da32d223dc44b08f5) (ReplayFast.packedGroup 6 0x3edc1ce471785520ea21cdc07f010601f41cd88690b9216fc2e5893912b2249c84687e50f861c5a1cdc39b11ee0efc84a87530eae1f0c46e89590dde1bd246ec08300fa16f449387178956139c48d439b918a01fc041839b11ba0f5437f85cf0d0a260438b88690786429c4ac85bd0b5616a44938d451f124282853c07f01061bbc77b85a48e2f01fc04185c90b7e172c49c8959124e423485087c30fc90e6e03f808307360ee443485c90b7e172c49c8959124e42343f287c321421a144c0439b8de2231403f808301021c5c1cd83c70dfe20a442285cf0d0a1f0c3ef85a51302256485085bd124d429619e839ca147082c157508f92fe25ce8478972a143020c03e9096a13f23741ea88f6a13b0894162508f81060204847509b9072205284cc31b0805425e27584aaa12b01fc03e83bf03ba0682849c5d11f9a1f863f087f51f873f0c2fe5091886e25ca462c6e11189423e30b8676a11b14442d3508b80be1ebc7d88f791f66002c11f5089810a03bc06b50878c6e202439b508580a2028a1e8c39307a1420e2e1849aa09b03f48264df181ca036c0718df0a103113c83fd00900e11c9602e854f10863c9409c403d807a017406e907f026e1ce4392507f833a024283ec2dd07ea0f2283dc2dd07ea1ccc3ce83c8a0f300ec235844f20ef40240374047808e028a83ac2eb0d56134c34d50738b62271a7eac2811fa9418607b804b20c141c60df8f7aa0df053c2ad816ca0db1c64038506b8a8e04e232ac5430bad193e32786550da5189631286d2a0d3107c20e86d2a0cf1ec4226473181020b841c98730a0cb09a48025063899e117a830c28500f1417e19a832f0d520a3282ec2031fba3dfc11e505b89ba117a7efc0ff1fbd416636f85df0dfd415e00c8078a0ab0b7c103808100be3ecc7dc823ca0a71e741e7505185d6035a80dc0652035413e209864508bd413630481fe841f1a0410782329e33075c78c504b8d0e035a814c1d300ca40a2750c6fd1d4141260248078a08f106422250458e2e0e5a821c41308b93c6617b8f18a07f136c81f50418e7e090a7f4cfe909e140fe2b484629d6b3ad47818ec8a07b136c22e470b8c921c2a81dc413088140e60188442a06b1ee439a87190f6240d281bc47900e540d60388007089940ce2a781388edf081c04083fb0edd408e1068234a02b1c74038500b89ba3c0a803c7a10de93fde78f862a9fe7401439f8f929fdb0e141f783ec9fc71c740394fd78826110a7d6c41308893ea604082b7040a1dba20cc419082e1b4a7cdc06d1f023e4a797c2db1e5d3b8616d825f01be00fc1608ee09f333de4390806c9f131f144174f83885e14ca1bbc26504790dbe1b786cb06ed3cbe0738f888edf0b643b74f27803e408a770c07d1f5108de02f82368a2f017c7cd443d8a2e10f231fc0690c7d3b7e070900690a70b6c797470380c21c0a428c1b31f310a76040829c909f13147c1484d85c63fda421c4c91f5921067728ee0826f06cc09b483b80d2402a419c069202920c60d98fec905b06cc7eb482789863fca40ec4791e4d01c602d807080db016c036406f80b601ba33bc6ed0ced19ce37686728ce31bb433845a58dde16922d0c6ef0b4108f602f823c812701f4049409580fa025214fc081053d05ee03f817a889f0184227409180fa0242248c08309211136030844c88a70184229445180c21142120c05f0481091602f8244847f017c11f424380be090a09cc05d027104ee02e813a827b017409e448f8106123a40bc4eb09510a8604082a08927020c24943978de20e5a2d3c6ef0b4d168e37785a2873f1bc41cf439d8de20e721cdc6f107350e66378839890230ef476f480d907620b2400c83b10191fee41d88008e0f20cc38347b990823f8a380c8410e011e8e42087b882171e8c08547a18f461e823cac7a30f291e263d187888eef1e8c3bb47578f461d5a3fcc7fb0ff11f9e3fd87e68faf1fec3eb47c58ff61f123dbc7fb0f6d1d563fd8754901f209c40b4809904e203a3e1c8270f851ed641387b49007209c401470f90a61c3a3f8c85310211fbe42988088f3f1e7c3f847cd8f3e1f323b0c7ef0ec11fb640e87ec8fbb20743ee478b903a1e2a3aec81d0eb91c1642187048deb214437a482f909e1bd2414c84d0de91b1641886c48e6f20bc362470f90521b12085c7370215005638780148e171c2c00a47078e0e0052382c70500291c0638080149fa3038402d8fd0a0630e4c0dd82e1079140be177868507aa0aca802c05f20093e4e083805d1f253f060338fc09f9b1bbc7e64f3f81123cfa3d2c0890f493cf60448f3c9dfb01a477e4f0181f23c0224bc08b092d029604280a49dd3019c774425580ce095224cc08b0931096e033825a84af019c12b425980ce0962159c08905650ab604482ac855f02241574ef381123bca22fc06908bd053e032814e8147021405140a7810a029a4e3c087138d062e043818a8313021c0c4418f810e063a230c06908c1118e034846288bb01a422e4f1d88363c72816c0f91e193b9e0338ee6a0570bdc1f6502985ee3ef2813c2f701ad1dbe3b7829e9fa33f440364775904e1dd2812c2dd01ce0fd41824fcf8376017c7e75023806208d2810c60f0a1111960348464a03f3e8c3cc4fdb81fa14123cec7ef0f393dde171805f03763f6c3b38f76a03b06e43b547678ece)) (q (ReplayFast.packedGroup 6 0x72485f50118b123e2621990948a5f1afc297862a9d1312a473dc7c5100938f641487c3095d1efe30b87bf0ce1378e7c488169bb718643384dd781420b423a8c1a50ea214e2467c403118f0be435048b780f6441c331807b220e233c03d91070116021404488d3116e231c340888305a20b4c30982f9043a1a844118628918f032c064869a916f231c88588a5116e375c46048238ff6208a6ebc3b50de2098445dcf1f215d22de064802904aa2294378808b0112021c73d8e3d1d120e541c688c10c2a167c45d85bb220622cc80888b69ba71fec314407b80f622926e8cf5f1de242ba45fc69104b5223e274869e90ab185477a470b8e16375c2508dd28e17128c2528e24890b13b471b42958d4e14220d0c4eb108d04de21790ec80f701ec46941239dee3f3203dc20f111e378c87a885f117e446403d85b9117501ee4598855076e1bc4042807b0112021c0ba86f5108a1d5c3ef908d0b8622bc04784851bb637440d181a1052a0494091870b026d446e3608672a2330edc37886f50f120cf42cb81fb02ce0484460822506bd445e36f8572a22b0ca47b4511183f6101287fc4370c4d43d62e288bea1e71f5c2994de3911e378c2f883b70de20214043885f0b9243d4459882f0fae07bc0d685bf024243ca6f1c88f076e1bc488888b3108a16ec3ef88bb02ea3f3445b90ff010a021c2c98de3011e171c45751138c2a18d2888c88f0b1644443eb91130d6a14cc46084331159444e2c583b70de23d6a888c3b70de220ba887ce03032e36e2886c6f50eae068a885c6d7118d3776110822511050aee0428089010e05d404782bb1bba0adc6ed51058912168287dc5110a6943ce29a85111175393635a85349c77122433b4e398f121f6215dc0850112021c6ec8e39057638ea721c5cf0dfd18f631e86d29c7f138471bc8290e261a7a4c2c0850032022401482d105a60c6c11948a9852e0e743398893901e1e4a107c8d321f6229401380c7029e441442f820f130a224c0ba91031175224e0638027029e217c1e380c9017a021404480870dbe416437f855b1c9a0cd40ff88a90b8e43d47218e3f1bc638dc15d83f5112522a645f83b90de222bc467888f11520c048794e4d87720f1c378840305f238d44674e4b9052390640186269c6b20944144985841e229487d910510be0f1c4c28403018e009c0a78089010e440c34286a9111e232c45d829702ea39024c2c20f114a031c013814f21f6441442f83c7017a440c82c8685117607fc45f8175130938be4078672930b0224043888f1152232c0ee82971c5d083e042808905a2083c88380c7004e053c45290fb220a217c1e380bd0dbe440c82c86ff0d0a22ec0ff855b0d561aa40ba88cb117e26140438489115e171c87a8e52930b022c0438e4d1c6a17e4725420f914a43ec42f83b90de220a44018713041e022404282d3043a0b4417c86a112f22614884c6170c51083e87b8089010a0b4c168808b00320c6c107486990d219ca882d0fb220a217a883c08501120c8c16842198de20edc10c5105914a009c063833d029e440c1dc86f10dea1e541cc81751175440e0458087220314842f285b6a1ff163c456478d82ea1e3287ec8370dd543ee46990fb11a6031c2e488a50de20324042808707da07bc2e281ad024216fc45988bf117614441da858b1ea543ee87b90f983de101287bc37d115143d645f858b116543ce27590a0a1e31c5429a50ef85f21a8a7a9cf53109543b684f8532a1d71bac41b90e98ffe1c4435c8628a1cf0bb41088256a1cb3e047bd504585ce0824139825684330a5c8224217842e086436950e381020b6439950e1841209dc12b50df81fe141a380c05f04061c0286ec4990b7a127286dc08309921ee286cc5f30bad396e86c85f30bf2396a86ccec30bee3962052c0f10596029286bc0fb21ab072406b50d381f6072c06b50d189ba118a867c1c905d20ffc1f650cd8c2e18aa865c4a30942370a864c713107941de83b844ca18f03f40778dc8a0ff130c237907f08a143162378450a187196412d4093807e024a860c2e907d91ca63948090a17f022417780d6a17b04140838db4a177015c019477b8c3a1b9436947678ece0f3a160c09b05a10a7e16c8205056e0a7a049c4a30582024c3bd8308a173035406290b784ae007403c50b5839a04540a750b38ab242a626d84629f4b1354854433983663e9409e43318672030c19850b187a60d0c1d450af8c2a18a2856c50f0afa14d2855c7ef0ff93ed630a8fb4a153106c22f47bf8c4e1fec40a44478f7e12b221fc43f003e111a853c4ed214320a438986a4a13f1f5c41750958fa21ffc848c6270d7e14ca847c1491ffb1b9c2bc4d458dce0dca4c0c51b0a8125fe414880f0ced25ce373814906e525a615483ae8f7f1fc43df49598dce05242c985728fc742342888f530fc524e61948408924f1d5c37a48698fe221121cdc8690fca1f0c1cd8969010601f42e185c1124e24e484884ac86270c4c7fe491b8d1e035a47bc2f70d3521a61cd886912d1237609381a290d301fc04185b90b8221a2462c323081121a64ac908d12710e7e1ce8fb70e9d0e6e47b88c500fe020c040839b103620643ca87c50fce23744ac85a50b4e42342e786c312721bfc2e483c710d20e7c1df909e87370e6c84748f7873625fc37688450fe225ca3a9c845067a) (ReplayFast.packedGroup 6 0xdf460f5183a306304a8c9c37d1a6d464650b812719d120364068814a31f015c16a518ba316274e1e183bb13a54636696837d1865462e70e91899a52461e1be8c2e8673017419c497f8dda25fa8c2c1dd1ead460e1be8ce6a137426c7af4a719c3a29c41bf8ce0a3031ac43884dd39ba620528bfc5890b16323a4c7c9dd06fe263a52dc37f14b545f62c4858b192d45ee1e183bb13b127361e183bb139945e627686a4833f07740cf517785e20aca8bac323080545ce10882ed056545c637f86dd184144de2c4858b0afa31c272dc12711611d4e1da87529c3b1bb430b897e8ea71bc43a949c1876a0f0c1dd89c09c170df4506439f867a0e7c0d14e098786049c88645318af638242f985f91cb614c47054e099c123afc2fa8e569c1314c470e85f51c1141be0ea906e8e6306ec398501d84d240723d5c0e50f554366134876a91530edc454507f898a43627c8c0e520fd3d760738f908e4b070439243d185c20f42429c0e310a5360e2708d829c670ee47ae4de99bd238ca28fc1bd0a3d41ae0e0906aa1af0ba486b4fd581fe3f5214ec2e10539213e074884e90870184421422d80ae08b2861c4c1226d41f60e8907ca09b0bd4861483b83964132366c0f71075190632086cca0e707448394f3f8cf63cfa779c2ed1de545be02b8442a2db137c8b5c2f101ad45a617882aea2cf13ac2fd516587aa0eb28b1c3bb1051458637883b51051457e36583a8a2bb0f0484e515b8d963cc21b8c34306e145661118628a2af0be4204515585ce09628a9c02d003608ca397c72f0002003483b51518d9e19727cccf990485453e7c0806e9edf1b441ba427384e63dba8a6c2b72049308626c82f10cfa1a6a381cc210e05452e101826104790a661038298a2931b7c29085e50add451e0298132a28b10dc86651438dce1b942304d8388de360a799c0f7066d35ce1d782c91e6520766b98daf103a36c26f0cc5d024e279a6b9cde11ae537de6fb8da301b700dc06d51418c5a208c350513f817202dc11e913d8e7e04f2076c20305c608f2023c0ed008d08b614082c9045944ee30f8032a273104c77e5137881a128424747a58c8a416a394c2110f49036e06d872900d916d608e85b51ed544d636f856ea26703840365131811601941b683651ec61b4c2118032a25f44bc6068581186944be2be8585182944b6104825aa2570aa416746cd8d8e1b3413d8f6322530b9c12b50e3803e1172864c5110a6542063e887f50c01097e101825e9eaf3d5c300507d8b66062a83ccfcb0ee6438a82ecf2508a5216643d812710b140560e090329b073acc23a8ece9b031b9c1bc4d7f9afe360c2338d809feb432434f4f878042005c2cb81328e2b1c543754f238e861e7c2eb4e5581c6099c16d87b9027e1c64001806c9c673acc23b8ed09bd311ac2388ec49bc311c42378ed69afb081c11b476385be1d8a6bcc26320b935de6d484691b45097e12f8a009adf36ac2528d6e92c306044b047db8dc21f6a6bace5508de395a6b9cecf08f23b426b4c7ad1f6219247d980090271359e36686c70ae9347643581dd11f53466171876a9a0b00342294d019a0238cc0cd8de89a0306740ca8de099df1ce47bd4cd585c60ce265ec1b91fe92dae36f8b6a995332a46ba8d65032e35ca654cca91ad2066c6be4ca9833a06546b34c9f844a18b2610c013000a42025efc6150c4d2f260348bc917b711bc23a8e0e979301a40318bc19af2119c6bb4bb583b63d625c2c025002e11125c0c40b20f12dae03480650a3615d25afc2450e7e04e2582c0cf017e16f428147f387aa101a3edc06700ca0f8c1a183788aa3143c2a885fb0fb61fca509c06700ca0f6c1b747ab8e3e1eb423787aa941f06d483e4a0185b608da381c703047d27c6159896186860eaa4afc40b08d211324aed0150f95256e00f8025005600c428e854092973c8c22f44b5896a24a620a84968f1b06d41f98f868d6f3d8c12a451f8b3a05ea083c1b9020e04e2243c5230873108c369429985be09120b9c1bf0271049636b894b20b2177c09281730b8617142dc829907c62d7c4de8b1b16822dac1df912885332f6c5da8bc90a3e1a448948bde82e744641ea8b04824b0ed409241718b1a3e0a092c6d7024a05c42e28a0e82e3252c82c86d7024a16e468c83c7170104964a59059024a16e41e386b70d621a4468e85c50f1a284a092c5b9024a2dac89485c3168104962dc894b20b20bdc1e386d70d6e1ad435886b307d617042e185c5140224a44f8895d0d2e2e144ad896112be32b406b80d90dea211441787950fe21f5c1cb83990ce20a6c14c817102e6121c2418fb30e0e10e40928538970b170c2e289f117031adc358878c92bb34648948cbc925324a4894895c940333548948c9e93e3280489489f096bf2e043488b84929b136433c84230931252e36c894b0b7233ba4a5c6d70db234045af894b184232a41f18bc107661a44682894d22531ac43598489224f20a4407867099531b6435a86d50dae252c6108d0116be1bfc2e78691224e2f041a18d0507520eac149816f0b8632a477586750fcb203c3f251279a0a0ecc77d894d8b8632a24a5cb5f1a020f6c88c85e30d3217844a6894b01ae07f4202512580ce095c01480d6a24720dc3ff8626a243146c37386d2a23f10cc88ec6170c4d446637083db0dfd442e2188626a1eb))) (q (q (ReplayFast.packedGroup 6 0x491a92ac34307c61b849344d41811e3502918c3d3080912de25b9230804b009492a52718dde3d6a012c5bb00491af635e835ea4df16142c78c6ea4bb08941118a22a4ab497492a526d8f0a1b06360835ea4d70f044d45269895a0ea2933c3bb07822b12932c729075126961e183c11349498e1bf8a36a4c3139c2fd525f9de21baa890c343224149762e38024a4b71b3c1d452518b0e33ca91fc24f244547665a5921f153906961a183b0804b48048ec8b87004a47649009198804b069491f802524a14966879911ca4af10cc88f90f3a1e6201292ac68d093533c62878cf0a4a708941118a1ca3b306949298025247e480423f85cb23b2477c4cdc3bb07860f044cd523f87aa457c26c868f247e1272929c1a524a3136424d524f878220ba926d1bd1a29492e21b90eca49316242198532a48f14448765245886e4252907c24f241d487e1e0921e86a70d4c77a524388662fda920cc2d06f62a0291fc031055d46ae21b91aaa47b062c91dc02d055d48e62c58b6ea46f0df452c52358a9e3732919c37d152d48c61ea915ea45f049c70e90cca41b4834402522d803a3f02915c8090c6906962de81a4a4530f4c913c3290805488e1a1921b8dca0dd28f9c521224f1b9c0a4857296f710cc29d4aa585e20ea218bc32b062e035a256c72906e106962df91f3034a27349008b4f08fe477c376868b08fe449c66f41a5834a16fc90084ad137611fc90091f30b7e2a9434583bb16f6486c4d84b7b8dda449c5054aa593aa266c4e583c1243512b690081a5095a049c1e1847f16f62cfc552808f244512b60d2920108fe1bb41e1882f0f8a477c59d8aa3011e12b42178b28a24f1864893522586fa2752911c225086e480c256835f0f861af44144439884210e2910c5810b1633ca90fc22523c148761be8ac0a43710dc90cc6170dda392a90bc3bb07822af290ac7fb228948461a183d30755483e3728370a417013c05141a5834a48048f99171a3922d4a70ec805100e1e243eb920f06bd069670e915f240247cc0d2919922e106962df85b923e648040d289ad0b7e16e40d29201234f0df44df41a59c3a47cc90085bd23d611fc90a91a7034a30d28d3c6ed078620bc3eb8127241648448d38b0aa42b47cc900847f06fa06945bb4a5786fe295a160c37d0581483e3618538a4171bb41be8c2f24162ffa0d2c6ed034a30f4604920b886e0f0c41788290f8a200c90541a58dda0efc0ee86f5024e1e843ab819f034a05bc04683ad05a20f1c907521381e6028a908c58b0dda20bc8e387d70a6a42b4286908f1835483e17c83fca34f10dc8d3520d8fae14ea905d145095a087404682d2a413162464a4a5b86fa296a903c291008e0b52902c37b14d529461bf8a509c3b47cc70e51fd844642ba8f9c3d50dfe16b48ad4e1d852616fc23f9201233e47cc70e91fd170d480e3c387890fae1bd435d8538a3fb38748cc51f38d1647f48f9520187c647fe37086fea3fb25fc8fdcd3323f30df461b4c0186fa30028fbc5810b1a31ba84fd09f0a7547d62878f52a3e730e41be8d34a3e3139c7ab51ef886e3cda8f6c3430ef547ae20d84d50931108e376871085830dec5434025884616f4012808b22be0f9c34682c0a2bf457c37f51e98a263bd28f3c58113f547961bd8994a3c70ea40e7818aa3c31bb430b8fae85830bdc16051df8dda185c89342c186260b0406b51dd8b0e1baa8edc6df0da528ee1bf8a3aa3b3471c5bf47e38fc6310a8ebc5fd0a17142c37551d5902a1fec88e51d387760ed45c551a5a34a229a5ccc3b51731474617282b2a39f0eec1da8b9aa39b31141bd8a92a397007c11951c986fa2c328e3c37d162946f61be8c26804b00948de51c586360b52211c5cb0845078e0f180d6a3871acc37551bd819e1272211c5bd084646f28e0c539237f1f5c40251bd89b20bc41598031093946ee2c5858d190546e61b991b7839a04540c54c1186fa30428dac0fd0a1145c61f18b86896f0f548b84423896e16f421151b387860eec4ee51b18af615ba548c37d1875108e8b884d90df2127421084231521426e84d8ddaa35f249c0d251ad8c2a392a8d5d09f0a7146a62768f56a317204c8c1c8210d3d25fe30c897ea2b313b434f50838c2e45624edc3c30776276a817c2e321b112de26c84b69ffb16142c78c569c1b00cc1a58e0b8a4a1b4a538c36702c514c6292814b1ff912de2de808b093a009429884b714e20c4a25bc2a50b7a127400f8531005e04cc2118421054612dc11990831c1612cc53886af050616640b4814f07c627c2705c6df15231b4c1d086fe94e30f9c37f86cb0755263e14186ae896f12dc16a47e386f60df454845318b7a1274017841508461084817847f02de0e9c0c581c523520c7c84184b305261b4c8c18531139a29c2298d183005e007c09982930a620eec70e87e315060dfc69447e38d5238347054531a31614c43f1898ea30700bc00f813323061b843548b1913762dcc706c12703ba38328d4c5bd096e46a23f1c3c3024e38743f18c26a353127425982d5054a1abc017818b038a073400f813304660a0c0b1502f854a40bc8ba51a78b1614ea852c3b5214946961be88d0a00f0eec80383fca347112c31a51a188663ce2840c57d024e077484090aca33f0f0c1dd89aca33b0df4607519b824e3d4a8ccc37d1631465e1be8c1aa32b) (ReplayFast.packedGroup 6 0x2b2c2c58ac69d570d14755530f95a62bbc2c48ae2a61b134c2814eab868e00ca749c4d10a05394e17a825683533a4c75583931ca5069e0d381a902d9395602f8e54a617139c300530986fa4a3a983c149224e15c4291845ea60b4bb460a530382920dba980d28f06fa4ab69568b52a51f4a3c5fb8c150b1230d2947d28f0b1a162c5f652fd83e21842397c0610e5d4bb61bd8a728227044408986d283c707b40f14a57867a2bfa160c2c114ae30d2975c2070e614afe27392bea5b713b49418c4aa57f10bc2c48ebca573026416851f788663262665d1f718c2161c66552b197ce161c6055293a52616342c08c66a52733142c38c58a52310cc90c52858c2e442a92ac22515e5493e1128223144d490e2129296a467089456e521d882611828ecc6170ce1472636c8f5a999f10dc667513b87aa4162849c22515ed3d8695f88449dd74bac1634d0d87ce05f41d54ccf886631525bac4370866312a570c5110a263332552c3e5154913de27d84f701ad1f962e281228fc31f9477547298b0a3322256c6710fca16921dec6ed25090de637186d3057f187489d41238b92048a15ec6e71ec1048e09182bd057e1ca45b742bd857a048c15f926502de06041bc83bd0e520afa1dec58b077a1b7c94385cf0b160f543f092b8877b0f545b2909316b10de609182bf24ca0604689816f15c2333c1e0882f0fce3f3466484ad16950afe15e812306fa495458a42bd82462bc41e08d350dda34a441787e7057a34545bf837924ee4b6c67e42bd830249dc5bf412382461b7c2df82bf077a49941ea9287010e05f42f584ad1542343415e8b72952f3df485742bd857a2dd445e9280877b0ef415f921d057e0ef41be921f186520469768810857f048c2df86df057e0ef42c591c923b22a5c9329287095a05bc2e787e1153d2a5e1be86df24d22a5a8ecc3d507c648ca8e4c3bd02464724921837d23b1490e15f81230b7e1b7c9329287095a05bc2e783c125223bdc90f8b688fc31f8495851d98dbe49a497e51c9877a0df41ea83e325f92c461be8b10877b048c1de837915510ef609185bf1a3e0afc8ec91c9077a212c3fd9243044a433421983791661490e1bc8b86a3b30afc09191d9248614442df8d1f0dbe4994943816f0b9e168c3f3924ea48716fc36f926916d947661f18aa907c6487c5c351c98b7e347c62183c1044a185c42587fb248618aa15ec2bd0e2221148f088210fe21a8415b92f0857f048c89791c9095a47645a742bd857e20843ff881322120af497851c9a5261b7c93491c8a5270f8c8e451d5a3aa4bc283cc2d920f144be571921f19cd048e9598123225e0df492a8b76a25f30d45608c33225e3062091d30106fa048c2df925524ce2db428885cb25254c0692a92fd152d48563769214a5ff143c92c52fda43e2c62091d2fd06fa33345718ce7077a1bb497f816f0302048c66b52ffa4ee2d4a97ecc1518162af4609912fa25e1b641128ef18dd63bc488452818d1e0c6494080d6a5f715ec3eb90c8a5ef10dc97b52f99006442297bc43318994bd60a48eed224d1ede3db8804a5e715f48f7480d901a4bc26e9c4eb1ead0afe30b86a105720afc6e992f18c2e19ca977c3bb07822b0a162c225058a4bb688492eb8eee201a974c58908664322973c8230d494b9621992469a271bbc3768d12a30713b480891829c5f20a430b8e2ea5c7135c2f7443989b210e424e52e18fca19c2294c0310a514b7e29c91bf22394b7611290aea5b705bc7e652d98912477a90ad21510954b5e3ef87fca5ab41a423252d3886e4324968d1bf0c59496621b9258a59f10bc75e8eb7094637ca966c2f50d6d4b2e0698502a593148c8ed52c786020ef485052c58a461b4a961c4cd09354b061808e349def3bdc95852bf8fbe168a7a8c42f09ce16247a890c88d4713ac3514ddb8912376a95ec3010d41207e3f7881ea4cb0f54932449989ae126279cc6d90e2a3ce295dc42f1e710de60a48378a5730df49598b10a51b082c94652b78dbe4a1a94fc5a1253e169a254c5110912162421784e70a6612a43e187d4a56b0df458452b387aa43e2958c5110b4536060a48d80a4ff14447754729a1621ca4370927e9a1b1bbc3768d0ca55f1ad48764cd38dde1bb46694b4d8dae2d32956cb770b122cc2953c37f14614a3e606858f17cd44de5a4858d164d3ff69478a2b86fa0dfc5154a5386fa0dfc5294cc7998e44dc7fe92a69cc73b5c73185f71db54aa694b83a8998f331c95692a8998f331c66e858718b54ab62c0858d18d14aae032806302d14aa6643857f19e94a9e666858318c94a960318067051d4a7e0b7929ea547186433952a187560eb40449296a53f173c8ad529d810e02241d64f1589be3c5294dc51b23b54a6606285eea52f0d241a58032a4cb0eb40449264a2b7456c943529587aa101268fc6ef0dda347a949cb6d16c22d0c5c385d11df530ae37786ed18554a4637786ed16d14a3e51e837b16394a3617282aea4cb0f547a282f107590de61a183e30dc249941bc528b89be17ba944c0d50bdd3cfe1d48f3f0da54a1e1ea86fea50b21143ef8eeaa50713ac2738c7a8bf7139c2c785faa50307cc203527f87a60dc293ecb7706fa2c4a93dc4dd08b949a61a19268895b0f4c85886e7095949e60b7927786860f8c1d5527586860f8c1d45273844a0f0479052478dde)) (q (ReplayFast.packedGroup 6 0x20429e4c5591e394f1e21085af09394f161ed9098a7870c6c9e0c3d50805483e1f1920ea77f425487e5039803a40e29dec4751d314ce699c8032a7770f6c88c93b9880a100c9a3c4df268d4b9e137827125ce18b29dbc6df0bda1bfa994c1d126514ed629091369fb34e2c1368fd8a76740341ed8401276307dc48d53af8a364eb637381490ae93cee36c85d11e75256628d8958a23f447c2c6925e9e8f3cdc2878f46a757144c88253a9829205a29d3c2a9075a0ea4367811b20fa1a029d2c6a918414e8e04482f126a14e861718242a73f1a6c26f86fe9cfb133c2314e679cce09841358e7c9ccf39ac1328e669c63093c1444de7a68a1bfa6efcddf033606546f34ddf9bbe06747184e019c0237129cec3db08094d0607c8efd0056007c06b807907ae4d029cdcdff032e3812700ce07032e38029ccc97d044a228a9c5c03927154e5e01c806ea72b1d743bf539384ce2cfa9c8c02b08854e3e3238256a71b166c0c54fd99fb20c129c5c26d00d94e2636c8b22a70f03040698504a707006c9c1538586ce10027d4cdbf1b723ea46de5383805e110a9c0c031005e0d3420c4fc783663f1c7bd537f81020b6415b8f74a6fb08441768254a6f703dc1738336a117135420d8464846f422c227800d002608da9bcc37d16152c0e0fd85df160618429bbc14902d517f62e885fca6eb0bd48965373a6de3aac15e44f3898213ca9b8c05704694dbe30e84590cb943ae87586b30d623eba9b6c6d10d9615ca9b5c4e90862208e34f88230c4d4d76219858d26b3497c316533d849e0dba463c401118e20f28c5c83d1ebd455e1b78155080140360f383d908013fbe30b8803101e4cf43144f65a31619c2796c057262d3c4e8ab90a09d27016c7f74d1d8c9a3c0a4a7c27504120952082c1c10a8e0412495c4cb12bd2336261854912bd230e07c806303ae40323ecc08905da035a38ac4c7081e113229ec11520f90ff607c86051d250dd61fe8375142623421bac3fd06ea22f446887db1e2615ec490853d11be23ec1dd871509ce171c49547158de23d5a29ec06500c6076c68e43fd86ea172445e83fd06ea0dfc38a80651e26033405f806303fe14f40b147a1863e08d238ac6d900ce018c00b8023142621c445587151eca23341948287051e197c11a88c3118a076c79647158ba216ec45c43fd929e284c45a43759f8622f4033806500c6008400b8cc70b3205ac0b481db024204cc0f791a506de0dd41e3833b129e0ff447d88e90db21c5485643fd80ce018c1be837b077624f444490ad0fb21e843c483fd26ba0d7a4a7d359129d4d8e1dc8f5a9e270194031816b0b923c4a9afc0e300e14d661be88ec9a3b4d7c68e4fc3a6b23f0c1be86e1114d4d7e09781629f874d6445e86df26c64d7c7e1536982ea3f327e1c6f90dba1b847e153638dc222f42c288b49f874d8c41f87f91f854d9e0ed9294a6bf22f49ac86df0dba1b849b385850ba24d8c41b87d111724d7c2dd88b0a6cf1b8445a5365867a0ed41cc53639ebe230a9b0c66d0d354d7e0328063215a0484093816303de21729aec21d05f20a1a7d0c0e103be3e84037535b88d63b029acc6e111a14d5e2dd85ee9e5b163c7968f5e92db05ac03280630042005c4b65355826605a29a9c1ef02d541b6093853a92db05a40f7813291e71b7c03480650a4217942bc48c78e26231a45ec96d11e622f2363c6cf0d8e0dd2479c37d142623ca380c0390e0241b2878d0f10dd54d2e2a78830a67b4bc410e8293059d41ee05182d4a0ef0bc410b89f0a0bf1964729419f877e067a3d5c4c30f550f460dd83d08b3f1bbc2cf4cd580be33526b4c1b520f52da6175905e96bb01746b44b4f88ea00ec0374b3f8ed21c7c58cc06d000a08fa418c7ab08de19244188011000641da4ddc07f1979232e0248f5486230c8418880d691932cfc9a588cb11922c6458189bb16592c0e82c83df07ba134c06b80ff081126ee5c38b5d0b0e1b649a58b19252a2c0c37885c51eb60ee44dd4b3f970e4d4c82c8b5d0b7217045b48b4f267a144c596905916ba1b6487e87d10b8614cc2178b3ea6a74d2c37e86110b82170c596857b0b2a2d3c59f8b8716ba10bc79c535181fa3ef2552c2f1154a0eb408d818aa69f07f49a2534d8de20ee4388491b8d1a246a9a5c1fb16332c641be8b86a6934d1437f840508064d1e17590d2a68b0f7c1ee80d6a68707f42035341862a100299fc1dd0bf94cf65a7858116b94cee6f48db08297052c2ba93230ae54ce67559312a66f05041ba50f7a1ee234a996d32d18294cd603b930ca6671b3c36383728e371d1438d46578cae1b4a998c5110a714ab6372865c83e707cc2044b27964e4ab2281c0bf019e140a997c34305794b1637392c4a65b2fdc2bf8c22a6570df41bf8a4ea5634ac42c0858d17d1382e3718e0a825b021c04483ae80b304b402c531781164c5a994c1d707554b2e06092caa64f073c7b55317882a00ca5ddd317174a16345dd53178b164c5a082c10502714c9619182d4a26f108424b4b27a26e163c59352438da21b3c921532389b6117a990c54f19794c7e2bd8571198d3a766c98e9708d63a7298ec14302c933c65708cf119ad2c9e5908b270b162cc2986d30d0d5d4c6e209894aa6330cf410c4a7b94f60dec6114a5586fa0dfc52a53178b1e2e7a98ac1190da54c4e3738e0aa623) (ReplayFast.packedGroup 6 0x36e401a8209007600cc20c8dc286170184260808301d213cc233846d1b86372c02590611b7e4e3c39687b90eb21de4a3b84ed07f60c34185826504d60ad46dd90171b711cb60d981591b6513ce07480610982020c2798dbf271e1cb47d99473836a06dc6e0943d8dfa3732279c06301ee50f46e684f3036a06c46e08db5010e3c62894c3671b7513cea1e8dcd20c2370c07b828501d2076c20780610982020c894844f1f621f2c7d984f305ae1a7419b86fd080944a6270847f20c212f486580f7050a18bc786807914be36e400e8261225236eaa1ed061219603a426085f709e21f2c7d894748e5b3ec438a872d28e63732396c72d036a51f2396d38f0982103c7d8844f0c5e1c542a180e900c2020c3dc872d0eb21de43dd947f1b723c34a3b80c3018203142f883fb287a17bc6dd859b04ca123c275830ca8ff0be47dc81db28fe0fec1358a4f29031bf4200547f84ba09f46dd80ed28fb1bf46e0547b8106373c2338dc320c236fc9c794571b6e03a42618061036e1ee4a3d538f85ae0b6416d8dbd1b76084413e938ea8f7515c6db85f7036e119c6e18dcf20c236fc0749478a8bf0b6c261806101d6137c26c8dcd1b8e020ca2f8db7036e17dc3dc94798eb251de1fd81e0a8eb1c54a39c54f0a8a36cca38c1591b95517e04184c300c2515ca2f8fb11f660704a29546fa8ae36fc075826d007201c438c87a709be13646e68dc70e2a153ca36c5451b6651ae0ab8dcaa8cf053c6d954558c9a373aa1ec20904ea095a89fc26b227d50d626594551b9944fe89f8dbb286a51ac16b80ab016a02e416c82dd027a36f46e0864904221c7c9c58d6528ce3724236871508a2371c317867d287a096aa1ac7ad0f6219243919435027604f46db8003015201b4a368d64a8d744fc6dd946b1aca038c238938b0e321ce409d813d002202dc226546ba8d6130c23680eb089a003419c8db728db51846e7546b9b92519c05b84cb027a37343a082f528aa1e746e0946987e20f3aa33c95f1b863bfca31c27d1b9d44fe16d8203229644fc3b4876d1f1e19243d88719020e50d409d813d1b6a36dc0088003015206fc0e08087089a01b46e08dcd28ae359417b88c31b912336a308dbb01ea0584a138dcb1b860b6c13294631b7240b46e488cd0f5a1ebc3248f7902765196007823ca8c7080c8a5913f0eda1ec44af546185f203d4031844905ea191c13e90e704ae096487081611b7a00a41a28db9059a372c0aa82b71b6609ac2a48a210ae23c644b9545f8e2a5176a298549245948d607a80632036035c6d981cb2469516e0728070a8b30b746e0545788de11b46b2922d82c2372a6bec279245a01e22dac3d907fe0f4c6db85b5036642f47bd46fb9f2636d2321c0811af916c602b81af036e06d40d981b11b9a37046d98db509a218142ad8065010e04542f790b50df616c41b1820d0c854f9e12185171f1e00049f35455898e130c6e38dc90116230aa29c1551b6551462b48f1ca89f19146e7544d8ed636caa25c1b3036236cc6da85cb0a79405e13a9016a4d3074c035847108d611bc6e58dc31b92055c2ad84d10c0a41bc2f7801b005e16f42214643883200ca31ec6430c7936b619586af01f20a426cfc6e107c61a149344bc7978e367c2378ebc978f119c2358dac8acf1bb45e3455d852e38ba2aac55d0aaa1b4a2b0c5610ace3d8aa22d44504b1512630a8638a88f03840ef5445a25a0a42a21c56d0da535167558d44a8831b9c2b94aab87760f041da8aaa978f1bbc3788bc6a87f432c7094e1ba87e386c2528dc8a87f129c2508dc692bb03944ae84f2a87b0f8c8b9543b809250e2a1bc4dd286d50e61048232a86f417c32c803108c950d60d994338a9204f2a18c01f08bd50be0a48598a85b0134099542b84d201caa14c055026513ce25084f2a84f012c03c5425a1ce41141695185877e4612a11c13f16ba00442265421875e073c1d4541f83d21842a0ecaa1044a2dbaa0dc6d307421a02929c21d225529669298a58a8330efc1d989c2a82f11bc2338da2a82b00c4222494783ba38ca473c37d11cd1e86a0687a11c05216e1e1885a925f24bc2c0858b128d24be49785851261504e2758600a823093c981540f8a1e160429a485b8782216a448c3b507822242a06c08501120b4a3d0c01900521e8411951ab8a2246aaa05c9271c6550262e79118a5c3122497085a0a807032c015845ca21f093c1474e2d811e12ba701c08501120b42700d409280537f68878dfc9bcb3794716819b1c0534066808e00a8130f5418d807a81930324063807b07d945463659150a0af02f482b5407868604b2a02d29d27dd500e94e909900f5210e7db93648f53210c3d4851ea80314842db53ff806200bc1a653fd8db2497e92f911ca7f70aa489593f985a64fde07880a2a7eb17dc0db81e0a7e7305409389dca7e30d6c87553efa20e01ea53dca5514f54fb610182630481497692e8aeb04422a0a7becf7d0c4d4fae632837d17cd4fa61ad8f20a7cf1c6403653e581360b529f1cc65024e27ba893c5df224d4f861be92b0a7bf28240938cdca7bb33848bf8d28a7af16349eb53db98fe45fc62e4ac79fde2b1a9ecc4dd0add4f5e2c78cd8895b122425653d5867a0a5c1ce53d3a68e44629e8c1cb038a456a79fc3a720e63cfa9e7c31d05a94f3604c82d4a7970be47f74811852e)))) (q (q (q (ReplayFast.packedGroup 6 0xadc7e58307060a0e1c0758e36a04f03d47868db90406018c0e490f51b7a0b7c813825d050a36fc16682b7047a1d943b48f9f0c923f2c1c294511b8a0bdc06b945d010e032444e8db502923b7a813c06301ea072403c8019204d514603180f5039250e617b87a509ba00ac06b4b5f837e01745008fb3027e3ee40078244940300240058b5e84bf0204103825f140236e412e82672092359289ecdb30c5e150c103913d05ee37029cbc63f1b9d44f616b81bf227a09129c2c1b3036a4d066d9932d86ce370298ac54f28794ac61b3814f022e4c52102c20505be098c11f526981fe372426084c3098a371c6e294511b993dfe7bf8070a17703dc6b2803901f636dc07f8dc901b2030c0d990bb1b7649a426084c30ac2371c6e28257211609742a1806d1f0204f2934c0d901ee359407d8db7217636ec0d980390102031406192b11b8a49a412b825b04ba01b4428871905c21ce46e0813d06c20da42a192d4a56303ec6db80f71aca06cc02d80ff1b92036423788310a9e4e5c6e6871d0b5e51f2934c031018a117a2b0c4c1098613146e38dc51b9a158484550bb83660b7c86c4fed85b20adc7ec8fed1f9541562a1854f28cd40260e081b71b6636dc0aa946f1ac93e8639c8f2f06ce04f46d94f2f9dce3c263238dce9dbf041c6d94a5f8ad237324fdc4c51e11257e86c8dba90eb19b4159484f9b8e372407580e91b7e36dc830828502c2370c25e90cb1b961f762398a5e8f57097478680791b72007c3a882611b751d4632690b908bd164603180f701ad14f61b38f931b6510461c283e31b820fcc1e643f98b8a14f20cccdcd082215146e583f908d611bc0cc8dc31b92165c27d843e87f3373420885451b96055c6db81b71f1e02b402d80d90b2237041b38dbb04d201cc38f87230eba1f341fc85b18f72002c11e43f9836e036406280c1017e34fc16d90011b9217dc42781e107f238d22c8c1b70f2e02b40a4814100b6036406083f30b2225343dc8dbf05c603fc6dd8dc906d617dc6e381e1091e1d6c2d88fe28b2301fc05880011b6a0f247d084b1870a0e6e0c981888333373420885451b96055c6db80ad00b60364235846f0896370c6e48dcf01fe36fc0cc827107f6371c79784b11b821004280894d10ea197c1cd44119b9a02b402d80d90ea210442378dc9218e03fc6db85911b7e06dc6e3808321b6253416d91291b811d466e687e90be207e46db81b70bad1646208846b08de370c6e48dcf09621a9c2804411829202b43d384111b6e06dc06c80c5018202fc39785911b9203fc8008dbf1b760fec9c28be88b2317dc634441183b6431c0f680fb03ee07e40ab846f1b7e372c2f9854513f61eac60c895f089a1f741fb84110ea216422d8c25d04de36e402b9438806b01ac07d8163015a052407f8dc901b2031424790431b8a3fc423787b10e4601cc9cb806f04ba09a46dc8035287236ea247c0ff1b9203ec6db80d9018a03046e190cb169e11d438c87230f461f3486184f10b3617c42fb85ef1b9906660ed806b02da036406280c11b7e04040cc8dc50abe39f422e802f083a053c3bd8f9906ca0b6c6dd419983b601ac08084e11b7e0fec0b6805b0106036469f84c7081e2e046e18dcf0b621c6438f87a70f461d74229844f0a8625346e08f2f216a36d493481b11b9a07840ef85d1033238f4247494d836a0b743dc45b19b7e09c40ed806b020205b406c9133271600d40028db90b6228046dd820904ee08ca21cd00900e50dae1b38dc105ea0d941b680ad02820514032808b09b2035c06c836b1b96055c6db894d087236f24a6c3f3036a020417080bb0f1a1e6c0c99031079236d41c2818888730bd4108867d087216b44f845af81020b847d9436b81b21364045806b05ea15ec0b680fb1b7e0b7413883f109e61c843c0830d1b9e1a743238c210d3643841b1c66d1f5102b60a28065097e0d8c6b280ad1b964d041b58dc5098e42ec6e38dbb01160bd406b436b829212fca278462815b0d8c6b280ad017212fc0a4836b1b92130c2608dc51b8e410c8458dc30c5e19645a78dbb0e3209a47c7824286d70d8c6b280ad017212fc0a4814500ca3e646e2836b0996131c6e68dc70c0a3b7c04585ef1b761b842d7836505ea1b4c06b894d0cf2194427e939e9f33410c73e845d1b8618bc372906900760d946dd82691f310d8e0ac83629dbf02dc05c84e1028a0dac6e090551b6e0fcc1e787990e3a3ee476f505580ca055c86390bb1b953cbe1b38dbb02920514032815702b21bf46db8d651b9a3cbc26584c925613cbe6e681b704d20384269900120aa3cbc6e3500185b60b7c6df90011b79415604181b701c2017c86d87330e323de476f4f2f89a60bdc04580d701fe36fc16d93e70c5e373c3538c2120aa36f21b5c4cb28790d8e0a48155265a37247978dc106c60daca3a8dc505ee50d2a3ad0691df94cb60a4932ca68305249a0816d01f24cb46e45341a18e4cb626184c12563371489ccdc7289e422a797cf2f01f205b2797cf2f02d942ee05680b9097e11c42638dc70116035c17882eb1b7a36fc10382671eef08f47bf80729e5f36dc0a48141028a019405b84bf1b960fcc4ad8dc5098e132c6e38dcd0116035c17a82f105d636ec6de8dbf040e09947978f77032641f46da495ba6823bf489c895b25624cb280bc419217513ce033938b00da) (ReplayFast.packedGroup 6 0xe1e20d87a4852b1bec6d981c71b6e03846e780cd1b7606bc06980c104ce0fd41c381e10be20a521c3c6fb1b66071c6db80e1039a36d403f81d51b9a03346dd82e300be06bc3ac875d0f722cfc265862f070e371237dc0cd1b760b8c0d78fd50df636dc07090d89fab03346dd87411ef209a40668dbb1b9e06bc0688d1901da40140718db91e0b36f46df8ee385923f52303cf8100e50e7e10b82b2870f13241c340cd819a06bc80187390c0e36fc13c8d65073e3b8c7828dc11b9a1c7c3ae86fb1b6e03841f981e1081617c46e486ab01a6030428446078c0e3f4e07380e30ea336dc13f8d64873f400c39c839f035e074c0e790191b6642f46e281390ea24132303c60707f60fc46db81c91b81181e303877d0e3a3f7a303c2f9073e03343038fd3204a371452c8db9052219347738dbd05b23f9a812cfd320061ce406686072032370416e830514b20be41cf80cd1b720a4415b8dbd0c8e3b9a80cc1af03a6073c0eb8db3217a40cc6e650038e323f7e7828d651fa7518c0664f05819a373c13d82771b7e36e477fc0e327150e7e066839f14b309dc6e7439f819a36e41cf8a589de7370c7828dc48df7071c0e286fa873f0e7c6b280390c0e06bc071806d0e321e5c39c8d7d079237026bec1d3039e1bee37d8db28793038c1f882dd1fb20f2415a82b71af90e7e066824f035e09fc13c8275028a36dc6dc8db3073e1d047c9813d1b6a150c0e790d11b82068c6e2439f9b7e36e4303879d0f020fac6e0839f141e45346becdbd070a3bca3b8c4631b8903366be8eff0182007403c80cd0ee236ca066ceff1b6e07246e081c51b6a181c06980d1019a031c69f8213042236f41d8839303c6079c4c68a3f077e46ba7e5c0d30182438c03c46078c0e3c2412e80c101a242da303c0d11aca373c78490e10c0d3bfe0688f489dc707540e58db31be31dc46db4d7d81a2051478482589257151449585d70fda1eb265ec7190e7241c252ccdbf119b09ec6e748c380fe3e72427c2c906651dc60ed8135826a058a3b3d0431b851d4678485430062118498a8dc48c13074c0a7460784de36e2205c0e527e90c1e12e84e104fa09ec13b86471aca36fc6f88db90072102c6e2846f0986516c38c871f0e423eec3cb87a70e721e8c3ae8781060e51bc26f8db71b9a06dc2dac3fb20050c1e6b28df11b7e0bd434d866d053e36f47738c211b8e103c38a84930b360c1c6d983671b820fc416e83cb060a0e1415a8ef2860f150c6df8067060e153c7c98dcb1b9a36d40e887d90bde181c080440b8072191c27084dd1e06102c6e1866d08ea516c38c8fbb0f460a7c6de8c211b8e386c260840d0921102e17a84dd0d350f3613e8750865f09fc6db80e900c60cbc3178dcf0616371c1e680f71b7e0b6c1fd914b0ee21da21e6c4d901160bdc78c80d71b9a073c2a78db500fe3fcc65e8dbd05b64e946df432f840609fc6db81b300c609043b486490ee204f47bd83fb0a9e42f46df8dcd010e03dc78c41df83be068c6e0827f1b6e06cc1978dbb079a1da4324931502790f3607c80632296401416b82db1b7a134c6df8dcf217e0a141ef8fde865f518c17980f904fe36dc0d990571dfe01e44618dc3003a373420582570a9e18bc19741df8346370413f8db703660974130826b20ae373c6dd8dbf20c20bcc07b8d7d00f2370ca1a801d0816095c31781df1b92230c6e6854f065f417409e41df8c820da41b086d320c2370c20582f3286a03dc13f8db720ae06cc031830b08ce371c22787ad0c9204f47bd85b50a9e42f49bd832f1b9a074426b8312834718246e4806104fe36dc0d984c301d21d9c6dd83f30ee2213c3a08fa30f3a1d6c2d781df1b7a0d5c10881a300fe02ec16e8dbf04f23c2472941a383461d3c7db90a50799213e13f8db70366018409e8f7b0a9e002485e8dcd0176021c0e882dd1b7e03dc80c477184fe36dc07481b31a7e19243ae8f9303be0f0c886476784060984171823d0ed23ee43248fb300123dea304c27f1b6e0fcc0d986091b76080c13082e30ece08f21cfc0e705ba0fcc10e81b3056a0b3481282930efa1de43bf8fa30f2e1d747c983c903be0d5c1cf460984fe36dc1f983c71b9e09f43b884011b7e09ac10e8a59059a191c87343078a9244fa13fcdcf01ea09fc6e28fcb1b820c1c6df828505d61aa40b083371b960fbc3048dbb05c605546d981bf2866414c3a046098d52191c331427f81ea09fc6dd827d0ea2007c03c427f81ea3c346dc823928a2370417188cd04ba0a146df80ed07e21da47dc86490f161df413f87a51b7a106c15b8161060a05546e5884f1b66370409a81bf06de0e0c09e85471dc618246e648cd81ea01e400f87a4860f51846dd830728ba23327e5cfcb1b763f4c1428dbf204e134ca2f8dc89fa7517407a8fd31b7e23364669452a083452c6dc4fd385ee0ffc7e94fcb81ea3f2ca3180789f97518c00e82f31e933c2412b4edfa08204f21c3cfa51b8d09fe26e80f500c6022487a82f11b82035c80d82e3035e072c0e28db31b9a42f41c387410f3a3de48a58db904fe51a46df427f84fe0b240f38f48870f41ac916430781ea3c346dc825d01da3ee43be87690c921d947cf82851b7e0fc41718203060e36f404482f1070e034c0e281c7246a3b7c6da438785e2022407a806327463724a2f80d6860f03d47868db91a7e)) (q (ReplayFast.packedGroup 6 0x41143d8862f104e19646e2472d80be039413490051f7216bc0da81bf1b6e36cc0ab872ba06e372a381cdbd0e323e3c83246cd84ce4d7a2d8c0e509c2371c70d84c109e1145e26e80cd05d6164400c86cd1b9d138e07f8285019a018c82b849f85d63ef2070c0e100dd1076066862f083a36ec173827b09be449220ec3f31aca18bc26180e500c2033426f82eb0d361bf43368dc107fa3ffc06b8dbd010e081c3988db487fb0b8c0328db3037e43621f9c0cd04fe0a146db90570616371c26b829585d61642130c2610d5236fa130c62f04c20a541358db8852b3c3406190e104ca36ea130d38f0d3a09fc6db872d0c5e130c072806104c236e478680c321c20fec6dd830d0efa1de47dc85b084c34e3c17c869d04fe36dc1858dc7098603940308063043a0a541308dbd0186135c33e93c70dee085c16a82ae852b135c04584c301ca018406680d71e320bc46e08dbd07ea4dfa130c081056e3dca0e3cb5d0899068e13f8db700c6033426d81a3005e007c6e786cd1b7e08ec0e381671b960fec2b4895b029d08ee00f86cd1b7e4e3c13f8db701ce106c6e380830826370c20e802f019a372425e8e1b098208ec6e585f908e613c447f87c90f8e1eec3dc894d218606cc0d88dc10b3636cc6da903f0ad2053c8f693268477191485941c789b6156430283fd0b7a17ba0d7d4551b75068ea27932281d31e946e740cd835e03346dd82951b920394074823b1aca09fc6db81a31b9a07540eb81d11b6637046da90bd05c601fc7ce84e3038d068e14a8dc90476359413f8db70bee131407280cd1b76017c0d781a31b66074c0e68dc11b6a0b8c03f80bb0eba181a0d1c2951b92131411d8d6504fe36dc07281a31b8a03346dd80d304c2073c6e082e30a2e18bc2318fa50a86371c041833884c303346dd823b1aca0fcc16d8dbf15d236e41018db5052a372413f8db70bee13140d18dc5035e034c7c982610e821d0c7bc879f048218bc2318fa50a86371c2ce85d287e736d403f90bd052a372426280e5035e3e7211dc0e9052a37240d18dc501a611d46e1904f1b9d03a614a8dc901d213046e384c51b9a068c6e2823b2792372a11dc2951b9203a42628dcd03ae37040ea8db3039636dc0e890bd01ca17e40e3c3f31f8d03a614a8dc901ca08ec0748db7038e359424f8dc103a636cc0eb8dcd0bee073c85e8db5019a36ec7c98fc70e820fec7bc8dbf15d236e410182610481127e14a8dc901ca08ec0e38d65093e03a46db80cd1b76017c0d782e301761d7428b8db303aa37342fb860787e6078228bc0cd1b760a546e480e5093e06bc17181a31b8a2d7c28b854304ba3f2a24fc2951b9203940d18dc5019a36ec069808300fe02c46e38db5083607340e78db31b822d7c2a1845c838f0a546e480e5038e01fc00080091b6a07340e78db31b82453c83841c79b9e03a46db82951b9203940d18dc5019a36ec06986451e06370c0e382e305be0b6c6e08dbd1b7e075c9d28dcd169e386c2fb8fe8838f0a546e480e5047603346dd81af0e5503a614a8dc901ca03346dd81af04fe071c0e48d651b6640bc6e040e581ca03a43a8432f84fe36da11dc62f0476359413f8db70346371414a8dc9019a36ec069845f08c63e94209841d0a86371c25e80832196051c6d98cd51b82073c0eb8db50b6e37342ce8c4a847718bc0d18dc5019a36ec0d780d30476117c7d284131b8e370c041803b04d23a4a11dc0cd1b760b8c11d8dc10c0e35f20d1c0cd1b76068c6d981d31b820b8c14a8dc9038e36dc074832f1aca11bc261849f0df709a4381449f852a37240d18db3038e36dc07484c3039a36d403f81af019a36ec02f81d31b820b8c3dc87c703aa37342fb832f1aca11bc278849f13f61a7405d87ed01a618bc6e785d50cd2166c2ce825d1b8e3a4c494803b1b850cbe0d18db302b20a546e481a31b66071c6db81d51b9a17dc6e5861108da15140a38c6883470a546e484c3019a36ec0d786fb1b6e03a40d1854f1b9a075c0e88dc11b6a42f417188c283470a546e486fb1b6e03a426181a31b82073c6da89bb019a36ec16d8dbf0346370414a8dc90df636dc26180e9106235940668dbb15d236e4130832e83470a546e486fb1b6e130c07488311aca03046e78f0d034636e237dc2951b92130c0668dbb04fe07140e581c91aca36d46e68dc101ca153c42642959b9e0a546b2827f1b6e03346dd8ee31b7e0b6c07386fa9dc7034c06086ad0a12170c9c346fb9f9e37347828ee300fe00246da81cd1b663f5437d4fcf9f9e07546d94fcf83a236d40eb8dc1019a36ec7e78fd58e7e3f52782c4cb1e0a37127eac0cd1b760a546b2902d20813b8e14a8d65205a36e40668dbb00be06bc3998f79019a452c6dd46fb835e3dea14ac2951b82074c0e78db31b6a1bec3248f928df7373c14a8dc103ae37340e781c91b6e038437d8dc51e0a36d403f80cd1b76017c0d7871f1fba36e477180ba9e0b13241c3c3871b8d3b8e0668dbb01a20b7c16d8f048df70a546e081cf1b6a01fc0e48db701c2075c6e681d31b6642f46e780cd1b7606bc06884cb0a9e405472a93210c9236fc16f871f1b7a3f747718db8852b373c0668dbb035e034c06082e30df636cc0e681d5038e36d46e68db700fe038414a8dbf0d5a0fcc7ea875903c217c42844fd5819a36ec02f81af21b61ee46e384cb1b8a) (ReplayFast.packedGroup 6 0x37046de845d08be150c31781730e7e0a6208bc05f1b6602ac081802f0042009c06680d701b203ec6db81b31f3a01fc6da811b023a4e5a059c4c11b8e196432b832e81631d2c3ce87730e8e3ee4103829d047a0bf4818405f8156040c0178115022e04646da807f016202cc17582f705e20bd46df8dc11b7a36ec7e9839300be06f40d28dc50cb6373439d8dc70a3e13247c641a581620bac6df82f51b7609941788dbd200a02c417a8dbb00be04546da82f71b820bc46de8393040e0bac6df8fd30166035403f80ab020600bc3b28fb91f3e1d147d982a102f6131c33681a4837b046408b85d2834b166c24e8dc6816702c406181151b6a008401381bd0376373478c8dc0816302c408c8117005e373c059863f1b8902ce6e781a51b8202cc6de8117023218f4017802d0df2213431240b3805e045408b81190162009c01080cd01ae02cc6dd8dcf0c7a126406c81a51b82017c6da807f0156040c37c86d30dfa37340de80bb0e6a1d243f687bd03be1f246e341df837a34fc207859d0a3e124c1c683950cde3f842ec40b1834a37040598dbb00be04546da807f0156040c0138d3f018a12fc29e80b11b7a13746e2902909be13646e48dcd1b8e06f42ea840f01763ecc3a48fb10a3e077c38a838d072a18c431988488aab09a46b243d189ba3712058c1151b6a02c40de84df1b9902c625f80b31b76017c08a8db500fe02ac05d87350e921ef405841df897e113c413846d28e23592058c4bf020600b426e84df09b237146e68dc70b3a147c20780b0834b02cc6dd805f022a36d403f81170156040c01683c7037614f42aa8749034a12fc26e84df09b21cd46e28dcd1b8e1ef42ce851f081e0e4c0ef8492834b046408b85d3005e1ea429e81151b6a02cc6dd81170232009c01080cd01ae12642aa879b078e00b433d81a507a236f233dc05f0cda1bdc369867b0efd1ea629e81151b6a01fc05581bb016636ec02f802f022e04640138021019a035c24c87350f7a15543a483c7020600b46e687a91b8e167428f83931b7a069433d866d0da6124c2078dc50ada11823d4cdb521ba017c336867d0eff4bac6de44998932373426584c91b8a371c39dc4611062510a24cc65b1b8a130c6e48499098e371a24cc73b09fa1a1424c465b8ad211822aac53d022a36d40dd80b31b76017c03f8119022e02ac01780bb0cb637342aa84c3098237146e385690c9e422a2aac02f022e046408a8db5037601fc05580b31b76017c29e80bb004e008406684bf01ae196c6e6877f0ed20f1c0168dc9218e403c07c8db71b7e35941fa8267061a1a742aa8dc5098e371c39d862f0ec636f433e81a48e771a6c33cc6790dee1b4a32dc4cb1b8a1556327905a8a7b008401380cd01b2039406b84d31b91077e3368dbd034b0eac15940b3828202ca05cc6530cb61b4a059c119022e00b40d2825a8163124c1c2887481570b5c059802d016222fc0598691068e15546e280b30cda02c405c80ab05ae00bc00d8021004e00b412b825d119a36fc16c82dd1b7a370433d867d06ce0da43698dc71b66147408e840f1b6a1ea46b282751b7214f439d87bb03be111424890cb1b911ea67cd80390e9b36e438dd0e11b9d1c1e46682568caf00bc016904d0cb219e41a3931308c11946010802701f2404a2aac0b1005e196482d4527a8aa096a059c1030166134c26e84df09b237246e28dcd1b8e17542938db30a9e405479287148a4f00b405882d70a4e096c08a811906da0d9c6e090770aa91756237947b1ac9149e34b80b381620b5c0108027005a033406b80b3056636f416c8dbf1e120cbe34d832b04ad02ce01382d70042033406b80b1005e006c01692970166069412d869b04ae0cac1f194591b7d06963288656816700bc013802100364a5c1c280b105ae040c01681190a4e04746d9849d1b6a371c059862f0cb237141d587a9287902ce12d83e313e20692058c0ab05ae040c017801b0042009c01680cd1b760b8c16d82df1b8236fc6de80b10b2235940598385252e0e946da832f055e35cc1898db90dfa1a6c6e685d30a4e12746e38fdd0e36147a2e9c63d1b9d0cbe6dd82e31b8250f46dd82df1b7a19f46e3866d05c6370405983a51b6a0e1416d8dbf004e02c401090d71b6e230c6e480b9016a040c01785f70b3a147c3a687bd0f3e124c2e9840f0a8649ec6e240b39b760b6c6df80cd004e0b5c05885911aca0b8c6e0802121ae36dc06b88c31b920b7c6de80b9015600bc01682b31e7a19ec19083ed068e4c4c37e884d0d22373408c84611b664d2c6e240b19b7613646e384dd1b8a103c26f8dcd0042230c6e482df1b7a0b6c6df82e31b8202e405a80b301620b5c081802d0d260abc15982c9070a0e946dc8db50406167428f87470e9a1c1c3cf80390baa35942fb832e918703342699000909b1be433d86d2906313643e4c67921b91f1e6108dbc8ef3017402f91291b651d46175891b01ae0cdc398c4df223119066db80d91b7e06cc17a80cd04e20fec7d5879d082219047bd86490e3e4e2c6dc8dcf0c8e4382320c1b30206000c85e839b1fa115561708dbc802306fc02e80e50e62106438c871d0f4e1ce409e8f7b0a860044a1b8dc50986209c2d7862f21ce36f220cc0e5169e370c20c806f08de11e46e28dcf1b961904326855508c11cc60df8007000600e47bd8db90e86))) (q (q (ReplayFast.packedGroup 6 0x12fc02f80cd1a7e08e410482111b7236f416c82b720121ccc7d990790ee63ec414f844d089e19bc82a854d0a96153c8438db3071e4cb205dc4dd0572033405d4071819a136c03882e7057202ee05d8dce80e3136c6df807108ca150c2b48db3022e1c6439c8187027901c6018807104ba394a038c4131b8600ec20d8dc72166372c23c84db01ca01c417a824c87270e1450743639b7e0224123824b049e0fec1388fd306c6370416e8393055a0ad47ec874c87274e147e9805f070a0d0c50787990f3a1c747d584f306da36ca1b1c1db00d629c215cc2b9119a4552176d06f1b990ae68228db9007203ec6db80ff1b92016c06c80c3270a09bc6e7806d04f61c7412b90e70ac236f42d790bb26810a861008fed1b79038601c80d901c201c46db826d01f636fa14ec2671fa63f8a074c41301d1097e6d981bf2899093638c87a309823c0c6e190cb0076257420684910d3a4d820efc47108ee3bca09fc2f50c8e449208cc1191b7e373c35384d309c204fc05e80bf0186431c07c8db71aca077c6dd825f1b7a0934a3982db04e20fec7e98d3f053a370c01d91331fa21c843c0830d078638da14ec2db1fa635e46dc820b04e2016c1fd805f00ae4c5c0198dc70826020c6e284c71eea1ccc15a879d08220ab2126cdbf1b6e35946dd882d1b660b6c1388fd300be093212fc11909c2373c09f90c71b6e03e46b284d30d4e077c12f8dba849b41bc6e68f05036e09349f3425f823236fc16d827107f63f4c2708d3f200a214c7dc877d060a0ae471b41df9b7e09c46db83fb01863f4c32390e10d3636e4336938b1f521c647738797270a19041e49340827f36fc35384d3019a04fc6e5829d2556035c0448dbd03be36ec323866083bf09946e58fd30d4e0a847c7825f0e320fec6db827f03bd0a86126876284bf099416d8fd304bd0a767e982d705ee0bc417a8dc11b7a36ec1f88265200a097e7dc8f8f0efa1c6418282b71b7240b40efcd6500e611dc2388dc31b8a104c3d2413f8d4e134c2848dbf0c0a183c6e68db71e0a06dc1fd81df1b7604fc126c62f0cc1077e6df8fd3019a019c17a8647224a1f6413b869b04ba0d8a09fcfd3019a0b6c132825f27ce36f46b2808905e2018c06b41199b9e1a9c26980ff020714142e18508817709ec89240b98a8a51aa059c05b1dce44b46de8db901020b8401c8f9681630b9c7a440ab80be00a400c802b0116371c6e784c71b8a19144a5405f805e02cc6e280b11b6a046c08e805f097e132c2638dcd1b8e16cc33c849c80bf02ec6e6805f1fa604fc1758dbe80bf017c6d980bb1b9a061c02f8db30156040c05c81191f3902e605c808105e236f205cc05f017236ca0d7c25d00e5061e0df947c827f008401380cd01b2039406b84d11b9102ee05d8dbb030e0bcc02f8db3038202cc6e2854f016236d408e811b0156040c01690150e861ec40d7813f0102020c0068dbd1b8e114c1d2862f22e6096c33f83690da506be0168fd3035e077c6df4187817636ec01681871fa636fc17381af03bf18bc38341879b8202cc6e2810300be36cc80a87430f623e8c05d8dbb0382153c0588db502360174055802d027e16bc0068dbd08a60bb4317825b0dc20dca0bdc62f1a0902ee05d8dbf00be36cc0e080b31b8a153c055810305d614f409f8119816236d4017802d0102020c6de81191b8d02ee02f8db3038202cc6e2854f0156040c7e980bb1aca09fc6db813f005a02040418dbd1b8e05ec33e917682f702c46da80b31b8a017c6d98103070a0e946e09015203e283a05dcfd30175046626c867d0566061c24e40bb80be36cc05581c121b102c605880bb1b76017c6d981b90156009c06682eb0a7a04642c890d91ac9046602f8db3037201fc0598dc500ba02ac25f84d909be134c39a8dc71b9a37243d8840f0a9e175422640b19b7e02c47e980bb1b7604640598dc500be36cc0108027019a12fc26180d71b9203e48638d65105a36da058cfd3017636ec02f8db3037202cc6e280ab020600bc06a82f705e237046de8393016204640bd84c70b36371c34a849c837b3fc46e341af8166371402f8db30206008401380cd01b2039406b8dc909a213346e687251b8d02ee0168f0901763f4c6df82e70e0d02ee03f805f1b6606e4055805d1e1206bc05d864902063dea0d7c0b31b8a017c6d98021004e00b406684bf0996130c6e68dc905ea4d44807825b01ae03e43208d648233017c6d9807f037202e608180ab1f3902ce05984db1b9a017c6d984bf0382133c6e480e5020602ac26a8dc701063e72059c05f1b6602ac017801b019a117422f85430c5e02cc6e480b91aca09fc32880f91b6e01e40d9825d049a3b7c6dd40b9817236fc7e9802f08be18bc22e80ab023219249c981ae817302cc6e48021004e033407f849e816700bc22f862f08ba02ac07280b91b9a15646e581a31aca06f408c84791b7e1d0432480b31ef21c7c6dd806f000a09120dec02f08ba02e46e685591b9602ac08c87410c923de423c871f022e06946dd40b981ca00bc22f862f08ba14942a1805f1b6602ac08181c1098a04fc03f8a011b6a36ec08d80b8822f3f4c5a78dc31a3a373a059c027005a033408b82e71ff620cc0598dc882e705cc03841a584ce1b340b9c0050479046602f8db30206150c09d411780be36cc081802f022e0b9c17482e51b76) (ReplayFast.packedGroup 6 0x4646e4802300d2373c02e8d65019a13043968dc105d2035c3228884837b36fc26e8022827f042c08c8dc91b7e008c0348dcf00ba35940668fff049a08b426a869d1b86371c01d847512b9039608c8dc91b7e008c03480ed00ba359406680e4821704646e48dbf004601a40768dcf00ba3594066828104f636e46dd80e581ca1c647c782051b7a13747ff40e580ba35940728fdc804704640858dc501da03346e480231b8e04fc6de80891ff636ec02e8d651fe21ec4391846f01ca50aa09fc0231b8e37146e4810b1b9e03340de8dbb04f604fa0dec0ed00ba35947f887af1ef209a43b140239b8a3724261805d1aca11bc072810b01da03340458ffb1b7606f4011823b04ca36f211dc0ed00ba35941728335066e0b2412e823b1b71008e08580cd01163fec6dd8dc501ca03b402e8d6505d6035c01182951b7a19f415983d507fa370214ac4c300ba359423780e504cb0b7c37d42638b5e3ee414c424d85ca213a0dec6a91b9d042e6e280ed1b9e042c13280ed00ba35941f782631b760a546db81191b92137c0de8dcd049a1eb214ac05d1aca0ffc6e0826927421db43d881bd80ba359408c84d9037a3722131c26301da042c6e786472849098e076810b097e03546e7805d1aca0ccc34e86ad1b9203942378263045e36e401c8f91046e1c6439187a70f9a3fc427a8dc709ae37342fb854f28da36da131c05d04c6359213fc05d0aa9098e137822f1b7109363ae840a8217373c12e828104f636e40858dba846f11bca2d410b80ba359408c8dc901ca11bc11d40ed84c618bc066810b062a03b46e2822789ba0982076c24d1b76098c08c8dc906520fbc02e8d651b9e0a046dc803904ba11bc20e945b1b9a1c6438f8f8f0eba03b420582371b81042e02e8d651b9e098c1408db9007209741268dbb1a7e09fc06a84bf0232372407286a9066a0ad4169829309ba3714319863108de1074a2d82271b9a136438c8dc70f4e1e8c041840f0e2a1c042a5854f06a21cdc362880f02164bc42ce849284ff373c354827f1b9201746b28dcf04c60a046dc803904ba09346dd862f019a0a546e280691e063ffc6e184750e06516a14ac27f1b9201746b28dcf04c60a046dc803904ba093431780cd08de1074a2d8dcd16d21c6416987a71ffe4e940328dc71b66153c38a427f9b9e1ab408142658d520bac19b42639b9e1aa431786651b9d089e13182030072516c11387610e41098603480d70056117a126c62f1b9e033413d82e7224a032c8aa80670ea108ee9f680391efd08de1ff8db680bb01746e741c7a56237020d8ca5f1b6505ce15b8308827301e485c943080c30e4c0c4405d84fe36dc0308db300ba06cc08c8dc901ca04e412e828504fa0a0c6df8dbb1b724e3c1fd914b0ed23ee47bc86490eba1df47bd8159061a00242728732827304646e480e504fe36dc0308db3036601740b98dbf271e04e46e286450f4a3e9411d8dc71b9a436c2fb9478827304646e4827f1b6e0c2c6e384d900c236cc02f80cd0272150c2a78dcd036201fc6da907d0b6617142f741b182e636fc9c780611b66017413f8db7036604646e480e509863ecc7d187b90eb204e42a78dcd0a860c2c6e384d9019a51dc2f885ef0b661bf485e90711b8104e613f8db700c236cc08c8dc901ca05cc6df938f09860ce40b98dbf271e01846d981191b92130c13f8db7036603945ae81b11b960c2c6e384d9010200240068dbd0272114c178867d1f4618bc34d875b04c216d46e641b1898606cc236854903620034a1141b188da071a0b9d0570232372413f8db7019a145c0b98dc50616371a030c061034704646e441599fa651da030c15904fe36dc02f80cd00c206dc0da81b11b9a37046da85690ad637141858dc709ae512c2d984971ed60e8c2434061819a01846df828520ae05cc0ac827f1b6e371c1858dc50abe08dc6e5417389b20a520acc27f02b2372c0d181191b8a37240b9846d049a3734308854518d1093608c8dc904fe068c6e28db70616371c126806107e636fa126cdb7019a06dc0d88dcd1b6a135c1fc85b30bdd068e02f80cd029e05646e5827f1b6e018c0d18f1d1b9a06dc11b8dc9099e256c1fd84e31b7d08de6e384e100c236fc142906101ee370c25e90cb0f561f72030c173271e0be413f8db701ca138402f80cd00c237141fd8159034607846e686110eb2131411b8f1d029e371c86d8779080223c211bc27f1b6e0fec0f087590fd2068c32a8dcc80c30184236947080c301840b9c27f1b6e17e4a38406184fe36dc1fd830b1b8e017c0308dc300c6012c98b8201271e08dc7dc815902e60ddc6dd423781ca1d6c0f0406182b2119c13f8db70616371c2618061271e03946e585f907f609340f08dbb0ebe1d6413287810f7208dc18680810c5e1a743e3426b831236d2126c27f1b6e0c2c6e3846702e5071e0d98549038d05ce13f8db707f60be413e808b00c6017c0b9826b1b72082478680490066030c210894f2262059a0b9c409149d02e66e28dbb017209346dc40b985b6018407284bf018a136426f8dc71b9a020c2ea80b90e661ee47bc87191b9e05cc7868d64817306dc0e08db71b6609fc05c8d6508721c52126c2db05f213646e384df1b9a175404180e5097e517c6b2803928de3a4c0c3c1b71b6d045e17c84d91b8e137c6e685d5081e020c100806101ca)) (q (ReplayFast.packedGroup 6 0x19246e1871f169d002e003823906dd001e0058149000e002c011805d1aca00346dd82b90dc602aa006c023000e03ec005805d002600343d38023000e03ec6db80ff1b92002c2a180d900ba359402f846f09861c542288dc70c5e373c9d28dbd05be1cbc0db82ec815700343d38023000e03fc6e4800b0a86030c02e8d65057209cc3178db9007202ac35b85651b8a49a486240ab804601746b28007057218bc07f8dc901f6002c2a1825d1f22004e0b6855f1b890036011800701fe372400580d900ba359438c800d1b760ae437180131b96157c2ab8dc51ec611bc05581af1f8102ae011800701fe372407d8db70016004c6e5855b1b9a17dc0068dbb0eb203641b393850c0e3702009c00b004601746b28007001a36ec15c86e30e3203fc6e480d9017e02f402f847901c22d3c6dc8dc304e608241b29016801b1c6402e8d6504d2008c00380ff1b92002c06c805d1aca40dc6e5855f1b8a11bc03940078016001c6e2855f1b9636fc0068dbb05b601746b282670046036405584791b92004c0ef875d0c5e2cfa055c00b000e37142b48dcd0abe372c02e8d651b7e00346dd802301b20a743ad87cb0026372426285f309e203a486583871b9d004e00580071b8a15a46e6855f1b9636fc01180fd1b6e06dc2fa8158800f04640058543000e1c643d380ab1b7e00346dd82db00ba35941338f8f1b92130c2268013047902ae02e8d6508de068a003c05d1aca36fc0068dbb04ce002c2a1802301b2001c6e6855b1b9611c4039400785b601746b282670046132c05581b71b6e431ca2b8237034a001c833876c8157008c06c805d1aca016c08c8dc908de40d40008236801b002c01180c3029200346e285650ada3d8c293400d801605246df802301b2030c02e8d65001a1c649c58db9041200d652c8254801b1e9c00581491b7e150c01a8dcd001a0b647978dbc801b01746b28dbf04e23eec01180d9018603340558dc1001a18bca2290e11dce096c1508db8801b132c3d3802301b201746b2805b08a2114c237800d218e061c3dc40ab89961e9c01180d9018601746b2805b03861ee40bd80b2806b002c2a180230186017402f85630ad641bc7b190c728ae096c261862f08a1002e01180d9018602fc05e805d1aca017c066814f015a02ac6e280351b7e002c6dd836706da0d946e082dd07e209c427987190e421e5c3c08305017236e410490171b862e04317871a81730ad41f882dd0046030c15b8dbd04220ab41c283ca801700d46df80ab1b8a017c066814f015a008c06c805d1aca016c11c826705b604646e4810108de07b4039829d0e323e3c0cc823d00161bf43708fb31b820dc40dd826a806b02ac6e2805f019a053c01180d900ba359407f8dc908de00d46e083671b7609a403987190dfa066201ac0230156371402f80cd029e02b406c805d1aca00d46dd82e31af236e405c862f1b9e1aa414086648173008c06c805d1aca0b8c6bc8db901f636dc0da805b1702370c6e7822d04c636f201ac02300ba359402f80cd029e016c15c862f006a0dac6e340ab80be03340a780ad0046031402e8d650156055c82180b90202123c89c40b980be03340a7802301b2031405f805d1aca03fc7cc8dbf1dfa39f480082dd0c3a1b940e38dba8157008c02e80ab218e05b2055c02300ba02e40558dbe817301746b28dcb08f2138401180d905f204040fc81f704e201cc38f87230f161f3405c85f31b9a3ca42dd86fd1b820fc41c180bb8b0a162c60540b981d2373c6e18645211616c2055c0fb02d9008e05c8dc509ba02e46e28069004602ec6dd805d1aca099c06680ab0e323e3c8028dbd011245aa055c0ab0232372405c8dc500ba359401180bb1b76099c01d8766815704646e480b91b8a01a402e8d65004602ec6dd82671fa603340768dc1217e36f4055862f0ec63e3c38c80e50abe1caa072c0bb1b76033405c8dc500d203b46e090bf1b7a02ac0728db3037236d4043913d01ad02ae0768dc101ca02ac0858db2815704646e480ab0172371405d8dbb00463f4c02e8d650abe15a46e58dcd08f217cc7d2829d1b8e1f2c27880e9219503b607280b91b8a06fc0e181b081cb03946de80890172371403480cd22d602e41e840e58232372405580b91b8a008c05d8dbb05b601746b282671fa6016c04086431f6618bc38e803b2016370a01dc03b08ea516a055c0ed1b9a008c05d8dbb05b63f4c02e8d6504ce039412f8dc10172371403480ab1e3103b601180bb1b760b6c7e9805d1aca099c072825f1b8202e46e28069019a13142648dc91b8e0bdc7d340e58172371402f80cd015a053c2b48dcd098a068a05cc1a30892008c05d8dbb05b601746b282671fa6033405c846f098603946de808905e2035c0328db3022e215c0764117837e3704085c1c1287903b602d8f7081cb02ec6dd820700ba35942378023017636ec16d82671fa63dda05dc2f50346373c32380bb1b8a008c06680e504ae045c89240e58176371401190e11b7201746b2826d007208dc39087811fa60c1c34e80ed1b7a039477340ed85b205ca072c06700460be402e8d65019a1f641b1946f1b6d02ee32680cd044d008e02e8d651b7e373c01180e51b760b9c32680ba81cb01746b282691b7e008c03480cd037a03946e3808b20a103960728db9027e36f46df80ed0ec63e3c38c81bd0216) (q (ReplayFast.packedGroup 6 0xae64258f5b0ff61acc88542b78b1e49843fa87f70ffe20e48e1910a82af144441792470fce055c2d042a18ffe442c35c8710853f0bec350429d8f6e11ea14cc32703e50a5636b8f5a84ff08fc79b427b9eb61bac35c912284e7439c1d4427184a6086a137c23f234109b6125824f0d3509ae370927706860f8c8dc426982ea3d82132d0ef0811098e269800284bf000c82c4255877e212a126c6151e3e442a122c5950ae108fe8df86268047008c766423d94b61f8a11dcb1b06fa2e2211bc6e30ae908b61e2808f1dde0b1a113d3470d5d082e9ff906884130cf41da835e840f0a1c102c2f304b5077e24487e10ce1071e30a90fe837f4ee437f41bd87aa4ee494341bb8bca47ca0dcc2250ffe1e0c36086288367162421990908363161477841af852e42920d2c50f0db243c20d1c5830ba2211a0ccc6ed214d061e9a293b7123501066ce84a31b3500fe3858e22806f00dc01f80411b0d05ee834845c82e703bc05341718dba1bfa0acd02b0dfd055e2508846827f02f406381fe826b0a5c951412590961ae43134119886e4b7a08bc24b07ae4c0a08ac1fb1189042e3398893072d03b61dc940a81d3043c0c540e5809a484a070c0ef019b013405140b987863d6a05bc4310c2e3a2488540b5a5b64a0c65640b38d020b4c26c84b48163162c7ad40af9dd618a2056c2a905a502ae275869e81030f4c908811506e501ce19186ae80df1a24825406d8d6a1ac47a9404980a601240b4406180da1a2c030806f00e62d8c1ed837d184901ce036868b00c201bc36c8ceb16c60dfca088a7c80df01cc59286990d2e01cc03786b10102177c82c920107d624344878ba301ae0ecc2ca81f91c7e1842040c0730db2319a037c6d901022d544a1894500de305a040cb250bbe44645f5407f89c21842039c6d90d6a1ac42e285c10b860df403984e90d3e38dc41087d10102177c03f8171168d020636c86b5198a4a4c7c1407fa40244645c883b913a101ce6518bfd166e01c61ed905880df44642f180d703fa4e72036c06d0dae342c68b86d70b82334435a8c770b1a495c688406d8db21b5c3488b671a1633b42ef911906fa30a2030c1251a1d017e57b8aef09d62b7202ec1d125c500ee36486d106e500d6225863a80472f1c23a8da6802718544114011867a0f0c11293d5052e42740cd835e801f16048f7400d843a4332005c31b081100261548680800f1bbc77b4005898a070c3dc400385ee4352000c0071b66017409a8001004601746b280fb1b7e0b6c6dd800504da000c6dc40058002008c07d8dbf05ba370416c8dbd05b636ec05a80071b6600146e280090e324c547d040098046431c02e8d6501f636fc0028dc508de0364039400580020b746e082d91b7a0b6c6dd80b50046036406280bd00ba359402f86591dd20d841b492d50a8613cc7d087188003001c6d9802301b201746b28001016e002400290c68013001c6d9805d1be100164af80051b8a01746b284c51b9a19640384005800e36cc011805d0986431c6f840038412097402e8d6504e202c46df400180ba35940018dbb00020974138826f1b7e36e410480b0800300140008009000e36cc01180d900ba359402d87088013017c0668081010601fc6de8dc71b6a0e942d68f6a800709fc00080071b6600240858002800b001c6d981c11b9a1bf40004003800636fc13f80071b66008c06c80c500ba359402d87b91f663e5c72a87191f7200142a18073047e112c31787708013001c6d9802301b201746b280af0ed5000e0038db30046036402e8d6501f636dc0d990d88003001c6d9802301b2031402e8d6500b637040df80011b7e03fc6e480091b7635e46e780031b7100260038db300ba359401180011b7e03ec6db800b1b8203641398db900720034428806d001232f2006c05d1aca09cc6dc803900460ae40038db301fe37240df80d900b609747e0937d1b9e084c6de864b0b5e1c7420c4001801601746b2800104da099c0088db9041236ea000c02301b201746b280071b6637040df80011a3236ea000c00b00ba359400080391b72082401180c3006900060038db31b8206fc02e8d6500b6008c06c8f97001637040038db3010200040048dbd001a36e41058011197a003a008c023018601746b2825d04ce09546dd400f8046036402e806d1ac900366e0805d1aca00240038db3037e008c06c8012801737040058dbb001a003c6e1805f010236f410880831b8e008c05f8f2d1b7200240038db3037e036402e8d65002236fc009cf7b1f024e2a008c0070046017407d8162801f00340048001000e36cc0df802301b201746b2800f1b7e03fc6e4847521ca01ba007c00d00fe36d400480071b6606fc011805d1aca017c066800f218e36dc1fa8f7b1f921d040c9879d00c1003e0038db319de01746b2871904e200ea006c0071b6606fc01180d900ba359402d87b91f661d647d1800d000e36cc0df802301b201746b2805b00be03346e490c701fe36dc6df8f9307ea35a46da84b1288d00360038db3037e01746b2800d0e7a36fa006c02301b201746b2805b000e36cc0df8fb31f46017c06680fb057236dc372824f1f2600446da834307361e32001c00d0f723ecc7ce87191f72000c0078b4f00de09146e1846f0c5e3c0c6e2400d804603fc6e480071b66036402e8d65010200246de8f7b045a) (ReplayFast.packedGroup 6 0x17547af41a595f2033e1ed90f8817f1fd499f406982e20f1c88d839680cf1bbc77c406586fa2cc2020c0411ad5018e30c91a28043163c87540178042005c1ba40218c0a005c2d7857b00ca20dc03480cf00420c6c30781210b62018c44d83c1037224ca031c8370fa2503c29d90fb121610cc0314065819e284c2b240638b722552010c6070c0a005c30781210b5e15ec2d8887d034a21ea00bc5f90be6033c00b8a131161005e2f988bd0c0a01a4067806700ca018c0108017017e04cc0b181db07fe0dbc2fb86b50c3a140a2fbcfc3117a162c72191d6817f22f4302858b019e019403181ef02c6048428186b50dd620dc3e880be8a0718142c583f500d2181c06785f70636140c1e08f528bef033c50988708a07033c509888c87eb1ac435d90f083eb0ee43788f52817f23cc0678a13083622e2034c60700d202fc952888907ea140c0fa88bd0af6138403280630c4a058c0ed86010fea1f442fb887b10b2106c582887e8bef07d42fb462582ba18c20fac0cf0c1e07d47c343f58b5e033c03280630bee25b205fc06907ea15ec2708607019e140c31881db03f602fc45e83750be618043fa87f70fa220e4312888910b221ec72686ea8c4b1fd43e8865f0c4a21ac490893d12f6049c5bd463180ca018c010801702c63e1c2fb81328a07033c0f78409019d0fd6067806500c64d4c1fa80690b5e140a1fac06507e9140e2e385028c4b1fdc41c87f50fa23d7c375891912e224dc35a92488b5b109c790406980d216c42d645a18ff616822d6c5f700d301a40678021002e3e54099406980d216b44554069819e018c032816303de2e1403480cf1426187672d885c8c1f033c032806303f6058a034c06900c62f2470c8e1308d635ea303c37f0c0b16b446845f98b2a16ba2fbc3750be7164c5b545d5907a1c4c05545658aca1baa2e9c3b904d116d62358e5c8b6710cc137c61504dd16c62cb85af819e019403181fb02d516b650980ce8987130c22645a18dde212a050c0a105a907c630a8e40819f16b40328067234a0dbc1e385a100c60df40b4816b0242076c3ed80cf11be07c42dc886b12c638cc0ba88430e9d16b68d2857b0b420df40678597127a16b4032806706de1f6c46f83c70b72258c87d87cf1f6e4d940ba85c510d516b603280630242049c0b181f110d51686471806700ca018c47d88a706de0f1c2d085ad11da1b642c386eb106e1e3c3e887db11aa4d942dc88ef02ea21840f885c902c623a409090fa8b5b019403382e900d2177c84745a1914e033e032806705d20dbc03483750dfa423a05fc0cf017e40822b6c7fd100e3edc3bb8789002115ae1e189a6837b0f5494e81bc8acb1b6445a45638db24d8a2b0c08f09ce10c4257455b864e156a2aac5551b5e4d6c767455b83ee102217bc2f70805156636786cb0da24b3432e4377876e0ee44ce42ef85de0dda2abc43126b115566c194171b51153610e90ea8a97439c1b8454987d64eda282c685024506560ca8dfc84a70df44e4421582ea1d4a0cacde5033a06546ec42139cca17e476c40d58096104c1298659243a117c06a825b0426085494d941484a7012c1298079048e104c127894b068e4874991914312b2411a129c4130096018c05e80c51d56117c22e82530ca6141229ecec51da2119c76b4527a2ee0b4228fc36b18e109d613a943a86071b9c2ba8d670da2141217ec2fd06062bda28bc4371c791416962933889eb0da42a0411f831a047a0d8c6d9036110861dc8420807f1c2c01f8dd5094e38a2279d205181113c62c0858b14e913965498a2706022972271c61925c1135e37791ac89ab160414a44cf89b20022266c2f924a5131e1dd83c31395130603b81f9020112fe7738286879b1bc414a427d85520b4209cc27d079a193401881390186095a25ac08922d912c6201840903ee000a251c3d507510fce1f98f16893f16342c58aca893b127473085f31cc512762fa8e6286cf0ed44cc420586ce081224cc5210ae5124e9a386fe8923100c9a78408891f249c0cf4487886e483487f447ba3ca2772229c6152215114637085dd0dfd113e03b8286887338e487d411d831e06348db811d005e034c22f8578884314440ba86f1000e3d4c2fa80ec883b09a435a8f5a8837162c87d441983924eda0e7c0f52091046e08d818d039e25ca208c0192721103e2769184881b136424b440b87f205921fec08505990fe6017801f02650fd600b802100c64d521f9d3231acd0f4e2bb91370ae90786114822b0065039e0738305272a07821e8c7110fea10bc2738589213e18040ce8e3c87972a2c1bd8c3c87930df452843a386fa301a1cdd37916850e4e7a7906c871f464c61d438797de0e0e1be8c8e86ef1b2c368839e8237046c0c7436d876a1c421b5c37d17d10da609581310065098e94e8f4481fb03f41314081868e02021b2c6d728910d8e19182ce839b164c9d741ab8dc64dba070c1ab01c106460e6819086c30f9455240df80c6232a049c0df01250ce61e1922e861b0f0c46e430b8d0213748b5430781de421217dcb1116d901762d9805c80a7014c7aa42f39f463ee4a32907085db014c11a42e98d923dba011c02305bf2f1c238846d08d23672011c02305be11dc2398da485bf3ab423c8d988047008c75742dd85e6096213fc6150b0209fa163c4370b164efa0abc58b02ad)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x416087810518b22e7c6308c5d09120ed48ef415982ee05e47c54105802e043c0ac818f086e04144878c7924320ecc5f581ada7762c92082c10f087e04140ac818f069e06b41da8511086e486400b843700ca247464b90ed0af646ec5818cca869f144421b8065076620a487688030af610dc88e8c972376332c2ef8381165a4bd453141ad886e077a0c7cc751916323c288818f17de0ed477d81918b9e4464594418f991a31d4244851100ca0ecc1de8829109620bc0b781750f861f4c3fc89e70b8a31fc2c5841b2826425c09081db011a06b2082c66102b2063c21b810518fa31dc63c86d70c664862082c437069e14440828c91192a496490c858b077232042e289e8820b144421b8bdf0712391c08281911c4d0d3e032838d0c0a0d3c5f5438d99222fc41d99218869f019430281df97e606e624487be831f31d46458c8f191a322428884892136186427181df1eca15ec8bf85cf02ea138463f92fd13cd05665d58ba71746055e24484370f7d04761e38398821f1a440ab816f00ca043c6258c55173a311c62886d7076a3bdc7ad80b10b9e16046268c490b8a1b7c08e410f82ae0d3c0878c5d18ca317c1da80170dae31640b7808700ca21147db837d17ce0cf442a83990a260f1c62b86df037d043e0ab834f0cc206440b7843f02b210dc71381b918ee325408290ff0c5a1acc1638c810b8a063c087835b1c2d06e621b816f00ca2f7c30281b9020a2faa0dcc017086e05bc0438bdf100620f40828c7d04fe3d7c2c58c670af62c0c6394105900a1f5c3fe87df0a22423486485a30a7212042a381c1020a1d0c3cf85d720fe17c42808ec082b3055c1a7819102de019463a8c8f191205640dc84d5052a3bdc635857b0b9e445a1a7c065174e2e7c5d18baf175210dc28886d70c2a135c1a78f7c838700b429441578d22070c286806502ae31545ce8c4f071a31420abc6610386181c0ab8c5d18ca317c1da86d70a1a01941c5415783861984303850d087e056421b8e470c4a055c63d83910c1e16ba0acc0170d92019448b8c8f19121b5c0dc84d5052a02c4635857b18fe148c82c85df0d26416c58193070ae2074c0ac4607887e2e9c5cf8ba3086e181c2d786258d2644da0e1c69100ca070c6258c55173a311c6278c510a220e3636b83b507170cf442a41c38cc201941c58c59173e318c62e8c6518be0df45f3863108fe15dc1c68295235a21143ef8fb70c4a17344ef85f102ea169c2d28e490d86132c49581c307310e3663183b913be17142808c5b09d639441c6867d1d2118c66318c6506fa2f9c62c8065076a46b431289df02ea393c2508e368c4b01942e28c5b0c3b13ac0f78f128717198421f80650c4a11fc2bb8641086e391c31d863f0a2210dc30e81750c620e241c5464180ca31d45d38c8f191214440dc829509aa019c2bd8c6b0b9e44d20dccc89191a323c1dc89e70b8a31fc2c581b88c4b198421f8625086e391c0ab8c7b0c7f2eb464c8c9302ea1b5c4f682c70b8a32120abc43700ca055c31dcba318fa31dc36b91ad0c670b1c1dc8c730b8a278a0abc4371c8e3aec28885af0b3a181c0ba8157071218c64f485c50a0232042758ec08713019430a8bdf235a0e243fe4157886e01941c58c9513d22fc42e283b302ae32021c5c06517be1814401863123162fda1c4c06507160e243878ea70dae0f6c5984631a51e17144e44625802e19840328c75174e245c6478c890c4a2fbc31885c513ce0ee414a84d50af62c0c6354631991a140463f84eb0b163b547288f5f0b3a20fc3fc91668c4b1b5c03283b3052a1354058857b18d631fc8938b288c3b10dc5d78ba90c0e09fc5ef8ba1100a1b7c97d856e8923005c9a483270921183e37e8ea68c0f10dc5d78ba90dae0b1c13f8ba50bbe2e82302c3b3235917e6414880325b90e460328bad1932324c1c886d70c2a3df226bc4d7175117de30a91e88be70ee414a45b1886e46b22d7cec71d76167472345038552496c00440b590424af2032c6ed00ca02d45f986ed0b5d0dd66328ccf191d01962f985b10a0601942f28cc70d0a17da032c5f30b62140c1ba869100ca15ec66385210dbe452437f8fa520b6107ca0d40658d0a01922fbc5b10be6166434886611ac501962f986910b6219846b185990dbe019437f45f38b72140a2d8c5bb0a0516be1be8c9680cb16bc1ba83e300c916be1ba83e3016a2c222b2d0ff237e47ba281c6ef18fa1bbc05a82ab86fa2faa05ac3750dda1bbc05a85030bba17841558c788a07005c1ba86ef0a0606f43708b248a0702d41ba85e70a060aae00b83d5253a06f49e092950d96434c15584a28a0702d42f285cf06ea1bb43588c83192e49bc9b391d6816b0dd41ea850322220dd490083d502e24adc8ad90b521a21bb437785650b5e31cc63c86850b8e02d22d7c37507aa480495b817121a2456c85a85bb0acb331c2cc8d611ab2350c2a78b228a07005c1ba83d522b64adc94e85650a0606142d7891b065a07dc20345afa56e16ec2de8cc70b3214046ae45038dda1ac43778c7318f2319c63e86850b0a140a2b2c375256e1bb435886ef0b8216e463c8c7d0d0a4a4c281cc7b072f3fd437543758de21bbc5d183750b722e921bac6f10dda2eac34286f106ea1bbc2de8ba286eb1bc45d685f10dda2eac3778ba3173a2ebc1ba85bb17750dd63488ba90373) (ReplayFast.packedGroup 6 0x10b41bb84390d16106c1ba839115a5106e032884b10721f4c7af841a88730ddc663806518d6143c6f08f52885b441c21c844d085a315463892ff192d10b6032884b10721a2c216444d877210ee08789ae8873019464789e70ac631aa216cf5f18a20cfc640442b87660ee44e4436b80ca212c87687d30a1e0dac62a8c7125e6321a20dcc5119024bcc63643c58b7e00521c0c38118a90e56342818e8723019442590ed213e1fec112852e871b185436d8a9684cb07bc132418f802a16f40c7438b8d22325a0c8c6b503210e2603290eb1eb61ad41ad8f52831f05e40c78c63188e06c462d84eb00ca0d061da8e36831f005c1c4843f068200540d88501031e248c62a8c9906ea321c275838b071a3af466386df0bca452475f84dd0bea379c0fb8e56871b005c49185990dbe17940098c950d2e156c6f3438b8cd63b020c7c1b107120d040bc801500ca0e2c2bd858b198e452497b84dd031e48648d691bb0d2232020c7ccc70dbe162c48883b70772127c0c789e4871701941da838b1eb6212c88c86b30db21fec2f290ff18910e2e032884b1eb61fec35990ff163d06b621b81ad00850e2608293ea87072f945fb928f06ab0cfc5f641058682474c082835487030df45f2410580ca0df45f28437243246b4082435582f201941ba8bf70c0a212c64a87fb0d22447464b434187062fbc48b810f165106c62dc8014834b20840554179973e2e9c00a8065175e06940bc83410b862e945dd8af90d0a44645d5868b0bca185c5d48ba10dae3d7c28781b1016220dc1aa882a868300545d38baf173e2e742dc8ba517760cfe21b82c7035b1acc35a90f30c4d06965d78015175a05e457c83db2232173c2ee85e5174a2eec5d086d923ae1bac0ed88c682af13ac75e4043a48a43f200ac04302ae0054632801712120dfc590838b14c1005600b8157002a010c0d285c3198e1a3419f858b124606b219fc0170b86331c3468911035b061c27e832d03ee1abc34589390ccd06961c48157008601940d2833f06ee06b463e884b10720d020d6c33f02ae0e240d281ad0086055c1c481a5067e14441bb8381002e218c4d7837f27660ca44c841ad991e2b4c9f1822503590e2e19493b2834b01945d18aad034a270c1e2851123350e26021834f02ad0e0603283812812174a1c0c065109620e47af868b16550d3e00b910722ea23141ef93b082af055c9f5433f8b960052186d17f18fd094e3458bf082af0c340bc8043002a474c2e5815704a60cfc64393e3084227ba129c51100ca172c8cd825286833d7c3458c76867f331c346857b0a2201942c589e504d2173c593868b260d0c362e1801484a7094c4f742ab86fa2fba0d6c4390411041619f8bf281434be43ea40438142010c590801707b61b8448481be8087028402180679662005c49193ba8087005c00a80a10086019c082891f27762cba082c017020a243c0d6410580ca20a4389810502b30f6c46741058a2201942e18b270321019e00a80a100860ed40328ba3175e144403381050db22be45d083db20b22eec0c8410580ca02c42e18ba480cf0f0c0d289c28087028400a8c75174e323c64683b50a2224544898065105220bc38987d70556322c08286b30db22ca463591190bbe173c63f8ef700ce38dc35088690b16106c277848d09160b6414d924700860562155c691020a1b5c64440a1a7d602840abc2ab18f9028600a815702f20e1c8e9830d19322fdc64b91e1043a0282186d1d302ae0e1c032837d17ea2fcc414921f1572077e38993cb0d4105e65d7837d1715055e00a815702f2077c63e8beb061a1a4463b430d80ca0c3436b83b30c0a14b47ad430d80ca1b5c1d9838a83bf00540ab830d03be0df419f430d80ca05e48e98829100642bc10e834119322fdc050c065105e1d54414871325821a8456982f901420b544f7808d02ea0c321a0c6150a22019436b833d1de90cfe3488bf083bf1a4464a4179975e05e43488ba883234fc47a9417980ca1b5c8e98f5b0b862eea0abcbef02ae05de3488c8882af323c36b8ba70766041603280b10b8631fa00ac10502ae311c00a8be51206043c58f401598962e743458c5507661444627890111fe019462886150dae1a1462991e1243220bc422885502ee3d6c022842d0fce1fbc1a0833f0b0200542d386350f621c520abc105069e077c34580170322055c4878c5918fa2dd463b86d704fe0b1c6338c730d1a061c2ef84ff03fa1654308415783221a140ab8c6518be1b5c00b8c610c2e12244828909120e0fbc34681b923b2126c215843b102a20643fd88010f8a42bc31a8637040605e4289851918ae00540c387b101820cb422684c3099612ac256817513be3b84750928082f305e497041578702055c64b4381886e06e421b8c910dae09fc1638c6f190601c4596419198ea31743428c8b03221a2c64441918a2218640c892e083bf0d3c08281df18ea31645ba8beb07661a1490c8c7883bf0d3c082838107124fac345843703be0ecc21b81b900ca46b464843898d0a04121c0c34f020a019462e8c8f17de14441d98685191612241de868b19121b5c30c8fe512fd0d3e0828ba7173e2e8c3428157175507ce0908f52831f005c0df83df26920c440f941798b9e44645904105802e041462a890306fa2f949dd8b1e82ef185c0328ef5072a38ba087c0172775)) (q (ReplayFast.packedGroup 6 0x2ca4329d1190d1a17a413f84ca8c8f019c0ba81af0c8d194619e83b500ce005403285bb0646172463a85c713ce05d442287531f6e0a4c1cc840786c60b441e3920b01de101a326c685192d192e21381211301191e3428c8a8c871b7c2f286fe8c830a5c978463f82ea2be2319c327062a035a0acc6dd0921019e0338b2f0172019c48f810e80cf02e40ac80668c4b05d4312443b8d2a1a4c0fb80d682b3005405c8633096a10ec03288290e26056403288451f6e22b403285c10c7e06fc36a86df16ae3d6a31fc3c707aa2be49b281750c7716ec592443b90c610ea319c0b9096a0ed41e1886313860f544d786e1037d18c618c82cc8b5f1ff43f892f088931b740de442b85f238d21b2c55b0a3d02e625a80b9002a181c06ac5bb04d502e606a8bef171612d44e4842b017200540328bf70c622fb49a6882f108a202c41b87e71f6e2c241bf8a4f06ca2fac0dd88410b5d0d960ba936926ca2fa41e381cd2606112411c824f06ca2fc2318c5c10029035625a842b01720054032837d175e27bc2e08c8703ba20bc42287e71f6e181c2dd8c7d02ea03b49b49365024231c41e381cd13024ea406a9302817312d400a8631139215ec0328bf70b262fa436c80b88c6315ec25a80150c660efc2c9859706fa321c63881dd00ca18c2319c37d13dd18c67ac85d10c4b16ec63e4613861e0c7406b442ba83210ac5c5460f81863c42303d2b51661149e11485268bfb05f418844a78bd6035a020c0411ade12842538d6c81930f6c064848c8beb178c37f45dd9e2a1bfa248c6970921175e2c291c88ba74e0422145af86fa1bac36c8be8866b0bac19a45a3859e0b4c0788336896b172400a4355848e00ca14ac22515a501fe2f183772686120200ac01500fe12d41aa8c6500fe00540328c570db20a5466392b30172277a2b1c3d5253a0ddc203852d83ee120226ad3d125290dde1968480810316e43709211223202042f1818a830f1a340c34355802a01fc1aa8377096a331a1bbc01500fe12d400a807f256601941bb8c7113de143c9f1852c86ef005403f92b307aa4a749e0929509aa2ca41bb89ae8a8f4a2c943452d87863d4a294c6e1037912d636f81bc86ab005403f829587aa444205fc0f1014d01fe9f5807f017e0054032928f052a272409383c316120d0c1f1897323ea2fa214ac0bf00fe2fbc5fb928f06aa172c5f240bf802a0a5405f4017802e12d2181c0170605147e00b9348837b005c0de44f5802e13d2258c0170961014e00b80528927005c24941e1802e07821b4c01706d10c2e00b830a84bf005c12f40fd802e03f20dfc017037d089e00b8226862f005c18b42bf802e0afa1bcc01706f1147600b937280df005c0374187802e061a28cc017287113de00b90168007005c00144ef802e351226bc0171c19135600b93d28997005c9d944c3802e379a255c01725510c4600b8310891b005c9a2448b802e2c0a240c0171235078e00b81e2889b005c9214439802e4c5a216c01709ed106e00b8eaa878b005c94b4395802e4a821c5c01721e90e2600b8ffe86d7005c86b4313802e0c4a18cc017211109fe00b831884a7005c78d40d7802e035a019c0170065064600b851c817f01fc00a81910a3e331c2e5837d190e27bc9f190ad07161f442e780be832301fc66383870322312421b83bb06d50646287819106fa31520c8ccc700ca0eec925407f80fe00541c48bef17ee170c4728be5086e06445f4827f04a50e2603f80150b8a0df449193e3032231c42e18388871748045984389802a31541ba83888323005c0c843898a1e14e43e787df1662480434285cf0bba325c9d58c7c8707160436c804287030f8c82c430d8d0a1f920c8c5df20b216541f3891b09fe07e4308407f80fe4faa0abc621259101fe032807f070e0c345fb928f17da055c0c880b082af0c340ab81058786272203fc5c3002e041400a905907ce0f942ef83810b720e0c5f78bf511ca2f945f5843703722fcc348869317e2035c00981f900fd0e0e1c08157020a00542ef920116522cbc00b85df2402416403289af077e09544148e3725821fec58f88ad1532138487f81df0c22184c46481f9099e000a1c0c5950209055e03285bf0b9617140ab430d802a041414ac37d02ee2cc20d8c6910245055e0ab838306fa326462a8375190e31f41dd91ad1bc63254244838a82ef0d0c1f1897282af00542df8c8f17de0c346278c750a22055c64583bb077a49e4594415780ca0eec14a8176820b019408281b1198e055c2de838707120e045fb89ef190e31f41c8c3bf0e2207743fa85fc87030e041c441b18a3e170c082838700ca143c0d88bf706ea27bc12a87d327c614e2082c5cb0b8a04121c4cc7107122fa20abc599198e055c1c8838303620e264f083bf07110e460328c8d17de31fc4f38c4f031f07741df8dd2820b0e1c2cc8cc702ae04140c741578a0210fc64c8c5506ea055c64343818b020df44e4837787860e220d8c5810209063e0d68c48820b0e042878065086e43b40d683bb17ed005600a85bd020905e61ed9174820b005c0c78179002a0194082890918ba4fac2df89df077216e4414868518c206c436f85e50d1a379c1968e2f052e2b1a0d8cc6500ca315c66391c8820b005c0c78015020a06c436f85e522061a346f3832d096106c60d88395078a04140c78179198e) (ReplayFast.packedGroup 6 0x1e3676e8cc309ce34ba3c5c7930f1511de3c687ad08ee11e474b47ad9b2611cc6c7478d8f1a36523d1cea908ea3a923bcc81d20761e7a235c7792675065e6808ca908d6377c00087a3032e37fa0c3ce0b030e00ca3d5cbdb1c2611ac70c446f88ea11bc74a47a9978235ea3d3ce1b287e38423d1ce0508d6381a3cfc79f0f4611dc2398dae8f47368c23c8ec08f3f3b1476b84751b611e7664c8c5509d6321a3ccc66700e701cc4624279850a09e48a84797804600523c9c7931b1611dc73f479388f211cc6c447919dba330c67492bf1a5d1cb63968b3a855b0bc4156464f8c9e1dfa3c7c05508891e369de8ea280e7441c039478b9b1a3a0423a8e8a8f1303747c247838d6e3d6a3c0cec51b624cec23a8e7d1dad1c7622b80d681c7038c16d83050efa1c747dc8b188eff155400a42c985924a32233cd8f08ce3642103c20708051de66f48d76884b1b3c2124773852e1cf23b8c29715c51db62738cc28ed713a42178e2c8ecf10cc96891a08ec720a440184330ec3189c35f90ec82f31b9c2ca814902f11d7e01781888ebb0f8c22847598dae1b6460e406d80da3d6a3a5c6f12141181e8cc874b22e2181c3ac93790b86181a3acd1c7086e48642e2919e8e971704303c75922e21d2c8e387350c0d1d662e387588d9b1b347ad475ba4722d2a3acc7590dda0eec414880326f2471c94286068eb32c2c58a875b135a0f0c3ac92188eb72c4c19f85c916191d662188b088ea720dc41c87ff02491d4631386bf0a711d3e2c080428e9b0f0c4e8474ba4fa162c8b84749a81a0c4c9e680d68e8f273402184c68ce332742c28c9a887b41bc37f42a58ce210f2097c587002904b6097812d06d20d2415280e9875e5084074474585a6474416a4743953a43ec54f44a789da32c21f0c5ed094d0926124899a8307009c0c1404587c20112064c3d501910cfe2c5833e8e83161479d42ef87420bba39fc3a51e7d09a637882688e7b1bb443440ed8de203b20d1c6ef03451476373851c865f0bd4197436181a20d8239dc6ed1c5d0f3e17183ce8e73161c9fe448b8b2a122a39bc6c51705127e24f930e858b0f0416244aba53a12aa031c6db00c5127e988849f0b1e2b7a31dc63b0b1616144fa4735a23e1ad492b47339866304c8568c1e8e5f026c9e7472d88662cca395c5eb06c91ca634b83648e4b0f041dd8a1c8e470f549cf424982462aaa10dc24904351c861dd8b988e3f0eec1da8b948e371bb446443658dbe0d9238ac5df0c21086e152821a8e1f0f540b8470b824e503a384c8f720b11c1e36c8b588e070f0c1dd89d683a707540e986fe8e031b5c5bc46fb803a08a483d4183805e006c25583950546060c06b428fa88a0a3a37bd3b709011b8e37886ed14951b3635a86d7169a1b3459e44a5a4421292369c3e7276d1b369258b788d6f1b5c35b46c98a224412362c37d162d1b0e1da83c115291b0635f862a8d6f1b645ad40fd81fa0b3a356c0ef05a11a26079920a8cff0f1c0df467d87860f044ce467b8d7614ca33cc37d161d19de16782d10b8a482a338c5870b1a3322337d0990ab61a5c2464665876a0f0455a465d880610140f3827e8cb703449444659863a01dc148465587d63faa078c0f101990b9e87382e68ca30c449a1464d8de21bb45cb456b8a921496346868f1b5a035a122c1490489052e292814a89e30f042b542e784ae0b9c167449989e21262283d0df1e96141a323c58b0b0232921ecc3d9028902ee05d8c190b02303231dd1e713ed052e373814a8c4b077498544fda5963d3207ed20b05a101ce03980fd22e913e627e84f901ad17d606280d303fd176e37083eb0be916961e1919a8ac70c7c8954273868609cc6c0455d86261aba14ac6f1052912d61bf8a8283cb079420241d983221b4a0a6c14d03b112963948cd8893329b42c28a6e828b05141b7443d98d6160462e41d783ae035a203c1f900050ede1938400873b0d1c99b437987c6258214dc6990d2e035a14ac6ed17a9042e1e3810a820b0eec08241878a460de20bcc5db0931019e18d8f68809f0b44106804f046501161a181d10755005603380150172011414a81790b921a149328b3107aa1b840c39118852b011425a89ef02f22b4c5d78c8f00ce00542e38c55052a193419e83b7052e0a6c312839c8537185c3c887930ff61dd4407862b22ba129433b4179808a02e403381791661061e79f90b0808b02e40228067252a4f442b140458c8e02e4033801500ca01140c3868502f212d414d83c3108a20a44258fb70eea1e14203843d0b76004463c443d912e194c564440791ae194c5d1429b80ce02e4431865313c5061e022863b0029011632380b900ce019432a81870d0a446434585cf02f2101c1da8175108a20a413487df1f6e200c35f86c30b4a0e74041804511524b7464840458d7e22545688acf053612b45ef843d008a18a2203c067017205e43428065076a12d44ce855d13d5061e32a86470172019c9f784070cb205d41da806515320cf43288187108a0cb40fb8fb7023a100232cc0150b9226ba203c0670172195400a85c90b8e26bc0ba83b50646019442287531f6e0a4c20393648caf1a2c33346558172235c0878af88ca34e240328b23067a0894289868b1f6a2caa03fc3db00fe4462323cba7122e02e40338065076a194456684b513ce21147db864718ea))) (q (q (ReplayFast.packedGroup 6 0x43ac112875315b222644cf8f5f0dae20dc7ad934d0dda2abc56d92950ab6079c34a43cd81020f3434c88d1049e0f6c39883d9115a0c9c06b875312490f3604088d10dc206f415c8aed079a2aca468d41d21d5221664f868516e615b457f4853844a3502108c66110a508162bd9325008e0d8c19488c522ea01cc14380e10cbe0844102816885730894875427b857210c413d450b9ba6504c358850a90a70c6c903406d824e01b230fc6150b62049c30f4753919a1d4c00a86eb0d620ae2040c08103f64e723a7c225011e37aa396c433118d1c6e28982688cfb0ca432f8e308103170404043bda4c60dfc4298a2f14661d3c518408181020ef41bf86058786262a1dec08106fe28bc37d8a30810317040338081134a221433e81ad078626c2040c08116961bec59d40818102019c30288d10d22232400a83bd0e36486415c872c91ab480c35e8f2091a32d445a089bd154e10dc09382250c63387464f438b871618c237dc8bd002918162e086048ca308940478dee8c0b18141bf8a31145e28e451b898b086e18541e18127235a187e35d87dc8c0b019c27942078636471437d8047040d13ce2e084f3002a161c2c6863f168913ce0fd863f0d6e16e494a8367002a12563758f5b106e1bbc37887b71f122ee208ac327062a380406b4081822a1a3404081fb27de125419684b18192101224ac68d0961024e16d8092807308a401c414b805e052a138c61f04e1123e3108494877f0efc24743b9817a1942134c3b904d112763788604865f0f2427942f38b9e1272171c2e305e50316062832e919f2a1454680ab14d1232e6918d31015632da430c6ef0de229142dd8860899f0aa49d3915e86ef0f0c1da898c81030f5494e808127820ddc06988ca892f0aa49fd801b003e16ec24b86cf23c625a224bc009099e125a2fec3c3076a271226cc2a90a060eb426c85fc919b10c400a48cba80a10140f5827e918f163479c48c383b615e245fd32b117b163421782b285cf423c1f0809d87d2092c981401790fe005a02cc09d00b1094612882e68a6714cc90b464d86fa193243bc37d1dc903361be837f10ed013602680cc9173146c2c984f48a971b841f1854b24e90ace15988370dd61ac495742b38fa20aca420c9cd0b1a0412399cf5b0dd61bb441b87d106fa27647e287328e131c242ef88408eb30df43ac48b586fa30aa458c1490b2a05a23f1c60f0fc51dce30c877284db15ec66381491ece4c0c01d857504da417a2bcc16d285e058a1b3c3c107860d9a138c34504e1061e0c380330da211642bc48ada2ae0a1a455c14902d24eb4025931a9153179488c48a78dde1bc457e489b8bca4ada44bc3c3076a26aa44ac3c30782265a33ec67d0b1a2212449d31d006522361bf8a3491130dfc51a858f145922161e183c1134118fe89d807b09150ef62dc83bd1666163458f43bd910a019442288c9164a2c844d787df091214441de929f0c7d22162c684e919a638da3ddc67d0b1e0f0c1e089a28d4f01ec0ac467b83a2035a0f4c1e903f201ba327d42701ea059a159c67b0e21094687382510b4503363e480cd01860aca31ec63d0c9d139643587ba81670a9c05942fd85fa1392235c46b0d4e008a0e1c1c31ec5215e354885690ff030494c487d8b26260243dd1ad1a7121d600a846b20c61e7c00a4871938e46dc2b9405d80ba12da42bc6a70202120217ec2fd188a0bf442b486b997234542448d3490d3287c51280ab144516be2d7910890c7174400346958d2a1a4c06b486194862924523833f148121765be8b6f01562cea42cc21722ed215e17f8ac4858f2e345c78b93058e2e52429c6d91465214654185d714ed15f62be8cb4909f4aec00a45f3940a348c2f98bcc909b2d8436d8b82907734a450681dd1879089e41d82268afb15f465548498dde1bc45584847941227e42be89fe88df119c1fd85b488cf3a7423784668cab1b8432a4843886600520a6c0d707c20fac0a644a789d2129a3e7cccd19ca112c63247bb9a6a34cc3e7897e86eb1eec1ba484189ba0912419cb95179a07744e248318bb61a3418b80d709fe13023e7c7cf1a6920b637786f117211e4621f8015198e166428087908003377c9cd800090570bd412d48278de21bb45f0482395ea486457848078c2a200628887dc8ffb074437f47ef8bb612023f6c6eb106e1f443ff8ef1215e33fc65d91ef19c51fa62ef8595260d113e22780d68fcb1b841f48fbe8fc73c2c14347e18db21b5c67b45b59afe35d423a85b48fbb10dc8e090fe87671bbc7d7421b977a0ecc60a40398c3e086a01bc0371bda00e46b847db9cb2397c23a8d848f231e443dd8ebc8fb327f42258a0a87eb2ba41fa427b8d6209ea3e7cbd9052e2bc231ac6150c6a42ac314477199ce1dc45de44258da21092297c829213e43b4401852e8f9b008c14184688f974f6c9eb93dc8a7b01dc0fc816a88e715fc67044698a7a11a4760846d1d6511a623984691d9d1f269fc82ce8f8f1f543eb8803107e1bac35986268f771eec3de8ce0897f011c25f47bf80ee0a3a156c2ad0d011ef6217843319711eee218843319411e7676e879c87eb0a0c99a406d87ea01b23d1c7a31b2d1ee637786f117951ede37786f117891ec6497894112de15f44a84495892a1a023d7d0690ae91eb6805881c8f2700ac2228085011602f406581030979) (ReplayFast.packedGroup 6 0x2d5c39481a510c902fe03383c3015608740fd863f252a0054218862d100602fc8b08afa870340e49b841058cbe01ca007c00f06fe26b44c585c1136e041444a93c3112d003e055821d135a217c4d98381086e122c31689b5001e20121c0c9b3067e26da122c69306c9003e3eb800e820b06944d740ab810202ac600810501560204122837d13aa306c61783c30db216142eb86eb0dde20dc61387d10e1616ec607424586fa02ac04089d50786091404081050156306c36c83811eb61bbc3788c270eba2e521c0cc1b0b0e2fba082c37d020909160558081238d06ee12382bc820b020405589d5078604148e389590b9e17046178bef0bf6163c3fb87f910721bac358882e820b020405589d50786303c45e8bee816f05242ca853d06dd02ae04081bb0156131a026c04d0e8902ae0dd83bb010206ec05580b7020a02040dd89c1133610c439c88c722f6125c4e640b78786273a055c0810376266c4e080ab13a60cfc4e6849722f6041427380b7091216ec3a640ab810206ec0558381138106ee1be8081037609141e483cd10ee272c5fd86d90dd620dc7ad90eb269a1bb41128b8d180a125c55d43c986fa02ac04081bb07b2256412285e5002a173c1e489cb17fe2ff42c786ef1eb61ad436b82691806483c5c643d9810206ec1229309002a0df45fc84330565091604081bb048a00541be85b917f62ff436c858724e10f361be8bf917f61cb45f2435186a23eba122c081037602ac2ca81490792177c122944109ba3bb43f4426d998e1d4a0ddc37d04da02040dd887704f602e20ddc26d015602041bb8593017210c40d29219231a06ec61286ef049a1a446184377a6121d4a136c5c104da02041bb438b8b2a1c521bbc8bf14a509b61be80ab010209b49f0875284db05242ca853d06ee09b4776912684db05e41e688cd04d90dde0bc83cd06ee16c4348838a879b0e04416438b91f20dba1bbc8eb06df176c34a4367886e14e2136d219235a30fa055c0810c0e02ac263899b1382125c4e68841035908462cd8576815702041cd80ab040b49f40d292b4818b023c8ae40ab8b8202aa05fc58704f502ae040839b0df645c2040c0ab040a020429485fc81030dfc05580bf040a02045418a67018a2a242758e370de214a452440c5817e02ac441820501020314377865314fd0316441885107b6132c342868b0dee4c0c7b380c4840b02fc93180ab86fe081405580bf0a520dda102c37f017e1814055c37f015506962c7827a815702fc0d280ab10f2043a055c0bf0422069410280ab017e0204294886081571c44410810f0156221a102c081017e0694440810e834b02fc04082050422081c1bf86dd037a06943788a28834b28ec4468711034908463458205840a084412bc3db0dc250340df4211840a02fc040888d040e1e643318a3b09d638dc6af84d30a0d081e1bf8a2e840b02fc04082570dc206f41bf8205040e198c10886f11a92089450d421190961c443fd882110d24b7446742078dc206f41ed86850d1e1b8c42585d70ff60844103420586fe1b840de820511ae291a12bc0bf01020dfc50c8225111243aa108d3031ece095a103ca2125ba29e2102d25d215e0dfc54240bf817e081436e8207037a17f2103c2050d321b7405f868b037a081c12783db0e620f64456869105f20c9c14a8e3512f2035a103c367040a02fc040868b04da4604410885c840b02fc10889a5040e0812108c081017e084437093c5037a0dbc1c583cd0b0a100437887b711522efa200d11907b61c44410840305f20c9c18a86a112f20f8467d43cd8dc206f41ed8d2712ce2bac6918bcd0de2458471a880f05f204d48068401087634921c5c329099600542c7896686df1b840de836f07160f3437886b117ae2ecc2ea86ea879b3d6c38886d71042232a1c5c5f30de22f321b7d1190b9e1b840de83db06521a142658401052a2ed44b34211817e0204161821086cf02fc04082c3802a0aee2c78b6e842302fc380821104db1bac7ad883d0de21c4c58093c105f21a845be4211817e0ca40ead3c10e023d6c3788b00817f02fc10381d50dba1a642ad81bd06ce0c6c1c54207a78a216c08741d5817e020410287bb03a908162ad820683ab0d9c1ea81bd2782489c36a82f909e21bac412883c817f02041e680bf0dba081433e824f07b64464398836f0d220754981935704d9081605f8699040a0c6c44c4205879a02fc04086dd037a01ec3948b56817f02fc1e68205042102fe1e684bf010202fc37081bd05762b5c659888517610aee04082bb017e0b0c44f810e858744642e786e1037a0f6c1e68081044a1ba487482c30de23ebc79086bf0c2a10dc5038cdb0b7609a468542c39042202c5e88bcf0d42185431b82f9047222b205fc0811672020443293c1037a0be405f86cb09460a4c55082250586214c4db4865954208945b8886515fd221630a82251109235e4019160910b1bc47d748658de222ea15dc3cd01020ca49e080150b1e163444284cb113e219449288d90576254c2dd8930910b0f3419480150b0e163c9e0808100f626dc46b8b390862221246bcae511a31a341b244bf8b1e00521e6c3cd063612fc34c88998ab60e2e84c840907be1a5c1c544bf879a08441e693c506360d8c25f9324879b0f3444c86dd037a43ac1128753155e1bc42eb8ad5153605241ed933c9133)) (q (ReplayFast.packedGroup 6 0x52c1b181670c1e17d41f0930686c70fe4099942900ea21d2113c1a70b7a09ac4e082270a990b1e0b1860f0bea46d4163430b9f5a111420b908e858f00542aa8fa5097a106418c4227806e02ec08f9308834f00dc05d811f261202ac10e90eb0a0e131a08fc59312b2171c055811f0dfa089c0d3411f92b2073426d85930a36052437380ab045208ac2dd83d30bda09ac08f80150c26104c20f85010f3e011c03b82d1061621620d3d30304ea4dda08fc0330322047a05dc0bb06c6172c16340bb86c602ec26c83c906c6069a1e4c68501770d8c05d8759006e1bac41b883d0ffe0f241ec821d079e027c39989db03be45ea1e7c0bb0dd620dc4e087110b32358a1b1c5c906c60db62e380aa823f0d1c0a0812b0caa047a1b1c87707f90c16342823c850b0524102804909de106c7b682bc85074cac52a82778e5a294a01bc2770d1600dc3334277806e19aa121c10f040300a400c823280b30cbc160833f14a500de01b80590402197c2ca814b0b8a170412182718b8602aa121c22b050622c42e281328403198402c8037030f1b9c2ca81491dda177c2b94095a11e0d8c1744059a78a016401b80950f42036e18f85cb0b7a1524342848104d6026c293872e812b00dc04a80590cc217cc054c24f0292486c1a286c70dce0e749818eed028a0fa4052872f05ce116c06b40a58456080204ac5c700b300dc02c87a1012a1524347868d0902078c04c807710ad010e1be804280b300dc0a480a5012a1b9c330824f24360e74363834501520c3c18e8281050a10fc02c940d01b502a63308037014a093c0a4921b068a1b1c373839d26060fa40548287071201dc03a80db87c2061a054c24f24360d14363922326121b9c10e822b0152036c47382018dfa061a06dc015119a4d64359936a81531c8487540a58b92025601b80ab043a09dc997809513824c248754095a6061bf44ac4037806e172c200403788020d4420085c5006d010e219843117f100de05484cb0b3210fc021865f0a0221dc372824f073a10040c98015028a090c14280231e3a0164a01824f087e1e2c011825d056a184c22b843f0c5e00cc1008271048202943b280370e4e036c04a8d711bf211d46f940db919a010406d8df284870a1c1c4856c8153132c2cc843f0086197c280887708020a0414186e5049e0e74317825d056a00540a284770f9a1e2c16d82430ed23ee43cd877d1eba1f6c0f680a90f460fa4a01871d03c102a616d83f1079e02a4182426d849e051414d4043880217142658043034f4f843ac83cd119a13c2021c4cb0b324f8433087590dd620dc1e68043034e09b42b1836c834f132c330831f0eb2100410e8283097e0d0c13e81a712d112fe9f086eb106e0f3425f804306d9132e2e48401a78a10021b1c27722e60d8a200c4010996170c28f45d5849e051434b8699085b10b406b86130136130228fd3e1015608741e68507097d132e265865f0802147c2ea85f380321e4a2eac4cb049e0514372839d241e100434893e1091e15b4143831d03fe15e4099942d003a1d122b6c0770535147e9f083eb079a141e0d689cc8997100433084d9099513c6375925f106e46543e8837d1e6e304a26cc0150d0a170c3ac93e10dd620dc3e884d9223e273439944d9a32a0df48d08c1289971d6420093e1015608741e684bf0086273225fd3e121d5100620085c70915126603a841a891f27042a6448b8156087400a920f1382478487585870d2246521f5c0ab043a21dc875414587d60512200c5c70b8221dc05583fd843a1d6437588370ffe0f62163c75901761bac41b805d06fa0b1c3ac86eb10720de493a82a90fda22d41ab884a86e30f8c1b843d9a15e1c0c87543c9815608743ac80bb0e8e43aa05dc37d01750e2604483fc82ff05fc1d7436d877601745c74207801e17141b6800f07120d442e48206878b1b7c349851e8713003c2e28388877b212c9368fae8713003c2e48b27001e07bc20490f907be0db410381150d260e22103c88d254e0cfc1034389801e43e41ef81ef08124a541b681150d2e16fc2b386c30d990db62e5800e86a30c6c7ca4053840a014a172c4d904f90b2e1bf8498840b00c48e5405d8de20db2007c05d040a49f425f800f0b8e01748b88607001e0b941658691013e1cdc10e8dd0859701744cd82ca85cb01744e091710597210c159405d840a0d441ec800f0b8e0d44102800f278206f41ea929501f61b2c36a86df253a4f442518f3105ca0e242698695077a017437588370b7a062c01682af06360b2c95384bd084e42521dec2e5064616f491e4351801e171c1028b27001e171c1a888a7112e43ac7ad884b0d6a1f4c112835b1ea61d0c45992a70cde2d321a8c5bd001d08162e1800e834b0d4442a40ad8a2209a204fc2a9015a027c04d848f010a0f14a10869482b31c44874822510910086017818a801f056400780ab043a2ce44d883c300422c7a0acc00f26f2003c0d28207115e05620d2c00f015608744578b3d215e200c41e8f5f091604bc59a40bf8ada4422007c37d001e02fc1e18205017e003c1e186070d221b1430f85c122e102fe00780ab043a0f0c1bf80bf10e643ac444848b0b820ef205fc3c30156087405f83c906364f0400a8431034a3c843788afe879302fc1e180ab043a43ac1e483d9837a1b7c5ab43c980f602ac10e90eb002a) (q (ReplayFast.packedGroup 6 0x209c0c488290b76200c389819110fa06ac218862d043a06ec03b804703fe0002118c0370b9246cc00a803b0d22052c11485bb00b21ee412681aa84530d0c1f18716844f46cc4178755235a4fa45088d2b18822f744a38d1a83c30c7c32f910f00ee171c9864191806e17248d9824f0076109c81c862d043a06ec03a8047088606448f684130ef609e48bb82cc83770a1c17c9219198246343518d3c819308741de403b8b8e172401b899b002a00ec06481c10d16483c4cd85bb0375070609e81cd08b20da20ddc015035610c40b4c6910087010c41140c98192266c00a803b82b200ec2dd86851a3d0566280866100761e346af40c98d1616ec00a899b02b2032443e81aa8193266c907824f028a16ec3dc882f0ff220a4401801508623c8410e80c90af615b40b440c9993e03220d5ccab198632d4657879d034505664cd920f049e16ec3dc882f0ff20e040ac816902db01dc13641698fc605b20acc4270af603243488042807702ec0ac803a829704f428d859310fa052c45541599052200c05d90af044a2b742188ad280b3325402c8d2a819326a45628aef15ba189456940bba4e646b457940018002486450a40599a3632fc68184e7034501265e9833d0731010e4139272807732542188cbe806f016400c8029006e032411880bb006e016406480870086484444881591bba05a40d58049007615ec8754049806e016416580488357033c0214169808603242dd81690b2600ea0b4c1ab00b105661bf886e8193032401b8059008607ec06580bd096103260b48059006e010c00c8029046a032c05e808b010a00ac06780ab088a12f428483290192100a024c0872422224400c802902b2012444e4159846a02ac90886d90dd620dc2de81588357032c06381a78bde44620b4c059006e006401482350b920db20b3c64b0779057e127921a82bb191c338414d87b61cc42ed86331ff1047e1ed8450822f035c1eb82f5260500ee0a483db1ece4c0c01d905f2759018608b83db22320f840fb83b680b3043c021404987820ae2021c0430b86018401b811b26120df400a80490866047a024d21705722af2021c03700c2046c021822f00b217140554043806e01840a4813d0086266c055821d046a43ac2bd80488087171401b806102364c24021811f823e1acc35886b50c4e201440187d70a6620a209ec3450375046e2e3851b0b2617240a486e701560124811406180c2046c141411f8dd620dc3ff87d1023d018608d803727c201843ac86eb02be20da030c13d0be2046c9f080370b7200549078aab06fa053441b86eb0db201849728c0a823f047c316413d823600dc09e815c82bf00541be87ff1f12057a0aed3e10eb21bac41b87d10ffe00541be815d0366057e60892dd157905766068ac117da08949ae414d9556056209ec03727c200549078aab0d2219341be91c90ec6302a08fc11f0c4d046e2e3811b006e4f841e68753035a485a08fc6bf06fa08941ad85371579046e2e080370b92266c1f540cd81de028a01bc0cd04ae00da066c0cd048600da066d3c5006d02761238229051101563eb9248806f00dc04e811b019a047c0a4813d0b2a4cac2e08a530b1a10cc762814d0f1e01540188459060505363278168827b046c160809d023e4cac2c7814d14a61cd409e414d85824cac4ac85cf056e171c197411f8236295408f85c32656161c36c832f0706155c529821d0b9202aa08fc11b14aa4cac13b811b14aa1b6416085852656171c08f413d8d2208f208fc6eb106e0cbc15083570aad046e04e868b013a1b94127839d04ba00dc08d8149030e06ac98182bd22a2116c08f808701120064042808b017a142437e8959061612f44738043007e3a147468ff31c8d047e0f0811e8237046c2e2811b013a170c245411b8236172c08d8877006e17242cc843f00863b1208dc09d0dca093c1ce803710ee046c09e859902ba17cc0a6415d851a39dc03a813306b638820a6c24f0dca00dc11581e1057e4ab48348343091d04f62e3811b8916027205dc5c504e1027604e85c5013a02ec2e185c10b2a052c0a480ab228e22c413a82bd0bbe4db205dc09d0b8a02742e180ba813713ec04d831d098102ee05d80ab043a1d649f0804326b102ee2e0809d8236172404e85cb00b1027605d809d0f42036c05d811b013a1e8412e85c9032600dc15a85490ad612041fa843f008602646fb409d8236172c08d8037013a501c47385c92612140421f8015008609ec76084e90e41027605d811b0b9200dc9848501087e05242a1809d002a010c7628e271d82053409e8ec721660f8403b8554827b07042628f230279053627684e70745010e0218014823f0af424c828c823702ec01b811b019a047c0a685490d1e1a3427c855c829b02ec08d814d265e09cc7b68250829b046c05d811f0b8e294c99584330582162c4e082b2823f033402c80ab0b260a1208dc0bb023600a400c80270056021404580bd0196501c3d089c1129614240e6844506ee12f4473411b8176069c06d81a7006e02ec08f81490b7a09ac08d82270cb2059c0ae815f029a0c2c00f807502c60a442fa836b08be00ec847414d813a057c0a482c700ea05840a684dd211e14c4291835505d1057e859855305cd057632c85bd04d6046c0ae815f051a092c12383e1029a034c26e8531285a1a543a241678292) (ReplayFast.packedGroup 6 0x8a404e8433020a03845ef85b30ffe308c05a8ae681c3340c92a8766813b339457180ed199901360098001006e013404e80e1063e176c00a86850d1e1a344188481085a1fa4079831900ee026421f90d10b7211bc6788c1518124fcc08c8c4281c302740268013000200dc00a80b701c60382082c4331a1209bc69d40e3802a10cc01b800100264a44071809b06de209c43d40e38cc210fc6ab80c881c330546728ce9127624fc5de8ccd0de2112c8d68429086a051204ec04d0026038418f865f0d06170c0b5809d22ee01dc33b40e1849e004c0c3804d000200dc2ed85d5002a1a5c34c83750c26035c03b8287043a18b440287ff0ff61f5c41080e12522212c8d086f102d10386674888f19410326790884b06b61fec3e98750809b004c0008037009a176c00a868f0d1a20c418b80d7011a01dc342816b019210cc41380ba81932b8c3b882c519cd01d6287857f24ad013600a804d0002004c05b8037019201d205bc0b70e11032601b80c90de22f742d98bc2819310cc01b80ba80eb33945718885177901360098187002a00dc0008075019200dc07086f1009903862198bc30afe491c2dc8bca809b10cc01b804d24e62b9a026c433006e15fc92380e1009a16e455f40e18b7230b2064c015086634242bf92470b72348203acc1519d22b8c5de82251022041a009c10f002501561e083b5156d010e21991ad0ec61624695403b8652041433e816b00ea08d2009c037002600ec00080a524ce010c34580db019218541ac83bb251e121c6044043806e000401d80130312038c34587d503e2032201dc013006e00ec0c8868b002a05dc02180db01c201545e98cb50de216c202ac43300a903862198d2b17ba162437880e0808700540bb80370d0a10cc02141918076004c000803718ca1a3c0bb868d0a922ef418b80d70de201dc0b58ce5049a328434280db225d05ae32f910e824b0c7c127865f0a3a08ac144403b8076210c0008013006e00ec1ba8ccd0d161a146728ce70db61bb40b585bd19e100ee0008013198e00dc01d868b002a0494695819119e9049602a81248323112c36d8f370faa20248894125806e340c79b87d50fa6200c092403ba4321a146734013806e0004009803b0313210c05241458db61854378916102d63ebc40487130a2a087c31c829f0e0a1d948a540ed889603b2024c04922b103b636d82250c6900ee0a2801300760004076416b8c2a06920b4cbc30452341a0accb9b0452310a09ec50f06a647d2076c037027a05644218037182a33746328ce509da18542de81770f72335c2e58bbd1f5e42844fc835b07f603b20acc13d0cc2109c4218cc70b3233746328ccd19ca112c27687811da23c0476b4145849e004c01d8001006e051499780a9027a210c60a8cdd18ca2b8c5de84ed06021d2a0a2c0130076000401b813d108633746328ccd09da068c2de8cd6827b47dc67441098c420fca026c22506024502009c001006e004c03180a5009a0192071c065014a03561ac83bb215a308a032c3bb186901361dd918317ed004e000803701aa04243308013009a30d46958065093a05dc5e940659a56321c2cc8cc701c633d2026c065009a46b49044013806e33746328ce509da004a084c001006e042409e8c8725221a44696413d80ca20a440187610277162400a40658d721aec032823f2491042690c81078d22339a06ac001006e34bc6748c9901aa015469d40e39d8a112c90e8ed080ab16240708bdf0d76015440240d5806e34bc64c800119d2162406a80e1a13e0d6c29740d58de2483c5f140c987763102052c3bb1829018e1dd8c448093207c031403b8a02000421f803b056a097401b837502da0164317824f1cfe0324024932f0e42086c8e980a507764a3a052d0950f66208423e86a507ee038a024c001087e140401b837502da016412780c926060f1c0a486c71c4a04f42a18e7f0dca0e743178d550076097442588450fa63edc00a920f014a39bc10182410ed2192409d810702124d940249249177903262cc8cc71d7901663308ec0809b20a442588030fa62f7c8488ce4807700dc000843f0a0200ec1ba816d1aaa3af4939849e807700dc000803b049e00542cc81771556056201dc501000210fc01b803b06ea05b4760403b80722aac000803706ea05a433040398dc20dc2000c5c1021e171c000803b0b92013418f86850d1e035401c8149027a25642c983e122ee01dc16880e102d500e62e4804d00720622026c039000204ac09881210076172401b8059028a04f40e68033083e16ec89089c10ace03240264145806e172401d803900b2140400a91b30cc205b40a28d5f243220a421887130d3e330a0b6c79d1a5e1db464c414b842e1f2202cc50100b207344ac8593201600542f686950cc201dc3cf4059802a08a48d985bb00b206443dc824c8073171c34585c9006e00ec000813102560afc01c91b30382093c34888271052200c38980150b760644218862d043a05b40dd40398dca0d0c01c81d88003171c01d800103c2052c2e4818981aa00dc00a86850b7606442188188832332ac65a89f3176e32bc2e8871a8313209c11340018b8e172401b91b3002a14041188001029619840a29219086216ec0d541459982463450a8d07188634f427385831abe103a000c231006e17248d980150dc2093c9078145073a))))) (q (q (q (ReplayFast.packedGroup 6 0x509a08cc119021e00041e54119806a04642ca81490a7a1fbc05bc187016d046601a85c50231046e37786f10235046600080a125de00d408c8cfd141a323c670850f024e15fc8fa81f50dde046e5ec875d1a2904662e080348143053401a40618dde17440d040378dde0e4201ac015000200dc01a84b5006a018401b4039821e041a01ac037014200040878a91006a1a2c0bb91f90dae046201ac001014200dc0878a910b1e1a2c3f091f90dd620f4404811900721a1411c80350c6e186467c4119806e163c3758837000202840878a9125de1a143268710820f0dfc91b40d586fe2a2201bc0011a5200dc000837b021e30f201bc0d5020e1a3401b85210bca1524345908f24023e9422f85bf0ebe500201bc1070b761a3434584630b32331c0008af119fa34cc67083c108961b6c6ac8685006e34d2083c0a1000234da06ac001151602840008af11a2a34dc1e080d50b061f2c67e81770b8e1a2c34284e481ab0004578868f0dde0f0406a8ce10a22041c50681190a921a3406b81e300ee07cc2bc411999fa17447a885cb1971041e28886ef0b4903560008af1021e1bbc1e085c9000230f450685c703ba47c465c40a181420dfc0008d2901420004276825d0d3a19ac1178af104420bfc1e08d492141028605080011506028406a806180c200048c3406180c200045758cf307821b642c38f5b0de214a45e640d58142000469440a18142043c39280d5020e29540bb84850de20df451f41078b1e13b436c839681ab02840008a8a8193000408d919c816b28342e48ce08143043c064858f00024bbc05081770292046c06a824f02be4c0c19d83c70d22193405a8ac3187208645ca40d5800205dc2c784ed0d3a19848fc86d71eb612546af85bd0a01028600092ef0b1e028490786910c9a175c05a8c1a81434bbc2c784ed0d3a19848fc80a10eb23d7c7ad883f1abe1fe473e86011ab60fec2258c1a8193043c27680c8816b13b405a90a08193499c0008c3d15e20c04050920f0e962f62050c69d0cc242846af8d5101fe0cd201bc6190279000600080370142021c00c8027010a222c100822306f623f406485c503f621b40ca85c10265032601b80010142222c1bd88fd010e4844470888b04460804064910711461a1408c89868193248c4b780cb017a2624335850909da39d2050c0a10b8a000401b810f236611ec06a80370002043c00a8107260a049c21988d504464a44064823d0de208a452641078b82028206ac037000202840878015249e03542e09305024e10cc31840a18002043c050803702b2041c2e485cb065e473c0b4837b25da059c5264169a39e2e6c60a81678de204120acc68b0a95041e000810f0142041c342823d0dda00dc8d9868f0dc205642a4868d062647840b3821d0a360e7c16741598002043c0508685047a1bb4160803708f629ec0ac92410b76059a0acc5d10a2605641bd82691499056652e8b9b04464da496b910882330a5c2d74107814200040878037249e499c8f0830481ab289c1bd8ac4814b28540938ce681430464083816902f217241c28001058200dc0c48357077602940bb8159014203520c4c385006e0624111837b23c205620c4c5c9000200dc1608a7306f249dc0bb8a8102de218c53d417982d2000401b91cf058206248f0823d03220dec5cd86f11f5e18540bc4191949a1bc47d786150d222a3a0c4d1cd0446293402e882122b200520b4c0cf020f04640008037021e0b048d9847b020e05a41149277047a05bc37691e104460d6c1df8a5c82d3000401b818902cf000416080372366059c414884b0446200c3e98168820f000408782c1006e46cc08c8107045208f400a92190b8e10c41974107806e000423d91b3020e06263788a4d06f62e6a083c001006e20a4401810704460dec84190af047a05e63488c40820f000401b8a5d149a041c2dd8a80820f20bc3f386f50eae05d44a38fcd06b629ec2c9810682d7088c1de416994e606cc5324167877a4fcc976837b024e26520a2c3c324d505060938a72823b2b8c09389a8823300dc000822f249e043c19882fd0cd639aa083c1671e41041621b80c881db10cc80887b325ce11f2071c17526c903863d587a8817f1cc40d340b587f646a204ec431053a114a009c5c708861502000c0010026501c44893c50026000401b83bb11f9010e1ed93028027000401b80130086260c30a809d016a05e43d0896527320eca05ac5c3125a260c065802b08ca25444918411089610c46a991ac813b004c00080370086032ca0388e1067a1fa44c189510db600ac06584650c2a022c04386611246112c7248ecb0b72167c4b24043830e2544a0388e112461bc419e80431282143c2bf85a5249621b42e5892c80871bc42dd85c512ca21b4289826902ea21142e78fb7023a05c2009c001006e004c4c1940711c21bc404e802b004e00640148923129607340218940813b254436d86150de20cf404e89650b7625043d8813c813b1b6c2fb40138d1625bc4c489230d22261c0cc91e105f208741c49398800300dc0098001013a019c0fd923100a902760098001006e17148d9400180260534000404d844a02fa000c013000200dc02683430dc205dc1f1920f00721f941b98141013a176c3ae834307c60ea490085e101ae091c3428831055e0eac04c818a813b00541f186e1273e) (ReplayFast.packedGroup 6 0x16e435781490c221e9426e8577010200ac75b806b00b6020ca0f81f9080e3bfc13087a30e320b5c00240bb8d5e197c0a48375087e355409b82df08d61e9426e85770056007c75a81fb03f207a48d980a310d60b5405d41379cde056c1ad8e12819b170c2e085c50b721abc32f814906ea10fc308847908da02040118e6d02b60d6c70740818d5e17142e186110f4a007c06686af0f4a00ac2dc85c30aee137404085c106ea10fc16a81370082361c9198cb8826f184407a825e812709742dc85c50b82170c34e81370d5e10fc32f83751d8639cc75f8e9b029211e42368da11d6204e402385771d0637d40498eb88293323c62a89ef18ca31f464a8127100d04de2e085c30d5204da09ec469191e31544f78ad306ea1d3a09bc43f06ea3b1a092c019004e21b449689410266049c3d3411f8002471a08dc0010cf22d8208cc4d103ad045e37e90f8821f2e241038b7c820f18cc22740e7a49e2a2c1108af081b70be47b440d58a8a153c71540c980022cc205fc001145502e631d8846816f15f465040b59d3e36a41338e86816300047fe40a981de482a050c2070c0d026e1ea82e5099d00264b486cf0011025630b86ed1fed020632290d0808717242e39084807703ec19b4035868e3d0a000c03b006a000447a837d12f900ee01d80350002220c1bf897c807700d401d85c5010e484400088db12fa219c48b934d106e010c038894880871b648ee403b8102093c01a8087242200a400088db007625f44b386f1076a25e448b84ed012a010c4a440958db21d0405889570b7624d2040c09500ce00d42e28019005200044be82350b86020204ac035010e484404580290002236c4ba897d076a02540a493c507b6228499982ad0ee625da04ac0350002259c06389490b0a3d7c41b87d1019e02fc43385bb0e1624d203fc4ed0aa1016618c82d480731ab407e4035806a000401c8001006a043c1e5403d841a052a01ac03d006a01fc2ca81490a7a1fba01ac059013600f403f8035000202548c383870b92049406d858f02ce47e46008f5f09ce10bc41b883d107e1f443da87f90a7611f4985812100d6230a02cc0950136000401a803d00fe04948fc9225230e0e1c2c78f5f106e20fc3e887f900b230042fd85cf12b2059c217906c812b00d401e807f118a01cc8ba9229039205240fb81170d0e1bf428c80948137026c0c9803d00fe00d40008d29016a036c6478cb9014234d425485bf1a290286342803c813700046948a0d021e30f40ee91b300fe323c02c8cb90136059c3e583750141026e0008c8f1972139c05c4059807a00d406d807e807b01fc05b80a900fe052401e80010a02026c2e4843f021e2a448c382ab1802059c0ac842f117a016491f871e813702a401e800100fe043c54891870556489404d8c010b1e22f4285919d0b7625640bb91bd0f6e173c20e88328153172c03f85c7007a00043e58035021e059c91285bd015246f48fc85110dae047a050c3930c4900f603f810f0142000461e83bb02920e3c6948cb909d600d415a8c8f0a02032405a852b22fe1ef421f8d551c4a427c71e803d1ead03260008c8f187a0eec65c81dd0172059c1ba843f1aaa0f4205cc5bb12b234542e786ef0bfd02862e58001021e171c0b3838f141a049c61e8d29141a077464787cb09da18043fa87d10a6a1aec06a409b87860eec4ea407f806a01fc05085f101720c7c12e82b50002041c06483870db2161c04d8c010bb61a3c34685c1027a1a2c342848102ce10fc18c91fb08c613fc03b92bb085e11bc23385b50b72112c3ea8f471872309c0db80e7101e0b6433a409b80fe00d4050809b0fdd041e01a8067014302e4000810f0192462436c85850dd620dc3e880a11802041c91285c9109e059a083c00100fe02e406486d90b0a1bac41f87f9106e0f0c21180150c4a1a1461c40a18172000408780c90db246242c286eb106e1f442e580a1244902e603f803501720004647831f020e30f42ed868f0d1a170409e868b0902118c216831909fe01dc21f846e820f00d403380b9800233f4694810f187a0eec0838cb9023234d4376882f0fae1fe405c85832576189405a41198d0a01fa083c00100fe33f4694810f0d1634cc36d85cb0d0a0e1c5068d35089618642e38167024e42b491587d480ff00d403f810700ce057c00080c902ce143c1c381190236300421788c68237046c65c8c3d077604da0afc5c1020f041c03f815f0069059e8ce8ce082bf00042808cc70f2216640af86d90dd6005441b87d1278a467495d8c0082bf10fc6798cc918d64afc6534159894e13ac62741078b92000403f8501021e0e1c1c780c92312129c2c1810701920e1c33091fb08963b3c85485bb1db21744926411f824e43c208cc2a508e501fe2e185cb0002043c1c391890192160c1c784ed0b8e166403f8107a41e1a4438f82952392035203fc5830cc201fc76b844b1cfa3b4206aca0d230a30f2064d19719f901fe66f8c372102282a01ac001023201fc08380d5029200d42ca853d0fde00d406a807f030e0004977803501aa165403f81190002032415591f90cc2163436b811e827b1a3c418411f9ac63d6a06ac0350232000403f91970db20aac2c392ef0b7249c48de40a18b8e1c2c8ce407f806a01fc00080a10232035401a81fb2462199408f83db0f6e10ac7fc40f781ee)) (q (ReplayFast.packedGroup 6 0x81c19f8433022216f40f087c72191004e2e4851b0dbe008c01e803f008216ec02780330002055c2c98013021a010a027c20d0c4602ca021c157069a089c08491da8027164c0198001004600fc0ab851b002501063488022807b008c3488001004600fc0ab8041253600cc36f851b0b26171c43e803d021a0d32020c61b0c46164c45c820f07e500ce2e38023000200fc01986850b7627042e0804105f208c43dc816d0471010600e812d003a006402040338046171c2dd8221130a0f141908033012e0102019c001004600fc0ab8023130a171c2dd8221025600ca01fc5c70b92164c2dd80230dbe1a4c26783e70dfa21c409b80088047008c00085c90c0e039402140238b920004469804f01ca16ec011803f063a02c201fc5930dbe146c01f814706c20f849ec80d6807f164c36f851b0ae60d841f040238b26013c02b85bb01461b7c28d8041004601dc2b985ed007e0f8203bc6df028e050c019803f07c2035c22a856e807f0f94151802080471b7c28d85930146013c02b8041007e050c01980fb082615bc011800105aa08cc29f807720dd03ee02780570b8e028c01f80c10186010401185c1000221f40a9810105aa1404119868b10ae0a3a01fc0a3009e015c02085930b8e1b7c28d85751fae146c2c986df0ae6173c2ba804f00ae171c2dd80c3014601040118d1f01ca170427a82d103ba116416a8293074201ac9cf91b3002a08cc09883f5020213841268d29107617fa011c04f01ca164c2e0851b0bea183c01f80fb004500fe36f83e1203615ca011c0a3009e015c02085930b8e03942e084fd0dbe03d400a812b00660b4416a803f05de13dc83480228083007c8c788b8807f03d40608593009e015c2e385bb01ca17042fa849b09fa46cc05180010a360ad40108293002a04ac0898033075604c401f8413038206242738ec91da611c46d5403f825600cc07a80d90b26171c43e844d0f3e11dc0a88459209a1984333878b0d3a097416d83090efa010401f901d03120b8c722413199721cec66040e5a56e0f542f285ed0bd64a741b0831107c207dc3f940a3809e015c2e3812d27ee028c07787f3009e021402b812d02560392096c085003e014445c412b805e07e445c40e5810a164c02780570b8e028c07993f7002a46cc2dd8d1f03ea000401980e5082611643cf806b1056199c143821d11762dfa072c59303ea171c2e085bb014603cc07780150dbe000428d856f00463cac29f906e80af164c28d801d00620d2400985bb0259013e36f851b009e00742e3803c809f00042c98057009e021436f851b03ea171c095887d09ea03941058796825702142c985c703ea1b7c9c08051060e0da444940578dbe146c42c404f8dbe000416982d100ae21f42e3804e80af04c42c985c10dbe000428d820d15d2171c00a8233063e0a0428085d30f3d010e36f80010a36171c42c804305a60b4418d80570256014a02bc6df10fa013e02b85d28087171c027832101e2010c43e404f8b8e1b7c28d8039059e002c02741138dbe062c1d3802f02264e0c31e4021895600841d64239a142056211ac31f0161088601882208463003c08f4227828646dc01984390012083a110c623054e1034340421f8de21bbc66b889b177904960e581248437207490e879e822700b400d8f4109ad043608683f3022507e60fc9382820b0f0c082412f86d6124a050c12f000202845ac421780022d62109c0150b1e084a00bd27724ea48040e880168427494400a42038c2a1592100c057204507f65518207155107e62e38f0e83eb171c02341f380020dfc5b041f1864210220f5c001234d042630d810883d3000433c411180024de2075c111228d02fe07580be83c71adc42641e180020bea03ec07d0f11077629187ae83b30004980407180e218fa0ebc0c1077107360008b7c82bf057c54941c1800249f20ddc1df105106ce000888c83570004103927c834f477c71b84a11c95055e9ff8156834b00045c4417782ee2aa20ccc5130719065627384af1cf6114a0c8c42f0029062630382fb073612245c34187800201ea0bcc001170d05de1128b7e82d307f40f5829a82cf16f45b6415f800228ea066c0cd02b3000411d4137a76a04da0a5c001169105261758332827b06f4058413985e6084c73141378aee15ba092c4df01ad014e100805281d700041039262819b000410340a980024302040c503274e12da035c001170500163d6879e800700542e185c1087e18440fc86110b86171400280ab00d61704040879f08d616e42bb80a909ba1aa40018403017700048b840a98f3e11ac26e86a9015602a42c692cf03f2000c201809380020e6a040c01900561de422087a508d501ae574898f039d0016002821d0b8a17042e1861100b60dd4035892d13e6328419c81e9198101ae2e085c300b60dd4002821d0b721714308808103f646cc0358127242a21b40f480a480d7319466b85a100d5020e4df812716a50206968808126620d9c50186bf07863874315408180022d4a035d0cd08a6339c3418ce480b700045bf4005800a02c40fd8610800b17142e18611000a0c7c0b986a90b8210fc2dc813d09ba15dc092941f062d00162e185c1087e024c2dc85c50c221abc32f8375029202ec0668e71000a008c023815b05aa3cd408e8e14800b17042e18375087e3a640758e710b8a) (ReplayFast.packedGroup 6 0x434426e905b00560d9206ac0210142007c072809b015601cc081810d278a08ac06a85d30df2100a087c0150efe0584234410d839e081482d916f0efd040e2698fda81ab0c6c1ff80048137008404d8001003e0354868905b0dbe082a06ac0211c0602fc17b80d50d2642642ad848c81ab007c039869b09be081c01085c701ca0284147815500ce05842b8931f1db63b4406a821681cb008406bc40901370c6c05f40738042028403940218042000400f84f280430004103801f0e02005401082f90586026c37580bf107a0ca438991790399026e1038b6e8043000410380150576007c0008207134a075200fc0010136007c34c806d0d22035c1ea870f04c6178c01040d780da081c3488d130136269400f81fd11922c04414880f0dea1e5414b873d00d21acc2ef810e8137007c34b869901360f6c2ed81d7130a035a04dc2071182007c03cc6970dba05a420483110642043200fc001040e007c1ea85fd040e1a2c03687b7022a005200fc01f002a1b74000820700da1a2c3488d130226028484c855900f2039404d4079802a0004103806d0d161a446898078803f005436e8001040e01b434586911a26044c0b8801f00f317f408a401fa13201b479480e50bba21fc81e801f040a01e405585c70205044e4d2811481430284089865f017d044e00082070142005403684490f6e17f40898115839a12145b74113814219ac224800100ce1a9a086c5e3098502863308667222a000419493c1040e4fbc05088d10425028619493c1040e2c040368329040e100c1e38b6516f23d7c41a8fb701c626e2036c0bf021a02840c385b90b76045408693c5040e01b2050c5b90066044c2f2813101420004383812d0dd504c62f385e90c6610eca40412d821a0a5441b81150bfa1c4208ac1130bd2179c00080bf022a3e52095c299017d046684c80048227043488c82070b7216ec2df806d8bfa26e43ad806d1695043e0508f5a821b16e41ea810f021a048c089915f05e2428c2de80aa82270f5494e80b30bce044a086c3d5253a02cc349810d0bd206148ad411389aa0432087c3d5213202ca086c6332781042602b81d104a5040e2cc840a82030c949f240fb83a20ec207bc20d04020bb42a040ed81760ad4038821f07820ad442287f101da03dc95b926507aa226c09183610bda00860c5923b004103de6738bbd0c823382076c21f0782338411288bb0d2201aa064ccc115ba0a5c5db40bd8c12058a037c25d017e097400080b10202000412e80b101ee2aa403785bb16a6032405e8323034a03b45bf40bd80020974058806f019202f408181ef01f626fa081c25d081202c2080c10116ed03de12e80f700de02c207bc25d000202c41e080bd01ed040612e80bd000217144df83c300de03de07b80c881f70f0c07bcb7f044616f43868b42817b1bc405980a280df01bc07b825d017a006408180fb0dde097400080bf16fe03241118109021e03b45a985c9137e0f0c080864b1e4104260008b7f0dde04244df85c903de2d4c462843324e62aa2084c00116fe088c37781930786042409080830b5a2602084c3c30dde00040b58b7e8207097405f80010b8a26fc1e180f716fe088c37785c10106040605f8001077a2dfa05ec25d000202fc06480bd0b0615fc5bb85c116a502f612e80bf00022dfc11188d302022d4c2e0806f04ba02fc064854301ee00045bb85d1017a3b6c73b865b10fe08140029049207a046440e40bd84ba02f2080c25d017e00045bf82230ece0322037c25d00de02f632b866a80df097405f810100e6039c064800116fe040c12e80bf020201cc0008aa9078203245bf857b01ee1bbc03785930ec62d4a037c00104ba02fc5bb88d300e6039c11780f70032174473c887f000a0f7c1ea806f160e0ac45c380bd1cd1040607b801504ba02fc0d2825d017e00045bf822302022ddc081c5970b2a2d4c3b380188203097405f800116fe13b40768b530b2600640d183c30b9226fa07dc00103662dda07bc00106fe2db2076c4ed0b1203b2070d3d10fe5020636584a305e21b7434d404f87aa013c04040b387aa0012056c01500e6057c7b493c1150e293427686f10681012605f8a3c800b02c407d840503ce100c000800501ee02b42ee86dd01660c4405f806b003203840d28b770d2605e40248014815b02c407d8101000a02fc06590f90dbe04f40518013037e21b405689408203001405f80cb000203dc5bb85cf0ba21bfc36f801881f703840588405080607dc0a440f7a22202c2070c0b100025014346865c819700045b640bd852e2aa2051c001160d009e0008b42803300040f98a32800b02c405181e70c8600640fb829b000a19a405880a303ce190c29680198056032c22e80b1017a006403c8001019600ac01385bb014607bca028133020600542de844101c2217c09388b2800b16ec2dc80010c8616646638005010e022494e81a9114900162dd85b90162190c2cc80a303ce07dc14d80fb0202134c26e801501ee0012080c46304fe46d400a821b01ef03dc23440fb880602c2059d29d116d028e20280b081374a1c994854680ef10cc05d405789a219ea010c18d0316006c010404f87aa026c154915f01320eb40e88694808716a40124041a4ee16ac900403f85520eb41f38694806706ac0008207001e00cc01ec5c9017500ce00a858f0002))) (q (q (ReplayFast.packedGroup 6 0x7e1a785c903e6016c10e88cd0129000e006834f000608d416740038006003410e83e70d0a04543d0834f0d1a007c03b4097869605fa03bc05b012607cc90a80ba8007172c02d80150b7a032c001834f012e0454341806b0c2a01dc074809f043a18ac40287d725d2003c99840e9869e02ea046c1f30dde212c72587d3086602340a54097800619b404b400d801a0c7c01240a987ce120204bc5bd01960d3c08a86ed0b8e07cc42587d30382023602d92e90175003600685cb055202241f3820f02021202006c34f01260054154805b0862003408a83a1074a0224001808d0b7e011c1f385bb008610fc03f910109021a342cc80f302f61e5a046c34f05aa08742df86170dda07cc7fb400d8552045402d8617002a0a4c1a780cb012638ec2188097102a02343fd800c812f185c2448e3b0862111a012c34f0161000e05483e71c0617142e085b90b86016404c843f039203f416882cf09fe011c04b80e906860d2c07586fd0d0a00940018163089a157c0a740e9875e03a48db81628393016c14982a923aa0452054c3e70d1a1e84189405980b202a4077c31f013502a602c81c9069e02a202cc34f03920164000868f07d9016610681c9069e380c0f6860f03fe17d4077805904fa0874107c11500b6185c1a781f30dda3eba0f6c1c903da380c240420d8c1a180c3058002801b003416a400f801e4f7a088c00f0221016e007805a81eb003c07a40a1801e02820b3c00f02cd03b600780ec8193003c06440a3801e028a0a0c00f0281069600781a482ef003c0bb4083801e020a035c00f00d5082e00791ce840f003c3e74055801e015208ec00f0239018e007806280cb003c0324145801e0512102c00f232105b6007816c8407003c678405f801e017a100c00f27e507f60078cce83f3003c57041f7801e499a0fac00f1a3d07ce00791b283d3003c49641e7801e21b20f2c00f12d50786007896e83bb003c4a041d7801e26220eac00f1999073e0078d08839b003c5b041c3801e2e6a0dfc00f186906f60078c448367003c65041ad801e2d0a0d5c00f15b906a60078caa834f003c60441a3801e330a0cac00f196906260078994830f003c4f94185801e28220bcc00f142d05ce00789a882e3003c58e416b801e222a0b4c00f15c505860078af682bb003c577415b801e2b120abc00f114505560078b7682a3003c5834149801e23820a3c00f1551050e0078b88827b003c4ee4137801e29aa099c00f15cd04c60078a26825b003c4ff412b801e26fa092c00f14e5047e00789f88233003c6744021804202b2022c175022501062188194806b1b841f191ff008a1a2c1a183ab20e6010401a818a822b003c0bc41138b76032a02cc1c906d60162088c0011551040610e8100821f43e42ad83df0d2904361e393188207108407240f58d161bfc03585cf09c500862de802081cf16e406540e58b7a032e065800103c2081c5b240d7816606f206ac76b0029033621b86c106cd02fe2388014816f150c66340a5819a424a04cc00f06e9022e05f80e6810b185c0d3403f807e0054219800f1a5a02948be91830a7634f43ea88030d162f7c035403f801e339a019d19f133608a44e04009810a09f418e80330012022c01f4033810a09f418e8087006502160428099007e00ce0be8694801f003c019401f86264ae4240400f8b8a0004007801f023d02ce03f85c3016e007c05986df01aa02dc059801f023e06b408840d58b0207a205bc0b70d0a035436e806b0dbe0054783844b01ae0dd421f90d11d65035e2e1807e81ab1b7c3708b60816f1b8405b801500fe1b7c0598b7f119201d45b040b7803e181a059c6e101032d4c00f80ba80ff01fc019c01f0066047a03fc07f0b7a02043708b5316862dfc36f86e116c21b74101806a815b001494a40ab88a6005203fc6df0dc22d8403f86e116a62dfc5c380751661028630a86191a6901fe03f86e10d0a2e2203fc6e116a61b7c3708b610dba01ac0508d290dba01ac0508d150dba01ac04085d100fe0052050c5b30029026e05980b081031b7c663407382ba02da015c1c31055001600f83d50056190c0fd8005244e16ec3c8402b87aa07dc0f793d1004e00ac36584a31e620bc40c5802d02320aba015c3d5253a4a1c1b08124804f1a44015802680db1bbc7b0402b8d0a1982013c02700564f1418d8e0321320f741ef828f01ea1a52015c02b03ee079c00080271c021a52015c02703ee07ec0008685003e4f0403d83c500563c9c1c0850108c2043a015c29102b614040b68e1f06b639d2013c01f0cce00141ea83db05ba433c015822f1cce009c5138a8b03de26fc0b986508057199c00283d507b6433c00f806f0159007e00f802b07be0792015c01f03de01b400f802b00e602040918001040e199468980bf1272102421581cc810301cc000801f010201ec0958694810301cc0de86dd0dbe00ac0008207003e01b40f785c9252a129433287b70f0501ce00f81ef01ad00ae2e2801e804349941ea93c1037a4a5400283150d964f4491e84a2803f01b400a80a1003e0084039802b07aa133c04d86cb0dbe3cc405585c70b8602042cc80d309a613740c58f0f08d102ae015806d003e008403983d5099e026c3658f31094602ac16480e1031642648a9409b86c21c8a015c01f00e60284072809b0156040c08680d5021e) (ReplayFast.packedGroup 6 0xd602d803d03e6069c01a81bf0b82039c10080bb0dde46aa01ac1bd034e00f409e805b03e613ac032815b044a023c03881130dde00d401d4071807a07cc10080bb086e145c90186bc80cb069c02d803d00ca1bbc35c86bb022608043ee80ba80cb069c01e813d00b607cc42288290fbe200c03281c300e2041405d40718226004c9b4811a80cb069c348806b215e018e0e3821d092e02ea029c1eb027900f62e5809300c6014c018803d00af064402b40638b8a0702029c023041500ee348806a8047008c01840358bf2056a011c0070b8a048c01d80070dde008c0008034807707dc2e58027252900d602d806b02ee22ea004c511001207e2011c0070b8a06c2010c6ef117500260768168800f00042e585c5000e0f5400480030b9200c402d80930dda122401081bd037e02ec2888437102e378c3e087fb0fa645141ae836680430704244815907761bb44668de2800f4acc2e580070526016c00486170ce620643f3802302de00d401083bb0e75008601081a68047016c004800707561b2c37f85cf0062185c149867310321f9c01183bb0e79008e0d386c90079008693f803c800f016c0048617075a0ea40b780350d9600846eb86ff0b9e12b40d383bb000e17240d940218006171417c83a90d961b441d6803502fa025c94e805b00121bb40108023063a0a6c03585cb00a6069c0d183bb0375008e00185a31e6600ec011843d02c5002608a80090135015e09d924680a71bb46ed880f102620a441080630d460192027c5c300a601ac0278067015a0152027c06700b6185400085c502ee051c095804f01b602ba029c05b00de01ac30a802b026e039c2e088010249013e0a3808f0359010e09580e302a100fe421805a805707ec02785c50b8200ac09381e7029a020a015c04f1ed20c9c2e285c1023e077403381210056039c94a8043007e18cc26e86970b86081c0538d008087034c06085e30085013e2e085c500de05040c44043891a1bfc2e080b2808346b403540158b06005201fc59b031900de2db80ca806b060406540318b7e032a016c521019500ae03380708053000c027402580020552011d15300a50086187809a803f049c05d401d815a024a002c22500b5000e00e80030042001400f85bf0d0a016c0fa81150d523fbc8b1401f861a0082001c021003e008c2e585c9034e02ec001815b00b616fc11280cb03b24b4a001c023004200742e480bb0166172c0d385bf00061a1406581150a2203d2011c021003e0d3c282801c804300ac01480230b7a0084012801f02b606fc09e81a7011e0054020805a8057007c00080230b7a00a4010802500b600540d68453100a1f140e081110ac207aa014c68b00d5008e342805b00461a2c03581150c32007c0658021011a0052011c115019600842e3805b012623340dc4021804a00040118685004100963428001004a0c7c08a834f00b6467c3768fef10510016002801d8002008a00bc4690029001600b800501de1aba00bc6850d16007c6cf80170dbe01ac08a805b00ea005200bcd9f000a1a143478017069245a434686af003a00a487b80890b2100a600f80050d0a048c34686af003a00a409f812e805300a400286af065600743458d9f002e1b4404e8349051a0bb40b181d321ee1202014c0b1003b0014357868f0d0a0f549329287065a4a740844017802e1a1400e9169094602c200ec0050d0a005c8b484a31b3e1a3435790f706560c5c00e83e701f5005e04d80290d1e367c34580170f7e00749948480802f026c1958029003a007c34281230152005a00ec0a90dfd005e018801d07521cfc1ca40058002001434580170d1e20ac1a4802b07ce1ff41d5402b8d1620ac0148259225a149200bc0050d0a1a2c77386cb002e007c03f81230d1e096c0168089075e16ec0c54017802e1a3c002868b0d0a00d43558ee7225a0b3a00bc68f000a1a2c00f85bf0b921a3400b86d30e9200049ba40178166005c01540058d16001436983e70d0a00dc68685bf0b9205f419d8343075a0a4c08a80cb0dde01ac02d80a103c6080c4064037800a007c01b85c7259500de00f800507ce00dc342804301a603040c186d301a2031c34580b30dfe1aac0e580570bd24ca41d685cd0da20a4c25d84b905aa0054231844d084a087406f91470456065c04a85af007d00de355801f0d0a048c00280e10da6045404385bd002a032c02d921f02ba056c0b981330b0600da044c3e701a2098c0e8915e810f001400f92ca800b1a3c00f808709f200143428089013e4c3407982d105aa0a4c10e81150b5e016a04fc68b20e9001600287f309a609fa044c01f0492022408a809f01fe016c8f0821d0516022a04fc0870901022604380f90901021e044808722ca501c87b4043808612cc961409d9ec620aa04ac9930fb202d2011c0230d0a0452011c151012a1a2c03580230ee6044204ac01500b60d3c011809500264a4405d40958d16016c035801f00eb05540e6809d00ea06b42e3808080ef042c37f40598bca032a011c20b069e015200fc5c30b82007c0d9805b0d0a045401181ab044a17140c381fd0671008e00f834f0b86024a00fc5b90196016c345868500d6045424491d9102a1fec055401ba34e04f2006c2250355000e02c834f001a000c342811507c6172401185c70126007c16782d30f92011c078801b0179)) (q (ReplayFast.packedGroup 6 0x16002800303ce07840ee8149024e040a002c5c30007000c00680170be202dc0024003801a000c0088017003a001c37885f1000a0ed4009801b0342173c88c80808023005c00386f10be200340028003076a004c42587d30021004e2a181b300e6004c8fa4003802e00142a1800d0be2006c003838500060054067807b003201cc0378137021e14040b685990562032474740198036001c3788017003a0e1400a80550c39005600d8351002e001400680070de20ed442587d300de04dc0928011a5e6016a002c003034a00140068017000e00440ea81a9076a13ac00a801f0229005600280110036009c00580188023006c0088027130a07c41e24011800e016c8b081df022900160088007070a0154378801522c221144078fb7000a04540108135052e01ac10a805900d100860028115002e0084003838500aa00342f88003035605a402f801e800b001c3788017001a0e1402a884b0f0a00540c980b300361a4c002816902ae04741e284210412000403780c3018200b410e8131020e1a4404e4005800e1bc4006884b0f0a03b40938004804300540c98007067a0e1402a800d0006068c1028161023200cc02d401d8006069200ac01b000e008400a81e9030e06ac037813703de043c00e84048043001c00680b30036000c0eb817902c201bc0af8117021e1bfc00ec10d0229005600d801502e6079c0378189003a091408a401d800e00348b0880f016619b498c83c7003a016437f40158036005c275800700ba20841324011800e0e1402a800d002e006c378800303aa06a40e7813309d620bc02e87c510420354132812c801b001c378800d002a0ed48b0884b108a200c3ba87851f6e172409680210266016c96e801100d61a4408a4021802a003400c801b002a00342e4812d000e0ed437888451f6e42641e3804526c900562e481130a26005c2e88007076a000c1348179002a061a002c0050411005600a80608037001c1c2820b002e024c00d800d0096046c00a80610225006e00383850416005c2f8804b000605b400d8115012602ec00fc6f1108a3edc42587d310521f0c02b813b0322374c0d0909f20da378c2578f3721da06dc06e85cf025211fc24185d90a1a1fac01b872702de06bc048401b802e17c4001816d0a0210fc04c8ec10d22198200bc003034a005c08a801b003e001c02d806f004206541da86f101090086033804f02d601e200fc0170382045402d80070126039c24483850416477a00dc01700360704088811501ce001c14b9161101e19d4049401d822a001c14b86748037000400d804f02a9006e0008017022a016c30b8007070a015436e801b032a295c0ae829700ee190408b881b030a1ddc062401b800e016c08a80e7005617142e0800901324b7c0b4804d023d005e012801b003a00040038385002e01ec2e0804f0166124200bc05b01ce000437881110d2201ac19e8017044a066408d401b80b600940738001000e1bc41da833d003a019c348801b00d6078c2fb811a803b02c4348804e803700340324007800e028c00d80ad00a5006e01180a2800f000400e80070036000c0d6814702e2050c18081770459007605680a28037028c056802300a6001c088804b003a016c112801b011e1ae43798301015d006e3768115000600d2003c021014602b408a801b0002001c0f986ed1052203c0d680290225006e000800703e60454376803101ce20bc3eb80b30006024c0e0801f23d600e48b890ad0036050c0b881cd031e00b402c91b08073001c041401f8dda001c07381c103e620bc3eb87550072007c0294039800e45c48568171025607340cf802d00b20102018c00703e6045402d92d9012500a624491d900b5008601886ef014600a401080390be2019201cc023005207cc348806b1052200c02d91fd00a2011c01c813680a300a4025c00302b1011e035861503e620a40e084eb00950086011802903e61a440358497043a008402d4031808e028c07380310073016c348806b0c2a00a40f9822904ba000c0ac8093038213ac025882900720be435188210ffe018c8744039855219b415a80fd007209f489580c301b21a248968d4f1a9635343b78d468097200c3898629099a1a92023c09b014500a64c28028808305bc01b4033844a10dc1af8e1d0f0e1f5c066402f8dde039200bd05901ce0f1c377814702e20c04963900709c2076c1c540138366049c0c3400d8026003428d86df0b2603da006c00d000617042e3816c801b171c00685c100061402006c5c7002e1724019887d0242044c3778013028a016c00688cd1cde00bc71b80a4801b00341de402f9cde00bc32f808a806700cc00980708067109c02d9219022a044c37791ad007500be0018660802f044c01782110b263b3c76b8017017e1054221804b1b5d00be76a8e7500b60144019802f1cea016c4668ec10826004c2e485931dae3b3c05f8daf008e37ec6af805b0a360514112817300fe387c0a98237008100ce2c98e7500b600cc76088cd00a3004c00640338b923b5c2e0853f2706110c70f804b00a236bc6fd80bf1d9e01fc0c3818500ea12240ed8033022901d60b28569027100ce6af8e6100ea39442ce85ff004e00ca03fc19d033639847288075838a4e32024c06f009101c602a80230289019602d81c101ce1bbc049803d03e61a4403585b10175) (q (ReplayFast.packedGroup 3 0x3edc3ef800500020fbc0a581e5030a1444719821502ea038c03685a7036a0b8470484c900f9001600983850002003400480050e560042004c0130de20ed400685cf0002000c00480e50be207e413480b91eb2076c00580108013000c072800d0b9e000405986f100260ed44148803001209a40f381730cfe0cf410c8015022900363788013076a21147db80b300021bfc1e3911900060e1402180e48003003400b80bb007a000c00080530106059c37782550fa600fc9984017807a07cc41787d7040202ec00b803f0a71005e05d8511000d005602d92dd0075004e2e5800280230004024400d805e000a003c0e50005) (ReplayFast.packedGroup 1 0x185c7000a028c06b8000800b00140038013000200ac00740078006001c2e183b500261bc44178755108a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31690 : (runProg 6 (evenMask 217) (s31690,get4 s31690 0) p31690).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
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
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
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
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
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
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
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
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 36, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h26 h27 h28 h46 h52 h54 h64 h76 h90 h94 h100 h110 h114 h119 h124 h127 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u63 := (R u127 Z3211 127)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s31690 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3778,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z811,Z5033,Z811,Z811⟩,⟨(R (R Z1653 u92 92) u94 94),(R Z5602 u114 114),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7061,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4164,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1009,(R Z5170 u124 124),Z1009,Z1009⟩,⟨Z1873,(R Z5688 u100 100),Z1873,Z1873⟩,⟨(R (R Z2770 u118 118) u125 125),Z7608,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z386,(R Z4471 u100 100),Z386,Z386⟩,⟨Z1197,(R (R Z5425 u27 27) u114 114),Z1197,Z1197⟩,⟨(R Z2077 u100 100),Z5808,(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3317⟩,⟨⟨Z635,Z4699,Z635,Z635⟩,⟨(R u28 Z1412 28),(R Z5500 u27 27),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2245,Z6786,Z2245,Z2245⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3827,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u26 Z875 26),Z5064,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u65 Z1703 65),Z5622,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2550 121),(R Z7168 u52 52),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z293,(R Z4232 u114 114),Z293,Z293⟩,⟨Z1049,(R Z5215 u27 27),Z1049,Z1049⟩,⟨Z1925,(R Z5715 u124 124),Z1925,Z1925⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),Z7720,(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64)⟩⟩,⟨⟨Z440,(R (R Z4506 u100 100) u124 124),Z440,Z440⟩,⟨Z1222,(R (R Z5444 u27 27) u100 100),Z1222,Z1222⟩,⟨(R u121 Z2121 121),(R Z5835 u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3357⟩,⟨⟨(R Z676 u46 46),Z4927,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1484,(R Z5523 u100 100),Z1484,Z1484⟩,⟨(R Z2316 u46 46),Z6860,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z941 u27 27),Z5104,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1760 u100 100),(R Z5645 u124 124),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2643,(R Z7341 u52 52),Z2643,Z2643⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4348 u27 27) u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1088,Z5240,Z1088,Z1088⟩,⟨(R u7 Z1981 7),(R Z5748 u124 124),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2946 57),(R Z7810 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4584 u124 124),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u57 Z1254 57),(R Z5461 u27 27),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2186 u122 122),Z6047,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3428⟩,⟨⟨(R u7 Z723 7),Z4966,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u62 (R u26 Z1518 26) 62),Z5556,(R u62 (R u26 Z1518 26) 62),(R u62 (R u26 Z1518 26) 62)⟩,⟨(R u126 (R u110 Z2386 110) 126),Z6892,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,Z3674⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4070,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z972 28),(R Z5128 u100 100),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z1815 u100 100),(R Z5668 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R (R Z2713 u100 100) u114 114) u124 124),(R Z7481 u52 52),(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R (R Z2713 u100 100) u114 114) u124 124)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4416 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1143 7),(R Z5271 u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2030,(R (R Z5777 u114 114) u124 124),Z2030,Z2030⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u76 Z590 76),Z4640,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1378,(R (R Z5479 u27 27) u124 124),Z1378,Z1378⟩,⟨Z2226,Z6691,Z2226,Z2226⟩,Z3495⟩,⟨⟨(R Z783 u12 12),(R Z4993 u100 100),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1591,(R Z5582 u124 124),Z1591,Z1591⟩,⟨(R u127 Z2435 127),Z6925,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3784,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z840 65),(R Z5040 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5606 u124 124),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2489,Z7077,Z2489,Z2489⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4182 u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1018 u92 92),(R Z5180 u114 114),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1879,(R (R Z5693 u100 100) u114 114),Z1879,Z1879⟩,⟨(R u119 Z2855 119),(R Z7621 u52 52),(R u119 Z2855 119),(R u119 Z2855 119)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4476 u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1205,(R (R Z5431 u27 27) u100 100),Z1205,Z1205⟩,⟨(R Z2081 u100 100),(R Z5814 u124 124),(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3322⟩,⟨⟨Z646,(R Z4724 u124 124),Z646,Z646⟩,⟨Z1450,(R (R Z5506 u27 27) u124 124),Z1450,Z1450⟩,⟨Z2253,Z6810,Z2253,Z2253⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3833,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z891,(R Z5088 u27 27),Z891,Z891⟩,⟨Z1715,Z5627,Z1715,Z1715⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7278,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4320 u27 27),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1058,(R (R Z5220 u27 27) u124 124),Z1058,Z1058⟩,⟨(R (R Z1945 u46 46) u54 54),Z5722,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u119 Z2911 119),Z7787,(R u119 Z2911 119),(R u119 Z2911 119)⟩⟩,⟨⟨(R u26 Z460 26),Z4542,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1226,(R (R (R Z5448 u27 27) u100 100) u114 114),Z1226,Z1226⟩,⟨Z2131,(R (R Z5841 u114 114) u124 124),Z2131,Z2131⟩,Z3375⟩,⟨⟨Z683,(R Z4935 u124 124),Z683,Z683⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5527 u100 100),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u110 Z2323 110),(R Z6867 u52 52),(R u110 Z2323 110),(R u110 Z2323 110)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z947,(R Z5109 u114 114),Z947,Z947⟩,⟨Z1765,(R Z5654 u100 100),Z1765,Z1765⟩,⟨Z2647,(R Z7381 u52 52),Z2647,Z2647⟩⟩,⟨⟨(R u71 Z325 71),(R Z4354 u27 27),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1103,(R Z5250 u100 100),Z1103,Z1103⟩,⟨(R u7 Z1992 7),(R Z5755 u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2956 121),Z7818,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4600 u114 114),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u121 Z1279 121),(R Z5466 u27 27),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2198,(R Z6395 u52 52),Z2198,Z2198⟩,Z3446⟩,⟨⟨(R u71 Z739 71),(R Z4979 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1574 u27 27),Z5563,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u126 (R u110 Z2393 110) 126),Z6896,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4103,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 Z978 28),Z5143,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1820,(R Z5673 u100 100),Z1820,Z1820⟩,⟨(R (R Z2717 u100 100) u124 124),(R Z7510 u52 52),(R (R Z2717 u100 100) u124 124),(R (R Z2717 u100 100) u124 124)⟩⟩,⟨⟨(R u7 Z343 7),Z4430,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1163 71),(R Z5290 u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2042,(R Z5786 u124 124),Z2042,Z2042⟩,(R u28 Z3081 28)⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4655,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1385,(R Z5484 u27 27),Z1385,Z1385⟩,⟨Z2233,Z6716,Z2233,Z2233⟩,Z3503⟩,⟨⟨(R u76 Z791 76),(R Z4997 u100 100),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u127 Z1597 127),(R Z5589 u100 100),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u127 Z2443 127),Z6939,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3801,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),(R Z5049 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1674 1),Z5612,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2505 u128 128),Z7146,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨Z268,Z4200,Z268,Z268⟩,⟨(R Z1022 u92 92),(R Z5188 u124 124),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1894,(R Z5698 u100 100),Z1894,Z1894⟩,⟨(R u127 (R u119 Z2862 119) 127),(R Z7680 u52 52),(R u127 (R u119 Z2862 119) 127),(R u127 (R u119 Z2862 119) 127)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4488 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1210,(R Z5435 u27 27),Z1210,Z1210⟩,⟨(R u57 Z2089 57),(R Z5823 u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3331⟩,⟨⟨Z651,(R Z4909 u100 100),Z651,Z651⟩,⟨Z1459,Z5513,Z1459,Z1459⟩,⟨(R Z2264 u12 12),Z6832,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3841,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z913 u114 114),(R Z5092 u27 27),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1724,Z5633,Z1724,Z1724⟩,⟨Z2629,Z7299,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z309 7),(R Z4330 u27 27),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1073,Z5227,Z1073,Z1073⟩,⟨Z1951,(R Z5732 u114 114),Z1951,Z1951⟩,⟨(R u57 Z2938 57),Z7800,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u76 Z481 76),Z4564,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1230,(R (R (R Z5452 u27 27) u100 100) u124 124),Z1230,Z1230⟩,⟨Z2151,(R Z5854 u114 114),Z2151,Z2151⟩,Z3386⟩,⟨⟨(R u7 Z707 7),(R Z4955 u27 27),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1499 u125 125),Z5535,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2334,(R Z6879 u52 52),Z2334,Z2334⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3879,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z954,Z5116,Z954,Z954⟩,⟨Z1790,(R Z5658 u100 100),Z1790,Z1790⟩,⟨(R u119 Z2652 119),(R Z7390 u52 52),(R u119 Z2652 119),(R u119 Z2652 119)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4362 u27 27) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5254 u100 100),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u71 Z2012 71),Z5763,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2963 121),(R Z7828 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4616 u124 124),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u28 (R u26 Z1290 26) 28),(R Z5470 u27 27),(R u28 (R u26 Z1290 26) 28),(R u28 (R u26 Z1290 26) 28)⟩,⟨Z2210,(R Z6527 u52 52),Z2210,Z2210⟩,Z3454⟩,⟨⟨(R u71 Z746 71),Z4983,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1579 u27 27) u63 63),Z5569,(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨Z2402,Z6901,Z2402,Z2402⟩,Z3708⟩⟩,⟨⟨⟨Z164,(R Z4130 u27 27),Z164,Z164⟩,⟨(R u28 Z987 28),(R Z5151 u114 114),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1827,(R (R Z5678 u100 100) u124 124),Z1827,Z1827⟩,⟨(R (R Z2740 u54 54) u55 55),Z7542,(R (R Z2740 u54 54) u55 55),(R (R Z2740 u54 54) u55 55)⟩⟩,⟨⟨(R u71 Z363 71),Z4441,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R (R Z5301 u114 114) u124 124),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨Z2052,(R Z5794 u124 124),Z2052,Z2052⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z602,(R Z4674 u114 114),Z602,Z602⟩,⟨(R Z1389 u92 92),(R Z5489 u27 27),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2237,Z6727,Z2237,Z2237⟩,Z3519⟩,⟨⟨(R u76 Z797 76),Z5009,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u28 Z1611 28),(R Z5593 u100 100),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2454,Z6987,Z2454,Z2454⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3808,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z856 65),(R Z5058 u27 27),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1695 65),Z5618,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2518 57),Z7153,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z287,Z4212,Z287,Z287⟩,⟨Z1038,(R (R Z5210 u27 27) u100 100),Z1038,Z1038⟩,⟨Z1920,(R (R Z5705 u100 100) u124 124),Z1920,Z1920⟩,⟨(R u127 (R u119 Z2869 119) 127),Z7708,(R u127 (R u119 Z2869 119) 127),(R u127 (R u119 Z2869 119) 127)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4494 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1217,(R Z5439 u27 27),Z1217,Z1217⟩,⟨(R u57 Z2102 57),Z5829,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3351⟩,⟨⟨Z655,Z4923,Z655,Z655⟩,⟨Z1470,Z5518,Z1470,Z1470⟩,⟨(R (R Z2289 u100 100) u124 124),Z6856,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3609⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3860,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z917,(R Z5097 u27 27),Z917,Z917⟩,⟨Z1730,(R Z5639 u114 114),Z1730,Z1730⟩,⟨(R Z2637 u52 52),Z7308,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4338 u27 27),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1078,(R Z5235 u100 100),Z1078,Z1078⟩,⟨(R u110 Z1961 110),(R (R Z5741 u114 114) u124 124),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u57 Z2942 57),Z7805,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z515 u12 12),Z4571,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1234,(R Z5457 u27 27),Z1234,Z1234⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5864 u124 124),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3422⟩,⟨⟨(R u7 Z716 7),(R (R Z4960 u27 27) u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u62 Z1510 62),Z5543,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 (R u110 Z2377 110) 126),Z6887,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,Z3661⟩⟩,⟨⟨⟨Z87,Z4050,Z87,Z87⟩,⟨Z968,(R Z5121 u114 114),Z968,Z968⟩,⟨Z1805,(R Z5664 u100 100),Z1805,Z1805⟩,⟨(R u119 Z2658 119),Z7464,(R u119 Z2658 119),(R u119 Z2658 119)⟩⟩,⟨⟨Z334,Z4396,Z334,Z334⟩,⟨(R u7 Z1132 7),Z5263,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u119 (R u71 Z2019 71) 119),(R Z5768 u114 114),(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R u57 Z3021 57),(R Z7846 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z581 76),Z4631,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u28 (R u26 Z1300 26) 28),(R (R Z5475 u27 27) u114 114),(R u28 (R u26 Z1300 26) 28),(R u28 (R u26 Z1300 26) 28)⟩,⟨Z2220,Z6639,Z2220,Z2220⟩,Z3469⟩,⟨⟨Z754,Z4987,Z754,Z754⟩,⟨Z1585,(R (R Z5575 u114 114) u124 124),Z1585,Z1585⟩,⟨(R Z2427 u63 63),Z6918,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3715⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4148,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1002,Z5160,Z1002,Z1002⟩,⟨Z1836,(R Z5683 u100 100),Z1836,Z1836⟩,⟨(R u119 Z2757 119),(R Z7564 u52 52),(R u119 Z2757 119),(R u119 Z2757 119)⟩⟩,⟨⟨(R u71 Z367 71),Z4452,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1182,(R (R Z5419 u27 27) u100 100),Z1182,Z1182⟩,⟨Z2059,(R Z5803 u114 114),Z2059,Z2059⟩,(R u127 (R u119 Z3255 119) 127)⟩,⟨⟨Z618,(R Z4684 u114 114),Z618,Z618⟩,⟨Z1393,(R (R Z5494 u27 27) u114 114),Z1393,Z1393⟩,⟨Z2241,Z6741,Z2241,Z2241⟩,Z3545⟩,⟨⟨(R u76 Z802 76),(R Z5019 u124 124),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u28 Z1618 28),Z5598,(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨Z2472,Z7027,Z2472,Z2472⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3780,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),(R Z5034 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5603,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u110 Z2484 110),Z7068,(R u110 Z2484 110),(R u110 Z2484 110)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4168 u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1012,(R Z5172 u114 114),Z1012,Z1012⟩,⟨Z1874,(R Z5689 u100 100),Z1874,Z1874⟩,⟨(R u119 Z2852 119),Z7609,(R u119 Z2852 119),(R u119 Z2852 119)⟩⟩,⟨⟨Z387,(R Z4472 u100 100),Z387,Z387⟩,⟨Z1200,(R Z5427 u27 27),Z1200,Z1200⟩,⟨(R Z2078 u100 100),(R Z5809 u124 124),(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3318⟩,⟨⟨Z637,(R Z4704 u124 124),Z637,Z637⟩,⟨(R u28 (R (R Z1419 u12 12) u27 27) 28),(R (R Z5501 u27 27) u124 124),(R u28 (R (R Z1419 u12 12) u27 27) 28),(R u28 (R (R Z1419 u12 12) u27 27) 28)⟩,⟨Z2247,Z6788,Z2247,Z2247⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3828,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u26 Z879 26),Z5066,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u65 Z1704 65),(R Z5623 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2551 121),Z7266,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z295,(R Z4248 u124 124),Z295,Z295⟩,⟨Z1051,(R (R Z5216 u27 27) u114 114),Z1051,Z1051⟩,⟨Z1928,Z5717,Z1928,Z1928⟩,⟨(R (R (R Z2902 u54 54) u55 55) u64 64),Z7723,(R (R (R Z2902 u54 54) u55 55) u64 64),(R (R (R Z2902 u54 54) u55 55) u64 64)⟩⟩,⟨⟨Z447,(R (R Z4508 u100 100) u124 124),Z447,Z447⟩,⟨Z1223,(R (R Z5445 u27 27) u100 100),Z1223,Z1223⟩,⟨(R u121 Z2123 121),(R Z5838 u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3359⟩,⟨⟨(R Z677 u46 46),Z4930,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1485,(R Z5524 u100 100),Z1485,Z1485⟩,⟨(R Z2318 u46 46),(R Z6861 u52 52),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z942 u27 27),Z5105,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5648 u124 124),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u119 Z2644 119),Z7349,(R u119 Z2644 119),(R u119 Z2644 119)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4350 u27 27),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1098 u54 54),(R Z5241 u114 114),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u7 Z1984 7),(R Z5750 u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2947 57),Z7812,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z523 76),Z4590,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u121 Z1274 121),(R (R Z5462 u27 27) u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2189,Z6219,Z2189,Z2189⟩,Z3430⟩,⟨⟨(R u7 Z725 7),(R Z4967 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u62 (R u26 Z1519 26) 62),(R Z5557 u124 124),(R u62 (R u26 Z1519 26) 62),(R u62 (R u26 Z1519 26) 62)⟩,⟨(R u126 (R u110 Z2388 110) 126),Z6893,(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,Z3675⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4076 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z973,(R Z5134 u100 100),Z973,Z973⟩,⟨(R Z1816 u100 100),(R Z5669 u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R Z2714 u114 114) u124 124),(R Z7484 u52 52),(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4422 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1146 7),(R Z5275 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2035,Z5779,Z2035,Z2035⟩,(R u121 Z3058 121)⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z4642 u124 124),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨Z1379,(R Z5481 u27 27),Z1379,Z1379⟩,⟨Z2228,(R Z6695 u52 52),Z2228,Z2228⟩,Z3498⟩,⟨⟨(R u76 Z785 76),(R Z4994 u100 100),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u127 Z1592 127),(R Z5584 u124 124),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u127 Z2437 127),Z6928,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3786,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z843 65),(R Z5042 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1663 1),Z5608,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u110 Z2493 110),Z7079,(R u110 Z2493 110),(R u110 Z2493 110)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4184 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1019,(R (R Z5181 u114 114) u124 124),Z1019,Z1019⟩,⟨Z1885,(R (R Z5694 u100 100) u114 114),Z1885,Z1885⟩,⟨(R u127 (R u119 Z2856 119) 127),Z7623,(R u127 (R u119 Z2856 119) 127),(R u127 (R u119 Z2856 119) 127)⟩⟩,⟨⟨Z410,(R Z4478 u100 100),Z410,Z410⟩,⟨Z1206,(R Z5432 u27 27),Z1206,Z1206⟩,⟨(R Z2082 u100 100),Z5818,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3323⟩,⟨⟨Z647,(R Z4906 u27 27),Z647,Z647⟩,⟨Z1453,(R Z5509 u100 100),Z1453,Z1453⟩,⟨Z2254,Z6813,Z2254,Z2254⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3835,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z902,(R Z5089 u27 27),Z902,Z902⟩,⟨Z1718,Z5628,Z1718,Z1718⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7288 u52 52),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4322 u27 27) u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1064,Z5222,Z1064,Z1064⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5723 u124 124),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u119 Z2914 119),(R Z7792 u52 52),(R u119 Z2914 119),(R u119 Z2914 119)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4546 u124 124),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1227,(R (R Z5449 u27 27) u100 100),Z1227,Z1227⟩,⟨Z2136,(R Z5845 u124 124),Z2136,Z2136⟩,Z3382⟩,⟨⟨Z689,(R Z4952 u27 27),Z689,Z689⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5528 u100 100),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u110 Z2325 110),Z6869,(R u110 Z2325 110),(R u110 Z2325 110)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3876,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z948,Z5111,Z948,Z948⟩,⟨Z1773,(R Z5655 u100 100),Z1773,Z1773⟩,⟨Z2648,Z7383,Z2648,Z2648⟩⟩,⟨⟨(R u71 Z326 71),(R Z4356 u27 27),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1105,(R Z5251 u100 100),Z1105,Z1105⟩,⟨(R u7 Z1995 7),Z5757,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2957 121),(R Z7821 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z535,Z4610,Z535,Z535⟩,⟨(R u121 Z1280 121),(R (R Z5467 u27 27) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2200,Z6431,Z2200,Z2200⟩,Z3447⟩,⟨⟨(R u71 Z740 71),Z4980,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1575 u27 27) u63 63),(R Z5564 u124 124),(R (R Z1575 u27 27) u63 63),(R (R Z1575 u27 27) u63 63)⟩,⟨(R u126 (R u110 Z2394 110) 126),Z6897,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,Z3691⟩⟩,⟨⟨⟨Z141,(R Z4114 u124 124),Z141,Z141⟩,⟨(R u28 Z981 28),(R Z5146 u124 124),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1822,(R (R Z5674 u100 100) u114 114),Z1822,Z1822⟩,⟨(R (R (R Z2718 u100 100) u114 114) u124 124),(R Z7520 u52 52),(R (R (R Z2718 u100 100) u114 114) u124 124),(R (R (R Z2718 u100 100) u114 114) u124 124)⟩⟩,⟨⟨(R u7 Z344 7),Z4432,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u119 (R u71 Z1165 71) 119),(R Z5292 u114 114),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨Z2044,Z5789,Z2044,Z2044⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z4665 u124 124),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1386,(R Z5485 u27 27),Z1386,Z1386⟩,⟨Z2234,Z6723,Z2234,Z2234⟩,Z3505⟩,⟨⟨Z794,(R Z4998 u100 100),Z794,Z794⟩,⟨(R u127 Z1598 127),(R Z5590 u100 100),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u127 Z2444 127),Z6951,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3803,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z851 65),Z5051,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1689 65),Z5613,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2507,Z7147,Z2507,Z2507⟩⟩,⟨⟨Z270,Z4204,Z270,Z270⟩,⟨Z1023,(R Z5190 u124 124),Z1023,Z1023⟩,⟨Z1897,(R Z5699 u100 100),Z1897,Z1897⟩,⟨(R u127 (R u119 Z2865 119) 127),(R Z7683 u52 52),(R u127 (R u119 Z2865 119) 127),(R u127 (R u119 Z2865 119) 127)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4489 u100 100) u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1212,(R Z5436 u27 27),Z1212,Z1212⟩,⟨(R u57 Z2095 57),(R Z5824 u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3335⟩,⟨⟨Z652,(R Z4915 u114 114),Z652,Z652⟩,⟨Z1461,Z5514,Z1461,Z1461⟩,⟨(R u76 Z2272 76),Z6834,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z914 u90 90) u114 114),(R Z5093 u27 27),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z1726,Z5634,Z1726,Z1726⟩,⟨Z2633,Z7300,Z2633,Z2633⟩⟩,⟨⟨(R u7 Z312 7),(R Z4332 u27 27),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1075,Z5228,Z1075,Z1075⟩,⟨(R u110 Z1952 110),Z5733,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u57 Z2939 57),(R Z7801 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4566 u114 114),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1231,(R Z5454 u27 27),Z1231,Z1231⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5855 u114 114) u124 124),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3388⟩,⟨⟨(R u7 Z710 7),(R Z4956 u27 27),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u62 Z1504 62),(R Z5536 u114 114),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2336,Z6884,Z2336,Z2336⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z958,Z5117,Z958,Z958⟩,⟨Z1791,(R Z5659 u100 100),Z1791,Z1791⟩,⟨Z2655,(R Z7393 u52 52),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4364 u27 27) u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5256 u100 100) u124 124),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u119 (R u71 Z2013 71) 119),Z5764,(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7833,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u76 Z574 76),Z4624,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u28 (R u26 Z1291 26) 28),(R (R Z5471 u27 27) u124 124),(R u28 (R u26 Z1291 26) 28),(R u28 (R u26 Z1291 26) 28)⟩,⟨Z2216,Z6603,Z2216,Z2216⟩,Z3455⟩,⟨⟨(R u71 Z748 71),Z4984,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1580,(R Z5570 u124 124),Z1580,Z1580⟩,⟨Z2423,Z6909,Z2423,Z2423⟩,Z3710⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4132 u27 27),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z997,(R Z5155 u124 124),Z997,Z997⟩,⟨Z1829,(R Z5680 u100 100),Z1829,Z1829⟩,⟨(R (R Z2741 u54 54) u55 55),Z7543,(R (R Z2741 u54 54) u55 55),(R (R Z2741 u54 54) u55 55)⟩⟩,⟨⟨(R u71 Z364 71),Z4442,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1172 71),(R Z5305 u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2053,(R Z5796 u114 114),Z2053,Z2053⟩,(R u62 Z3183 62)⟩,⟨⟨Z605,(R Z4675 u114 114),Z605,Z605⟩,⟨(R Z1390 u92 92),(R Z5490 u27 27),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2238,Z6732,Z2238,Z2238⟩,Z3524⟩,⟨⟨Z798,(R Z5010 u124 124),Z798,Z798⟩,⟨(R u28 Z1612 28),(R Z5594 u100 100),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2459,Z7012,Z2459,Z2459⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3809,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z859,Z5059,Z859,Z859⟩,⟨(R u65 Z1698 65),(R Z5619 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2544 121),Z7158,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z289,Z4214,Z289,Z289⟩,⟨Z1041,(R Z5211 u27 27),Z1041,Z1041⟩,⟨Z1921,Z5708,Z1921,Z1921⟩,⟨(R u119 Z2874 119),Z7709,(R u119 Z2874 119),(R u119 Z2874 119)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4495 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1219,(R Z5440 u27 27),Z1219,Z1219⟩,⟨(R u121 Z2112 121),(R Z5830 u124 124),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3352⟩,⟨⟨Z657,Z4924,Z657,Z657⟩,⟨Z1471,(R Z5519 u124 124),Z1471,Z1471⟩,⟨Z2295,Z6857,Z2295,Z2295⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z924,(R Z5099 u27 27),Z924,Z924⟩,⟨Z1731,(R Z5640 u114 114),Z1731,Z1731⟩,⟨(R (R Z2638 u52 52) u55 55),Z7309,(R (R Z2638 u52 52) u55 55),(R (R Z2638 u52 52) u55 55)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4340 u27 27),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1079,Z5236,Z1079,Z1079⟩,⟨(R u110 Z1965 110),Z5743,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u57 Z2943 57),(R Z7806 u52 52),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R (R Z517 u12 12) u27 27),(R Z4581 u124 124),(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨Z1235,(R (R Z5458 u27 27) u114 114),Z1235,Z1235⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5866 u124 124),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3424⟩,⟨⟨(R u7 Z719 7),(R Z4962 u27 27),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u62 (R u26 Z1513 26) 62),Z5544,(R u62 (R u26 Z1513 26) 62),(R u62 (R u26 Z1513 26) 62)⟩,⟨(R u126 (R u110 Z2380 110) 126),Z6888,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4056,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z969,Z5123,Z969,Z969⟩,⟨Z1808,(R Z5665 u100 100),Z1808,Z1808⟩,⟨Z2659,Z7465,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z335 7),(R Z4400 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),Z5264,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2021 71),Z5769,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3032 57),(R Z7849 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z583 76),Z4637,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u28 (R u26 Z1302 26) 28),(R Z5476 u27 27),(R u28 (R u26 Z1302 26) 28),(R u28 (R u26 Z1302 26) 28)⟩,⟨Z2222,(R Z6647 u52 52),Z2222,Z2222⟩,Z3471⟩,⟨⟨Z758,Z4988,Z758,Z758⟩,⟨(R u127 Z1586 127),Z5578,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2428,Z6920,Z2428,Z2428⟩,Z3716⟩⟩,⟨⟨⟨Z194,Z4150,Z194,Z194⟩,⟨Z1003,(R Z5163 u124 124),Z1003,Z1003⟩,⟨(R Z1839 u52 52),(R Z5684 u100 100),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u119 Z2758 119),(R Z7576 u52 52),(R u119 Z2758 119),(R u119 Z2758 119)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4462 u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1191,(R Z5422 u27 27),Z1191,Z1191⟩,⟨Z2071,(R Z5804 u114 114),Z2071,Z2071⟩,(R u127 Z3256 127)⟩,⟨⟨Z625,(R (R Z4686 u114 114) u124 124),Z625,Z625⟩,⟨(R u28 (R u26 Z1405 26) 28),(R (R Z5495 u27 27) u114 114),(R u28 (R u26 Z1405 26) 28),(R u28 (R u26 Z1405 26) 28)⟩,⟨Z2242,Z6743,Z2242,Z2242⟩,Z3546⟩,⟨⟨(R u76 Z803 76),Z5022,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u28 Z1623 28),Z5599,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7029 u52 52),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3782,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z817 1),(R Z5036 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5604,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2485,Z7074,Z2485,Z2485⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4172,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1015,Z5173,Z1015,Z1015⟩,⟨Z1876,(R Z5690 u100 100),Z1876,Z1876⟩,⟨(R u127 (R u119 Z2853 119) 127),(R Z7610 u52 52),(R u127 (R u119 Z2853 119) 127),(R u127 (R u119 Z2853 119) 127)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4473 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1203,(R Z5428 u27 27),Z1203,Z1203⟩,⟨(R Z2079 u100 100),Z5811,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3319⟩,⟨⟨Z641,Z4712,Z641,Z641⟩,⟨Z1447,(R Z5503 u27 27),Z1447,Z1447⟩,⟨Z2248,Z6789,Z2248,Z2248⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3829,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u26 Z882 26),Z5070,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1706,Z5625,Z1706,Z1706⟩,⟨(R Z2556 u114 114),Z7267,(R Z2556 u114 114),(R Z2556 u114 114)⟩⟩,⟨⟨Z296,(R Z4316 u27 27),Z296,Z296⟩,⟨Z1054,(R Z5218 u27 27),Z1054,Z1054⟩,⟨Z1931,Z5718,Z1931,Z1931⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7772,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z458,Z4528,Z458,Z458⟩,⟨Z1224,(R (R Z5446 u27 27) u100 100),Z1224,Z1224⟩,⟨(R u121 Z2125 121),(R Z5839 u114 114),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3372⟩,⟨⟨(R Z678 u46 46),(R Z4931 u114 114),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1487,(R Z5525 u100 100),Z1487,Z1487⟩,⟨(R Z2319 u46 46),Z6864,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3873,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z943 u27 27),Z5107,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5650 u124 124),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u119 Z2645 119),Z7364,(R u119 Z2645 119),(R u119 Z2645 119)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4351 u27 27),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1101 u54 54),(R Z5245 u124 124),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u7 Z1986 7),Z5753,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7813 u52 52),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u76 Z525 76),Z4592,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u121 Z1276 121),(R Z5464 u27 27),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2194,Z6271,Z2194,Z2194⟩,Z3443⟩,⟨⟨(R u71 Z733 71),(R Z4973 u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u62 Z1520 62),(R Z5560 u114 114),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 (R u110 Z2390 110) 126),Z6894,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,Z3677⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4096,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z975 28),(R (R Z5136 u100 100) u124 124),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1817,(R (R Z5670 u100 100) u124 124),Z1817,Z1817⟩,⟨(R (R Z2715 u100 100) u114 114),(R Z7486 u52 52),(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4424 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1158 71),Z5278,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2038,(R Z5781 u124 124),Z2038,Z2038⟩,(R u121 Z3059 121)⟩,⟨⟨(R u76 Z594 76),(R Z4644 u124 124),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1381,(R (R Z5482 u27 27) u114 114),Z1381,Z1381⟩,⟨Z2230,Z6713,Z2230,Z2230⟩,Z3500⟩,⟨⟨Z787,(R Z4995 u100 100),Z787,Z787⟩,⟨(R u127 Z1594 127),(R Z5587 u100 100),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u127 Z2439 127),Z6932,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3787,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z845 65),(R (R Z5045 u114 114) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1666 1),Z5610,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u110 Z2495 110),(R Z7080 u52 52),(R u110 Z2495 110),(R u110 Z2495 110)⟩⟩,⟨⟨Z247,(R Z4194 u27 27),Z247,Z247⟩,⟨(R Z1020 u92 92),Z5184,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1888,(R (R Z5695 u100 100) u114 114),Z1888,Z1888⟩,⟨(R u127 (R u119 Z2859 119) 127),(R Z7665 u52 52),(R u127 (R u119 Z2859 119) 127),(R u127 (R u119 Z2859 119) 127)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4482 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1207,(R Z5433 u27 27),Z1207,Z1207⟩,⟨Z2083,Z5819,Z2083,Z2083⟩,Z3326⟩,⟨⟨Z649,Z4907,Z649,Z649⟩,⟨Z1455,Z5510,Z1455,Z1455⟩,⟨Z2256,Z6814,Z2256,Z2256⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3837,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z911 u90 90),(R (R Z5090 u27 27) u100 100),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1720,(R Z5630 u124 124),Z1720,Z1720⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7293,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4324 u27 27) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1070,(R Z5223 u100 100),Z1070,Z1070⟩,⟨(R (R Z1949 u46 46) u54 54),Z5729,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2923,Z7798,Z2923,Z2923⟩⟩,⟨⟨(R u76 Z477 76),(R Z4548 u124 124),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1228,(R (R Z5450 u27 27) u100 100),Z1228,Z1228⟩,⟨Z2138,(R Z5848 u124 124),Z2138,Z2138⟩,Z3384⟩,⟨⟨(R Z699 u94 94),(R Z4953 u27 27),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5529 u100 100),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u110 Z2330 110),Z6874,(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3877,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z950,(R Z5113 u124 124),Z950,Z950⟩,⟨Z1787,(R Z5656 u100 100),Z1787,Z1787⟩,⟨Z2649,Z7384,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z327 71),(R Z4358 u27 27),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1123 u94 94),(R (R Z5252 u100 100) u114 114),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2007 71),(R Z5759 u124 124),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2961 121),Z7823,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z538,Z4612,Z538,Z538⟩,⟨(R Z1282 u90 90),(R Z5468 u27 27),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2206,Z6475,Z2206,Z2206⟩,Z3449⟩,⟨⟨(R u71 Z742 71),Z4981,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1576 u27 27) u63 63),(R Z5566 u114 114),(R (R Z1576 u27 27) u63 63),(R (R Z1576 u27 27) u63 63)⟩,⟨(R u110 Z2396 110),Z6898,(R u110 Z2396 110),(R u110 Z2396 110)⟩,Z3696⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4116 u124 124),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z982,Z5148,Z982,Z982⟩,⟨Z1823,(R Z5675 u100 100),Z1823,Z1823⟩,⟨Z2719,Z7539,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z361 71),Z4434,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1167 71),Z5293,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2047,Z5791,Z2047,Z2047⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z4666 u124 124),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨Z1387,(R (R Z5486 u27 27) u124 124),Z1387,Z1387⟩,⟨Z2235,Z6725,Z2235,Z2235⟩,Z3506⟩,⟨⟨(R u76 Z795 76),(R Z4999 u100 100),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1600,(R Z5591 u100 100),Z1600,Z1600⟩,⟨(R u127 Z2446 127),Z6955,(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3805,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z853 65),(R Z5052 u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1692 65),(R Z5615 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2509 57),Z7148,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z272,(R Z4205 u100 100),Z272,Z272⟩,⟨Z1028,(R Z5208 u27 27),Z1028,Z1028⟩,⟨Z1903,(R (R Z5700 u100 100) u124 124),Z1903,Z1903⟩,⟨(R u127 (R u119 Z2866 119) 127),Z7705,(R u127 (R u119 Z2866 119) 127),(R u127 (R u119 Z2866 119) 127)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4491 u100 100) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1213,(R (R Z5437 u27 27) u114 114),Z1213,Z1213⟩,⟨(R u57 Z2099 57),(R (R Z5826 u114 114) u124 124),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3337⟩,⟨⟨Z653,(R Z4919 u124 124),Z653,Z653⟩,⟨Z1464,(R Z5515 u114 114),Z1464,Z1464⟩,⟨(R u76 Z2275 76),Z6835,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3596⟩⟩,⟨⟨⟨Z35,Z3858,Z35,Z35⟩,⟨(R (R Z915 u90 90) u114 114),(R Z5095 u27 27),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1728,(R Z5636 u124 124),Z1728,Z1728⟩,⟨(R (R Z2634 u52 52) u55 55),Z7301,(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4334 u27 27),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1076,(R Z5229 u114 114),Z1076,Z1076⟩,⟨Z1957,(R Z5736 u124 124),Z1957,Z1957⟩,⟨(R u57 Z2940 57),Z7803,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z493,(R Z4568 u114 114),Z493,Z493⟩,⟨Z1232,(R Z5455 u27 27),Z1232,Z1232⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5858 u114 114) u124 124),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3390⟩,⟨⟨(R u7 Z713 7),(R Z4957 u27 27),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u62 (R u26 Z1507 26) 62),Z5539,(R u62 (R u26 Z1507 26) 62),(R u62 (R u26 Z1507 26) 62)⟩,⟨Z2339,Z6885,Z2339,Z2339⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3914 u27 27),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z964,Z5118,Z964,Z964⟩,⟨Z1802,(R (R Z5661 u100 100) u124 124),Z1802,Z1802⟩,⟨(R u119 Z2656 119),Z7461,(R u119 Z2656 119),(R u119 Z2656 119)⟩⟩,⟨⟨(R u71 Z332 71),Z4370,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5259,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u71 Z2016 71),Z5765,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3018,(R Z7835 u52 52),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z577 76),(R Z4626 u114 114),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u26 Z1293 26),(R Z5473 u27 27),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2217,Z6611,Z2217,Z2217⟩,Z3456⟩,⟨⟨(R u71 Z749 71),(R Z4985 u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u127 Z1583 127),(R Z5573 u114 114),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2425 u63 63),Z6911,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3712⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4139,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z999,Z5158,Z999,Z999⟩,⟨Z1831,(R (R Z5681 u100 100) u114 114),Z1831,Z1831⟩,⟨(R (R Z2743 u54 54) u55 55),(R Z7559 u52 52),(R (R Z2743 u54 54) u55 55),(R (R Z2743 u54 54) u55 55)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4448 u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R Z5308 u124 124),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨Z2055,(R Z5800 u124 124),Z2055,Z2055⟩,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u58 58) 62) u64 64)⟩,⟨⟨Z609,(R Z4676 u114 114),Z609,Z609⟩,⟨(R Z1391 u92 92),(R Z5491 u27 27),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2239,Z6733,Z2239,Z2239⟩,Z3531⟩,⟨⟨Z800,Z5012,Z800,Z800⟩,⟨Z1614,(R Z5595 u100 100),Z1614,Z1614⟩,⟨Z2461,Z7013,Z2461,Z2461⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z864,Z5060,Z864,Z864⟩,⟨(R u65 Z1700 65),Z5620,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2547 121),Z7164,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z290,Z4220,Z290,Z290⟩,⟨Z1044,(R Z5212 u27 27),Z1044,Z1044⟩,⟨Z1923,Z5710,Z1923,Z1923⟩,⟨Z2878,Z7713,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z431 65),(R Z4500 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1220,(R (R Z5441 u27 27) u124 124),Z1220,Z1220⟩,⟨(R u121 Z2117 121),Z5832,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3353⟩,⟨⟨Z663,(R Z4925 u100 100),Z663,Z663⟩,⟨Z1472,(R Z5521 u100 100),Z1472,Z1472⟩,⟨Z2310,Z6858,Z2310,Z2310⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3862,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z938 u27 27),(R (R Z5100 u27 27) u124 124),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1734,(R (R Z5641 u114 114) u124 124),Z1734,Z1734⟩,⟨(R u119 Z2640 119),(R Z7330 u52 52),(R u119 Z2640 119),(R u119 Z2640 119)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4342 u27 27),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1081,Z5237,Z1081,Z1081⟩,⟨(R Z1973 u118 118),Z5744,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2944 57),Z7808,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R Z4582 u124 124),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5459 u27 27),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u110 Z2175 110),(R Z5869 u124 124),(R u110 Z2175 110),(R u110 Z2175 110)⟩,Z3425⟩,⟨⟨(R u7 Z720 7),(R Z4963 u27 27),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u62 Z1515 62),(R Z5549 u124 124),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 (R u110 Z2382 110) 126),Z6889,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4062 u27 27),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z970,(R Z5125 u124 124),Z970,Z970⟩,⟨(R Z1813 u100 100),(R (R Z5666 u100 100) u114 114),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2663,Z7469,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z336 7),Z4403,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1137 7),(R Z5266 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u119 (R u71 Z2022 71) 119),(R Z5772 u124 124),(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u76 Z585 76),Z4638,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u26 Z1305 26),(R Z5477 u27 27),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2223,Z6675,Z2223,Z2223⟩,Z3472⟩,⟨⟨Z774,(R Z4989 u124 124),Z774,Z774⟩,⟨(R u127 Z1588 127),(R Z5579 u124 124),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u127 Z2430 127),Z6921,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3729⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4154,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1006,Z5165,Z1006,Z1006⟩,⟨(R Z1844 u52 52),(R (R Z5685 u100 100) u124 124),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u119 Z2761 119),(R Z7586 u52 52),(R u119 Z2761 119),(R u119 Z2761 119)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4464 u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1193,(R Z5423 u27 27),Z1193,Z1193⟩,⟨Z2072,(R (R Z5805 u114 114) u124 124),Z2072,Z2072⟩,(R u127 (R u119 Z3257 119) 127)⟩,⟨⟨Z628,(R (R Z4688 u114 114) u124 124),Z628,Z628⟩,⟨(R u28 (R u26 Z1407 26) 28),(R (R Z5496 u27 27) u114 114),(R u28 (R u26 Z1407 26) 28),(R u28 (R u26 Z1407 26) 28)⟩,⟨Z2243,Z6764,Z2243,Z2243⟩,Z3547⟩,⟨⟨Z804,(R Z5023 u114 114),Z804,Z804⟩,⟨(R Z1630 u64 64),Z5600,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7054,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3783,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z823 1),Z5037,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5605,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2487,Z7075,Z2487,Z2487⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4180,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1017 u92 92),(R Z5176 u124 124),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1877,(R (R Z5691 u100 100) u124 124),Z1877,Z1877⟩,⟨(R u119 Z2854 119),(R Z7616 u52 52),(R u119 Z2854 119),(R u119 Z2854 119)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4475 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1204,(R (R Z5429 u27 27) u124 124),Z1204,Z1204⟩,⟨Z2080,(R Z5812 u124 124),Z2080,Z2080⟩,Z3321⟩,⟨⟨Z644,(R Z4716 u124 124),Z644,Z644⟩,⟨Z1449,(R (R Z5504 u27 27) u124 124),Z1449,Z1449⟩,⟨Z2250,Z6798,Z2250,Z2250⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3830,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z887,(R Z5071 u124 124),Z887,Z887⟩,⟨Z1712,(R Z5626 u114 114),Z1712,Z1712⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7270 u52 52),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z297,(R Z4318 u27 27),Z297,Z297⟩,⟨Z1056,(R Z5219 u27 27),Z1056,Z1056⟩,⟨Z1937,(R Z5719 u114 114),Z1937,Z1937⟩,⟨(R u119 Z2910 119),(R Z7774 u52 52),(R u119 Z2910 119),(R u119 Z2910 119)⟩⟩,⟨⟨(R u26 Z459 26),Z4535,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1225,(R (R Z5447 u27 27) u100 100),Z1225,Z1225⟩,⟨(R u121 Z2128 121),(R Z5840 u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3373⟩,⟨⟨Z680,Z4934,Z680,Z680⟩,⟨Z1490,(R (R Z5526 u100 100) u114 114),Z1490,Z1490⟩,⟨(R Z2320 u46 46),Z6865,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3874,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z945,Z5108,Z945,Z945⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5653 u100 100),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u119 Z2646 119),(R Z7375 u52 52),(R u119 Z2646 119),(R u119 Z2646 119)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4352 u27 27),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1102 u54 54),(R Z5248 u100 100),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u7 Z1990 7),Z5754,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2955 121),(R Z7815 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z526 76),Z4596,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u121 Z1277 121),(R Z5465 u27 27),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2196,Z6331,Z2196,Z2196⟩,Z3445⟩,⟨⟨(R u71 Z736 71),Z4976,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1553,Z5562,Z1553,Z1553⟩,⟨(R u126 (R u110 Z2391 110) 126),Z6895,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4100 u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z976,(R Z5142 u114 114),Z976,Z976⟩,⟨Z1819,(R Z5672 u100 100),Z1819,Z1819⟩,⟨(R (R (R Z2716 u100 100) u114 114) u124 124),(R Z7499 u52 52),(R (R (R Z2716 u100 100) u114 114) u124 124),(R (R (R Z2716 u100 100) u114 114) u124 124)⟩⟩,⟨⟨(R u7 Z342 7),Z4428,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1161 71),(R Z5283 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2041,(R Z5784 u124 124),Z2041,Z2041⟩,(R u121 Z3060 121)⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z4652 u114 114),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨Z1384,(R Z5483 u27 27),Z1384,Z1384⟩,⟨Z2232,Z6715,Z2232,Z2232⟩,Z3501⟩,⟨⟨(R u76 Z790 76),(R (R Z4996 u100 100) u114 114),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u127 Z1595 127),(R Z5588 u100 100),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u127 Z2441 127),Z6938,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3789,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z847 65),Z5048,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1672 1),(R Z5611 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2498,Z7145,Z2498,Z2498⟩⟩,⟨⟨Z267,(R Z4196 u27 27),Z267,Z267⟩,⟨(R Z1021 u92 92),(R Z5185 u124 124),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1893,(R (R (R Z5696 u100 100) u114 114) u124 124),Z1893,Z1893⟩,⟨(R u127 (R u119 Z2860 119) 127),Z7678,(R u127 (R u119 Z2860 119) 127),(R u127 (R u119 Z2860 119) 127)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4484 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1209,(R Z5434 u27 27),Z1209,Z1209⟩,⟨(R u57 Z2086 57),Z5820,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3327⟩,⟨⟨Z650,Z4908,Z650,Z650⟩,⟨Z1458,Z5511,Z1458,Z1458⟩,⟨Z2259,Z6831,Z2259,Z2259⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3839,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z912 u90 90) u114 114),(R Z5091 u27 27),(R (R Z912 u90 90) u114 114),(R (R Z912 u90 90) u114 114)⟩,⟨Z1723,(R Z5632 u114 114),Z1723,Z1723⟩,⟨Z2613,Z7295,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z308 7),(R Z4328 u27 27),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1072,Z5224,Z1072,Z1072⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5730 u124 124),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2930 u118 118) u128 128),Z7799,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R u76 Z479 76),Z4556,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1229,(R (R Z5451 u27 27) u100 100),Z1229,Z1229⟩,⟨Z2145,(R Z5850 u124 124),Z2145,Z2145⟩,Z3385⟩,⟨⟨Z705,(R (R Z4954 u27 27) u100 100),Z705,Z705⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5530 u100 100) u124 124),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2332,(R Z6876 u52 52),Z2332,Z2332⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3878,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z952,(R Z5115 u100 100),Z952,Z952⟩,⟨Z1788,(R (R Z5657 u100 100) u114 114),Z1788,Z1788⟩,⟨(R u119 Z2651 119),(R Z7386 u52 52),(R u119 Z2651 119),(R u119 Z2651 119)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4360 u27 27),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5253 u100 100),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u71 Z2010 71),(R Z5762 u114 114),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2962 121),(R Z7825 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z545,(R Z4614 u124 124),Z545,Z545⟩,⟨(R u28 (R u26 Z1289 26) 28),(R Z5469 u27 27),(R u28 (R u26 Z1289 26) 28),(R u28 (R u26 Z1289 26) 28)⟩,⟨Z2207,Z6515,Z2207,Z2207⟩,Z3451⟩,⟨⟨(R u71 Z745 71),Z4982,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1578 u27 27) u63 63),Z5567,(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,⟨Z2401,(R Z6899 u52 52),Z2401,Z2401⟩,Z3707⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4124,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u28 Z984 28),Z5150,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1825,(R Z5676 u100 100),Z1825,Z1825⟩,⟨Z2738,Z7541,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z362 71),Z4438,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1169 71),(R Z5296 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2050,Z5793,Z2050,Z2050⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z599,(R Z4668 u124 124),Z599,Z599⟩,⟨(R Z1388 u92 92),(R (R Z5488 u27 27) u114 114),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2236,Z6726,Z2236,Z2236⟩,Z3517⟩,⟨⟨(R u76 Z796 76),(R (R Z5000 u100 100) u124 124),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1606,(R (R Z5592 u100 100) u114 114),Z1606,Z1606⟩,⟨Z2449,(R Z6957 u52 52),Z2449,Z2449⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3806,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z854 65),(R Z5054 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1694 65),Z5617,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2512 57),(R Z7150 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z285,(R Z4208 u100 100),Z285,Z285⟩,⟨Z1032,(R Z5209 u27 27),Z1032,Z1032⟩,⟨Z1919,(R (R Z5703 u100 100) u124 124),Z1919,Z1919⟩,⟨(R u127 (R u119 Z2868 119) 127),Z7707,(R u127 (R u119 Z2868 119) 127),(R u127 (R u119 Z2868 119) 127)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4492 u100 100) u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1215,(R Z5438 u27 27),Z1215,Z1215⟩,⟨(R u57 Z2100 57),Z5828,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3341⟩,⟨⟨Z654,(R Z4922 u27 27),Z654,Z654⟩,⟨Z1469,Z5517,Z1469,Z1469⟩,⟨(R u76 Z2281 76),Z6852,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3606⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3859,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z916 u90 90) u114 114),(R (R Z5096 u27 27) u114 114),(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,⟨Z1729,(R Z5638 u114 114),Z1729,Z1729⟩,⟨(R (R Z2635 u52 52) u55 55),Z7303,(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4336 u27 27),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1077,(R Z5233 u124 124),Z1077,Z1077⟩,⟨(R u110 Z1959 110),(R Z5738 u114 114),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u57 Z2941 57),Z7804,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z4570,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨Z1233,(R Z5456 u27 27),Z1233,Z1233⟩,⟨(R Z2160 u58 58),(R (R Z5860 u114 114) u124 124),(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3410⟩,⟨⟨(R u7 Z714 7),(R Z4959 u27 27),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u62 Z1509 62),(R Z5540 u124 124),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2347 u125 125),Z6886,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3927 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z966,Z5120,Z966,Z966⟩,⟨Z1803,(R Z5663 u100 100),Z1803,Z1803⟩,⟨(R u119 Z2657 119),Z7463,(R u119 Z2657 119),(R u119 Z2657 119)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4376 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1129,Z5261,Z1129,Z1129⟩,⟨(R u71 Z2018 71),(R Z5766 u124 124),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3020 57),(R Z7844 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4628 u114 114),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u28 (R u26 Z1299 26) 28),(R Z5474 u27 27),(R u28 (R u26 Z1299 26) 28),(R u28 (R u26 Z1299 26) 28)⟩,⟨Z2219,(R Z6623 u52 52),Z2219,Z2219⟩,Z3458⟩,⟨⟨(R u71 Z751 71),Z4986,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1584,(R Z5574 u114 114),Z1584,Z1584⟩,⟨(R Z2426 u63 63),Z6912,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3713⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4140,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1000,(R Z5159 u114 114),Z1000,Z1000⟩,⟨Z1833,(R Z5682 u100 100),Z1833,Z1833⟩,⟨(R Z2744 u54 54),(R Z7562 u52 52),(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u71 Z366 71),Z4451,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R Z5310 u124 124),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨Z2058,(R Z5802 u114 114),Z2058,Z2058⟩,(R u127 (R u119 Z3254 119) 127)⟩,⟨⟨Z615,(R Z4680 u114 114),Z615,Z615⟩,⟨(R Z1392 u92 92),(R (R Z5492 u27 27) u124 124),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2240,Z6740,Z2240,Z2240⟩,Z3534⟩,⟨⟨(R u76 Z801 76),Z5014,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u28 Z1617 28),(R (R Z5596 u100 100) u124 124),(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨Z2463,(R Z7014 u52 52),Z2463,Z2463⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3826,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u26 Z873 26),Z5062,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u65 Z1701 65),Z5621,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2548 121),(R Z7165 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z292,Z4228,Z292,Z292⟩,⟨Z1046,(R Z5214 u27 27),Z1046,Z1046⟩,⟨Z1924,Z5714,Z1924,Z1924⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R Z7716 u52 52),(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64)⟩⟩,⟨⟨Z436,(R Z4504 u100 100),Z436,Z436⟩,⟨Z1221,(R (R Z5443 u27 27) u100 100),Z1221,Z1221⟩,⟨(R u121 Z2119 121),(R Z5833 u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3355⟩,⟨⟨(R Z675 u46 46),Z4926,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1473,(R Z5522 u100 100),Z1473,Z1473⟩,⟨Z2313,Z6859,Z2313,Z2313⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3863,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z940,Z5102,Z940,Z940⟩,⟨(R (R Z1759 u100 100) u114 114),Z5643,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2642,Z7339,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z319 71),(R Z4344 u27 27),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1087,Z5239,Z1087,Z1087⟩,⟨Z1977,(R Z5745 u124 124),Z1977,Z1977⟩,⟨(R u57 Z2945 57),Z7809,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4583 u124 124),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u57 Z1253 57),(R Z5460 u27 27),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u110 Z2180 110),Z6031,(R u110 Z2180 110),(R u110 Z2180 110)⟩,Z3427⟩,⟨⟨(R u7 Z722 7),(R (R Z4964 u27 27) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u62 Z1516 62),(R Z5553 u114 114),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 (R u110 Z2384 110) 126),Z6890,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,Z3671⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4064 u27 27),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z971,(R Z5127 u100 100),Z971,Z971⟩,⟨(R Z1814 u100 100),(R Z5667 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2699,Z7479,Z2699,Z2699⟩⟩,⟨⟨(R u7 Z337 7),(R Z4414 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1141 7),Z5270,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u119 (R u71 Z2023 71) 119),(R Z5774 u114 114),(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R u76 Z587 76),Z4639,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R u26 Z1313 26) u58 58),(R Z5478 u27 27),(R (R u26 Z1313 26) u58 58),(R (R u26 Z1313 26) u58 58)⟩,⟨Z2224,(R Z6683 u52 52),Z2224,Z2224⟩,Z3473⟩,⟨⟨(R Z779 u12 12),(R Z4992 u100 100),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u127 Z1589 127),Z5581,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u127 Z2433 127),Z6924,(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4158,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1008,(R Z5166 u114 114),Z1008,Z1008⟩,⟨Z1871,(R (R Z5687 u100 100) u114 114),Z1871,Z1871⟩,⟨Z2764,Z7607,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z370 71),(R Z4469 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1195,(R Z5424 u27 27),Z1195,Z1195⟩,⟨Z2076,Z5807,Z2076,Z2076⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨Z631,Z4695,Z631,Z631⟩,⟨(R u28 (R u26 Z1409 26) 28),(R (R (R Z5497 u27 27) u114 114) u124 124),(R u28 (R u26 Z1409 26) 28),(R u28 (R u26 Z1409 26) 28)⟩,⟨Z2244,Z6785,Z2244,Z2244⟩,Z3548⟩,⟨⟨Z808,(R Z5027 u124 124),Z808,Z808⟩,⟨Z1640,Z5601,Z1640,Z1640⟩,⟨(R (R Z2478 u46 46) u64 64),Z7060,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3776⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31690 ok31690)
