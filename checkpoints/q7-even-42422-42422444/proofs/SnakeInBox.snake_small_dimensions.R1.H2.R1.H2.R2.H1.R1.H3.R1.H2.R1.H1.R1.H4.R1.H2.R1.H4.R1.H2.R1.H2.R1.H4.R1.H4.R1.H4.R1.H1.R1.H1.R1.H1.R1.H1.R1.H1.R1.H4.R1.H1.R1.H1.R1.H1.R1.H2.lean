import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s22968 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1008900881645305900) (lf 155653) (lf 155653)) (node (lf 8707709976289488486564) (lf 15436071014) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 140752589652128) (lf 6493974572352735019030) (lf 140752589652128) (lf 140752589652128)) (lf 3522875)) (node (node (lf 253963) (lf 16643981364) (lf 253963) (lf 253963)) (node (lf 9224218816401005428890) (lf 1130491477466808342) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 136904835899593) (lf 7969786163542802956324) (lf 136904835899593) (lf 136904835899593)) (lf 3285391)) (node (node (lf 972865490509791368) (lf 9150503904843137646664) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 48933703852103) (lf 1103512761730449446) (lf 48933703852103) (lf 48933703852103)) (node (lf 958517) (lf 108857020432452) (lf 958517) (lf 958517)) (lf 116556688949259)) (node (node (lf 15235063971) (lf 9150593983432754987092) (lf 15235063971) (lf 15235063971)) (node (lf 6107619411) (lf 15972868206) (lf 6107619411) (lf 6107619411)) (lf 3318163) (lf 112155958018088))) (node (node (node (lf 1089541) (lf 1116994970222805044) (lf 1089541) (lf 1089541)) (node (lf 35737416605737) (lf 1130491476527284232) (lf 35737416605737) (lf 35737416605737)) (node (lf 59930430971973) (lf 7305703369191469744150) (lf 59930430971973) (lf 59930430971973)) (lf 3260743)) (node (node (lf 1812127763) (lf 102263037837370) (lf 1812127763) (lf 1812127763)) (node (lf 1581121) (lf 1130491477735243802) (lf 1581121) (lf 1581121)) (node (lf 7315742797) (lf 12349423658) (lf 7315742797) (lf 7315742797)) (lf 3187075)) (node (node (lf 18143888187405) (lf 125357748158536) (lf 18143888187405) (lf 18143888187405)) (node (lf 128107668906183) (lf 1103490772168654896) (lf 128107668906183) (lf 128107668906183)) (node (lf 1693419988264583256) (lf 8781695123058330501190) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 7822194192156302082076)) (node (node (lf 1368103) (lf 737366) (lf 1368103) (lf 1368103)) (node (lf 48934106488855) (lf 101164197216264) (lf 48934106488855) (lf 48934106488855)) (lf 3293455) (lf 1117018059967332392))) (node (node (node (lf 11074183301) (lf 116554273030196) (lf 11074183301) (lf 11074183301)) (node (lf 1387172460461703204) (lf 1130512367248523272) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 61029808136231) (lf 104463671476246) (lf 61029808136231) (lf 61029808136231)) (lf 3539285)) (node (node (lf 10537312389) (lf 918839882871832640) (lf 10537312389) (lf 10537312389)) (node (lf 5033746499) (lf 1130514567882424352) (lf 5033746499) (lf 5033746499)) (node (lf 958547) (lf 118759067680816) (lf 958547) (lf 958547)) (lf 85767678558219)) (node (node (lf 8117414155484147122316) (lf 1117004865827684428) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1663170) (lf 2056376) (lf 1663170) (lf 1663170)) (lf 1007725) (lf 1008892084881113116)) (node (node (lf 10920940888539839889416) (lf 16643981398) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 12691900403601495457864) (lf 8781388846397831544844) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3178785) (lf 9150422824656682041388))) (node (node (node (lf 614411) (lf 136347495645236) (lf 614411) (lf 614411)) (node (lf 1107989974287171734) (lf 1130500272888872972) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 9076870067985174806694) (lf 96767761055776) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490145)) (node (node (lf 12416458903) (lf 1116998268757950528) (lf 12416458903) (lf 12416458903)) (node (lf 97926681115943860034904068) (lf 1071946879120293924) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 2007219) (lf 1071965575314260038) (lf 2007219) (lf 2007219)) (lf 102260353220619)) (node (node (lf 10625756967207516225564) (lf 13691240524) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 5436465223) (lf 138004279394372) (lf 5436465223) (lf 5436465223)) (lf 9445858999802391134396) (lf 94565113888808)) (node (node (lf 59926672416805) (lf 125359358771296) (lf 59926672416805) (lf 59926672416805)) (node (lf 12765696388194831515674) (lf 828752501322055700) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3391789) (lf 9150503889449974857772)))) (node (node (node (node (lf 548875) (lf 125355869110316) (lf 548875) (lf 548875)) (node (lf 8707709976289488437388) (lf 136347898544234) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6913040483) (lf 7305631311597431685142) (lf 6913040483) (lf 6913040483)) (lf 3408193)) (node (node (lf 2214731789) (lf 105565599039546) (lf 2214731789) (lf 2214731789)) (node (lf 12685107357) (lf 1103478675795738646) (lf 12685107357) (lf 12685107357)) (node (lf 1117020816129425608) (lf 1044925280483311652) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3359091)) (node (node (lf 50031738724379) (lf 116561655005256) (lf 50031738724379) (lf 50031738724379)) (node (lf 48933166964745) (lf 1130512369530224682) (lf 48933166964745) (lf 48933166964745)) (node (lf 8523817079) (lf 118753162035268) (lf 8523817079) (lf 8523817079)) (lf 737291)) (node (node (lf 55528894275619) (lf 9150611997831264501844) (lf 55528894275619) (lf 55528894275619)) (node (lf 14295916691) (lf 7969714090555602108424) (lf 14295916691) (lf 14295916691)) (lf 3178761) (lf 14227767336))) (node (node (node (lf 4630585349) (lf 954873077803057204) (lf 4630585349) (lf 4630585349)) (node (lf 1369129474381381648) (lf 1130494775062216712) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 107598678076773038304280612) (lf 8781442895090918227990) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3195211)) (node (node (lf 14161191059) (lf 9150611983537613340730) (lf 14161191059) (lf 14161191059)) (node (lf 175926222913568) (lf 1130507970409906202) (lf 175926222913568) (lf 175926222913568)) (node (lf 7315497005) (lf 101166881472560) (lf 7315497005) (lf 7315497005)) (lf 3416479)) (node (node (lf 1279039888305586188) (lf 109959619362888) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 118760746303624) (lf 138000521101360) (lf 118760746303624) (lf 118760746303624)) (node (lf 136904835801273) (lf 14496235600) (lf 136904835801273) (lf 136904835801273)) (lf 102265050841116)) (node (node (lf 15503515811) (lf 15033172054) (lf 15503515811) (lf 15503515811)) (node (lf 12618104419007622332438) (lf 891787497708224520) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3227927) (lf 136347495776296))) (node (node (node (lf 319495) (lf 1117009263874179124) (lf 319495) (lf 319495)) (node (lf 12416606375) (lf 1103500665089097736) (lf 12416606375) (lf 12416606375)) (node (lf 128108608643239) (lf 1071939182068891670) (lf 128108608643239) (lf 128108608643239)) (lf 3490135)) (node (node (lf 954848892909928580) (lf 918839885556187200) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 14161633475) (lf 1103473179177041956) (lf 14161633475) (lf 14161633475)) (node (lf 974899) (lf 972881985465417790) (lf 974899) (lf 974899)) (lf 94560953106443)) (node (node (lf 4228128799) (lf 1117004865827717196) (lf 4228128799) (lf 4228128799)) (node (lf 44535388921869) (lf 1103490773108179006) (lf 44535388921869) (lf 44535388921869)) (lf 2056413) (lf 10469720092)) (node (node (lf 10994736873683535806474) (lf 15033172058) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 136903762026697) (lf 101164465553420) (lf 136903762026697) (lf 136903762026697)) (lf 3293473) (lf 105564659515436))) (node (node (node (lf 81000833945388945089052676) (lf 1117015860944044084) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 2039993) (lf 1103512759985618956) (lf 2039993) (lf 2039993)) (node (lf 57731273498665) (lf 101165807829024) (lf 57731273498665) (lf 57731273498665)) (lf 3424613)) (node (node (lf 14564139159) (lf 1026926275271098432) (lf 14564139159) (lf 14564139159)) (node (lf 98530627489893313900199942) (lf 1103478676869480486) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2023603) (lf 127555697705040) (lf 2023603) (lf 2023603)) (lf 12885426187)) (node (node (lf 15100813469) (lf 1026937269984608340) (lf 15100813469) (lf 15100813469)) (node (lf 7449731143) (lf 1103509465343000646) (lf 7449731143) (lf 7449731143)) (lf 1720444884832141374) (lf 123151745187880)) (node (node (lf 11068532859376786292748) (lf 123153758896224) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14832804045) (lf 101165002522644) (lf 14832804045) (lf 14832804045)) (lf 3211569) (lf 954857686116761644)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11543593004) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1958065) (lf 2056309) (lf 1958065) (lf 1958065)) (node (lf 6913024035) (lf 8560009908611962896406) (lf 6913024035) (lf 6913024035)) (lf 3547567)) (node (node (lf 3288473609) (lf 112162668904506) (lf 3288473609) (lf 3288473609)) (node (lf 1564735) (lf 134700241289238) (lf 1564735) (lf 1564735)) (node (lf 61030211084363) (lf 7969786164642314584102) (lf 61030211084363) (lf 61030211084363)) (lf 3252619)) (node (node (lf 102814874558611) (lf 13422477384) (lf 102814874558611) (lf 102814874558611)) (node (lf 44535120437257) (lf 1103509463463952426) (lf 44535120437257) (lf 44535120437257)) (node (lf 8523800663) (lf 1044953867785797700) (lf 8523800663) (lf 8523800663)) (lf 15435874315)) (node (node (lf 55528894308389) (lf 14227947604) (lf 55528894308389) (lf 55528894308389)) (node (lf 12544308436063486623812) (lf 7969741112153366380552) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3178765) (lf 7114244136))) (node (node (node (lf 2483200005) (lf 109959619084340) (lf 2483200005) (lf 2483200005)) (node (lf 3959857203) (lf 1130500272620437512) (lf 3959857203) (lf 3959857203)) (node (lf 9003074085041039229092) (lf 101165136740374) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3211601)) (node (node (lf 7748434236364146507923) (lf 102263037968442) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9445602264933595545776) (lf 16845586458) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1957999) (lf 12349472816) (lf 1957999) (lf 1957999)) (lf 3539325)) (node (node (lf 121506572230797) (lf 8486457149184428113996) (lf 121506572230797) (lf 121506572230797)) (node (lf 58829979623499) (lf 1103512762401538096) (lf 58829979623499) (lf 58829979623499)) (lf 9187586568371679461560) (lf 900805693153017884)) (node (node (lf 26940786663433) (lf 15301640278) (lf 26940786663433) (lf 26940786663433)) (node (lf 66526426882133) (lf 891787498379329544) (lf 66526426882133) (lf 66526426882133)) (lf 3162395) (lf 136347898544168))) (node (node (node (lf 9740205138888510980100) (lf 125351037157428) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416508055) (lf 1130534357481406472) (lf 12416508055) (lf 12416508055)) (node (lf 128108608413863) (lf 7010483408616565243930) (lf 128108608413863) (lf 128108608413863)) (lf 3440987)) (node (node (lf 1252047976952643590) (lf 9150539929242110165056) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 55531042021443) (lf 792723702625468452) (lf 55531042021443) (lf 55531042021443)) (node (lf 811091) (lf 12348686404) (lf 811091) (lf 811091)) (lf 109955995041803)) (node (node (lf 1318945) (lf 125358016593996) (lf 1318945) (lf 1318945)) (node (lf 59928820162573) (lf 1130522266477199422) (lf 59928820162573) (lf 59928820162573)) (lf 2105565) (lf 1035913684658733084)) (node (node (lf 102815948431523) (lf 15435874394) (lf 102815948431523) (lf 102815948431523)) (node (lf 15101272265) (lf 1044912086343778316) (lf 15101272265) (lf 15101272265)) (lf 3260711) (lf 900814490588217388))) (node (node (node (lf 112711552835717) (lf 1117018059967332404) (lf 112711552835717) (lf 112711552835717)) (node (lf 34638576050203) (lf 1130493676355878932) (lf 34638576050203) (lf 34638576050203)) (node (lf 66527500738633) (lf 104464342564896) (lf 66527500738633) (lf 66527500738633)) (lf 3424615)) (node (node (lf 12416360585) (lf 12885770304) (lf 12416360585) (lf 12416360585)) (node (lf 126457260597442) (lf 134701315031078) (lf 126457260597442) (lf 126457260597442)) (node (lf 1859795) (lf 15570763880) (lf 1859795) (lf 1859795)) (lf 13422362635)) (node (node (lf 1335331) (lf 1117009263874195540) (lf 1335331) (lf 1335331)) (node (lf 53331750395921) (lf 138003205521488) (lf 53331750395921) (lf 53331750395921)) (lf 141303889002688) (lf 102261695397928)) (node (node (lf 97318390292621) (lf 15301689444) (lf 97318390292621) (lf 97318390292621)) (node (lf 53332287299617) (lf 8781559987581718446100) (lf 53332287299617) (lf 53332287299617)) (lf 3391797) (lf 94565114232876)))) (node (node (node (node (lf 1335443) (lf 11543756844) (lf 1335443) (lf 1335443)) (node (lf 1564839) (lf 1103464381204840456) (lf 1564839) (lf 1564839)) (node (lf 15504007363) (lf 765694405394120726) (lf 15504007363) (lf 15504007363)) (lf 3260741)) (node (node (lf 5436219409) (lf 12482953274) (lf 5436219409) (lf 5436219409)) (node (lf 1432179870104240158) (lf 1130514567211335702) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 109412288176133265261609002) (lf 1044936279760633894) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3449251)) (node (node (lf 12483518610) (lf 123158724870216) (lf 12483518610) (lf 12483518610)) (node (lf 57730333810761) (lf 1103486374122078256) (lf 57730333810761) (lf 57730333810761)) (node (lf 2023655) (lf 1071965570347958342) (lf 2023655) (lf 2023655)) (lf 774704900767809564)) (node (node (lf 94569074278532) (lf 14228111444) (lf 94569074278532) (lf 94569074278532)) (node (lf 9003002018649834406036) (lf 792708306576998408) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3162383) (lf 123152416636968))) (node (node (node (lf 10000343173) (lf 112157300195380) (lf 10000343173) (lf 10000343173)) (node (lf 1466531) (lf 1130507969201946632) (lf 1466531) (lf 1466531)) (node (lf 1892455) (lf 855766397136388118) (lf 1892455) (lf 1892455)) (lf 3391829)) (node (node (lf 46732801187861) (lf 900825484362317888) (lf 46732801187861) (lf 46732801187861)) (node (lf 9445602263833815416992) (lf 1130496975696117792) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 69826438291535) (lf 1071953475719954480) (lf 69826438291535) (lf 69826438291535)) (lf 3441023)) (node (node (lf 6936696433977169445004) (lf 1008918473160179788) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 99740291233317385788735498) (lf 134703463465030) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1007723) (lf 112160655638556)) (node (node (lf 57727649128485) (lf 126452293746774) (lf 57727649128485) (lf 57727649128485)) (node (lf 53332287332425) (lf 1044909887320621064) (lf 53332287332425) (lf 53332287332425)) (lf 3391773) (lf 11543150636))) (node (node (node (lf 13422895236) (lf 136347495612468) (lf 13422895236) (lf 13422895236)) (node (lf 855785096216887446) (lf 1103473177566429196) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 131407143297191) (lf 8781541976481743814682) (lf 131407143297191) (lf 131407143297191)) (lf 3318163)) (node (node (lf 10805764245) (lf 12885606464) (lf 10805764245) (lf 10805764245)) (node (lf 55531042086981) (lf 1130507971080994852) (lf 55531042086981) (lf 55531042086981)) (node (lf 2023669) (lf 130854232637508) (lf 2023669) (lf 2023669)) (lf 125351036878859)) (node (node (lf 53330676293661) (lf 13691076684) (lf 53330676293661) (lf 53330676293661)) (node (lf 129756131049612) (lf 16442327108) (lf 129756131049612) (lf 129756131049612)) (lf 2007229) (lf 10470015004)) (node (node (lf 26941055131685) (lf 8456585306) (lf 26941055131685) (lf 26941055131685)) (node (lf 50033349713947) (lf 828744804740546580) (lf 50033349713947) (lf 50033349713947)) (lf 3522857) (lf 8265060173910305767468))) (node (node (node (lf 112161729912964) (lf 126452293746740) (lf 112161729912964) (lf 112161729912964)) (node (lf 11585104749883086422042) (lf 138001058529300) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 13282196222757367775272) (lf 828753601907441700) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3391851)) (node (node (lf 14563942537) (lf 12885934144) (lf 14563942537) (lf 14563942537)) (node (lf 44535120453701) (lf 134701315129382) (lf 44535120453701) (lf 44535120453701)) (node (lf 2007157) (lf 8781541996272953114686) (lf 2007157) (lf 2007157)) (lf 1026932871938015243)) (node (node (lf 6644129827) (lf 14227816532) (lf 6644129827) (lf 6644129827)) (node (lf 12396644407632502259728) (lf 138004682096720) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3219847) (lf 12885426216)) (node (node (lf 130304007577741) (lf 15301853284) (lf 130304007577741) (lf 130304007577741)) (node (lf 1585320401054597152) (lf 8781623037976501747732) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3522869) (lf 94565114265644))))) (node (node (node (node (node (lf 286725) (lf 123156845821996) (lf 286725) (lf 286725)) (node (lf 8707655931444491223180) (lf 1117019159881777254) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 140752589619360) (lf 828750302432985110) (lf 140752589619360) (lf 140752589619360)) (lf 3309887)) (node (node (lf 647199) (lf 1032244) (lf 647199) (lf 647199)) (node (lf 9224227823600260169882) (lf 1130493676490096662) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1117020816129425608) (lf 101166076166180) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3309935)) (node (node (lf 972878685320429716) (lf 954873077937373256) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 57729796874311) (lf 1103478677137915946) (lf 57729796874311) (lf 57729796874311)) (node (lf 2040053) (lf 972886377069330500) (lf 2040053) (lf 2040053)) (lf 6040502283)) (node (node (lf 11476983971) (lf 1008922873220038740) (lf 11476983971) (lf 11476983971)) (node (lf 5839151171) (lf 16846274670) (lf 5839151171) (lf 5839151171)) (lf 3416479) (lf 13690830888))) (node (node (node (lf 872488965) (lf 105560230330420) (lf 872488965) (lf 872488965)) (node (lf 11215908654132547092496) (lf 1103472077786349576) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 57731139018789) (lf 792716003158392854) (lf 57731139018789) (lf 57731139018789)) (lf 3293511)) (node (node (lf 5570224147) (lf 123157785346106) (lf 5570224147) (lf 5570224147)) (node (lf 35738356162593) (lf 1130494776270176282) (lf 35738356162593) (lf 35738356162593)) (node (lf 7315742765) (lf 1071950177185071146) (lf 7315742765) (lf 7315742765)) (lf 3219847)) (node (node (lf 1279039888305635348) (lf 9150611991234194735176) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 128106595147913) (lf 1130512369932877872) (lf 128106595147913) (lf 128106595147913)) (node (lf 1693419988130267224) (lf 8560262138778398425162) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 94568469331996)) (node (node (lf 1324080283297005574) (lf 136347495645270) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 12618104419557713788998) (lf 972878683709308936) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3326223) (lf 15435874344))) (node (node (node (lf 738671712145571973) (lf 1008922871206674484) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 1387172460461703188) (lf 1130514566271811592) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 108203214782563847118798918) (lf 8560145016600784257046) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359063)) (node (node (lf 14295474325) (lf 918839884214009920) (lf 14295474325) (lf 14295474325)) (node (lf 13624729795) (lf 137999447359520) (lf 13624729795) (lf 13624729795)) (node (lf 1007735) (lf 8781623053369664536624) (lf 1007735) (lf 1007735)) (lf 85767946993675)) (node (node (lf 8117414157133615890572) (lf 112158642454604) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1679437) (lf 134705745166440) (lf 1679437) (lf 1679437)) (lf 208915397509228) (lf 10469687324)) (node (node (lf 1400875) (lf 1032278) (lf 1400875) (lf 1400875)) (node (lf 123709622493385) (lf 828755799320117260) (lf 123709622493385) (lf 123709622493385)) (lf 3211553) (lf 7527136367765052981292))) (node (node (node (lf 1155085) (lf 8456454196) (lf 1155085) (lf 1155085)) (node (lf 1107989973884518550) (lf 1103490769752735756) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1908841) (lf 8781442900588476366880) (lf 1908841) (lf 1908841)) (lf 3514795)) (node (node (lf 14563942551) (lf 105561572720704) (lf 14563942551) (lf 14563942551)) (node (lf 1630279) (lf 1103512761596231716) (lf 1630279) (lf 1630279)) (node (lf 2056439) (lf 111063023091786) (lf 2056439) (lf 2056439)) (lf 102260621656075)) (node (node (lf 10625756967207516225552) (lf 1117004866230616140) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 7449747535) (lf 134706147213380) (lf 7449747535) (lf 7449747535)) (lf 69826975227967) (lf 11543085096)) (node (node (lf 59926672416781) (lf 9150612004428334268512) (lf 59926672416781) (lf 59926672416781)) (node (lf 15101305045) (lf 93468420816916) (lf 15101305045) (lf 15101305045)) (lf 3457325) (lf 954857684774584364)))) (node (node (node (node (lf 286739) (lf 9150611975841031946284) (lf 286739) (lf 286739)) (node (lf 1450155) (lf 16644030584) (lf 1450155) (lf 1450155)) (node (lf 7181475939) (lf 720658409120333846) (lf 7181475939) (lf 7181475939)) (lf 3440961)) (node (node (lf 3288473613) (lf 9150449853951027707962) (lf 3288473613) (lf 3288473613)) (node (lf 12953559213) (lf 1130500273559961622) (lf 12953559213) (lf 12953559213)) (node (lf 136355080093896) (lf 130852890460196) (lf 136355080093896) (lf 136355080093896)) (lf 3391859)) (node (node (lf 50031738740763) (lf 9150539933640156676168) (lf 50031738740763) (lf 50031738740763)) (node (lf 57729259986953) (lf 1130514568553513002) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121147495) (lf 127550328799300) (lf 8121147495) (lf 8121147495)) (lf 8456454155)) (node (node (lf 29140078370853) (lf 1026937271729553492) (lf 29140078370853) (lf 29140078370853)) (node (lf 116562394103954) (lf 828752500516749320) (lf 116562394103954) (lf 116562394103954)) (lf 3227913) (lf 1117009263874179112))) (node (node (node (lf 1409392645) (lf 109957203165236) (lf 1409392645) (lf 1409392645)) (node (lf 12953460909) (lf 1103475376321282056) (lf 12953460909) (lf 12953460909)) (node (lf 107598678058756990325784612) (lf 855785094336987158) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3293515)) (node (node (lf 10403111059) (lf 126456320278586) (lf 10403111059) (lf 10403111059)) (node (lf 106115691389089) (lf 137999044608026) (lf 106115691389089) (lf 106115691389089)) (node (lf 15906676941) (lf 891813893100847152) (lf 15906676941) (lf 15906676941)) (lf 3441021)) (node (node (lf 88521223397525) (lf 136352864600136) (lf 88521223397525) (lf 88521223397525)) (node (lf 127556839325832) (lf 16845766704) (lf 127556839325832) (lf 127556839325832)) (node (lf 9445854497302812360920) (lf 1044953867785797712) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 105563585773596)) (node (node (lf 1892519) (lf 1117015860944044118) (lf 1892519) (lf 1892519)) (node (lf 1777753) (lf 74772159954952) (lf 1777753) (lf 1777753)) (lf 3277079) (lf 8456585256))) (node (node (node (lf 581639) (lf 116556688949300) (lf 581639) (lf 581639)) (node (lf 12416606359) (lf 16845438984) (lf 12416606359) (lf 12416606359)) (node (lf 131407277777095) (lf 118757322850326) (lf 131407277777095) (lf 131407277777095)) (lf 3342681)) (node (node (lf 1237015) (lf 954868679890862144) (lf 1237015) (lf 1237015)) (node (lf 15235375299) (lf 1130494776941264932) (lf 15235375299) (lf 15235375299)) (node (lf 1007715) (lf 12752191550) (lf 1007715) (lf 1007715)) (lf 327687)) (node (node (lf 2080595991) (lf 1008918473831350348) (lf 2080595991) (lf 2080595991)) (node (lf 42336231399437) (lf 1130512370872401982) (lf 42336231399437) (lf 42336231399437)) (lf 2056381) (lf 123155772080156)) (node (node (lf 10994736881380184383498) (lf 125351439925338) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 14564368585) (lf 909828289194442764) (lf 14564368585) (lf 14564368585)) (lf 3326241) (lf 9150449846254446313516))) (node (node (node (lf 81000834017446539126980612) (lf 123153758814260) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16711688377) (lf 1130485979774369812) (lf 16711688377) (lf 16711688377)) (node (lf 66527500755017) (lf 972878685319921696) (lf 66527500755017) (lf 66527500755017)) (lf 3457381)) (node (node (lf 10805747849) (lf 125357211287616) (lf 10805747849) (lf 10805747849)) (node (lf 98531217785703672605851654) (lf 1130500274633703462) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056419) (lf 130854232637520) (lf 2056419) (lf 2056419)) (lf 1116998268757737479)) (node (node (lf 123708011454621) (lf 1035944469373567060) (lf 123708011454621) (lf 123708011454621)) (node (lf 53331750412365) (lf 1103512763877933126) (lf 53331750412365) (lf 53331750412365)) (lf 17249018081) (lf 426024)) (node (node (lf 11068532857727317475340) (lf 136354475212896) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14832803997) (lf 12349243412) (lf 14832803997) (lf 14832803997)) (lf 3260721) (lf 116559775957036)))) (node (node (node (node (lf 1204357) (lf 1116987273641803820) (lf 1204357) (lf 1204357)) (node (lf 1400999) (lf 1103458883646619656) (lf 1400999) (lf 1400999)) (node (lf 15504023779) (lf 8781370837496880168982) (lf 15504023779) (lf 15504023779)) (lf 3178821)) (node (node (lf 5435957257) (lf 954865381355978810) (lf 5435957257) (lf 5435957257)) (node (lf 69823350956091) (lf 137998776172566) (lf 69823350956091) (lf 69823350956091)) (node (lf 61030211084331) (lf 891813892429758502) (lf 61030211084331) (lf 61030211084331)) (lf 3375481)) (node (node (lf 10470252690) (lf 1117002666804428872) (lf 10470252690) (lf 10470252690)) (node (lf 57730333745221) (lf 1130531061228175402) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986798679) (lf 8781560015069509140550) (lf 7986798679) (lf 7986798679)) (lf 868363)) (node (node (lf 55528894341157) (lf 1117009263874359380) (lf 55528894341157) (lf 55528894341157)) (node (lf 12544308436063486623764) (lf 828759097586614280) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3195149) (lf 704552))) (node (node (node (lf 4630683653) (lf 954875276826345524) (lf 4630683653) (lf 4630683653)) (node (lf 3557187619) (lf 134702523547656) (lf 3557187619) (lf 3557187619)) (node (lf 1099005867797004452) (lf 972878684648833046) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3244369)) (node (node (lf 1220629) (lf 136351925076026) (lf 1220629) (lf 1220629)) (node (lf 9445602264933595545760) (lf 1130534358689366042) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 69826438324327) (lf 891809487940780080) (lf 69826438324327) (lf 69826438324327)) (lf 3359103)) (node (node (lf 88521223348365) (lf 954875278302806092) (lf 88521223348365) (lf 88521223348365)) (node (lf 58829979607107) (lf 1130534360165761072) (lf 58829979607107) (lf 58829979607107)) (lf 9445854496202495295672) (lf 900805693421453340)) (node (node (lf 57727649128487) (lf 1117018059967332438) (lf 57727649128487) (lf 57727649128487)) (node (lf 53332287348809) (lf 7969885227341442498568) (lf 53332287348809) (lf 53332287348809)) (lf 3195163) (lf 918828887084269612))) (node (node (node (lf 79791760605864921497911300) (lf 126450683002932) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16577405095) (lf 1130485979237498892) (lf 16577405095) (lf 16577405095)) (node (lf 131407143526599) (lf 8781370839695903424538) (lf 131407143526599) (lf 131407143526599)) (lf 3473755)) (node (node (lf 1252047977422446598) (lf 954868682575216704) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 46734412161093) (lf 1130500274499485732) (lf 46734412161093) (lf 46734412161093)) (node (lf 811059) (lf 118759604551748) (lf 811059) (lf 811059)) (lf 116553870114827)) (node (node (lf 53328528793629) (lf 9150611993433217990732) (lf 53328528793629) (lf 53328528793629)) (node (lf 12249124497688531386436) (lf 16845881406) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 2105533) (lf 10469851164)) (node (node (lf 12550758563) (lf 126452293746778) (lf 12550758563) (lf 12550758563)) (node (lf 16711950553) (lf 130851279847436) (lf 16711950553) (lf 16711950553)) (lf 3309863) (lf 109962706092076))) (node (node (node (lf 112711552966797) (lf 125352782102580) (lf 112711552966797) (lf 112711552966797)) (node (lf 11585104751532957909034) (lf 1130496974890811412) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 66527500738601) (lf 1044923081460056096) (lf 66527500738601) (lf 66527500738601)) (lf 3457383)) (node (node (lf 14563844233) (lf 1116998268758081600) (lf 14563844233) (lf 14563844233)) (node (lf 15436677319) (lf 1103490771497566246) (lf 15436677319) (lf 15436677319)) (node (lf 1859763) (lf 15973417070) (lf 1859763) (lf 1859763)) (lf 109959619084299)) (node (node (lf 2617548835) (lf 116556688965716) (lf 2617548835) (lf 2617548835)) (node (lf 53331750363153) (lf 2056272) (lf 53331750363153) (lf 53331750363153)) (lf 3162371) (lf 12482723880)) (node (node (lf 95119232770189) (lf 1117018059967381604) (lf 95119232770189) (lf 95119232770189)) (node (lf 193520556769360) (lf 972858889278717972) (lf 193520556769360) (lf 193520556769360)) (lf 3424565) (lf 11543429164)))) (node (node (node (node (lf 1597587) (lf 1116987274044571692) (lf 1597587) (lf 1597587)) (node (lf 1958055) (lf 1130485978969063432) (lf 1958055) (lf 1958055)) (node (lf 15504007331) (lf 828759098526138390) (lf 15504007331) (lf 15504007331)) (lf 3162439)) (node (node (lf 1204243) (lf 1116994970223034426) (lf 1204243) (lf 1204243)) (node (lf 1432213955031851038) (lf 1130522263792844822) (lf 1432213955031851038) (lf 1432213955031851038)) (node (lf 109412288167125515646877738) (lf 1071957877524906022) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3473785)) (node (node (lf 1286173) (lf 9150593976835685220424) (lf 1286173) (lf 1286173)) (node (lf 48933703852041) (lf 1130507971886301232) (lf 48933703852041) (lf 48933703852041)) (node (lf 2039929) (lf 118760544075846) (lf 2039929) (lf 2039929)) (lf 918820090991149084)) (node (node (lf 125355869642914) (lf 123151745499222) (lf 125355869642914) (lf 125355869642914)) (node (lf 1098997070630109332) (lf 7969786148149640167432) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3211535) (lf 15033172008))) (node (node (node (lf 11074084997) (lf 13690830900) (lf 11074084997) (lf 11074084997)) (node (lf 1466515) (lf 134699301765128) (lf 1466515) (lf 1466515)) (node (lf 61029942616135) (lf 7305766419586253045782) (lf 61029942616135) (lf 61029942616135)) (lf 3424597)) (node (node (lf 10537312403) (lf 8265042170506912530496) (lf 10537312403) (lf 10537312403)) (node (lf 1597507) (lf 1130500274231050272) (lf 1597507) (lf 1597507)) (node (lf 1648378493627318350) (lf 891809488611885104) (lf 1648378493627318350) (lf 1648378493627318350)) (lf 3506559)) (node (node (lf 8117288054694580748428) (lf 1026932871938097228) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13691871426) (lf 16443179088) (lf 13691871426) (lf 13691871426)) (lf 1007707) (lf 954848888681562140)) (node (node (lf 57727112224777) (lf 868438) (lf 57727112224777) (lf 57727112224777)) (node (lf 66526963769429) (lf 118756383326216) (lf 66526963769429) (lf 66526963769429)) (lf 3440925) (lf 1116987273641361452))) (node (node (node (lf 106507) (lf 8456421428) (lf 106507) (lf 106507)) (node (lf 1107989974287270054) (lf 1130494775330652172) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 9076870068535266394310) (lf 118757591285786) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3375457)) (node (node (lf 10134659209) (lf 1116998268757917760) (lf 10134659209) (lf 10134659209)) (node (lf 55531042021381) (lf 134701180813348) (lf 55531042021381) (lf 55531042021381)) (node (lf 2056437) (lf 108863999836230) (lf 2056437) (lf 2056437)) (lf 425995)) (node (node (lf 53330676293649) (lf 1117004865827848268) (lf 53330676293649) (lf 53330676293649)) (node (lf 1062970472097464460) (lf 2007108) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 1941725) (lf 94564040146984)) (node (node (lf 26941055131661) (lf 16643981402) (lf 26941055131661) (lf 26941055131661)) (node (lf 1558312547387064394) (lf 7010438369321756573716) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3162411) (lf 8412634126500250615852))) (node (node (node (lf 112161730035853) (lf 868404) (lf 112161730035853) (lf 112161730035853)) (node (lf 9224227824150620029098) (lf 1103509461987557396) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136904835916005) (lf 7969741127546529169444) (lf 136904835916005) (lf 136904835916005)) (lf 3441003)) (node (node (lf 14564139169) (lf 1116998269160849472) (lf 14564139169) (lf 14564139169)) (node (lf 48933166964805) (lf 1103500667102363686) (lf 48933166964805) (lf 48933166964805)) (node (lf 991349) (lf 12751339582) (lf 991349) (lf 991349)) (lf 13690830859)) (node (node (lf 11208532131) (lf 8412724220483030745172) (lf 11208532131) (lf 11208532131)) (node (lf 1728595) (lf 16443441240) (lf 1728595) (lf 1728595)) (lf 3252619) (lf 954873077803057192)) (node (node (lf 103915460010125) (lf 1117018060370149476) (lf 103915460010125) (lf 103915460010125)) (node (lf 140752589652184) (lf 8781695095570539806740) (lf 140752589652184) (lf 140752589652184)) (lf 3359035) (lf 11543461932))))) (node (node (node (node (node (lf 548869) (lf 1008900882987483180) (lf 548869) (lf 548869)) (node (lf 8707709976289488486540) (lf 16643981418) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1153045214430691488) (lf 7010483406417541988374) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3350935)) (node (node (lf 9961593097067841011718) (lf 136347898544180) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 12953559227) (lf 1130494776001740822) (lf 12953559227) (lf 12953559227)) (node (lf 136355080093924) (lf 12349374500) (lf 136355080093924) (lf 136355080093924)) (lf 3342703)) (node (node (lf 1269787) (lf 954873078205808712) (lf 1269787) (lf 1269787)) (node (lf 44535120453641) (lf 1130500274902138922) (lf 44535120453641) (lf 44535120453641)) (node (lf 2007269) (lf 1044943972181000260) (lf 2007269) (lf 2007269)) (lf 704523)) (node (node (lf 8338730055520019054755) (lf 1026937270387376212) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5839151123) (lf 1103512766159634536) (lf 5839151123) (lf 5839151123)) (lf 3449251) (lf 116554004594728))) (node (node (node (lf 1409359877) (lf 12885426228) (lf 1409359877) (lf 1409359877)) (node (lf 1369121227708629008) (lf 1130493675550572552) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 59930162274341) (lf 7969786155846221561878) (lf 59930162274341) (lf 59930162274341)) (lf 3342663)) (node (node (lf 10403094675) (lf 1026922976736215098) (lf 10403094675) (lf 10403094675)) (node (lf 175926223028272) (lf 1130496975293464602) (lf 175926223028272) (lf 175926223028272)) (node (lf 7315693645) (lf 8781541985277836836906) (lf 7315693645) (lf 7315693645)) (lf 3375485)) (node (node (lf 1279039888305635340) (lf 126457259802696) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 128107668906121) (lf 1130514568956166192) (lf 128107668906121) (lf 128107668906121)) (node (lf 141303956185305) (lf 130855440597066) (lf 141303956185305) (lf 141303956185305)) (lf 10469408796)) (node (node (lf 10847144904496058220550) (lf 1026943867054456918) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12618104419557713788950) (lf 12349145096) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3162391) (lf 126452293746728))) (node (node (node (lf 73735) (lf 1026937269984591924) (lf 73735) (lf 73735)) (node (lf 11363716796102272647188) (lf 134699301863432) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 108203214782563847118798886) (lf 8781505945485701529622) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3408215)) (node (node (lf 14295408773) (lf 112163071557696) (lf 14295408773) (lf 14295408773)) (node (lf 14161600707) (lf 16845635616) (lf 14161600707) (lf 14161600707)) (node (lf 974947) (lf 104465953226814) (lf 974947) (lf 974947)) (lf 1026906483658555403)) (node (node (lf 2214846491) (lf 112157300310092) (lf 2214846491) (lf 2214846491)) (node (lf 44535388921925) (lf 138004280049768) (lf 44535388921925) (lf 44535388921925)) (lf 2105595) (lf 1116978477548617756)) (node (node (lf 58827831877675) (lf 136347898544214) (lf 58827831877675) (lf 58827831877675)) (node (lf 136904298930389) (lf 828759097855049740) (lf 136904298930389) (lf 136904298930389)) (lf 3244321) (lf 8265006130714777223212))) (node (node (node (lf 42334217805837) (lf 123152416636980) (lf 42334217805837) (lf 42334217805837)) (node (lf 1581241) (lf 1103509461450686476) (lf 1581241) (lf 1581241)) (node (lf 66527500755045) (lf 101165807730720) (lf 66527500755045) (lf 66527500755045)) (lf 3539297)) (node (node (lf 12416376969) (lf 123158187999296) (lf 12416376969) (lf 12416376969)) (node (lf 47834058006599) (lf 1103475378334548006) (lf 47834058006599) (lf 47834058006599)) (node (lf 2023651) (lf 118759604551760) (lf 2023651) (lf 2023651)) (lf 1026922976333217803)) (node (node (lf 10625756967207516209168) (lf 116554273046612) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 5302214727) (lf 134703462613062) (lf 5302214727) (lf 5302214727)) (lf 1720444884832141422) (lf 1116987273641295912)) (node (node (lf 59926403915789) (lf 126458870415456) (lf 59926403915789) (lf 59926403915789)) (node (lf 15101305037) (lf 8781442893991406600212) (lf 15101305037) (lf 15101305037)) (lf 3522861) (lf 954857685043019820)))) (node (node (node (node (lf 548883) (lf 1026915281496997932) (lf 548883) (lf 548883)) (node (lf 1450151) (lf 134699302215688) (lf 1450151) (lf 1450151)) (node (lf 7181492323) (lf 7969714098252183502870) (lf 7181492323) (lf 7181492323)) (lf 3506497)) (node (node (lf 5435957261) (lf 109963645616186) (lf 5435957261) (lf 5435957261)) (node (lf 12953559197) (lf 134702523662358) (lf 12953559197) (lf 12953559197)) (node (lf 136355080077512) (lf 8781695104366632828964) (lf 136355080077512) (lf 136355080077512)) (lf 3424627)) (node (node (lf 85231410240267290920763402) (lf 954873080621727816) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 48933703852101) (lf 138000118448170) (lf 48933703852101) (lf 48933703852101)) (node (lf 8121147479) (lf 130849266335812) (lf 8121147479) (lf 8121147479)) (lf 15033171979)) (node (node (lf 55528357437477) (lf 126458065109076) (lf 55528357437477) (lf 55528357437477)) (node (lf 1744981) (lf 7969732104954111623176) (lf 1744981) (lf 1744981)) (lf 3293449) (lf 116556688949288))) (node (node (node (lf 2483134469) (lf 109958276907060) (lf 2483134469) (lf 2483134469)) (node (lf 12886352044) (lf 1130496974085505032) (lf 12886352044) (lf 12886352044)) (node (lf 107598678076771388835266596) (lf 101165136642070) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3457357)) (node (node (lf 12013756563) (lf 12483117114) (lf 12013756563) (lf 12013756563)) (node (lf 106115288670369) (lf 1130512368456482842) (lf 106115288670369) (lf 106115288670369)) (node (lf 15906676909) (lf 101166881570864) (lf 15906676909) (lf 15906676909)) (lf 3473789)) (node (node (lf 88521223397517) (lf 13422805064) (lf 88521223397517) (lf 88521223397517)) (node (lf 127557845983368) (lf 1103509463866605616) (lf 127557845983368) (lf 127557845983368)) (node (lf 9445854497302812360888) (lf 1071975465952673872) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 9150449837458353291292)) (node (node (lf 26940786663461) (lf 123153758814294) (lf 26940786663461) (lf 26940786663461)) (node (lf 53332287348821) (lf 972852292208853000) (lf 53332287348821) (lf 53332287348821)) (lf 3293463) (lf 16643981352))) (node (node (node (lf 1122313) (lf 6040502324) (lf 1122313) (lf 1122313)) (node (lf 12819308711) (lf 1103509461182251016) (lf 12819308711) (lf 12819308711)) (node (lf 131407277777063) (lf 8560262110191096102934) (lf 131407277777063) (lf 131407277777063)) (lf 3359067)) (node (node (lf 1252017190627065862) (lf 954868680159297600) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1017928978064261315) (lf 1130496975964553252) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 1007699) (lf 108863999754308) (lf 1007699) (lf 1007699)) (lf 327691)) (node (node (lf 4228112411) (lf 123158993305676) (lf 4228112411) (lf 4228112411)) (node (lf 59928820162629) (lf 1130514569895690302) (lf 59928820162629) (lf 59928820162629)) (lf 2105589) (lf 125354795368476)) (node (node (lf 10994736881380117200906) (lf 15301640282) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16711885013) (lf 101164465651724) (lf 16711885013) (lf 16711885013)) (lf 3162407) (lf 7527172396562072010796))) (node (node (node (lf 95118293049477) (lf 125351439925300) (lf 95118293049477) (lf 95118293049477)) (node (lf 1531963) (lf 1130488178797658132) (lf 1531963) (lf 1531963)) (node (lf 66527500754985) (lf 12349341728) (lf 66527500754985) (lf 66527500754985)) (lf 3506533)) (node (node (lf 12416458901) (lf 9150611986836148224064) (lf 12416458901) (lf 12416458901)) (node (lf 127007083520195) (lf 138001058676774) (lf 127007083520195) (lf 127007083520195)) (node (lf 2056403) (lf 14497022040) (lf 2056403) (lf 2056403)) (lf 109957203165195)) (node (node (lf 15101075617) (lf 116555346788436) (lf 15101075617) (lf 15101075617)) (node (lf 53331750412361) (lf 16845979722) (lf 53331750412361) (lf 53331750412361)) (lf 17249018049) (lf 136347495333928)) (node (node (lf 11068532859376786243596) (lf 15033417824) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14832738461) (lf 8781505944386189901844) (lf 14832738461) (lf 14832738461)) (lf 3309873) (lf 954857687458938924)))) (node (node (node (node (lf 1335429) (lf 94566456573996) (lf 1335429) (lf 1335429)) (node (lf 1564843) (lf 1130480481410842632) (lf 1564843) (lf 1564843)) (node (lf 15369789635) (lf 828752501456273430) (lf 15369789635) (lf 15369789635)) (lf 3195205)) (node (node (lf 3288604689) (lf 954865382698156090) (lf 3288604689) (lf 3288604689)) (node (lf 69823350956063) (lf 1103490770423824406) (lf 69823350956063) (lf 69823350956063)) (node (lf 61030076604459) (lf 972878685722574886) (lf 61030076604459) (lf 61030076604459)) (lf 3408249)) (node (node (lf 12483526811) (lf 109959619199048) (lf 12483526811) (lf 12483526811)) (node (lf 48933166948361) (lf 134702523875376) (lf 48933166948361) (lf 48933166948361)) (node (lf 16712130791) (lf 972886377069412422) (lf 16712130791) (lf 16712130791)) (lf 16643981323)) (node (node (lf 125905692565667) (lf 116556689129556) (lf 125905692565667) (lf 125905692565667)) (node (lf 12544308434414017740820) (lf 792708305771692040) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3244301) (lf 8456421416))) (node (node (node (lf 4630814725) (lf 112156226453556) (lf 4630814725) (lf 4630814725)) (node (lf 3557187603) (lf 138001058430984) (lf 3557187603) (lf 3557187603)) (node (lf 1099008066820260004) (lf 12349259798) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3342673)) (node (node (lf 29139004465171) (lf 12483280954) (lf 29139004465171) (lf 29139004465171)) (node (lf 9445602264933595480224) (lf 1130493677161185312) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 61030076833871) (lf 96762392510512) (lf 61030076833871) (lf 61030076833871)) (lf 3383707)) (node (node (lf 103914654638221) (lf 116561923440716) (lf 103914654638221) (lf 103914654638221)) (node (lf 99739700883462732043010058) (lf 138001461477438) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2056315) (lf 109961632350236)) (node (node (lf 57727112241161) (lf 125352782102614) (lf 57727112241161) (lf 57727112241161)) (node (lf 66526963769431) (lf 8560181037701221892104) (lf 66526963769431) (lf 66526963769431)) (lf 3293467) (lf 1008900880973856812))) (node (node (node (lf 9740205152083120300038) (lf 7114244148) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 16577405079) (lf 1130491476795719692) (lf 16577405079) (lf 16577405079)) (node (lf 127008828350631) (lf 93468823470106) (lf 127008828350631) (lf 127008828350631)) (lf 3490139)) (node (node (lf 10256777031044682629126) (lf 1008911876090413120) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 55530505183301) (lf 134702523777060) (lf 55530505183301) (lf 55530505183301)) (node (lf 679987) (lf 1507396) (lf 679987) (lf 679987)) (lf 5771788299)) (node (node (lf 53330676293663) (lf 1026932873683042380) (lf 53330676293663) (lf 53330676293663)) (node (lf 129757137707210) (lf 1103509464806129726) (lf 129757137707210) (lf 129757137707210)) (lf 2007277) (lf 85770363551772)) (node (node (lf 102266125508770) (lf 868442) (lf 102266125508770) (lf 102266125508770)) (node (lf 16711885001) (lf 5903633724897170210836) (lf 16711885001) (lf 16711885001)) (lf 3408169) (lf 7822338316140471222316))) (node (node (node (lf 94568470126724) (lf 15435874356) (lf 94568470126724) (lf 94568470126724)) (node (lf 11585104751532957909018) (lf 1130500273425743892) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 57731139051561) (lf 1071944679626932256) (lf 57731139051561) (lf 57731139051561)) (lf 3211625)) (node (node (lf 14564139157) (lf 105561572851776) (lf 14564139157) (lf 14564139157)) (node (lf 15436669122) (lf 1130512369261789222) (lf 15436669122) (lf 15436669122)) (node (lf 1728691) (lf 1071984267011932264) (lf 1728691) (lf 1728691)) (lf 112155958018059)) (node (node (lf 2886000675) (lf 1008922871206723668) (lf 2886000675) (lf 2886000675)) (node (lf 101553310987325458780586000) (lf 134705744511056) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3187075) (lf 1116994970222805032)) (node (node (lf 97318390243469) (lf 125352782151780) (lf 97318390243469) (lf 97318390243469)) (node (lf 193520556769312) (lf 1071938082557263892) (lf 193520556769312) (lf 193520556769312)) (lf 3473717) (lf 1116987273641639980)))) (node (node (node (node (lf 1597603) (lf 102261695397940) (lf 1597603) (lf 1597603)) (node (lf 1958079) (lf 1130488177992351752) (lf 1958079) (lf 1958079)) (node (lf 1876069) (lf 7010555464011580047382) (lf 1876069) (lf 1876069)) (lf 3211591)) (node (node (lf 1543675923) (lf 102261695660090) (lf 1543675923) (lf 1543675923)) (node (lf 12953575611) (lf 16845553686) (lf 12953575611) (lf 12953575611)) (node (lf 1941613) (lf 828759099868315690) (lf 1941613) (lf 1941613)) (lf 3506553)) (node (node (lf 18143888236565) (lf 1008916276150272072) (lf 18143888236565) (lf 18143888236565)) (node (lf 57729796874249) (lf 134701986119728) (lf 57729796874249) (lf 57729796874249)) (node (lf 13872496543863466164312) (lf 8560262136579375169606) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 85769020833820)) (node (node (lf 125355399856260) (lf 125351037190230) (lf 125355399856260) (lf 125355399856260)) (node (lf 1098999269653364884) (lf 101164197117960) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3244303) (lf 1117015860944044072))) (node (node (node (lf 10000375941) (lf 1117004865827602484) (lf 10000375941) (lf 10000375941)) (node (lf 12550824099) (lf 137997836648456) (lf 12550824099) (lf 12550824099)) (node (lf 61029942616103) (lf 855766397941694486) (lf 61029942616103) (lf 61029942616103)) (lf 3473749)) (node (node (lf 14295408787) (lf 109964048269376) (lf 14295408787) (lf 14295408787)) (node (lf 4765294659) (lf 134702523744288) (lf 4765294659) (lf 4765294659)) (node (lf 1958118) (lf 108863462883376) (lf 1958118) (lf 1958118)) (lf 3539327)) (node (node (lf 8117414157133615939732) (lf 112157300277324) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1671371) (lf 134704671424600) (lf 1671371) (lf 1671371)) (lf 1007675) (lf 116558702215196)) (node (node (lf 57727649128457) (lf 136347495776342) (lf 57727649128457) (lf 57727649128457)) (node (lf 66526426865737) (lf 8560262102494514708488) (lf 66526426865737) (lf 66526426865737)) (lf 3490077) (lf 837764095804915756))) (node (node (node (lf 221195) (lf 125351037190196) (lf 221195) (lf 221195)) (node (lf 1107989974287270038) (lf 1130496974353940492) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 9076870068535266394278) (lf 828752502127362080) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408225)) (node (node (lf 14563860629) (lf 105561572687936) (lf 14563860629) (lf 14563860629)) (node (lf 97926681079912863791333380) (lf 1103490771363348516) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2007267) (lf 13289062470) (lf 2007267) (lf 2007267)) (lf 900822184887795723)) (node (node (lf 10625612834976808796176) (lf 112158642618444) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 129757137707148) (lf 2056260) (lf 129757137707148) (lf 129757137707148)) (lf 1941693) (lf 1008900880973791272)) (node (node (lf 24741897609229) (lf 1032282) (lf 24741897609229) (lf 24741897609229)) (node (lf 1558312547387064346) (lf 8559964871516177481748) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3195179) (lf 918828889097732140))) (node (node (node (lf 918828892453707908) (lf 136347495776308) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 9224227824150620029082) (lf 1130531059751780372) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 128108608659657) (lf 828755800930730020) (lf 128108608659657) (lf 128108608659657)) (lf 3457387)) (node (node (lf 14564139145) (lf 918844282260521032) (lf 14564139145) (lf 14564139145)) (node (lf 57729259987013) (lf 16845684774) (lf 57729259987013) (lf 57729259987013)) (node (lf 958565) (lf 118760007204926) (lf 958565) (lf 958565)) (lf 116554004594699)) (node (node (lf 11476967587) (lf 8486511196778003169364) (lf 11476967587) (lf 11476967587)) (node (lf 5839167571) (lf 1103509466550960216) (lf 5839167571) (lf 5839167571)) (lf 3260675) (lf 109956934729768)) (node (node (lf 130303739076749) (lf 15435907174) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709823844512) (lf 5903651740395191353366) (lf 123709823844512) (lf 123709823844512)) (lf 3391803) (lf 1116987273641672748))))) (node (node (node (node (node (lf 155659) (lf 1026915280154820652) (lf 155659) (lf 155659)) (node (lf 8707709974640019669132) (lf 1032298) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1859683) (lf 720658408315027478) (lf 1859683) (lf 1859683)) (lf 3375425)) (node (node (lf 1140957193) (lf 864793390150582330) (lf 1140957193) (lf 1140957193)) (node (lf 12685107373) (lf 1130496975025029142) (lf 12685107373) (lf 12685107373)) (node (lf 128108541542600) (lf 1071957877390688292) (lf 128108541542600) (lf 128108541542600)) (lf 3482023)) (node (node (lf 50029859676187) (lf 8265096218100487585864) (lf 50029859676187) (lf 50029859676187)) (node (lf 57730333745223) (lf 1130507971483648042) (lf 57730333745223) (lf 57730333745223)) (node (lf 2007253) (lf 1071965570347876420) (lf 2007253) (lf 2007253)) (lf 737287)) (node (node (lf 1351717) (lf 125358553464916) (lf 1351717) (lf 1351717)) (node (lf 14295916739) (lf 1130534363923857512) (lf 14295916739) (lf 14295916739)) (lf 3383707) (lf 1008922871206674472))) (node (node (node (lf 2483101701) (lf 1116998268757737524) (lf 2483101701) (lf 2483101701)) (node (lf 1369129474381414416) (lf 1103473177297993736) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 107598678076773038304280644) (lf 8560081966206000955414) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3162443)) (node (node (lf 12013707411) (lf 125356808634426) (lf 12013707411) (lf 12013707411)) (node (lf 175926223028256) (lf 1130500273828397082) (lf 175926223028256) (lf 175926223028256)) (node (lf 7315693613) (lf 8781623050071129653290) (lf 7315693613) (lf 7315693613)) (lf 3391869)) (node (node (lf 1279038238836817932) (lf 13422641224) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 127557845983430) (lf 134701986218032) (lf 127557845983430) (lf 127557845983430)) (node (lf 141303956185273) (lf 8781695125257353756746) (lf 141303956185273) (lf 141303956185273)) (lf 837755299711893532)) (node (node (lf 1324114368157466630) (lf 1035951066443415638) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 12618104419557713690646) (lf 1044936277747367944) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 3211543) (lf 868392))) (node (node (node (lf 188423) (lf 14227767348) (lf 188423) (lf 188423)) (node (lf 1387172460461588500) (lf 137997836746760) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 108203214755541699262988326) (lf 1044917583901917206) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3424599)) (node (node (lf 117108525670533) (lf 9150503900445091135552) (lf 117108525670533) (lf 117108525670533)) (node (lf 15235342531) (lf 1103509462792863776) (lf 15235342531) (lf 15235342531)) (node (lf 974931) (lf 891817192172601406) (lf 974931) (lf 974931)) (lf 10469212171)) (node (node (lf 2214846487) (lf 13690945612) (lf 2214846487) (lf 2214846487)) (node (lf 59928820162635) (lf 134702925643838) (lf 59928820162635) (lf 59928820162635)) (lf 2056429) (lf 85770363387932)) (node (node (lf 10994520700901422022666) (lf 123152416637018) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 15101272277) (lf 8781442889593360089100) (lf 15101272277) (lf 15101272277)) (lf 3277089) (lf 864785693569187884))) (node (node (node (lf 80999653353768227677749252) (lf 15033172020) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16711688377) (lf 1044912087619141644) (lf 16711688377) (lf 16711688377)) (node (lf 57731273498697) (lf 891813892027105312) (lf 57731273498697) (lf 57731273498697)) (lf 3391845)) (node (node (lf 14563860617) (lf 9150593972437638709312) (lf 14563860617) (lf 14563860617)) (node (lf 56630687899719) (lf 1130496976098770982) (lf 56630687899719) (lf 56630687899719)) (node (lf 2023635) (lf 1507408) (lf 2023635) (lf 2023635)) (lf 12482723851)) (node (node (lf 12953329821) (lf 1008922871206690900) (lf 12953329821) (lf 12953329821)) (node (lf 7449731147) (lf 16845946950) (lf 7449731147) (lf 7449731147)) (lf 14093884496544902529086) (lf 94566456066088)) (node (node (lf 11068532859376786292772) (lf 15033253984) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 15101304989) (lf 101165002424340) (lf 15101304989) (lf 15101304989)) (lf 3178801) (lf 8486457131592242069548)))) (node (node (node (node (lf 548899) (lf 126455380754476) (lf 548899) (lf 548899)) (node (lf 1564849) (lf 137999716098084) (lf 1564849) (lf 1564849)) (node (lf 6913024067) (lf 87970996813846) (lf 6913024067) (lf 6913024067)) (lf 3522881)) (node (node (lf 2214731785) (lf 918836585679126586) (lf 2214731785) (lf 2214731785)) (node (lf 12684992669) (lf 1130507970141470742) (lf 12684992669) (lf 12684992669)) (node (lf 61030211084387) (lf 828759099599880230) (lf 61030211084387) (lf 61030211084387)) (lf 3506547)) (node (node (lf 85232590957989897410068490) (lf 109957203279944) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 57729796874309) (lf 16845717546) (lf 57729796874309) (lf 57729796874309)) (node (lf 8523800679) (lf 14496235588) (lf 8523800679) (lf 8523800679)) (lf 15301640203)) (node (node (lf 29139809902597) (lf 1035944470984310868) (lf 29139809902597) (lf 29139809902597)) (node (lf 48933972254741) (lf 828753600028393480) (lf 48933972254741) (lf 48933972254741)) (lf 3326217) (lf 123151745466408))) (node (node (node (lf 4630618117) (lf 13422362676) (lf 4630618117) (lf 4630618117)) (node (lf 1466419) (lf 1103478674856214536) (lf 1466419) (lf 1466419)) (node (lf 1099008067021611234) (lf 891813891356016662) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3178833)) (node (node (lf 14161240211) (lf 1116994970223198266) (lf 14161240211) (lf 14161240211)) (node (lf 7121298999747529801888) (lf 1130514567479771162) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15906480301) (lf 972878686393663536) (lf 15906480301) (lf 15906480301)) (lf 3506557)) (node (node (lf 86322065875085) (lf 1117002667207360584) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663051) (lf 1130531061630828592) (lf 1663051) (lf 1663051)) (node (lf 9445854497302812229816) (lf 130856380121176) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 864776898818342940)) (node (node (lf 22542605918217) (lf 125351439925334) (lf 22542605918217) (lf 22542605918217)) (node (lf 48934106603593) (lf 1044909887320522760) (lf 48934106603593) (lf 48934106603593)) (lf 3326231) (lf 1032232))) (node (node (node (lf 9740061023700435124228) (lf 123151745466420) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12819308695) (lf 1103512759717183496) (lf 12819308695) (lf 12819308695)) (node (lf 135805324288167) (lf 130851950936086) (lf 135805324288167) (lf 135805324288167)) (lf 3391835)) (node (node (lf 10256777031044682629126) (lf 116561118134336) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 55530505150531) (lf 1103478676735262756) (lf 55530505150531) (lf 55530505150531)) (node (lf 1007667) (lf 111063023042628) (lf 1007667) (lf 1007667)) (lf 11543085067)) (node (node (lf 4228112407) (lf 1026932872340865100) (lf 4228112407) (lf 4228112407)) (node (lf 44535388872717) (lf 138001460625470) (lf 44535388872717) (lf 44535388872717)) (lf 2105581) (lf 126454307012636)) (node (node (lf 12550774955) (lf 125352782102618) (lf 12550774955) (lf 12550774955)) (node (lf 136904298930377) (lf 12349177868) (lf 136904298930377) (lf 136904298930377)) (lf 3227943) (lf 900814489246040108))) (node (node (node (lf 112710479093893) (lf 15301640244) (lf 112710479093893) (lf 112710479093893)) (node (lf 34638576115755) (lf 1130491477332590612) (lf 34638576115755) (lf 34638576115755)) (node (lf 57731273269289) (lf 855771895499833376) (lf 57731273269289) (lf 57731273269289)) (lf 3408231)) (node (node (lf 14563942549) (lf 126456722931776) (lf 14563942549) (lf 14563942549)) (node (lf 13423403202) (lf 1130507971215212582) (lf 13423403202) (lf 13423403202)) (node (lf 2056371) (lf 1071975470918910040) (lf 2056371) (lf 2056371)) (lf 13422362631)) (node (node (lf 123158188531868) (lf 14227783764) (lf 123158188531868) (lf 123158188531868)) (node (lf 53331750395977) (lf 1103509465611436106) (lf 53331750395977) (lf 53331750395977)) (lf 17248821441) (lf 8456142888)) (node (node (lf 97318390292645) (lf 126459138850916) (lf 97318390292645) (lf 97318390292645)) (node (lf 1843297) (lf 8781541973183208931348) (lf 1843297) (lf 1843297)) (lf 3375413) (lf 1008900880974135340)))) (node (node (node (node (lf 1597573) (lf 136350985551916) (lf 1597573) (lf 1597573)) (node (lf 1958059) (lf 1130484879457419272) (lf 1958059) (lf 1958059)) (node (lf 15369789603) (lf 6494019608349008805910) (lf 15369789603) (lf 15369789603)) (lf 3227973)) (node (node (lf 5436088337) (lf 116560715481146) (lf 5436088337) (lf 5436088337)) (node (lf 69823216705567) (lf 1130512368188047382) (lf 69823216705567) (lf 69823216705567)) (node (lf 109412288176133265261609034) (lf 12349390886) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3424633)) (node (node (lf 102265051635858) (lf 13422510152) (lf 102265051635858) (lf 102265051635858)) (node (lf 57729259970569) (lf 138001058758704) (lf 57729259970569) (lf 57729259970569)) (node (lf 2040055) (lf 1044943972181082182) (lf 2040055) (lf 2040055)) (lf 1032203)) (node (node (lf 125905692565637) (lf 136353669906516) (lf 125905692565637) (lf 125905692565637)) (node (lf 1098999269854716114) (lf 7305703361494888349704) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 3326221) (lf 737320))) (node (node (node (lf 9463472261) (lf 1026932871938015284) (lf 9463472261) (lf 9463472261)) (node (lf 1532083) (lf 1103486371437723656) (lf 1532083) (lf 1532083)) (node (lf 1099008067021611172) (lf 1071957876451164182) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3375445)) (node (node (lf 29139004465157) (lf 1116994970625966138) (lf 29139004465157) (lf 29139004465157)) (node (lf 9445602264933327044768) (lf 1130494776672829472) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 69826438324303) (lf 1044931877553078320) (lf 69826438324303) (lf 69826438324303)) (lf 3408255)) (node (node (lf 121506840682637) (lf 9150539935839179931724) (lf 121506840682637) (lf 121506840682637)) (node (lf 99740291179273090748661770) (lf 16443179076) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1040507) (lf 900805695837372444)) (node (node (lf 26940786647049) (lf 15435874390) (lf 26940786647049) (lf 26940786647049)) (node (lf 66526426882121) (lf 972852292208951304) (lf 66526426882121) (lf 66526426882121)) (lf 3375389) (lf 94565113954348))) (node (node (node (lf 13490004101) (lf 704564) (lf 13490004101) (lf 13490004101)) (node (lf 12819161239) (lf 1130493675819008012) (lf 12819161239) (lf 12819161239)) (node (lf 135805726941383) (lf 8781415875692177211418) (lf 135805726941383) (lf 135805726941383)) (lf 3539291)) (node (node (lf 1237139) (lf 105560230510656) (lf 1237139) (lf 1237139)) (node (lf 55531042054213) (lf 138001058660388) (lf 55531042054213) (lf 55531042054213)) (node (lf 111830139851395718072385586) (lf 127555697705028) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 6040223755)) (node (node (lf 53328528777233) (lf 126457528238156) (lf 53328528777233) (lf 53328528777233)) (node (lf 120960038027404) (lf 134703462531140) (lf 120960038027404) (lf 120960038027404)) (lf 2007261) (lf 136349911810076)) (node (node (lf 1417261) (lf 136347495776346) (lf 1417261) (lf 1417261)) (node (lf 1117015867454554312) (lf 6493929535256949604372) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3457321) (lf 918828887755554860))) (node (node (node (lf 112160656171140) (lf 1117019159478976564) (lf 112160656171140) (lf 112160656171140)) (node (lf 11585104751532957843482) (lf 134702523645972) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 66527500509225) (lf 8781541979780278698016) (lf 66527500509225) (lf 66527500509225)) (lf 3359083)) (node (node (lf 12416458889) (lf 136352327729216) (lf 12416458889) (lf 12416458889)) (node (lf 1646665) (lf 1130514568285077542) (lf 1646665) (lf 1646665)) (node (lf 9224480056518695862450) (lf 1071961172301348926) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 112156226453515)) (node (node (lf 3422904355) (lf 116555346821204) (lf 3422904355) (lf 3422904355)) (node (lf 12396576851988690042896) (lf 134706147213392) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3195139) (lf 102263037575208)) (node (node (lf 130304007577765) (lf 136354743648356) (lf 130304007577765) (lf 130304007577765)) (node (lf 193520556703776) (lf 118757188632596) (lf 193520556703776) (lf 193520556703776)) (lf 3506485) (lf 94566456410156)))) (node (node (node (node (lf 106663500726404) (lf 12482723892) (lf 106663500726404) (lf 106663500726404)) (node (lf 1450033) (lf 1103469878763061256) (lf 1450033) (lf 1450033)) (node (lf 59930162520101) (lf 792716002353086486) (lf 59930162520101) (lf 59930162520101)) (lf 3227975)) (node (node (lf 1812111379) (lf 12482986042) (lf 1812111379) (lf 1812111379)) (node (lf 1564859) (lf 1103509462121775126) (lf 1564859) (lf 1564859)) (node (lf 7315742821) (lf 101166478917674) (lf 7315742821) (lf 7315742821)) (lf 3539321)) (node (node (lf 15944730714125) (lf 8486529204579442917448) (lf 15944730714125) (lf 15944730714125)) (node (lf 57730333745161) (lf 138000521003056) (lf 57730333745161) (lf 57730333745161)) (node (lf 1693419988264583272) (lf 8781623065464292442182) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 10469310492)) (node (node (lf 125355869642884) (lf 7114276950) (lf 125355869642884) (lf 125355869642884)) (node (lf 1098999269854716052) (lf 891813890416492552) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 3260687) (lf 15301640232))) (node (node (node (lf 11074117765) (lf 116554004594740) (lf 11074117765) (lf 11074117765)) (node (lf 12550824083) (lf 1103490769484300296) (lf 12550824083) (lf 12550824083)) (node (lf 57731273252903) (lf 7969849206241004863510) (lf 57731273252903) (lf 57731273252903)) (lf 3490133)) (node (node (lf 117108525670547) (lf 9150485886046581620800) (lf 117108525670547) (lf 117108525670547)) (node (lf 5033730115) (lf 1130507970812559392) (lf 5033730115) (lf 5033730115)) (node (lf 958563) (lf 8781541988576371720240) (lf 958563) (lf 958563)) (lf 900805692213133323)) (node (node (lf 8117414157133615939724) (lf 13690912844) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 13691871426) (lf 2007224) (lf 13691871426) (lf 13691871426)) (lf 2056379) (lf 85767947468828)) (node (node (lf 10920940892388331929636) (lf 8456585302) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 66526963769417) (lf 828752500785184780) (lf 66526963769417) (lf 66526963769417)) (lf 3522845) (lf 102266124582956))) (node (node (node (lf 352267) (lf 737332) (lf 352267) (lf 352267)) (node (lf 1107986675349635222) (lf 1103478675124649996) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 9076843046387410583718) (lf 828759099197227040) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3440993)) (node (node (lf 10805764233) (lf 12885639232) (lf 10805764233) (lf 10805764233)) (node (lf 97926681115941660810297348) (lf 1103509463061299236) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2007251) (lf 1044943977549987910) (lf 2007251) (lf 2007251)) (lf 954865381221548043)) (node (node (lf 10625756950164884652048) (lf 136353133035596) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5436465227) (lf 134705744511044) (lf 5436465227) (lf 5436465227)) (lf 1810621) (lf 1035922479140667432)) (node (node (lf 26941055082509) (lf 1026943867457142880) (lf 26941055082509) (lf 26941055082509)) (node (lf 1558312547386998810) (lf 828750302298767380) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3309867) (lf 112161729380396))) (node (node (node (lf 253969) (lf 8456585268) (lf 253969) (lf 253969)) (node (lf 9224227824150619963546) (lf 1130488178931875862) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 136904835915977) (lf 828759099465662500) (lf 136904835915977) (lf 136904835915977)) (lf 3539307)) (node (node (lf 828750302433935496) (lf 112163608428616) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 40136939708425) (lf 1103509463195516966) (lf 40136939708425) (lf 40136939708425)) (node (lf 958549) (lf 8781623061066245931070) (lf 958549) (lf 958549)) (lf 116554273030155)) (node (node (lf 12013838499) (lf 123159530176596) (lf 12013838499) (lf 12013838499)) (node (lf 6107603027) (lf 1044953869060997208) (lf 6107603027) (lf 6107603027)) (lf 3285391) (lf 13422362664)) (node (node (lf 6936768500368374268044) (lf 136354877866086) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1153045214430691488) (lf 7010456384819777716246) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3506491) (lf 94566456442924))))))
set_option maxRecDepth 524288 in
private def p22968 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a940cf8a86810303b4040807f17060854127811f1bc228b40d88224823f068402484eb09c6125408f81b109731d7c21c84611ace359208fca1b1486052c1a08a1d003636a2076cb830092085412788190d9206c408f80f701da286c5168a1700be05d404e80cd0b561a046f184b8823f1b240d88b83042a2b0c08f8a2d0af615e208fc6c9035a2b0c40c8b83049e012410a80f1023e2b345418a7100be05d404e857f0971047e10a811f00be016c6e18a5c823f2b0c5c1824f0092085408f8a871be603342d586810b3e2c34042411f807603f426d854909da03c41cc811f158620645c1824f0092152c29f81751b8606640a18019022e12e434085ab0ba22a6c5358a93071e294c09087208ba30334050809d14d912e6024859f0ba2021425c81a6823f1b240d68ac30362087c1278049042a152c2a4853f15022ae45108719156a017c0788a6f013a03342d28dc303321a8452a814300321644015811700ce047c55046c990322e0c0d0804909d6138c3af87610d92118425b8d671b6e386470d809501ee125456045db8d42176a52bcab714ae29722bdc36706d22a122bcc0491706017c042859d0af6173c2cd85790bba05d40e484951c4a2a126fbc4611bed389e5858d67161137660248dd89c4b11040d34e1f8122022c50a4e198122386c24a8a42944b06b40d88a24956f077c0ed8acc8e33152c2a48013006e00ec01c8da91b8e295409f8ab514de2a8408f81df035a1c622c5c6910b152a165218d671481296e02481b11c3116a612782191c4a387c5c18a850b52051c0a58ab7154636a46e882150036371c52d8ae70682076c57b84951021389602f821515cd387e04a8e25156d16a610c8a85008e2e0c57a80850b3a15ec2d48e1f1bdb011c0664af586ce0da457b8d6715e9035602380851bda0352712c09101ee28a270fc09b0142387a711c099010936261208d8904e9388635a85fa9c3f36a45514e1d8a0209046d0851e9c37085404a8091157203dc5164225842a36a40528a731b8a046c6e88a5d0056019c11285928bd3051c0a58aa0844b17a41124a5783b2295a70cc025009d385e2f882409c2b1a8c2c94db79b6e0892709caa3155e11046b38aac9a97135c2a18d4b0d1138462c385689c1f13ec2c38da29c1b00fc03a4e0b821622aa6b2caf7148637f40488d649bcf00dc03a45818a96152401b8039028115d62e685d30aea16042c486231bcd38262ce80849c0f02142cc859d0aea15ec2c4861f1bcf379c0294e05810a0bac2ce8e038d22187a700c04900962bd26ffc24f168137f60ba81a49bf7374455d4df986ce0da45928d67164537de4078811096620626facd6716cd2c361b18b0c9be7026c0508da9154937c60278001019917a635185e89bd737ac0424def8d2216a26f6c5a90d2216726f5c57f0b3d17b62c085ec9bd3052c54e4de7800a0baa6f2c05d00be2a926f1c0990122291a6f0caa502962a1a6efc6a10b4937760c887b8962f09345a04ac3812a02645614767962e06dc51a475f8ec21d9c259875e9bb7083c6ea4dd9810a16746ebc57b0b9e36ea2bfc57f0b5603326eac2150401374e10c825e9ba304b46e24dcf88fa06726e6c6a10b99372e35185b29b93083c6e3c54b0a8e0854102461b8d42186a2e0c6a30b35057e2ba85c102bd05760ae80851b6b36d42e04dc58a7e04526e1c03f0a9615240cc8075003203c46d4813c9b8303340278dbf8b4a1a842c44dbd8d6e19e635486789b73174c04285810b41067e29f8db88337066c00a819e9b7705d40d14db9815604626dbc0850bce36d635085989b6734ec28e4db1802e00740cc4daf8a1e159c2c3c6b30b0e1a9635285429b5b151c27584db085d36ae2a484ed09b60e5a6d4c53f023134f62848d3c9b4f141c1f483969b1336242fd4da58212048a6d1c5091b1936066c085fa9b431a546cfc6a90be136762ba862f06ed366e28982e7074536462a183f71b221a9a6ccc5170a0615b4133852e9b2f161c3034d9587ea13fc1be865f0c760e4a6c9c3f30c723646354865c9b1f0544061813c9b1b14dc2b44d8b8d66362635a85ee9b0f090c6adc5431ab617ca6c2c4fb0a411a3634684d68c771a6431d4d838c6e193635a864c9b031ad43494d7f874618dc321c6b50c8535f62dd8d7b8d3217ca6bcc28d0ac135de1f48d7589560d526b9c51d1ae30fcc6b7c6970d32197a6b6c505085e156c1cb4d6b89fe0ebc1be839082ff05fc0be8d629ad309f410a8d629acf0b0c1a04d65844a173435085e6850314fc14382809ac714fc140445589ee115417a4d61851615826afc6810b5535762a186691ab71a64355418182fe060427b4d59902e0a1c4594d578a2a14c2698c3e506b914ce28185328b0b150c15286a70d5218222c1c6ab0b0a17cc35385830d2a34c26aac3ed051e15826a9c3ed0ac1354629d83310942353e1ed8d4d8a8619346a5c6b50d49352627d851f0852351e34a86678d52199a6a2c53b0952350e0f385430bc61a1c35644df89da137c25783e50ac1350629d833107c134fe05480af027934f628f85671a771a4c69cc6b50d6534de05781129a6b34d44bf83b1135134d61da83bb12dd34ce1c38389003d34c629084c90481235625187a6917714ec1c083da917322e41da83b7117522e645c83bf11a922fe46d88e7076622fa28ec4fb0a39) (q (ReplayFast.packedGroup 6 0xbfc5b9805d008a024c1b08211043608745958afd16a606c40a68562915f2db402e804516e6024c1af82110436087410b8b2b15fa2d4c58781b102ea05342d14767808a0c1417547619bfe37a2390c091010e29822b1c5630109168e35981a48003000402845638b3a162c02941cb81262dca002c00500a105de2d18084801f09c429a853f092a0f6400788b10396073419b8a110ac605da345c35f16f10ce61a1833c849f04041278ab28667125419c41798b1618ca0bbc17902ee12a46a5400f84e20034007810f06660732312c0451c0d185e2cc80848bf737945528175034917ce597844b164517c66fa8b6c834b36e40d245df8d521a2c26b45d7808a06bc013804e8b5b12545b6400b808a163432c85d30346002c0018dc08b1b01142c685ad1be117060428db502c516d600880850b8215da2d2c6590bbd136e0a6805d09b515a634886168a43181431244db8532043430186590b690ab601f81f302fa0662137cb0504e22c6a112c58b0b29071e1c083dc822b017c0e34101956204042cf81150be636b40ce411595620ab426d8115037e1c8427d853f08c6045c34a86a90be221ec2e888ac837f067c2a584ef09c6151c6e88dc90ad1045e27d8a6c8203045455881011ba223a2080c2ad141e2ac40cf8a83022a136c3d38045009a152c27784e30a8e1c8455a8509011e051c11282630342084c1038201022e087c0808a710756009404e8521019a1a6c2d286870d42175c2c481bf08ee0142112c54b0a8e376a08ac4db055a2ac43d3804d0ece17ec08a822504ca22bc2d58acd141e067c27784e30a7e098c56c8761041a2b4c0de822114da221c411869504de1aa470b48f39b5202940a141159562067c15687670b561e9c27784e30a7e04546e88ad702ce22bc1318ad90ec2295c1068ad2915f083c1268ad303622b2a2fdc767055a2b5c55887210a7e045426d87a70a6a09a40b388f3115e17ec43e4767956217cc2cf81988d2f088415445f38a7e004c08c44db90fe2ac42f98dd10a7e22c4156819f09b620542a584ef09c614d42a380ed052215a61318213041a081226dcda9002600646e8819f09de138c0eb85ab0332295c569820f041a098a156cab10f4e061c15685f31ba223a443f818b10290ab62b484fb0f4e06ec0db8ab1009a14fc53686970d32182c15684db044a099440e88230aff0a4c15242ad8f4e06ec2b484fb14da1a5c34c860b036e061c558819f009a05443b38dd111d216ac586818b0552208c2bf82ad16092c3655881871ba223a429f804d0f4e067c3b385350f6e1ef42fd82650f8d15a63d381b7030e2ac40cf804d0a6a14fc39081511ba21d9c2b4818b11d220543de88130bf6099c3e348e98a96151c2fec2090416081a2b4c5350a7e21fc43e881d04ce208c15482930c12183c35486110bfa1af413a84c90ad11d9e27784e304ba083c3b3472195620134390822504d221f2390c5f315620134112826904ca1e9c29a853f11e622bc2fdc2930e41136e3d381bb0a022ac402682250be629b434b86990c1606440db818704ca136c27585470a7e17ec1528293086a22922fdc4db09d6151c21a88e88be72ac4026822504d209940cf87a70a7e22c447a887f141214041188b0d0be6090c12080b3036e06ec08082a90756183c29186110d3d17ce58685350f4e2ac402682250a7e22c413288f510fe09a45048721046214040cf854b0a8e17e42f785f30c221ad434c869f0bf6182c13c82a90386087c0de82210a461d841d58205022e0402586c5350f4e2ac402682250a7e22c413288f510fe09a45048721033e13bc2718b0d04c60684118850109b613ac2a382a3168a09042fa86870bae06fc2318473085e27d25a2c5350f4e2ac402682250a7e22c413288f510fe09a45048721033e13bc2718b0d04c608c42a58547030e06ec0c58761168a1ad42fd8279038635be1068200968b14042f786930486148c05983ab02011c8611880ed04ea06dc3904b0d8a6a0a4412680ed036e06bc1078aea844b067c11280fe95871adc55cc6a90bf92ade6f785c4955307d47064aa1841e2a9a54dca5d0c152a4e17f8aaa951f147c540c5430d2a1aa43534a7f8d0e175a06cc0d9056529be6b783f494db142428f45a98b522baa535c6b70c9f1aa43274a5d8d321a5a2d0c5a101092956554819f151d294e32486630d7518e63548638944b140411882428ec314fc3de881505261f1a3afc4ef09c6098a390c2a50e33365c2fd46c99bfa1ace21c84bc8bd314442b445d1846209022d5c53f03aa167e00c8da88b0705c40ea457f83860ab46e88a5714c20774569457b8b06150a08bc53f014a04bc08b44b98d6a1acc6d1408181021d8a127caa5092a2aba040c21d04322e0c0408aed035a06c40d98ad7146a2d1401d84eb09c601641918df68217042c5584225814a36a2040c21f010208742d440ed8a02093a040c21d010203dc0768081044a067c25c8b830342085427584e3023e125440c84b30af2359c230880e8af32b040a38a9889730204076853f0ff21d843de81ad021612e4112c0f701ca089225cc53f0f7a0a4429a8da90032004c0cc8a0f0f6e093e1188d88810302043b081b1149502060768b830342012410a84eb09c6020408f8495049e08946d480190026066451284b8844b17a453f81451501047e55c8145028e) (ReplayFast.packedGroup 6 0x2d4c2a2854b06720ad400582130a7e07345928ac116160a8c0e544b582f606721ecc0d70161073600583390a8a152c15a821307b22c3c1388b2b158a0a8c0e643d98436002a19cc20d00150cce13282b284df000407b8a38849f00ec02c422987b2352a0eac0010a7e158c51641cd8a7e08a444341cb84e22222005c081001504060728262810b0d7c711408387a21012040c75f09de138c072825a8017000452540058002288404b8a468003001410c853f00160ccc002800101020854552408183aa00045538aa30362002c6b38aad065e0214041807f008a09bc5c18e131bfa2a4c2ba400b800a085429f81cb0232004c00c819f03aa0014000810104de2e0c00581cd1ba2371c040819914ad073604280010202047c24a85788397001410a8005043a0732042c00503960864042853f066602140ea8d67000a00040228aa3155a2a9c0d8824f17060da422082150bf502160028219010907160b382b8810b001404281c5041e0ce20e2c091000a00045504085800a085404281d500020404022804d0a7e09bc5c1800b06d20d9c57a84b5096e389c0d88777038a3592137c21d000902160028215010a017c0308b0a810b000408081d5000a15dc10a821d00162e0c02280850b321a842c4826f092a22bc57b457783aa00140008aa7155e2a8c2bb83670be515de0d88001155e01840028045010a08542ce8dd715490756107800596a6001429f81d50667046400d8340849f359c0008045042e0d0400d8da915562a9c5568aa3154a00a417f80910362014c2c486a10b9a1b220d2c3670d15001600281a5042600040808b6d161e08a624a8b8280172c9458284951665001610d800515fa08a412781d5033e0ce429f8119042e006c2bb81b10666002c2c182f48017002c54b4583808a10e46fe85d3153a19642c6457784522caa199c00b150d093e10d824f033e00141148339042e0ccc5928af7153206c400540058002001219cc08f012237ec390433385820d940308045010a16642cd859d0d421a8c34885890aee173c1378afd0a7e0464052809b008a05d4008802514ea06c46dd426f8a7e04640528b0514e6296c573424f80022abc10d822900022a9c0008aa30362085c552817506ca01840488045000a168a114c20d034b13bc27181a503ab000455841cd8002093a0d2c19f04c5043e0cf875e80ab02146ce8598801f186c2c44005829e2a740cf8ab08003072c0008b72800737e459940018b5a001400780030002086402a8797036216a2000c0030002003c0d28213021e07320d2c5f100060154000800f00ba011429f81d517062bbc0e68625036210e46db81a503ae160a0eac05d008a02142cc86a10bce0154007853f13ba227c149822903622bf20e6cb8316962c1c6b3889c80ab00145954003843a086c2f88001000a01740018aef042e015458340038b6600040ea84bd042e0734001844b063a2c4a0eac00500ba2c6c0a6821704362c14575805582ea075425e4001801e13ac27182e3000209bc10c805484df17c4000826f0426003c182805d008a02142cc859b0d421a8c31786290d662e0c583833306ee0ce45a646b384de084c58785b384e21d9a137c00105c6003c27584e300ab11843b04001843a086c2f8830500ba011435980850b321a842c480010ece09c457781b100a9000602e8045000a02142cd86a30b66166435085890386003c13780008d67283c18282170007017457381b10d66000a507c005042e2c1244ecb4d092a27523b3c00f0a7e227a3b0cb830c4b27744ea84b313a1043e29f8b67161e2e0c6b3810e800b0834002461f956e058a199c2c1066517c60a68b528b5b0d842f84005841e0012087c2710b5a2272002cb73000a17c40878b528be30d7c2f8410f800a08445b38d6700ba053402280850b361a8c314800f021e1d8430f862517051d8617b82bb05dd043e2cd86a30b6616643508589029a003c02e80450c3e09c4000c001021d000e02280850b321a842c4805300060692312c33316d9187e1058b0e800b2d4c1b0805d008a053404282110b3a1a4430f85990d4216245c1830506c200143b3844115f9001602280048be708745c145dd8f461e9c25987ae8ac709c424a88ac86eb0c441ba41d5808a10e40d281b1036a17ca0e6c2171611003e2b1800f1ace2d9c31281cb03aa2d4c3b08b83039a0da402e804502ea083c22085dd034907560e5805d029a09c45c181d51ace2d9c1b48a0f142314fc45a84b31159283e02280850b3a1a4430f82eb057a2d72312c5631706003c6b38b6706d20174587821315fa1104507821516a605343124a0f961e02441058b2a8c4b084c57e81d51ace2d9c10586250bbb06c459541d59ace2d9c1828b72801f158c5c18b6d001e0244595820f16a6082c587849504e2042e29f88ac801f158c5c18b6d06ce003c5a98215161e125408581cd962e2bf2085c215161e0174082853f041e2cac0d88dd902161dc2007c56317060d9c02e8045029a02142cd86a30b66177431481cd0426003c58741cd8ac62e0c1b3805d029a0114042859b0d46177457e81d5161e125413881750399075657e856317060d9c02e814d008a082c59581b1010a167434885cf0a7e36dc0eb81d502e2068a2d4c5a915d923a6011806a9163098c070825a915f06c46ec4563915e359c5b38b5d0052))) (q (ReplayFast.packedGroup 6 0x1a546cf8a2495a7030c0a04acd84862b2e2fc869f1b092b161e18396958310a455fc5e70be92ade0598140956b356c2d14ab18d2a2aae6cf85a29543102c2144a9d8662125a54dc37f07252a66198849a952f0e4c1218a938bf21902543c5ab0bce109a542c6a109312a0e29e85ac94e317e4538463f8462361a112c02300a2089431f4a7582ce0aca357c6af0b511d9e3b3839094e713ec28e86950cce16b4265842894e31a7c28f4a6d898a13441d141e58a02367c2d681e5048d29ae29b84a3096636ba530c64f0cba0fd22d0c05f0b41296e287856694af11c44924a5588d6119449044b989721a4a528cd470a3d10b6205842c949729ac1ee4a478c5216c2056c0ad0231290e20c8a418a3213da03ec435095612b403e4a3d86d210ec1754a39893228d614881c304f5182e6bd860a94630a74516c23704f528a61f6807302852886440876b08e621ba343c2910d0d28760b683e30809286e2048428942f0df41d68392917f0df445f4a158b3a283e1fa88e98c521aea45fc3ad0b3a0e4c31d86b8917315b42b048af87c60e5a44ec2910b39221e36483968eef13fc2d547678c0616c23b0c6390cce109c26883908ebf0ed41fa46a78a121a9a390c5ab0bf6126a364c4f1085d1ace1d886b307251ad6148827c8d67180c358c69d1b091abe31d83928d5b14246c246318b6618c2355c417082a007a354ca9b054d1a9e1d58d84824f02e409346a387621a32350c5fb0b551a662a184c31b091a46540851c8d1f08c413c468380c2017c341468d95023612345c05d00b605640924689838e1a14328468782a20aca342ca5d1b091a0e205849a8d030dfc1f0467d80260662015c02b008e022433e80cd1bbe164233ec12100cd0a6615182988cef14140ce467387ce050a31ac02905fe0bac00780508ba30f94089801300ed115e01b8076880712bc1ad43fd87a201ae201855107f900be046802f069e01aa229c03b064a01621e0c147013a0e8406783c10ba216ba163c45308ae13da12ac3eb0ac1092e1258255058b0b1c16284f68baf18d432883da83470dfc1ed417382e6068c2eb46718b9e0de2335c3e90ac107f6118827283f707f40fd85608cd305fc0cc41a38b1237340d14663857a0baa101c38f119d07fe101855d03fd19866ae842c89d3150c30782a684c316c431483f284b3096427482608cb314dc708437581260dd232ac5371c1d192e29b8d3c8c9314fc6b44647917222fa066c147019918fe02d88e881db14f40764053808a014a027c045009d01460228050893714e424d44998a72126224bc539092d0f7e29d83de87b714ec1ed442b89fa10aa216c4fd0859068e02481a280d7016c03541c980be0722175c04b05d5019e02d8066866f018419b42e980960ba20d3c049034d033e02380ce81a3011c06840d3808e034a19ac061066901a602d8068848b140412242438a02090a123c501048d0e5627f8394872713fc1c942418a02090228fc4fb0a3d159629b856484e714f413943e18a760f821eec53b07b909e629e827884ef14f413b42758a7a09d2291c4fb0a450e4627f83908acf14dc2b3442789fa109a214c4fd085118d634c868c8c5f1a64338462d8d32191a313c6990cd116b635485ac8bc31aa42f045b98d5216e230bc6a10c2d15ce35085728c231a84313460f8c22183a300c6110c0117e630885f88bcb18442f245d98c2217622dfc6110b7d18a633186608c2b198c32a46058cc61922301c6630c7d16f633185bc8bf71a1c33e45f18d0e19ca2f4c6870c59179e343866a8afb1ad42be45e38d6a19da2e9c6050d091746302864a8b9f181431a45cd8cb21a0a2e3c6810b8d16ce35186148a871ac42a145b18d5e150a2d6c6a70a8516ae35685428b531aac2a144d78d1e135a2bec68909ad00462be80108ae715cc008410d828a04322d1c5010ba1071e29d81c68b3b14dc2f4459b8a06355a218c505086109f629f827c8a57140c29543998a0e0e62217c505085d10de28284368867141421944358a0a10d21cfc507073d0e6e283839a872f141c1cb439d8a0e0e72296c5030a5914c628185308a5f140c29742838a7e0a0a13fc53f04fd09ee29f827a80030004542459985860bba2c9c00114a116360008a468b0700045204579800228f22bbc001146115d60008a2c8ac70004514455f8002288219cc00114350ade0008a1c855f000451c426f895615820eac4150599043602e809f023a043209dc6870bc504e609d855f02710696257820082bf12bc1aa415d8cb2180a095c5510abe0ac2087c2b70aa60aba085cab10c4a042c0848752810b1a842d8400b8016021427784e3033e0972042c1d50016000408780f7148628e40308dc50256046c6e8819f000228c450d8e1f142a285c023814f0056057403385930d46166c0428a4682bb00040eb81db0b5628b2087c001021e28e407e8b510016041452a8abf03aa2c6c5a68147008e371408d815f169d043e5b6810f034a057456241a5843606920aec00b1b8a046c137814f008e018419c80950546057219cc1d5165509be137800a82bf0254030808507e2057c2cc426f833e2a72066c09d01990756106810e839b000451a410f821e002a0e5c1911a91002e558800b166a002c13781ca8017072c27784e3039a002c109821b0002290c0ea8a50839b037c07b825c8397) (q (ReplayFast.packedGroup 6 0x3af61328dfc9d7714042d64b0f9ae22c3a745c8bb12e12c4e2d88615117625ca528c49f14a22c4a6dec21f1d15253e4a78dbd1d593ae625385ac95cf2c4c573866c9ceb39d428e4eb79aba2c4a2bdc4ff13b221fc40a8a0913d214ec2538193077615ea753c5f91d4d3ad625282d90ecd3ace1dc82d707212d1629f8b449d63128c2d84eaf8d763ab6259850f0ac93aae1bf87669d5306346a44ea789920902752c4a11d313a8e0c98e789d4308dc0898d62960f14045834e9f846e28c414e851704ce084c12d4e9d85ce11ac1db8d850d3617c4221496992d225ea74dcabf048d3a6629b85091cf51e36239878c9c8f18a430286030a220df47234e9789e6192274ac2370a32097a3b3c4ff0ecd3a4e42c859d11093a4614886589d1f084c6fe4e8b82a20aa243bc885096621da3f3c5390faa1f9c2508e8a9d1b0e3c2164b3585922cd26e0cdc10a853a2e2d585fb129d3a261d883bb13493a1e0c982468fb7127c3ed494f881a12cc24b47b3894612843d94807850a08dc14e827c8fbb201c25384a50fb9201e40384a9129d1f6e25184a10fb53a161dd8e5b8172396a741c03f00ed3a060ac84e89cff0eec72dca971cb539f603182089c27384c1ca4e7b8a021a3273cc5390816127c73bcd5d085139d634a864f1175267e1da899e9ce734cc1cb4e71817e007a6d0cda10a4539be28886588d0b14243424e6d89f613f44384e6b9b5210da562c50d15891a3e082868e9cd302cc1214e678a0615ac2b04969876a25a2165c2cb068136061f6835c8e430df44d0463f8a7a140431f46db8526045c6c081fc898328946d08116897f1b6c25f84c109362ccc1f046db8d4a1c8432686da9c6338c435c4e6588da1e22731c3b1077a2442730c3bd1231397e12e80ab8156044a72ec1870869396e6c28e178d2a367c31c8e169c4f14dc7134e598d2a148a067c5ad0b521a546bd80cf0a3d395e45d89c29cab05640944e5381721d3a6e3c47b1b8d394625989249c9f12cc4f24e4d89662632725c4b310e9240e1da83bf120539266ce86949c8f0e441d182f907e5360e1bf86811b060e42722c60b0551390e04c8054839711cc0e54e3586fa38d2720c64d0cb538fe00b819c8d670df435948b98a0622e2454c293115138f6587851d1c77143442d4e3985ae35aa1fcc3ad017205641fc8a169c6f032c1d243cf879e0fea71ac0b90d6714343594e33832e10d2718ca5d022d38be3ab80b9132d38b66bd82429c5713ec27f88489c53061c1234e278b5a1a5408b47218a721c82076c29301d9389629b85ad0d2a2c3a711c4fd1c21048e0ac81229c3f056447b491387720eec1d689129c371d4c24f874c9c33127c4f04e118a72127c7084e178726384e26a82429c23102c3904e0f8a6e37de284868c95032a04291481d8a7a14e440e4db587760eb442c4d658a6e2c1629c887e958b0ed4346436790de127c43d433786ce0cda559c49f1bed2abe1858db494af119452b45d187ce1742325c4fb0c952ab61f18ac4954b0fb46b2442d893e10b2551c26b1609033602380cc8d4301740308aaf1ace2ab402f8aa504262a8c10b8ab309d6138c350470f806e016236dc4d107c11b3e02e805f0d1d1a0e38986830db51a8622084610e211a0e28086830a72127436785ab00b6017c09d81eb03161b32341c539093a12b438786a10d0538360c981ea9c0f02cc1234dff87860fea200c16b080137f611b825a9bf713d412f4dbf9b7e01420d3c175034d37e602080c89bef0b642164df59bea27c425289589beb128424f89509be70f8c1cc4a038a2614342888a029be30c146ec4a55817222fa48fc92314aa247a6f4c41b003d36ce2848db30ac9379625284269bc30fb40a145a586fe0e421fcc6390cba0fe22d0c5651a76361208ac1150b4a16826efc2ff1a1537666ec8311062e345a6eccd01063a341209ac1350ac1375e18b8b568d6314341d186050d6137462178dc989e20e726dac3031b69371e209842e9b870a240894dc18bf2091a565c50d1b090c261848aca9b770c146844db98a3e36841214173835e05ca565c30105f62eaa25cc4b9022d18865658a24819f132412140078c42380c6af8e09000e033a6dac2fd175536be205849f085136b620984309b5312342458413086936766cf82469b2f0bfc6684d8987d20e726b4c5090ac93596257807306b935861498da29ab7367c1204ad795ae148a6abc2f91739354e69e8b9e81ff054407f4d4786fa366a69ec30506223332584c51704ce2c22679c4ad0ac12f0e1be83908c6b0af431a4b9b835a06bc5cd4b79957e09025b9c48103392db666e844119e52d9e30786bc94530a3c5144b5d836206bc63f4b538826117a14cc14905312d4611b8b4f850e09f25a6c2bd05f60ba25a5c017003a18ae699839a866f0cdc25d85cd0c552d161448d52966b0b2c27b45d38ba612ea354c6a90a452cce2fd865294630a145184b2f8a7e0a142b04b2b8ade3582592c517090e14aa58bc4d304892c4e2058426952f131c2648a9688030f9c2004b0f8a1214723b0c2d70ec12bd62098af4961b0a3c257807304092ad62808ab496171454584c56d0a592c1e2d48d7b04812c162b683cd0a5d2bf632183a495ef0f4c2974af588fa10ba577c1df1785291e52383f495db05b415c4ae78c060e4256cc331117507a610f81e895af) (ReplayFast.packedGroup 6 0x14044e38f0d0b621854082894b139125d62d686b70ac91fa61698d6a825b04b43f4806f1c560a246f047e9825a1fa44ba89da8f53204c11b827d05223634264824103161ea24bac9750a023c4c4ad89d38b6218544a5899b820a264e11b8a3892eb01bc789850112b616c430a8993126e0cc474547e9825a1fa4775897513363bac1dd850103d616a452e8d7b14d62c4c264850b13a6104c7304b1383d639ea535c5011dd6383a4cdc06f12f125d64e3806f12ea1404535899a8fd304b458987e88ae715cc30982dc9cc3148c73082409daf104c2194b138caa08dc29d85010b62185451c8105129529ae28686a294730a24324496d94d612cc2068a388fd33b5c03787e90a761404144896d06622c4c28082891d9925b611b853b0a02265428485b10cb21854148827d020a071c4b64ed780de24d231ec06f12fd17a66c985a486a70ee4169836f07220d4c2f4863c9cc3061c77d49338772398241ccd711b091fa641c84a909421fa241cc93309461f523d9c7b310721eda730c2d31d5535061bf8d40938f14ec29c89c6948314142098a4083d714e40f546998d3217e412084cf09921a324a5c37f07b91f664a584a109461f624a5c94b0952200271ec417082a3c524c0c99109461faa4bbc53b0a7225da48dc42f086e105c0cc491387da12ac76b490784420a92481c9071226240c71e458780320e2c2c34907920e398448d490792ce26041db89069237246c1d789aa9c7b25c41d9890a825b3c142b883ed095604b41ae406f848a01ba6f0c6551076217c43d8ef5110501be06183eb1bc239a41cf83ab00de22046b2865509f616b434a8e3d1e331dac23b882e950313ec5404de19e0a15c414480c302ce3784096c265025920e625488389e2f08fc13e4f15851208fc00f81110c9133ee3fe81c70fe931c667d83f118e108fe11e823f003d361e2808d8687c314ec352864d038e0f84460833111ad3c4e29d853913ad1a6634f86989e1f1a943268d409deb0cc476645878a0a14fc11e841709ed14ce1e6826b0a6501be03785871ddf281c25188188b0f01bc2c38eef13b909161f582449ddf0fac77782890a02270c6c7c53b14b71a9432683eb038e291c0828d8e922b0ed41df8914921f0fac77746559dea128425187de85933a641df890e825f10342598a3914b501be164806f0caa3c2c09787d793aa128c3fd412f87d6127428282890a7e158478780c71c5210bc21a852503320e5c11e817f02fa0dec082812f04f60f741ad82910c2a3bd435d84a1094616743eb4f0b940a128c40b495b92b6128425187e092b7204c254895a8cab195403785370a02276c35289a11a723af676f859c8cab01bc16485370a020a242a186a50bf234e43268d770caa3b34756833112be255c209847b127e10cc0e38187020a3c4a32ac5370a021a943268d3907d60a2450289bb038e1674082829104fa13d41e6839680df0b241f582890a0a14fc28d8655093a15842b88ebd00de3bae77a84a1128d01be24e83eb00de0d6a75ec49d1dd519562c386550a0226841da8e0e9cd30fac0618e2d87960e7a32ac5370a020fac14485430d4a19542fc864d052238b473484f503a73af41ee406f80de074a775c3eb0512142478586950d26367c3278d391b1a0a4473483dd020a09f427a84f31dd539a61bd84d51cd1161e2c389ec9e271924788c22f04813af6082827c8b0f161c4e44e71853a3af2714c3eb09e2105c20a8e71073927960c582408b0f279c71485871e1a140429b894d06621a944d4864d1175161e28084ab1e1a161a0e9c3eb100e28c4097839d03a634ca2c3c53713d6371c4f285871d593c3e1cf839d0a4a1b22714ce291e1b128c401412d900e28c414e812d0416043a714c5370a020fac2a18e0f1c4e38b42fc83ab08c613c41cf8433016638a2785cd850a3e0eac23188869e130bbc22f4f0789562bd2782c50509562d1276fc29113b13b3629c86a50c9a16ac2fd83df07b6041426884c7093619640e18ecc85930b2414f89d89caf395c4ee42c985920fac14485050a7e15c42b084ab067939a6734839c9dab06040cc42c9867a12ac403834105923b5255bc10507c1276628b823705123b7a122c3cd1dc507ae29b853b13b104ee28085a90b5635ec09d824503d6018c55b4f0387aa166a755c53b1d553c0630482a89dff056477081289b2b0eb46ca4efd88263bee23184329dbf09ec1098ede9df312ac21a4e8f94620a747474ef783be091a77ac95909522042779c105100d353e29d8d4e9c5b0e741cb80b3075638b2778c9f1094e2042777c3ab1dc53bb62868e7a9dd70e741cb80b307563bac24e8e2d9c5a130c2678acc9dd710d4217818708c63922774c1171ab7352434a84d31ab53b9e2648b789dcb00f403a4e499c92148a771c0c3073d3b8628085bb0b7e35ec2a184cf04853b7e1348dfc9dbb064c0c8875c962f35ec58b4edb832606443b24ed9842609ea750cea1014a358a76bc06f06b93b561f4835d025e0e72716c4fb1c593b4e27d868c9da30dbc1f94ecb89aa3b2a767c50b0a1a26e2348c4fb0d213b36148827e860f0c6418983071a013b2e6bd8ec79d8e0912716ce7b0b5213247164ec99b0a061c7244ec781660e72560cac1048d3b1611b829f04f53b0e250893a8d6b368c08286b49d8308842c24ebf8a0614fc11b851709ed)))) (q (q (ReplayFast.packedGroup 6 0x275c352864d1de6252a034c3e112aa19d47898289023609b42058a310386084c04287d700d1021640381051462070c430894b0ca617ec24c88770a3239c2034c19309fa16ac2f3842d05b60b4416b86a50bc619342a185f90bca102c70884991c1a079c25b808b00d216442cb80850c22173c19a83771296364408682468ceb13f478988850326150c2f2816714620a7413281c3021e087c0f3447987c2255427e8f13051211e440d88130ffa102c76682290fe911e611b83e112aa13f478989450d4a19342a185f90b5a1adc1448479141221f44eb894b020a1ea223cc4fd07c23c4c4aa89450d4a19341448a0b0fae11e44a4894b020a192223cc28907c225144aa8a0b0fae13f478986a50bc616b435b812f0b56179c32685430bca046c4b681051296218447081931d4610b416b82db08f2070c13d82910b3a268a23cc1930fba38340f38479011601a470a867492db0f8450589551e2625b23ebc4fd1dea1f5c0c9886092db13f41448d63038616b435b827d05220fb432c84c902763a4a4aac4a7093e204a4a2c3e1132d250e03789e092770f844fb491b89fa129c0c98e871d1a1a6247ac3bb09fa1a642d68eab08463962471c09906ed23760c9869891af05d408a48c3885a0e3c123468d89fa1a32460c82d0bdd126e0e1849a90e70a4442a485d846e3b646fe48558a220e045258d8c906f393c4f643e19d3e0f823e3c3eb0f8d208e082813c8fb7283c6c647c79546139c4a243e180de25b41f087db03d6208c42a87c7106e14044374837851216b477a86b71d7a26ba3e3c7db127620dc28887c690ab25544fa89b510e60e042808d509047273c4ce851110ba1f1e280899a87c301bc4b688dd09fa1f6c0f5828907c21f1c4118ef50a861a942f2864d1182215411b88c903861e443f887dd83261f72460c4fd0b5a1adc75e482389fa07ac352864d1046205456c87f6904713f40f586a50c9a150c2f2891b10fe26fc0c981c7020a08dc6b187ab03861f7611081e68f8f1f6c3e384fd03d61f6c2d686b70fb908a6352864d0b5a1adc288859d038e238c11447dd9d7a24fa3e3c4fd03d61a9432682891286071c0828a3887c313f40f582890fba0f844118ef50f8d208e27e82891dea16b42a186a51046235c35b85f90c9a064c2ce81c705220414788827c87c313f446188c1081614441c0865907c2352c471c291020a08bc13e48dd80de25b44ee87db1395232613d8d630522041432c84c707b91f7646488dd11c61f7447a496d80de25b44c9cef10946127c404496d932604140f5806f12da274c4e689b10a22071c30a86bb1dbe36324e9c9b5139e071c30a85b10a0221ca4b6c993020a0fb40f584fd12da272c6a681c712960f744b7837b1289272e27e89a10a22266e74889d892db264c27e810503d61a9432689dd038e270a09dc1930275251606183cd073124ce134852e926314e475b484d96f22a82420c53b0a72272a419cb350681125e599849690630b5c75547dd870235423edc7db0fb9209616282f48fcb13f473c47d78a7213fc6ae8ab28d130b6457345678a723ac2293cd851a76159a1a9c50d0d1104b627d8e0e80df0d4c0378913095604b424087d680df149c0378847051213fc6f04353825a149c03788310fca11ec293806f06a63c142928867108e220c43d822d097a392c41783b919861ee441282210ed51f963f28352905b19341ee435380de0d4c293883306a6149c41a84ff03d6149c3d989d286a7149c037828906a518f61dc863c86a7219c1a187b303d6210442383430f6617a41a9882c9083218c420882b09fe0ee42d88e47109920c62b68f0510ce20ec418882f0bd2211a418c84110560b4c1b783b9109a18f66c98d6a86a70cc427f837f1d9a0d4c41845e985a60dbc1dc85e88a4f04b4293863d161119a629d8539128918f609685270c7a01bc2b68f05090211ec14486550a0207ac2d686b70cd224c4280896d1266245c77a892c92670ee4499496d93323bd44bc493386de140413049319322249c49989d48cd325644b08ead12ad149e293896d0cd1246e1988e568cd319a4280891b03d6195403786a50bc616c430a85ad0d6e0a2411b8a39020a24c44ee812f13a124c64cd8ecd12960cc475689309237244c25585271235266e0e389431a8225ca334c5270cd125b609684131d7e1454364854f04d214b2407c213049a09ea3f3c4ab085d19a603781eb0a020a243f28655147216c408286688fcb12ac48987d79c7a10ba3eac2690a6119a630a86691321149e037852714d604b423d8501051208dc4cd85390caa16c430a87d50fae25846a089dc8faf38ac3f647d58a7216c430a87d512da3a2a3eace2b0fce1f5419887e48a4f04b478285270a4a29ac23d84810c7a01bc144823713362c4c4c08eef0fae128c4a5880f0c2a3aba589c5390a0239842d8861516263a2e4a587fa96271404116896d11f21ebc589892c92db14e435285e30b6218544b6894b13a1398628087eb1c57266429c86a50bc625b44c64a6b9c561954280806f1322266c5354e2b8c7a01bc0968f050a4e26442928481045a204447887a7124e2c4e11083b9195d29ae0f585b10c2a19a64a589d48c7b18f44f3806f0cd225fa51cc2370c91161e00e85868cd314044e4894d06fe354231ec9130c7a0a242558e970cd210d231ec63d13ce) (q (ReplayFast.packedGroup 6 0x15f24dcc4ad1b9210d2201c073080514ce2b68532880315bc20049a3895e38ca479c4ad11e5228629b88a0933b1404736499b8a2e15ac1348af688ab0b1422a4995808e37aa1acc56f1439001e023800686af0d642ad835693070e3c16f496d862200a402841e383c625b20f2ce451449078e2a081e303ca3c024b6c5ad0b5218246bd8ef70551259627e8eb891d30fcc4748d8c92ab02e451249499b4a35f45124945878e37ca4a1c15907e924ee50284a112bd24a611582089237035c12f490f882a10ba480c4f309ca0972339c28d02d619ca47ac51908bd23ce20b81950861238600f81111e2d0f6605d83d88d47280c35148dd846221da13bc1c3020a09da0c7c18f0b451ffe0c587fe914314ec29e88a091930e1c1ce48c38992363243fc293120d21f664e8aef18f921de149827490db1584479813e8cfb006433e486b89f63892432c4150869218e1e3839e90c313c421a4831974632bc0d88c94905b096c074826290270a4c15348059b16168a3ffc9070c16168a3fecb99196a0bfc65d47cf8f9e2e2c5ae8c788ff3062c2d147ed84721fe23e7c7ed0f9d1fe611d801e8a4f142429345a18a1216823f8c2931b1a2b0c13b47ed836e06b45c747e3823205023eec4f504b51f5e6648caf054631aa139c29304e51f3e6478b5d17251ede496836f12c102a61f38e66814f029c05484f688070fb420147b59562045a3c6c51f022e3b3a351c50b13711a3627d86a28c2338c46b442d190ae0edc41741d380d2074c1d5878d05a1178e0c98ac085a3264c0e9823709fa0a2416887b50bc626441d889ba8bc707ac34642d183a6178c16887eb07621fca168c2d10762184442b42d18f320b443c445e393261ed429c82370512276c2f18a0a8f6b074c1d580690ad6145c49947a992520edc4df45e389fa178a3ccc5090a1a270a3b4c46510e904ce1f3839f0ed2153c1ae813300d51da61f383fa83a7074c3b480690f1b0f9c771476983a60f1c034475d88ce27fa3adc47108e61dfa390c37f0e411ae603483cf8ade05ac144829d0665074e11b83cf0512264c0f581d31032142435c41d389fa237427e888310be074c42b46b99cf61ee235ac51908b9189e239877887c30b641f043cf846e0f3c313468d937a28240e989d68d0b20b435246758a220b242b2462794163c4c4aa84fd0512276c2f1c1d31381136e0b5856b07ce0f4c20243cf851201a44c984db0bc60f3c31384fd106214ec0e989108c4f20c449643cf8ad60f9c1e745e38a760a2427e899903a625ba26dc99313b20a4427e89dd1cde26821f0c2d7120101be0b4808280d301a44a1806907c201bc26d89f30bc60ed44d745e380de01a426d89af00de0f8403484db13e614344368841132639ea26dc06f1326136c29c8069136215ee27d8ac489b701bc49d8069846e01a220cc09f09b502161f5839c80d3021403489e685b714e4787413b9dce10a2034c13b05b6021424f840b083214240e5875d0276106428482db0326127c7748471010a01a47348918883302144f64353883237a20e9c3810b6239bc30a829103a501a616d808506a620040c984a700d227a42848ee908e61e621a9c57b0816127c03482db010a0d4c28481cb0bc61d74308c49f0a7213f40c985a91af6189c461457b80d215ec284849f0a721a322f1c1cb0f0d15ee03482db010a0d4e24f853909fa260c40285a91af6189c48d42db810a219404287b505b60d4c28482d10ed10d4e042886a85b702141f088688593294c1d24085851204ec16482db0af60ed404283530fe2142429d84fd094e18421a9c085027615ec1da89be810b04ec2bd82db05920a240428675077e0ed42f183528ceb142424f853b09fa18460c986590b5216c41488d7b0c2a09f412081050b2313541ee4085827615ec1df83b505b60b2429d808507d616442f1ce690f9d164624f83ab09fa064c2d48d7b048e02cc1cf457b8af60b6c164813b00de14ec2c887f113263bb22c8c4fd094e23722bdc2db027615ec24f8e988af70b6c164813b093e14ec2c8849f0af5164677687f68af713f446e456786fe11e634a86930c9e34e435a83dc885b208c0e342d18816127c16842db885a243c09d842d07c20b6a216c2c9027613f421687b7094e14ec6fb887e885b0b2409d842d093e13f41448e0f093e13f46c7885a885b127c09d84fd1c1e02121bbc59d0d0a1ae216dc3b51b6a20fa164c13b10be277428482c90ff2127c20582da8593217c253837713ba04ec74c83b51cd20b221bbc13b13ba142429b885f085a0ddc3fc849f1cf50dde1bb842d876a0eec4b24377894e1a321a9c3b507761f8a16dc1cb0eb508a657e869282770b6c29d806907d60f844aa84fd051208a42d486a50c9a0d4c46481c30276041467d83dd03260dec765413b89fa14ec2d686b7051209f41488e6f1b1a1fd4264813a86a70f8416d8289045214ec034895506a604141f0853b12aa13f4352864d038e27121a9c3eb09fa0a246b1881b0386150c2f28e0d00c62b4a114c53b12aa13f443e87bb10b2102c2b38615117608a44424335876a0d4a16dc3e113b50b462398ea8810b01a427d83e103d602142bd849f0a8616ac2fc85e705a223d444142d18ffe246c431408589f61fb44ca884b0f1a3a8a034c3e100de27dc1f089eb07c2205c23c894507c2255427e8f1300d2) (ReplayFast.packedGroup 6 0x207a70fc9eb1c3e1d5a4f9c9f31ac1395e08e88129c9f264472d87529c8f1d3443789871cb627da722c381074537ee05e80c5003d234e28788d29bb30ebc7234d5b812e356a2b2c5110ac933f61818cfc91c70d8c47141d3883a074a099c3c30265298626e8a60993b09a46ec46a387d2327222fc51b0d45002e27184eb097a117c6b3821d0015218e1f18862897f14ec25f48e185122382494c28b1251213624f884c8d13127c34446998a021a62573c49f15cd34062868e9c86b30f1c1ac46a38a121a8a5d9c3e50105278e17e89e291db139c6fd430997660c244764bb39766340418a830d17613406680831b17512ece5d98d029aa7354c66d4a6189ca13cc2758a609c7b0f946ba4a3d87b60cbc51e45738ae601a2499c3cd126515ce2578b448823102420885729c6f10742424e3394ae10d2537ca6f159538c61bd8e371b1538ae23f8b0a9c2309a4708413d851a04f20c2c1a903092d9e28882930afe2d9c6c64e278ade0f9c202422984521472712c1090d0934561bf8a9b07ba208e059882299e714146794bb397663452708c47f1e05383e23d8b089c1b27fc2598a0491a7103425984448e5f234c05c872e9bef062c0c6886e94373a6c50d4dd39ba60972357c4ff0d5d2a3e27d8a8e9be706442144deb875a2852214c5010b56150c2f385f9195e10a2587cab10d5929b61da8aca8b230a4c2ce4447877e0db458742ef8a2629b422342759b461adc55c864f0b2209d20edc06303b621f2162c2c505dd37a61a08356965f15bc597413d84ca29d201ec13f007a04f26d9c5a90996109a03bc03d00ed298616282f0923f118422f84b108c636ca3aeca6107b911c648f875d08e211ac4f7475d8eba27da215c1910856091a6f2c53d1da5378635584329bb30f5428b85309b930b646f24d49899635226e1c55106b92afe147813c88572afc2154dbf89862a026ddc213192936966e1827a9b43153c2ae82b09b27251c25289cc9b1f0a1415940ad846e02b26c5c4e709ea09725d9c8ed06222eca6bfc4ad08690cde27284e71ad90b0616083369afb0e0423c4d739ac609ec082887287230df416c839084ab0a2429f850704a9295e27984e504b5247e48f8a57125535ae1da83bb1195356e1b0814706020e846ad80090019356e1808d5a9abb0c8c22882f29ab7051c1d080068cc70d8417c866285d7084c14142e986c63822048c36908820baa003c00705d1013e048804e9aab00ec0ce84131589353602f8e089a8334d43d648ed91da36ec5d648ed85f20bfc5db48a9915223b251ec3ed06a9278e15e8a3c896b141425a4843828e0e84069479d813a2652112c05f1329021e04382248e8300f406440d58a06141c3a080d5075a0ed442440d58e82140c06a88428e831414281874110860ec44f181910f391d0628285030a0e0eb41da874081ab0ec4434400d81aa001c00682e89a7709a412c4cfd860a0be45d74cfb861e345216dc4a105b51a36286868c99930f8c1e1839e892f0cc4250849707b532ee2578d54996b118c1858dd884ff0a1413f4c9d87920e7a638c3e91b923be24d5c539094216b24d2c47318e1259e2568e329273105c0ca8ef8926329343f7c7ef16e9213e1888b5e8fdf0c145b447698ed221ba3c8c0e304b91cc664e87310a062702398c7310776259a3c5c09301222c9a3c0c20d08b91d1604e80d08e8326240c8878a8e63215c64e80b90aae15343c08745077a0eec39880830e811e0664e85030f020eec4e04781816632741c7884f0a0a1fbc49c89b1193a0e3c42784f903221e0425289310f2124e62828a2912723b744d249398aae14142a6850313551fbe49c87ee9357020c2468b5e92730eac2ab854d08091fbe2828503134a26ac09d84a7094a1fbc5148938995f134c1204c9d8a0e25ba4bdc5050a061232421c5050a0e25ec3c38191108531f62538c7c8c27184c16f496d812625b23a2c5030e8925c624f89308e8b2164281850712e202e43a249679352215c0b480b90e85213e3c985031382141423989b08e83141c3a0884f0172259a64ac51904c5323e0598a250756368263ec193027531e60e8828098e3064409d4bff895a10c25ccc36106c632fa5c9c50d1ae50b2628882c91b192e3e1be85110b3a0eb41644b8b87ce044a5bccbc306fa35fa5aec64307452d3625584368fbb139c3ee41778292025c0bb4b3387d20e7a57ec4ff0b591db62328afd0f591d963d0876d03261d92438c18b031a21c2232cb330f3e11943d14b3388da11cc4f74b1380763b5257ec9f708d227fa57bc47513ed013e013804e8bd7171c2f54671851a04fa2e5c6710b952bbe0a48bfe809f06dc0274ad39b8a0ada12bc25704a2043a30fc1470c3e37b2562c03b033a0664560c4ad085d2ace6388cfc85870b0c17a4aa186c60fca09dcaa1098a04ea550cd5b0a3d2a4e2a78dc686ef0ed41bb4a7389fa29cc26284c31ced29ae1328167021d292e27d8e269473110421e8cde943b1e9c09bc4a10f0504d609b8134941f0924129882494130d841d08b4c86cb0d9416082e893b327643044a03944a03365498a1680a70244029408f895a2bd2012c08f019a00946df49f39b1628920adcb67102501560ad805493d30a2413e49d99572273a4ebc109038d274e051809d0725273e118827493970df41d149bd9aba37922bec53d0462))) (q (ReplayFast.packedGroup 6 0x383422f81870342057428f40d3945a32740b18249158a13c4355839b0162041407640d1838205ec10d82130076067420e8219041a039417b80d11aba034c68c8cbf17de33e46528d07013202741c78033029e3abc6f68d130b4e16cc60182e105760d0c19d40d38742034c1128cf71972328c686814f0132017c1b0800c81a71d14069814f17d9089615e85a70b5e16cc2908c0314122fd2068c1c1024a05ec101821b0076067420e8219041a039406582f7096a28b464e816301ee092456284f109d61aac1cd8a0f013602c408280d117ca318c65c8cbf071e0e8444983c1107e25cc46188ca81a303445f78cf91a0e31dc1c782a3012a0b2c46840d1874203442d385af0b6614841b2822519ee31d4151809511b60b2e6b5861e844b0af460182cb17e10706092817b0406086c01d819d043203940658187038228b464e816304922b1427886ab073602c408280ed1a5d07060bd82030076067410680e5030e068402684631aba12040e0821b0432084c6968cc319fe2fe46538d1f06c202640a7809d04490706706845f0a3a057634d8a7f03821772092c17b0406086c109803b033a086410680e501960bdc0d0826514d606640878d8b02c63684145815101f205b41cd846309020814031845706860494082814b02b9049660281251c1a22044cb875701722fe2092c45f0a3a1a5434d85b90be20ff4092874f11a61d621fece4f10f50b7e11088168537146c313429987c60e7a12bcd33073904d615e813484a73ac4631420382f600ec6e78d5482bb30140238d2918b634bc660805d1c850396072815d02f600ec06b819d0d562b120aec0e502f608640ae80f102c50576072815d193a05ec10c820d02c603dc13280fd158a13c41cd820304ae094c5eb8bdb05462f5212bcc1118860a8c6134253809a03940ae817b041a327401d819d0432058c13280fd158a13c41cd821b01ee080c12484eb04a6107425a825705320a6c1c78e6d180d0a6e75e8ac285332634732899684af0bdc6128c1f071e00cc22a8c2113c60af430e85b305bd080e12b8c4704062f7212bc8ef1d7e23da101c8ef0ef223dc2368203189903b6706845f04ae0a64259887b11e203b44564299910626643d789c3116a11b41d88ab084af23bc50088ab01da21d20b1c901158905760728d54826b012c1b48e0481cb05ec0ae81350a2e094c27284e701ca114c6ae83ef02c60b3419e8da71d99058e0b182239bf60e6a0b1c3ef1d9504d60bd803b18520864072819d033212b45b9815d07de084c1068453096a058c1508571044603dc0b7825d051e13bc09a820484473b3c55982a3181d058e10d821907de08340b18265025617ac1cb8ecc82c7312c0b18e0d189d058e1da88d881cb05740bd8c2904360864106845308c600ec06f80db01ca095c06b819d003e12045a581630446117c6b5851d0d26190c46c83a506fa0e0446642239c1a234446d83ad1a5d058e1f7816282bb05ec10c820d08a600ec2e0819d0902057406f80e504ae035c00f8b4b07fa23940b1cc050fad057601d817b0b820674240841d04360864109820d08a6357423182f7030e068402685cb0332075c309863102ba30f42e3898282bb02540a4822302c607042e485d50bb205746cf869f05320a6c2d181171101171e04a86190ad2171c319816306f20524622461398463adc6108c1d184a2f5c60b8c1f1732025c0a4803300be0af41c786170c2518c604a82a3187a31144c1863106f1172e01d817b0b82067410d841d041a114c6ae82f70b9603dc6058c0117aa30246068c13180e026401982bd071e0de431882de8b9730c460d80990b9615a43198379186d172e6178c2d1866172c5ec4c03871e00cc16f498397b630ec61f8c390b9700cc15e89828b83086c10c8213041a357417b80eb01b603c46178c03009630ac2e58c491846306461e8369012a017c0a485c0985730ac1518c1a8b970d8462080970292172c0b14c29807630a2767cc2318020fc46124ecd980a312a765cc05186535560bd8d54985305ec6e749e3985230844f18c1e945b05ec10c8213007628b40cc4ebf88da1de275ec2a3187d3ae61d883bb0f1d1ce63a984a10e713ade023804b1841344e1b0836306be344a758cd5b197d189e475862711ed0de61b183789d5f053c1124a2d850e28b26fccdf908693aae01f819c98a314dc29e88b6980b34d44f589c1075a265a5fec9ed1416220c742899884470a8c1114aef95de052c0a3814f18a12bbe5778145029a3012577caef17f9369628080b91b810a0e6d2828299eb20dc4f34ab195621472335c5070cd532664388774947333d451c8c989d53037c12f4ea390b60ec44254e4386c6390a74ec3690c6904e608c81389c1b383450542c5858a118274dcda709e23be24ecc10513b13a5e1e58b3292e313f44b840cf89f6033a720c94b1c82250a749c29304e93a46285846d0a3d36b623e8dac9d1b264425089349d1706e42bf4e7b882635fa4ecc9d9054d101e2038d7e9cf3084c10681fe9713128441d43ff915a128444840c98036005c06440e181c20ffa460c1091182289213ac10904e917ae6c5821911d9088e0a48095044617ac0b14ac39712039460648c39ac22b0c46e48778526230c43b481382b2204a738c4f31ba521361188191109939b61518c389cc3225c72cc7290172) (q (ReplayFast.packedGroup 6 0x1ad6209851903563c22357c00b08261a6e231842e8c43118c355842e8c3f1a6c30f83b50c411a6e1dd83b1134e11b43c746318aa63b62310c97d08da1e1a30fc96b08da1e1230cc12d0d32212a305c42301ae1aaa070cd6501c1172674182048af7118c487842f09e2105c111442389e613946e94421852639ba164c0b90d5d03fe1be82c9117e1f6c05980cb01fd0d9625285ac86a7004c03c43278a7a187a01ec03d00f219c2175c8a11da5096e11b829d100e28c40558dba8203040412d42c78f0a0ed43c342a580e20d7214dc3e9072e0fa41c38dfb073d06a61008eab040905be3be83b10ef50386346885a8017146c3b6816f001611cc28d80a10f2603842b7847302da2ecc3c18797094a0e040b6856f04ca17543b9853d06ee1c7c27d8e2481c3146c0b786270142002c51083d108e61e4c27d81a90e3e38d43c4879707021ebc7498773046e0a94070829b05d50a961488e6f0537127c3d341a988e615ec1d88acb0d2a18e4210400b8a361db428d80a1084605bc239879302de11cc3cd85c90f120ed408d851909f6182c14d82650f5e14dc00586210ee608dc30c400b8a0e146423180c5017a0d4c193823903520d94152891f00160dec1634327818a02f41e58463003e0bb419346219d2e1e0c3cb84a50019182e0ac85ca8b93146c7428a20884705bc239879b0e3e1e4c0b7851b14420ed42868d850d2a18e423984230af739a43c44423876a10865e1842108461a62152c5090a3223d422e82e309620e8c5298d6884eb0e04460416f8a361db4152816f0ade09940b685d5114e26c42bd874d0a3627e4050816d0ade2ecc4a889cd070214dc27d8e2504ea12a4148880905160aca152c51b014221bc2bd874d13f223ac0b789b10f3e182c4e68e93114e08dc1c083d108c60a9414880e10b920bac6fa8e9701e20cb2175c53709f61a1408282ea854b21546d186b70d7a367c30782a5054e06e408e82468b9308dc1e8851901c2172412e460b8a36261c1d88e468bab0a746c745c9846e02ac17540e1846e0f8c28c8dfd04c602ac13e855301c108ee11d891a8aff168c305857e8af726c40b7851b01420ddc3cf851b014227e4475816f07ce05a443789cd0af6229c11b828908f239a44c3447987020ec423c8aca8af70a4c4f988c30ffe02cc0828abf101111967458b0e86ef0f442ea416f93c221bc3cf816f136214341da837714da229c34a82310c42367c12080b313ca061c404857b11d60ddc453853d02ce28a4232457b94da1a7c30788a70a7a16bc232cdf50af50dde11b846513d227e4148837688cb041419a89cc82df27843a6816f04ca23ac0ac85cb136105be23285190b9208dc0b78619853a397c403416f8e9a23ac0ac86190a3602841e589b1076a05bc635461f8a7222922d0c3b50b4117262e489e08c331d344c38e8510dd17263a688a7136217244e646178ab60e5a0e5c9270816072c3bf4613851e17ae03983ed027d17662b78aec8bab05ac713440387da100a0c0c20503023aaa2e5c3b514dd17260848334869720bc4958921086226943bf4349869617241a4834517911726667834f17950d2e5e68ce3069633422e3c1190ce1170629580688b730eac06845b38fda097a2d7ca291b7a0b2a1fec28f07f90b1627884f5058914ae06183c701a112d62868a8e88ab37cc3bf4431893e249a208c0b91405103e15281c3043e2c32201c28f00e6100c0a0832f156d0ff62578073040d0fee1dd8a8087c3122c21843c992160f8449143c18a76245a1b4cd331b4d0d960d486b486770df435742e189422a720b2c1ad144d05861b885b480ff059403f8160859b14ec2d442cb851e01cc257820881530a3c25680a88577129420489bc85070f8c6ff425387c60fea124c40f082108960db8b908407080c5dc8ddf1a2d080e6f88cfd17690706446836f1121058e25583e91ba1039624083c90a56153c2a8888681a7145c49940d187d60e7a056c4e509ce0f246b6408d81422d0a045c08b179a02645e2408b8116023465640a181421d6c49084770f3d02864958af70f59026e0ec8bbe800f00ec0038058812b0bf467d406b9a22347417c8d2a801b0e04712400985f204d2003c1631aba034407880d301d6039417b817b00d60d0c050820d0426086404d8007195a02546344007815a336c6728369074200340048006815b051c0a78c6e813703c4075809b0132025c62f409b81e203ac06585eb096200ec19e809a8143058c6ae80d101e2034c07580e5041a084c10c821b014233aa035c0d101e201ac056821b19d502b6035820d02c6357406880f101a603ac07282130432086c050c20319de03c405080a5015a0a0c08c40a18132032c57781c101420d8467040a1808e265470480a11bde31644218c528383017c02e8c56813703c40658901059a344c00f809b014a2bbc0e089948407094c661406b82c600ec0bd8dcf00d5070602f805d18a901ae06980d101e203940b18d5d0432084c10680eb05ee01ac0238cf51566053c67381c11c86017c65041c1997a33046ad8c6082c7034407880e5019605ec10c816282bb042442a412587622662076c819044223e2069c0f301a30394065817b0432034422980fd02c50346101803b02f60674069848108c6034402680ec81a70344072812502f6080c01d819d0432032c0c380d281db) (ReplayFast.packedGroup 6 0x236c3cf48f392ae12944f748ed8166214a344c37d075a1a2246ec4a512690aee16c82ba91b712943c148c987c6232246acd351da523363b184a90f051ff64a187788c2f1ff4466861691a7281424f89f691a3087c73e43c985aa0f22330c4fd0cc122a645489fa91832784252894c907f398c41f4125824a270a1ccc4c5056d067e0cf881686731aac21a431f933239344c84307863e27da04ac53712e901ae03583070672342c1808d0480d701ac04a8d090606340a19cc30d05f6345a18fc4a512bd0b5616a898905a60b5c4a942d585aa0b5c49b4319879a0e642a8852e862b15ac29742b789fa39da0cfc4a713ed05160a28147056e067c19c4313862a230418f831306322eaa466c311060a32ca18ac8c1119a0c541868bb8919b2ebc18d8d0a9197127c3cf48c38f360dbc3c148c19182230c18783111779230e5db83171a55221e4438926887f0f8c595443b887610f421f8ce08877324c21d8c9a91833444684831d175908961128b9b171a06c464042259922089463d48a588b20bca30bcb9505f22e5a101c6170405160e2c6857905f2160a2f3cd530bce365c5d0449599d6338c24a8c9e913b2e9c674830519bd224e23d8b0a910f3944496476786de257a2f3cd3d1aad16ae27f85ab0bce0b5c21384d10ecd214e63883e909560d7401f8257127201d2427c8dd1cae289205ecc711df202f406286aa80af015c4dc47bd8a3e1a5452e86670f790b3e1e5843509e20e6a0b0c2cf02c10e56268839480af065c12b404380ae010a425c98b076226d2421c71b076e23fa41fc96f076e2422161c4ab07a23c1c71e8d310586379c19447ed89461ee211ec0c3050e08f46fd47e392720a6a11ec23d03a23a823edc4ab1b522d32063c2cb04160ff205fc0c7017e1aaa3e4c4a30f9115f6280857c86f302641bc47d78a2239123d5c4c30f551f461da8b92815b12040564581882a1f9a01cc3871b11004e0098580806f05145538147033e2a2a009c0131b8a152c2a4853f006e00e43f141e38a02078a3e6c53915091ef627e8db28f5715046a441db843e076a3d2c31d109d1e3e29e8ab48f0f335c66f82f919d10b1627382c48f0b16641aa434186820d523becb7f15011c9e4508a808ce714e44bb83b1137d019629e85390bba299c3938065111d19c60b583e70ce60294338477b8a9e154c1004473930e11cc3c446218a6e18823b7c79b076a1e4a3adc3b510ad1d164c383b113611c7643383bb108d1c6e49f84a113751ad629e85390ee11abe74489688d371c6c250871c8c3f128c4fa42db9ac6041416d45c98b92080230cc6190f9a12843e84619894612a447e4617996a2abc5d4830f1761182e49384a30fa516962d2885e81df03bc07a82b28bbb14f429c87bc88db0a3c679446b8a1a142c4294465842635ba21bce61048d0f0e5c4887a873b00fc0208142866f27f42508956865b02fc0638de085d7118c219843709e2105420b855b1bf60e7212fc3e70ade35e20b7c30316f1038611b812e803712b4595400b8016118c00d80e10d6a11ac66483c3155a182c19b84f5065a001c06d80f104bd038600d816f08da03844c68a0108da21d423589b707622b2c72d869f0e9e183c1bb88ef08ca22ac11b828908f227420b7c5dd02de11ac00d846307a2185c17584e50a4e0cb4003878502010bae30c849d05d5186634d800a8c2f002c2318b4d0f4e04dc175c52705d517760b7846b0036002c23184f3047210cc56283d1065905be005874502de1aba2bdce5b0e3d149e3c483b10f250bae175876a82df127478c82eb02de0ef43c442eb9d321eba00dc52700361ad4235800b05d60f2c078857b0ab638b2175c01b0bba149c35a846b0016001c01d850508c60f2c1758619066e36ac2ad8b131c5a036c47645dd8d6a002c231846b0bba149e30b81870d6a187c293846d0ede280443a898d046e1ab472d874f051227442b38a008a4f1ad43b58617030e187c34c849d08be361434a8d9f048208bc00d8617000e1ad430f800b08c610bc29384e50522040230bc00b08c610dc24e86b50c3e1df40058463086e127435a861f0f4e14e43bd401b8d6a11ac00d83ab08c60cb2305c433086e13c430b401b8d6a11ac00d84630eb51776219843709e2156c1e5839685d7118c305401b8bba061c35a800b08c60bac2368a0110ea26342848e5b1b0a1dbc3a7869300d234e447981970036238444e89b685d71ad417587858522149a30cc463095a065c305c60b085d0bae00584630d6a11ac1758785085e17740c3849d0c31177600584630d6a2d343c382910a4e11b44fe895714023a9443a45278f5e177429347878016118c35a846b05d610cc3c2c4f309ca20b419646218a721eaa175c6b505d611ac231832b0d6a002c17a801b8036005c6d884ad0c411df6236812d14011dee0968ed30a161e92175c2190016118c219843709e6157424e86b5042609ec22f82ea8edf11b44558875161e280223bc8d50ec511ae235877f08da2492235c47708d61e8a35ac00b0d6a1d1607084630e8a1d6e1e5832c858f3ae416340e18d6a002c2318745065a0eac070474588c6104c219851900ae001c5a9845d05da08743f681008c331a64096876e81c3118c0058413085e10cc0c3849d0c321a6409680e08d6b002c209846315821d14231800b1b621ad23a2cefd0015))))) (q (q (q (ReplayFast.packedGroup 6 0x64c27e82b68473129c11c43d99c9621ea1ccc70f06b90d4e3018eb2866f082c535432d8fca21ea037c3e700dd0ade2d48b17056d007600e8e3e8233289441189ce807b00f41a98118859f04c405d42c98d2a1a7c6cf8ab90c1e213a15ac51b0e8a391a03bc0770bf9096e05c8247084a384a060ca4b160a0302129c4fb0f7a13142618a868473064c5394131826221ba112c0b9019f033c26184cf1b71061620d818481cb0e1c6d340ad815a0392085cdc5021503fe28880fe844714ec2eb42038a2223a20a1c50d0f2504c6252883a825b0e0424b40bf801604c409680bf028626943d74143894a2582098c12d008627e2096c5090a6e2a3c0218df481b3129475d40bf817e220a060ce3b151d02fe021851b1442045c34a864f107621ec42b8ad910bd02ee3d58399151d02c61df8ed080f71a1c1fa4065840603f43c34043808639ec02182ab00161954032812d09f616a45478a4b1af6132428687950fee279442d40658016088a021c07b01760a3c25680bf0162019428d85711afe1194275846d1afe139427984f1051e12b402186ab01ae0f641318131042a081a05dc0bf00f639a406080b100f6002c2918a5d00d202ec32a85dd15021a640c586b4818302c469a40bf8472146c24580bf065a01ea05fc0b10caa146c005848b1206146c1eb877c81771ecc40e8a80816301ec295807b01620a3c25680bb044902c6058800b08be147c34a8655017d02c6112807b016212b414780bb88ca35fc27284f3051e12b402186ab01ae0362021c06d0182010a058c00b121601ec005822307ce05a40588d7f0d5603040a140b1851208dc08880bb01ae34fc0584225844a08e6256851b1cd50896005883f0445050e1448abf0286044403686aa844707ac11c412d8a6e14e43d441258a7614e44cf89c680f701ec005812508be089424e8223025908960f58a8e825b210c250871b076e249a092c07b0016148c34a812d024a248c24e8223886a13c420b84150445049609280650016148c34e862908be08940f58ed2844b128447887391286279a092c00b00f604b455684f108be07ac6bf8124825b08944b0812d044a0cdc4ac840d09661c6c68088fe844b002c291869509f608944d58a06844b146c096849d1cd5071629b8539137d05b629e8539112901ee03d845f0016147c34a8253017d01ee005825b00f504ae1be857c81b3376c13140bf89f616b4525867280f736fc348886b0a7235944bb89330ea9019603282ab00ca0364734807a810b13c405f808481b301ec09580d9095a099421a820d09ca08ec4a940d982da0364095416d825612b4132807b038a29aa095c07b00ca0ddc034845f1142195446a41258caa1a4203dc06505560194092807b053a002c132816d095a04aa0b6c3cb1b561414167843509e61394738882501b60ca2092c07b08be0a74005812505910366256828b1ba901ee032816d00f60eac06c412b844a1a543c640d984ca04ac0e2854f0ab638b41cb8d8b0aba0362112c8a109f60ad203dc06502da0aac0058265079604ac263885d00f635fa095c12b1b4221841cb416d82da34d403282ab044a002c1f085c9045621722e4c265098f28c422bc807042625d21f0c265021e3684071890108690896032800b044a11f46d68b7f093a2a02112c00b09f608941f088a108be147434a825b0b590896132800b09f6368411288a108be147434a82b5051617241098e32856b19542d6422584ca043c0058a310426117c12c80df044a188415a869082db0d640b683cf801604961298a4b0249094e74683b10e3505b61ac8253095a01946d6800b02da0a7445082c90a160cdc54042c991421a4412dce8d0786096c13ec0b90e71094e032800b02da0a74450865510d61a44263850b0556263c43c82c90ea105b6129856f04ca05b44b5425380ca0f440058253095a0a2c13e82010412084c22b822511422a0415ace8d07861a6c05c825a84a7002c32a8969053a1c9a032c51b0ce2019412982b50016292c1e742538ba215bc03283ab04a5174641f8064879f24544ae891c856b1f641df861884fb15bc256828b04120a74158827d05690d4e1a985c680cb146c338806484b73a342e883c280cb019432a800b04b601a4393425b80ca0f3c4be403d82d60f9c146803c80cb01942098d7f04b5029e0538df884b7096c032497d914219540058a8092eb02ac12c40658a3619c4032485d9142195442e496b856615740e2c43500f7083452b40658caa071403d800b0a36122c0328a80838b07141f0c20b146107161f0828d0a360994735854f03890f861f084131afe0f8412dc00b04b6242e45082398caa2a020c2c23903090cb648584f1065a02121f0c51b0ce2117c28d865504ca002c1f088a10d21217622f869087c30a1414e885d1b4213941f04671895a39aa2e3c16b07ce19c42e345d984ca17624b4c16d04ca043a4aec3b71359255e3d982cd10bd177603485dd0caa13ec2d44953895a1aac0368928926b128450345a58b4a211a499c0b90ba32a5c70b851c855711f476b42238796088a13ec4ad0a0a2cbc14582ab1afe1744279827c924713ec2d6886b0a72257248fc98d12de0b9c484491b8ac2050c0b485709217122c21948f591ea1efa16fc2df0f5923f61eb83088453143411448f991961e9a16fc2df11ed23d6254889091b7) (q (ReplayFast.packedGroup 6 0x2bac22080970011042e5c1854906aa359c23184eb09c614d4276846106ca042c08f8493028a1c3c3ca848117660c7c70683fb106d05160a2855e86cb15241aa8d671c02371435084eb09c613b41a184b108c2042c1a6870f08a61e5417b848117660c7c7218e0d106e0eec5b8434d8b06390c2c6434b82b2183c2df82a911a239520fec34b016628942f78d9f1c42182420781fc86970fb4039828f145205040a889d88233054408c43398c060e5213fc4a90a0216a212ac5b1148e18540a8842c8493141421a854709ed080e482882b01721cca046c48d0119072e27e85d0822304443b24199873a0662088c11110e23b6c3dd41118f4221c440540558c3e2032015c203125a00ac49581cb00aa23fc08888bd105e00ac49581170d2a367c12481870b46223449389170942045c34a86790c9e0cc425c83db07be0a442688105093609fa02ac111117a20bc015892b022e1a546cf8249030e168c446850500aa1cd41f684ab165e01a40398d80849300ac49581170d2634e41248413110e35a2124c02b125604be77c8042822300ac49581170d2634e434a86791b3e015439a825504920d2c1488293111a08dc4f48111025e0b16021891309560ce2097c293111a015439a8291046e27a40888917051200ac4958187025e16544178247122202cc23c88c9121104be14880550e6a0a4c4468289046e09ec29f8505124e182c109812f042e24941628a40869700ac25c892a84ab00ac49581170d3e183c34a8249105e1dfc282802b054215c43498d391b3e015439a892b06961f4c256828f122e3584446823704aa159c484434b80560a842b8892b00aa1cd427d818b0442241c43f89e50522223411782890ae609ec47f891703863512124c02b0695015602a882e81ff06540cb875080ab080c015892b00aa02fc0c384fb078203fc111c5431d4e2a3a07fc05511fe12844934055805624ac02a80fe840700ac005892a80ab00ac495800b023601544908203005624ac3058853127202cc2788da7075639240c380bc840700ac49583c1019e2a04059818f87562cca07fc00b005624ac07f89088307061c3ed40ff907e24ca02ac3c1005624ac49684310f7900ae417805500562484496877f032203fc74f8911111a20142ce40ff805624840c18735105e1dfc0c8892d00aa0f0445e818f02a224442ce86b70d7a367c1b2860f048e23fc48380b301fd063e4968055108a0a9a0c1c11b1336246402a845f1336246402a802b124213f41e083cd1b3222f42188e80827b0e0411140558522015444682370a2e00ac49083c104d2266c6fe825d122204f429785310aa6118c13d8183031e242414d882f11fe129422a418f923224441d68cec827b24b428880cb005624841e083ab079a038c06e890906fa20bc1d28eb50c8a23fc42189650e6a03fe51487d280ab0a444968293117a20bc2b6899b123204f420a8411122100ae13485171336246401582911222015445e856d027a366420a882f0e6a11b448480b91406223202ac99b123224b4488851100560a4428b82690de21bbc1e08293052a223411b8dfd04ba032c07f83ab079a242427f837d074a19d4322862d0c7216b432f8bc307ea0fcc550834d00a903fe318852e80571e44496899b12321bc437783c1122214442ce86b71b3e18e401588bd053a36647078415105e19b444683ab124a1dfc4848231031e0df43b38bc313a616b42ef8203069a0922015c92d13362464488859d0d7a183c28b8269109214bc069877f075624244838deb0ece22fc07f802b0e1e2f3a424c92d13362464488859d0d7618a435b864f0c7215442a9884912120eb46f5894302a21cd468a8916909324b44cd89191222167435e860f0efe0a9c48381590fa6015c39a445f88be24223c8c2691995145628a8790908b181c69c859d1221104648484110e69056e0ad8590839724b42848921105e10c40e548438c72367c12d8afc9053061c5554825946a350a3c6c78d11d5208e3fd82210f2d207630785f90c02213a2cac197032a007a2b4c05f02690b7617c85950ad2380c15e866305ba10e471b47f78a9e370a21ec43d03661e8a3e6c8eb0e9a05644f047c9801602ea3dec00b0a122a3a1bac3b51ce90d7e2808dc0868b0d7c1a283748f57044c32443158a2e0c523d4ca71048d1e5619283968c97002c325479188f614b23c6c79f044220223c3c41709e22ab20c2c1d10309015e20b83eb0186015a3bec4ad0bf91d9e4888919171e24b23aac4ad032e01c44944417895a105c0ca843489e313c44b38d328ea30f8c1e38e728c2f1e1430b45818b02105c3f347279bb21fca35ac40d0f991a6e1d984a906de109a2c0c5811bf6058a348c0bd00851a1e28688508ce7120464e466d89fe1404414461994c210ba2eec7c911e116ce01d80e70b6509be1f6826e8baf36642b682b301c634ea2eac4ff0a02211a2e8c4ff0a0221121b2c4fd06c9131e14e84c6856f129c15b45c983221f922aec5110a6e291c3438658831b06346ee8762831b06340c9876a89e7129c3b144cd966a0cfa15dc4fd0575125e288809488db08dc14e87910ba9117e488882f125a295439a44278a6e09821a9c353084d0d6e2cc835a86a713341a9866c884b0dbc31e441b90d236d44244415879a36621f0c9eb0ece24aa15bc537056d071e08e81c6856f) (ReplayFast.packedGroup 6 0x56405c834c8577041c15d8e110f450aee08382bb0ce61e7a15dc76b0f5e14dc083878905762a94279818d072a10a215dc78305760e562318c9c83c3285c3c941078f121dac081879b0f26041c3bc81e10e3e02e450b86410bf23a7c4aa877283c3041c3bc856d0f121e4c1be802b0a06040c3b585010f361ebc29b851105a637643c186bb0ae615943d387730b6208c424784d6820f1e5c3b581030f361e4c3c4802b07721b3436583950bee18341ce871f02b202e41fc8e410552091c1b9836d020e07846db439d8ed6140429d802b0f260e542d8849d02061e6c3c4802b0f2617a43c1837d07720e746cd87a31b8e1e7c71c84f30c6e1934201439d8c8a193c51e439582061e6c3c485e90f060df41dc86030c2a18a471c89430f3e1c7c2558a3c85a70b4c21243758a0e10fa103c50b040d0dae047888082c30dac0b04229877e1ff2035c3b31ae10196032806a801b14ec00641038f5e040c38f879706ea1de4114877302120a4c42a879284531e5c11b899b0f5a002c19d8a4b0f2635f4143847682071ebc295899b0f5a1424081876b0166002c6dc84c10ee60a2411783c10f11040e1ca816913361eb4005839d07a214ac3c481030f26149c065837d04510e763c9899b0f5a00ac29587890f5e0cec34a86390fd21e0c4cd87ad0f5e2a941d74395873a0e54295878903d61e4c23b868c87831e5c23c8792875f002c23b8a4a873b09a43d6439584d21eb40058aa507171ebc50e8a4a86eb1dac1ba83590f110dd61ba899b0f590dd61c685270af60e3429387990016147434a86390c9e0f9c0b5828d1a2a1e5a1b3c2d300550d9628085ad1b0e1a54118833b0ee63a7c3d6434d9b2a1e4a1a3c34b0c8107860ef81e11dfd0c76135831c844713ec11140018a8a00021a2c92f123a1cdc742890c8677002c08b42e1881a0b82196c4a115310c762b68a7485070a0c77287f68287091c2fc869f0286147a076c0ed0f5d0bfe5f4852917e50b3e505829311ed0b2e2f3802a81c30a1c07042af85a62442103c50f0a2627120a4c4a90b5104c63e0881b05261f2a060c43b1471021604287e6812f14441be83ad0a6e13fc523833b084e16c404a86590292025c30283630f3a0e92047c85f0a76220c047887b0fda1ef2047c08f110602c60058610811f220c00581170d2a18e443d82cb095a1424058881f011e211c1ec8af5105e0ef42d282d310762a9406084911bc9030644185090162207c42f808f108e1c9408486810ca22974005851e816321ec005885f046e02c41438883022e35f442b40b180161fb4060401b8a0a006a047c2af017e061c005808f059e21ba047c85f055e081c3b58131016200ac04788751d221a54285800b1076219c27d853b10ae1f441ba83470b5902c60988867055e20ec00583bf0a461a7431480b0840f359415787b300160bfc098c2af040e21bc09880bf030e1f22168c87b00162942103c207063a1e641688af5093a002c6b28a8e840f21d4285885f0a76081c18e82af05a21e1c00587b3151d081e157853b0a3621d42858131040e2a3a18ec85f055e14ec4418509063a04c4769431d91061ab452e82af008613ec07f895685ff219c3ad8a80855f0abc165c36704de220a157c2af0a560abc42984ab07d20f1c06287e3057b01d41ae42af90ae219c42f82798a1a002c1ba832f1aed092649c84f1049109c61488b5084df002c5254249878e369a10dc87b154a1fb201bc3ed051e01cc01b83fc840f1da444041f387ca399a0f2cbbb1a1e0bfc68d413b89260486149864a8223002c25a40bb824204440cd822d01761e34404879f10de062c5688993096a26c205dc1210222063405d87b9132604ea05dc1110242063425380ba8243002c088c817045a0b7c0cd811103ca2884568819f133a189c3d685431a863b043c7860f0bca17e40e1829111661a5c0f68247046e048413d82890ead07964fb822d03360b7c0888ad1033e10a4440417988520cb20bacf0d13cd05361088780828b0dbc015411f92da05e41a241158e3a106a085c31d00550406195802a812329f453d8560810336c433e838a80fb141413740378282070c3474009944a17bc7108231051e0ff416581c3043e09e40f2810502a217aa002c3af1a8d000e7178880800313ac256842f0a9212b4000800303e60d72001c4ef09d6138c2768248800313ac4d1854b154a12b4000807d040d00062a484ad06ba2a9455484ad0a92075c1aa8003012200042f980808003359c700832f15a615d42bb858d0002378c2b1859306c205d410e82af04e2053408a40038a9212b41aa8d67065e000c5528aa9000a0864003857915a615d42bb82af0b0600046f18271029a00da002c549095a0d546b3832f154a2aa427784e30686001407b8ea8800b12c427184eb08c238046e286a10a7e2b4c2bb80010ac60d3431284411c15000e55284ef09c612b40048003028a001c0804003954a12b40eb80090a920d546b3832f00060244700808115a615d4157858d000a00042b1827106c2235a048c21b000e164a001caa90a920d546b3832f1b8a1a840018365000e15e45698575055e160c002800104e200de5088568800712c42bb8b2316522aec58f80031636001c02582bd05f205dc5758521012100262a483551ace2aa46e286a1043a2e0c10c810b16462ca455d8037163e))) (q (ReplayFast.packedGroup 6 0x4ce06781250756002c5258228822304cc0f5811082670edc09280cf075600ac0998df50f0e1952099c3e30266369c27a815e819f033c1d88991031e033c1d88977093e04420c7c0cf076225dc0c7898503c60442067c18f001626ec06781e31495033e0678ea283c7127c3a240cf909625cc24f8971071e033a0c7c00b107e1e641e78f070a3e1a4c69c818f1376270c75689b6831f0ec44cc89911d5a2632092c1251a6903161f488530956031415e41258756002c09280b3031e21ec06789bb076a14340f18db9030e08c405680bf1146277c072823d094e20020c7c1250166002c29c818f093e292c54780cf1c75063e0c78539024a02cc005824513620ed470c4245951e033c343418f8a72049405983ab001602b40c381e3031e08e6525822310b5063e251818e83c70ed428687a910cd063e38d87e30fe504961d58125030e078a092c18f0472219c1d581250016088c59988c0831f08e443383ab024a002c0568187031e088c3ec8197032a18aa11cc3ab024a0efc1da8911047202b40c3824484730ed41df89111d2e04940058255030e08e212ace97017d08e612a822304721f94761425590f61f9442842459d2e002c716871b0ab62a3c1118af508d508e64d784a5127908d6123836a84530a6405980cf10b5078e59980be83c331f4047415f915e13b427382990a0e0a0c419815e838f289445141638b7209820abc1ad1905054e2a186610bf232ba0a1c5a3114504764e7811d144904de1d98426825334dc1cd4123838e0fd2083c0b301a23672081c2670399037605c80d38322091c21583390bed03460c880c2818f127c3de40ad9d36010a052c4a51be501ae05e80a50f2601043b1876b02061e6c03580b30a020f3455185330f5e139c23182b70f3e02b46d3802b0d361e0a061c0a5017a3a7c3b9806b01661dac081879b082a034a05ec0410ec61dac081879b00d602cc3d68e7f0f12002c0678c7d119a1e7c05e8187028501063c987af02061e6c061871f0082055c0a9876b00d602cc36686cb0a22031c3d68a6d0b420ed441c869305d22b343218def09aa08d46f683a4818f031c25781030f36030c38f804102a20294145876b0ada09ac15987970522215452a81090f121dcc29f866a818f040c3cd804102a20294145876b00d602cc06387ad0ada09ac1598291117e10543c440c78a2202fc1da8ec8808302943b581030f3601ac0598041144a091c1218773030e133c74f87ad0f4e1ebc3de8e7f11961a443c4404180d602cc081879b0bee180c02081e10f11010603585f90d3e010406880c5018d03462fc85f70ed6140405f87ad01a2236c310854281a3040c3cd8629015a00ac46183f6808301ac05980c30e3e040c3cd85f70b7a04a42fc869f0c520104063878301a20d441fb40d19af61dac28082cd0f2d031e052876b00d602cc3d7853706ca23e405283e90f5e12bc1458001127222e41b486a70f590296061871f02061e6c03580b30ef2056406380d108ee0294091810501ba367c3048271054d0376061876b0ef2031c38f806b0166040c3cd80a5024604140688477050e12741238243030e13245a8834b0f5e0a4435e8d8c814b03440638477050e1e9c09b88f9093a030c3b5877902061e6c38f815900d602cc2dd85bd1af6183412382a9054e061c10f8291017a08245a880a50e810346061876b0ef2040c3cd871f02b201ac059877312921e5a063c76b00d602cc063863f0ee5031e3bc81030f36030c38f806b01661dac7708123020a056409485010f4e14e474081e305222d443b140c382061e6c3b5806b0166031c061878901a21dca069c78901a3280c3c940c780d602cc08180c70f1203443d687af046e034c28b879b04d21e4c45f829104ba037467640d382061e6c1d6879281a31dac03580b302061e6c73f80c30f11031e061806b820e031c081879b00d61e0c3c987970f4e2b643288a5d14da09143d6406b80d6031c144810707d6141c3b5850102061e6c2b987970a7603443d686a30f2600ac1c083b304aa034c279879f02c614941cf40d3945201cc0a88141020a1d72068c1030f36031c3b582bb001603443cf82390ec628a40a885cb0f2503460818797020e1e6c13c8792818f01ac06387ad0016040c38f81070f361e5c1c58e97057600ac29187930d3a0cd43148ef30451031e03581070a2e08dc06982690aa60c6469b864880d7040c3cd8107018e1eb4163806b0f060f34068802b06de34a2163c3ab058e00ac068c1070f2e0e54068871e872b01ac06387ad020e02b446d87730a7a1dac28086a50c9a275c3c942c782061e6c1d98792818f01ac3b982bb0ed6002c29e8a810a46236c34a8829008501ae3b9853d020e1dac081879b0d9a1b2c06387ad00160aec2918ad70d2a1a4c34e8d9f157218a42d18187006231c43cf8189031a00dc3d7871f0a122a0405a841f1d2e15f43c9802b00d60e0c1fa8373088e054c2da42bb82061dba063c1070ed61dcc1188793018e061c12085ef1a7210543bc85910f5d031e0838415020e31c43cf87930ee6040c3cd87790576031c38f815902b61eba15dc76b0ee613cc0c6878e820f040c3b581070f5a1e243cd8e850e3e0b1c280800b0a461a5452e864f0f2e14ec1bf85a9093a28f450e4107820e0aec1a6c3d51b310aee08187890ed61e6c3bc82bb0e3e) (q (ReplayFast.packedGroup 6 0x4ae289812a821b03f42d940cb8e1e1df2053c00b0505025e00580a68103064c15d4075870e075201fc5190a0a104c111853f046e13dc01f81d700ea02042558413086a088c01f81d7067201d628c8223015e141428d8097095601d403d86951b3e023c209812f030e091c0598853012f104c0978187007e023c00580a703ae195201fc2230a7e14142098519046e13dc04b803f019613c2082c0b310c500fe01f808f08260cd4097403f8446104c04b812f095600fa03acb450a5615c201fc3e906ba00fc2e08074812f041408683e5012e146411184130b0e052c144816903323be20a5c08f012e08fc005814b012e1faa0a5c9330e45043604b8519044614fc2828413046e13dc040c0810085041604b808f0016041402181870639041604b8337011e01ec34e800b0a361f6c0c380a71dde26040ba87270c1502be1328e8e812f146420982230a0a08dc14384ad047e14fc27b8337011e02bc55280971afe34dc6b182ad1a61032e0ca8184812f146c1eb84ad0a7e2a9404b8237050e01ec005819701960414086873b0ace1cfa086c93312dd04163a38e5b12e5032e256853f154a025c282823709ee0dec136807b0d26190c34a864f0016143406589dd074a33b45fb83dd013a052c082826516a237b439782910b4e1aa46e5810c8197143429f8505046e13dc1bd807b0d26190c69c83a50d62363406582e30522098c77c800703c9065e28d83d712220d145fb8d7d040502be19b834b0056088c13c808f00860ab428c84130446141411b81870a7e0cdc25684f70d9208fc03d86951b3e002c28d819708a2001c47e85e7049a0d4c29f82870a362d3c0578b8b1c0e246a0cbc08f0086146420981970446141411b81950a7e0cdc11f800b049e0d4c14f8dfd105a3254470824b06110d4e0f58a811d1a24cc39c434b84460a661438ec4847f0eac2098337011e01ec34a8d9f047e04bc0c38247005602cc1db83bf053226a211fc337107d088e11184ab0826023c03d86951b3e08fc72e85a2847f088c1a58aa50f7e0d4c047851b047d0d4e047834b04462a9400580a706a31efc25188ac8447023c03d86951b3e088c02181870b462242111c08f00f61a546cf8043030e168c11183370c72225c44c87e900550d2e111808f00f61a546cf834b0086061c19d400187ca000400d434b8956104c72e8223011e01ec34a8d9f0677168c21b4223811e104c03d86951b3e04bc0c3834b0446091c059885300f61a546cf81870b46002c47a80a68447023c03d86951b3e104c09781870a0a14640ca84f10446152478884f68447104c0978195030e023c03d86951b3e13c419d8535000201ec34a8d9f0b460ffc00582228697015c1a5433b8826141428c833b09ed0d2e04783eb00f61a546cf8413025e061c1a5833b1c0e14642828d8909da20cc6bb434b819e023c03d86951b3e104c09781870b4623d434c433b89ea08bc76343398a7e08dc0408a40866f11f42098ac1011e104c0978f07066b061c005831d8caa029a18cc07b0d2a002c27d85ad149614ec4ee4197832e268c02142b787720adc2d540a78446130c2678e1c812f14140534005800a025a0b0c00502c104d60028134860300147214177800a05da174c0050b690b1e002899480230014008426784ce2cf215ec485069a121a15dc4a708510ade16b84cb0a820d4a158c82311bd0abe005885f0ff631f44e64283819e2a0201bc0370e3216ba13cc26514620a7419b84c684e3010c4898e29025d076e43e81db03ba31fa133c73114ed0986180802a84ab0ca424542459df21212093c309065200aa066c0cd048d018628b87d480bb02cc01b4005800a0174030871706761a543278126847f062c05e407b8016033c291405f8316030a002c07b00be017403080050d1616dc326812787be1c2202fc05f0d8d01ee38a899b0e19001600286e880bf1c54002899b00f601a402e805f0e2e1ba437387f10a221c1203dcaa500f61bea077c2f9005501ee02e806100be1c4c38484a1097d0016002871500b70f4c6cc40058e1a1c5434180050dae36641e686ff07aa1bb4381826b0ada140c02f870b05a6376437b85ff0d761b3c2ce86e305220a145a282b101de1b0c05c820b17c500166cc83cd0d060f5413583ab0ada140c02e806100b6091432b85bf0c020014367826100f61bf46c18127047e2d14360407b84d615b46cc83d5079a091432b86010d9e0984142864f0cba0eac02e82550e0201ec42a4255870209ac2b68d9907aa0f3412286570c021b3c13082850b7e1944316863b0756017402d812704aa1c446cd86bf0de621cc18e42558a06371c0158eb30fd21b142b986f8800b0914328862d0c761b5436886d307023acc00282550db1098612286510c5a18ec36f86e10dba0dfc75980050dca095628a8710848b0174030868111761bf211fc2af0de9078600581e08473001c64b41c7838e219a0c0c1810401007e00f823f18f1044e089801e839b01640e64229831a2022012c025153d050e0a1886683c732ac66382a318cd07162a18d870bf208c4123877503161f020c7c93b154a3c2a0bfca7714f215820afc17b1d55044e089817e8267062c0c88808824b06442348a1a8223119c01540cf819e04941d5800b0222071409980ad030e031438d8238818b1f8c29580c4826704cc4dd849f1361) (ReplayFast.packedGroup 6 0xa445a780ab04d20972022c02511be1d240ac82a70c0e34e42ce89a0806b00943a489c900f61a7431488df02b21d7c4d0402f8cfa1eaa012c9d5004a00a64ed89dd00f61a4c69c85371d5a274401f80c71399009642f8e9f1336272401289a1113e280c05c8748804f137c4a24025882a25e2007c00f004a03dc2ab802f07561534202814d005d00962a68555004e00bc1d5800f0aae14142ac85030a0e009459b808300de0454075836b168605fc717838f08e5009e282850312f60284013800f01e200ac01785570a0a15642a685030a0e15545af809105f600a45b482d50e1e0d6a017cb7b001e03f459f4029876e1cc2012c0291686009458a800f0a06141c59e8d4101aa06cc11c8ad48053003c59b8325167a0c8c59c8b3b0aae15642a685070aaa045455e83f112fe0e3c0bf80db1ab62a32013c5050a060232010c30d0055003e28180bd0042009c21c800f0a0a140c2838035030e00a40178a0d144e28cc5158049023e29342468a3b008a28fc1908a49019e0dac4cb88d3071e0d7a022ca4501320b8c1b086630652380c07480fb1a9a28640a38a1e805f155401285590a0a066c0d481710a0606f40d88af915fe2b9424682f715fe075c21c85050a06141c578896d0b12163c2ed861b0b9e07243318af308960c845808afb11c60de4067899713ee1a244e0402980420094282800f004e140c5178b0315d21e2c08f8b2d091a2c7401482f7087201442c48dcd034d00860128505008a066c15681d700422c9c5178a5f005e2c72010c179008a14140cd81d7055a003c01081b115f22964578802f869e0c440434021808a0ab40bc817d0cee0084282819b03ae009c0078503148a289c5098a3b023e00bc1a78a4d0b2e0b7424685cf147e0bdc471844b149d01160078503017a00d601a8045144606c45644045836e059201ac025145e2b3c0d78ae8804f003c01285050a0612143b68a4d165a2bfc0d880bc801f009428285590a06155400784850eda084c5268b2d004e00d456f8201036e1d8a01ac0250a0a15642aa817b0099009e28281d7033600945968adf03b22c42007c5050a06011409a819b001e288c1b581330185003e2828045026a066c0da805308720404226800f03722d92007c027004a1e2c21c850509ba1364281845b091a0bdc0a78b6b16c62b8c331800f0069053e1b180c3036e2b7431a8ada808b06d4029850508a211645268b75170a011406181b716862b7c3d2815f049a09445af8a6516aa053c54f413583ae06d402984390a0a140c0b68a4d089a12345278a4505ee28fc1b08099141a13e451d83290cc604d41d586231c0617b42e68633044e12ec471837909420554523416d836a014c2828503008a05b45b28b69089a12345b582f7018606dc59c8add02be09341288b5714c62d2454a814f869e053c180416d80a605b42268101926204020b6c1d7036a10e428284dd09b2140c22d848d05ee06e40b68b630052198c30e85211c2a163c017803514d2057c571416d86c200943c5843902da18d459b416d86c20934128816d0c6a2a420b6c36102da053c09a8b5a837300943c58b771d3a2d620dac053087200945968b27145e1144226809316422cc41828b15049a094458c8a89029e04d458e4053804a155c282855500a62c9c0dc815f163a0d740da8a5e837300940298a2f0a062b3c0dd80bc80a7014c52285570a0a155406181b91446057c1ae8a13147606d61a7800b0495014e0de8178806b06dc0294027804e28ec01a8a22823f00940da81b3145d01360d4819a804b094c01285050a061234012811f009a2294122404d809a009426e84d904da099c7848a4d002e0162136c0250a0a140c1798489048b09145b4411f809a009401585050a06047c2448471149a01645af801705e22da417d8b7d01fa2d0a08fc26709ba13640d5845c809b099c012826d0b32013401585050a06141c18983d707de02845b78b75023e2d7a136c025005625ec026826d0fdd009e014802715b509b61368dd7147d09b617e830b1475099e012897a84a700942828503014109160158b7505f22d7a0bcc503017905b651b8635168d0536281850718090096012814d0ab2153410783328107155c2a68082804b0834116855909c2083c105827b0422136426e8555004a118c2ab85050a06141c242846105da05e41a0816c82f3083c281855909c2082c13d88a1043e141427c88d311ee1614454824502f10536107820d09b21384458411581be0c8c19280eb151a2ce459e83a104cd035628285030a0e04546a080d503221abc4d94025829a0bdc2ab85590a9a15540058b4304a603f407d80f501d22b1c52680250121092e281895e829b141426e84d90a0605343b6824a84a7033c0058b7c8497140c25e8e0d17090916281836b047f0644020422393e212cc4fc4203852613a20b0c3cd00c100de0598036816f0dfc51e40858916021205ac1590a02129c0c989651d0236441af8b070c120a5405b80b509a6132411982a90cc202540b0830082571034095416d80f61a5400584fb1bea080c2d682530a7a14e40b682d9111d080e19385ac83eb002c067893283cb068c45d896e83b703f467841d58786168c1ff41998a761a1204dc87d03b6026c5e241978a36010c1228bfe82eb05d41dd8980830b07d405f416989461d4a0a5c03f0915)))) (q (q (ReplayFast.packedGroup 6 0x14dc0ea8a8e8083013401cc01f002600e40278e3d1e0e0cbc020404f803e2a9404780130072002c284853700a2013c144805313022a3a029c2370016159c08b40518016007c28d81830f69013e1a88318809b195413740418016045c34a864f0162068c18f4027805a007e013807b14ba007c42084fb008201542d440418016264c525402780a6007c4f8804f0082009c00f8083003e0ad2013c01f114e013c020804d003e002c08b86951b3e146c27d874d06d601444d58955144a15bc4a889870166009a026c00b022e0a2c0268051803e146c3a6836b059223aa020c04f0082007c28d874d00a23a141b540518082013c00f874d0016045c34f860f0d2a146c27d80b5130e229c4098a8311d637d401e848d04ca33c2027c04f0186014402980670016045c34a8d9f003e01a403040678016045c34a8d9f003e006c35c8061809a21bc3fc880880a7007c4fc40518a3602ec027c04f00f61a5455c8d9f003e21bc02e80b50099013e6fa8318809b007c4534045827609ca020c01f13c1008e2d18187004500e628d803d010900b601e851b007e122c2c04023808a010a00fc01f094a008c04789a500d5007e00f80388047008c00f802d007319a400f841d1bea029a016c07b0d2a199c0058dc9098a132c03d869505b203641684023803e237418c401f80460104015808f00f61a5431c8d9f0016107427d802d009a00e424f801f1c35013603d8a5d09f60ef44bb85a9093e264201cc76112ee16b2011c3e90046013c257803906ba01cc029403980462a941f48023009e0a1c047807b0d2a12bc02681871b3a02cc01c8d8906ba0e240388112809b008c257804f0a7e0a1c1f482370082002c20e851b0412069403881d11a6601346d380f31bf600ac02880f50f0a0182029c4af046e0a1c1ae81f100a50186241889c80a73a841408d371b11013e027808f00f61a546cf8023047e168a027c08f009e06444508771093e029a027c00b00f61a543338daf115901361f48256808300b401e808f00f61a5431c8d9f0cce002c0118041032236bc3a9801f803e2642016c023095e146c1f6828f00e600b4514814102ce06fc040402d811e01ec08386948047078403d86950cce002c0c68daf1021007e12d8224803705ac2b783e7051a136c29583770036007c01183c9017e17640c281f700c1008e00d83770ade136c0b583e707de075c08d82a1014212346398b6100fe014c2e285c30b1638540268bd10112019c01680231912093c5d7404d96c21c3c02681f9175e32240278cb680370ddc1f384ad003601bc2e3806d04ca073204cc5010d49020e068802b13620f8c04189ef05ce026406383c50ad62c9204cc2870a7e12bc0f98785090611c425e82231a41020e4d88287046e14fc04184af03e627dc4fc809900f5020e28c801312a2034411b853f0662020c4cd83c713ee002c067848d1a4503464d8803d12a2034470889f700f61a543278ad90025034601e8df5136227bc43789f90446140424b40c793de37d44fb807b0d2a1a4c33c8d3901c227e205ac1cf053102b609180128153061c1a340999afa004a048c4af07ca014a024c449089e0122046c7b901721faa042c03f010901762d18a25030e0172043c03d0109003e00781808107003c2664081801e246a03ec00f04bd01be0078b2e80c3003c4364053801e2caa028c00f1485013600781fa8093003c27b403d801e0f2c734803d07d20e5c27a84ed09ce3a5c4198ee506ad00f600783cb07d212bc1cb84f509da139c4198354805326042d6401f801e0f9c0b5856f051612bc65d80730c260a942cf819d0bf9005628b852c8027007c00a80290f8e005400f80490052004c146856d009a01f474f803d00a2251a01ec28d0ada01f4054803c80a32724024802b12f20b4c4d0404d809a10e400f80490052121c584404d803e00a458484631d3e01344ea89cd10be227c42680c2809b007c23d89d08027040c0098058805300a446f40498052007c1a688de806f04fc13b82048053217c00f8029006e327423180c30b92275201bc01f133609a4014802b006e003c00f8cf11392277429b841d002a26845a083b319da0f34292897901020adc3fd8cbb1b2500de00f899b13922774231816100c225e44d083ab05ae18f4288816e806b1ffc0614029803e266c4e6801f005219cc0154029802a00a43fd8aa5128e00d425089d4806b005401487fb154a27244a3836f13ba140409b89a0805300a44ee81d70542005415880c3031615fc034889e8053266c00f40258316088428088250b09007e01489d4801300dc0044015802a276c4cd802480330b5c01540158e9200544bc81f510bd0056012801900f61a5400a80bf030e007c41a84a50f91007e0828d9c802b007c00c841d004a0f1c00a82ae803f227c00c807b0d2a217c6cf80d10b45006642f8025139a00641248019004a03fc05f4019803202fc0c3807b0d2a29746cf8241099e13ec3fd8149128d0066012851b0b020b0c0a540158536006400a80e5047a04a400f4025806a00944e44045801602b46478c70804b227c01288df0e9205644ee815b134100d602287fb004a237c4e4874902b200d44ed89a1009200ac1d983f50cca183c41182a880931c1c3a4885f1392009446f89dd0a6e0bdc05a8673139901164e4803513b6145c4ee8237008a) (q (ReplayFast.packedGroup 6 0x13f40c98e6f012d031600980710016019c29b84fd02620a2419880c504fe064c7118d7b0482070c26a822f05b5031604b80670662002c20584fd0512031445d822f0ca617ec19681c31ae500b62a780d90059009611b8289002614ec0148025018504ce06c80ba82630364013412580d20366009836b0a02019c29c8aa5005201c419885b10c2a22ec0534091929e0152042c04d01e2021c0fe836a80ef1e3c0264001812212b406c828b024a1e1c09882010386024400980010036041401c80eb00ce103429d84ad097a033c03b8499010a17ec3bb4131812212b4092801300360004082821100e201de1458067067a033c198807717e10496048836b030e00040828013048e033c03380eb0bea17ec170807081b303ac245812101220004256801b020a033c25e8b8706ea004c5fd806701920cfc693833100e1024609284850eda036404880cf097a2e1a06cc76d01d6002c08280d90261049600580e1018603ac082812506d504c620480270bc60daa00fc105093a007c097c06f009a09d40534105820a100402d8002825313f40a94123801606441b54121821e030a08fc0fb128500ae172802a82370c0c015411786e600aa08ac36d0055044e188802a821f11bc015410d88ea00aa083c30f0055040e18b802a82030c6c01540ff85ce00aa07dc3b300550316288813c81570f1c062407b84360f0a039c617005501b613285d6808b0f7432b86150c021aec43b40378a0203d2008cd5f0021002601e802b051e019c24f85390012228c05083b314b6004a004c07307d60a3c0048045012e0a4c5b3815b0b22087c0a886b7157200da004c49f0012061c3c7405d9b3e2ae402e40318816127c29c80ab00c201ec0368089011e144424b863f04621e3c32c84b7016600c46a58189052e058c1c2838306e20ba2005c00b13ed03de0058c9881eb002c0e240f180160b3a076c00b0261000e005800281d7002c4ff40e9801638ba072c00b07c1038e005895a81c3002c18340d98016067a06bc00b18a1035600582de81a3002c70f40cf80163832063c00b1e2502fe0058f0a816f002c46940b180163562055c00b0dd5029e00589c08143002c44d409780162162047c00b1115022600588e6810f002c47b4085801624da041c00b0fc10206005883c80ff002c4a0407b8016231a038c00b12bd01be005875680db002c413406b80162082033c00b1409019600587b080c7002c4f54061801623ea02ac00b1415014e005896280a3002c45b404f80162712026c00b1165011600588848087002c396404180161fd201fc00b132d00e6005802f0002234a017c00b127500b600581d31e0a27da014c00b031d009e0058816804712ac4324007800e043200fc3e500dd002e00f803f0026007c013800b04e2061c014851b010e01ec34a8d9f14ba13ec0ea82cc8017008c0f5807b0d2a367c013801f0016146c34880cf1502061c0164023816a008a016c04511da08d2011c023003e08dc1428807053a131c40780ab04c61394017812e804f009c014c0231462084c14e80c304ca0964067820b021e038c06f8830804f00a406780268053008c03d8695114213ec014801f0b5a3a343aa808f1b3e225c2d18187007e008c01c801e804f030c00f802300f61a54013808f001624cc4508d9f005a1ca42d187f9030e1c8c3aa803f0073065c355826501ae108a016c4fb0e7216b2013c0411142009c03d86951b3e007c27d80390026228403d86950c9e007c27d80290cfa010c25580b6804f046c01680230542007c00580130082009c0c382c48083008c016801f00d228c414e8aa514d607bc0214027811e01ec34a8d9f0286168c45a8027112d00e65528043030e07542d64027877601ec34a864f0c722a6c25c84191295008e18c802700f61a546cf851b003e0dac02088f1016a128444488c500462a9401c88ce8083009c03d86951b3e007c05a8041154a0116021818703a9010600f8027016a146c1b5807b0d3e183c34a8ab91b3e00e40268041109e008c4cc4041803e009c05a8052807300b401380b50a360dac1c68039008a396473f88a280732ff43ac40278a3600b4061803900820dac2ee802702ea260472d804f06a201a40b48722809f01ec34f860f001621fc09086db09262042013c041004e1952020c00b149600e603d86951b3e030c27d8eef00a216b2016c01f008212ac6988063009e00b401c80c30a3601ec34a85e106d6015420080ec80ab3bbc40c818b03d9013e0168041009e007a028c4cf0a7220544f28d64805b010401c801f154a00b4067851b13321d6472d836a8083007c02181870072146c4b0836b126a025a01cc00b0a6e142402080390caa2a3a01cc041003e00e4027c51b09560f940278f071a6235d46f38d6706560f4412a404f87ca007c255800b0a3600ac01f878509160192026c04f011d010601c800b022e1a546cf801f095a01440008043030e013429f837500aa0104525405580163a34525404d803e0144000804c80a300e405a808f04de01440228e590d662262022c00b022e1a5455c8d9f12aa08c43a980450e55014600f808f0072002c08b869f0c1e1a5455c8d9f009e014400f805387fe00b444b40518046213c467404f8e52008c39e40418a3608d413e836a807300e402080b5003e013602181870016045c34a8d9f0a12) (ReplayFast.packedGroup 6 0xa34159820f0571007e000801f051a36641d5801b0ada09ac02d8867110601ec42b85d50ab9007e00f834d0001007e00f802510de383c00040258036211c000885700b6219c43a800101fe144c1be8d990756272c322862d0e4a18e4327865f015a0e4a00fc001069a0004135801f003636641d58857108e0df400c8ae710f5007e000846302222c2c43a401b882a0002008c1451005003666c8ceb01de3382005c2f1059500260008a930a2900161d089b68007030c0c888a6800300241b58001000a0034001806700162a94055400b86d614040058012801b0034002800300ae0022006c0050012000c006841709e202d41b583cb0736004c059812e801b003407280111a52018c07d80a68023004400286710011004600680e500120dac0028003030e0654278802519ce03f42c68a41045e09042fc805506d6140429b80c4801b00040048055016a0032004c013017e0022005c0a700e20e0401f400986d60024053853b013219340338ad900e100260018005095600f41f4800101aa0e641168072800b0154009801f070214440008009004e00b405b801b0a6e001400584fd0a861a9473784211a9e06642fc8643052a03b403580f7048e0ea404f8010803f0024013802d016e006c02a800b005201040508097026a1e3a008c04709fa150c2fc81931d0e04a41208033057e08cc0088dec80130dac01580b70026007c004402b851e02d41b5800307d602dc00d8055001613f401a804c8053013c14980a0801b00e40534009816a035c00584fd001201bc01480511cde0282004c00b09fa000446c8043001a023a002c00b0002000c025802706d600140178037006200f402e865d0d6e002446c80610112191c01580ff0b3a15941f983f501de046c0bb89710ba50026013802d000a00dc01884af0006002c27e8008806300bc1b580e100fa00dc005800306d6009c27e8045005a0004002828f07d6019c01880e1005e00d40324045801601fc2528001005e009c002828f06d6000c1f5800b09fa236401a804e806f000c2958026805f009c016804c8053150c30085a91af604742744027800a011400f805500de004c0ae80a6803f011400080f0803700040434005817600060098005020a00041b5801b025e0494000c027005e00a429d8005020a000428c80af003e038c01b8080803f00040028519015e14ec082836b0a0203d400f8004805f000c2958004805312a429d8005000214640578105006e0daa002c0010a3202bc0618005005212b406b849d06d614042a185f9009a1fe40134029800a1274017836a800b0014014836b01c200be0178076807f3544033402f8246030a014c00115ea39ac0008af5049e00140008af5082610bc13280e500020b2c2cc844b00ce125403882ad0691001600183e9007a1e141cc8265059500060298005007e000401284ad01d6033c014890f0006019c206803d005e031c171820708c6110c02f866e805300fc00180050002009406784bd007a03ac10380290025017e75d836a80a712f4002803f00020094001803d01d6033c009802f00ce000c103802900ea0cbc0484029805e014a012c4ad01d6122c0908619004a00a201fc03f000a000c06784bd01060baa01fc0cf097a00fc075820700be000c01e80e300d2000c01e801700f1017e02f808381d636c4001803f007a038c10380698026014e033833f1a4a2e0404a833100a5017e001803f007a03ac033840d00be0104041812d0025017e075800300ce103401f803d01c6081c03484990cf619fc31785e5088a0214054836b00be079a054c00300ce03ac01f803d01c6077c57086b4810b019c001803d01c6126433f85e5178207a45e381ad017901a65e981dd191500fe00280eb0916048401f84bd019e32340348a61086501a607581210916030c69080ff012e062c020403f891600146d882f1004a00fc1ac8002807f03ac090848b0053039468b80ff014d00962c08002800b1db41b5800b0186172403340038186000c012803f09fe00a402a85370a8617e4034801b00c60014053406986d600fc012806f12aa0494026400386d600fc27f802900aa14dc2a185f9004a009c0c587f9048e0134001810500d100961b58085004a00a4074863f008902160148025007e01bc1b580670a72009c02f8da4806b0a4c29b8543040617e43008118804b01541b580870a6e00fc27f8029004a0134078803500e21a942d8878f0c06061c06c812a806b01340fe8035004d011605a804c80730134043808501a2056a014c03900ce128c24e803f014e009c014806300de011402680b10212021c1b58003142e02a4066410980ce128c0928026808b00a401c8063014e00fc099836a8073019c25180a7004e00a401c806f016a01340098087007e0df4084804500a904ce0748a02825700fc0538c0507222f0c00583670556019c09580ea8217339c66a81131749041e0d4817b0ef5040e1348103174e09a4674811319ad040e13481031742041c5ce410384d2040c0858cd0826303bc0898b9e824b099474f829d1462075c098845681b3004c1a1852b00ce00a401f84ff03d61a9403883310c9a068a055c0b500de021c02a85010a72013440e80ab018b00bc2a1407d82461e3a012c0d90d72021c098802506d500b6092807d005a031402a407d8a7e01f40994135894e))) (q (q (ReplayFast.packedGroup 5 0xd2449f80fb12990126022870f19da01340258048809b16641ab404b84c2339a024cced199a00846734045808a339a023ccc519520a8c6324045808a00840808b9c808b334c0898ba2802b0d9c0a2897e80030054000400380061e32021c0030f99010618a8000807f34ec000403d8b36000201cc3d5000100de1e98000806b145c0004033800623ba018c47f000100be001822c805b1204000402b8a620002014c52f0001009e00187c4804b000c3e140238006239200fc2690001004e009873c80370f34000401381860004009899b12fd004e009800104d225bc07d8ced1332000c000826901f6233c0ac85170a22047c0ad8a150cbe196c44b82910c5a34e429f82371bfa38c42b2825d01ce040c024831e802700043398c9d108e261c23180308007000413580c30002009c009834d0006007c6cc83ab00363a7c0148025022e0454015802d048e289412181870316225c45581c10992008c3df80ff05e20a2c065813116f100b6000834d000636641d5801b0bde17dc69c86430c06285c4c6891f1332225c289859d07460e9c14b80a3058d00ae0008027003636641d5802b0bee180c4b78721072500960008b09004e36641d5802505fd00ae0008027003e3a7c5128898804b00041a68003004a006c6cc80c901e6002a014c0011d3e006c02d8d99075625fc01481c6804f000c01280350e9e000401a802f00260d3401380011d3e0a2c00d834d004a007c2808d99075600ac016873d1cc214441be80ff0a6e08c401983a3067619140c384070bbd00d600f80b90002006c009802f095a0a2c1a680270006009400f802b005a263448f8e9f00660cec0c380cb08ca061c11587ce806700046cc83ab0bea17bc2f88d390c860bbc2ce81a1052201b2017c02f00020d3400d8003004a007c6cc83ab1d3e00cc05c802b005a1d3c19d851106fa03fc5ae85ee8067006c012801f1cc226043c7402f803e006c0c5808d004a1c8a013c003004a007c00d810f1ca62632009c003057a009a001c001004a007c00d8e2b11262c2c23180c30006016c4bf874b13c2006406e4003800200bc5858463112638ac00980c3003e000c4d8801901a5000e000801f1406033474f80028027000400d802f01862c2c23188930872007c6cc83ab12de26644c385370322172405282471b3a17bc32286b7002619342b281e505821f5a017c0011616118c4498e2b0036009400f80c3005e261c018c5c9132100be000802b003e36641d580b906fa1d3400c8ae70ea500b6012801f0036266405c87588057006c00f8743017225ba014c5f70c060e4c1be89a8804b059c012402796120002012c0010ada) (ReplayFast.packedGroup 4 0x1c3c00180f901e6039c0068005001607fa006cbe1182a321c62e809d028e0d8c163400b8426085412c4001800600e4179800300720b2c00180e700721c3c07c800b000200fc10982f3041a39e404d8059002e339c0118de9004e051401240018016003400180390e1e039c21180110fee121c000400d8006006c00580390e1e039c21180110396086464b82f30522121c10e802119e200340608537087a00cc47985848023000c00d8039086a35fc10784ab042a0042005c0030072002c02c80030072042a005c0030072005c01d800a8047078c0778046804327b43db8ce68023339c008809b0fbd005601c8002801f00dc00140059bee08a2001c021000a00d40158463005e000c6584005807a003c0028ce6801f08440074005804200d40158323006233b400a8c9700462db466e80051869008e01a80290aa2010467680df01b60e7c011897f17d60e3c66a400f806a00ac010802d0052154c2a2854f002a087410b87dd001d00f66738035005600840168031002a325c09382f5003a32145d2809302e50086020802080470fc46364015841a084c01a80290aa6153c0158041007a041a008c1450022005401180c3044232a201ec02d0041000e678802d0336000c0c68c84806300c401e4021808a33b40248ce704c200843878ccd0b32)) (q (ReplayFast.packedGroup 2 0x16001803900020024001801b0026001c002874d017221ba002c0030036004c00280190006039c000800b018604340ed844d192e32c41278156800f0004001801b002603e4079800917be010c00c8be6800b0004004800301ce001c002800b841a083c01f4007806a000c00e8006800b1c3c0458ce70186) (ReplayFast.packedGroup 1 0xf800f000600e408580010356000400280150006039c07980f90e1e00d411d8e950271))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22968 : (runProg 6 (evenMask 217) (s22968,get4 s22968 0) p22968).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 54] [57] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h47 h56 h64 h76 h84 h87 h90 h91 h98 h104 h107 h109 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u27 := (R u91 Z1341 91)
  have u111 := (R (R (R (R (R Z2453 u79 79) u103 103) u107 107) u109 109) u127 127)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s22968 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5294 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1124,(R (R (R Z5867 u56 56) u120 120) u127 127),Z1124,Z1124⟩,⟨(R (R Z2504 u104 104) u111 111),Z7191,(R (R Z2504 u104 104) u111 111),(R (R Z2504 u104 104) u111 111)⟩,Z3596⟩,⟨⟨(R u7 Z308 7),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1498,Z6176,Z1498,Z1498⟩,⟨Z2706,Z7518,Z2706,Z2706⟩,Z3823⟩,⟨⟨(R u76 Z594 76),Z5661,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1823,Z6446,Z1823,Z1823⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z7798 u98 98) u104 104),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4587 u127 127)⟩,⟨⟨(R u65 Z847 65),Z5772,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u57 Z2095 57),(R (R Z6705 u47 47) u111 111),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3326,(R (R Z5139 u84 84) u107 107)⟩⟩,⟨⟨⟨Z35,(R Z5338 u90 90),Z35,Z35⟩,⟨Z1193,Z5972,Z1193,Z1193⟩,⟨Z2572,Z7241,Z2572,Z2572⟩,Z3647⟩,⟨⟨(R u1 Z398 1),(R (R Z5565 u109 109) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1606,Z6236,Z1606,Z1606⟩,⟨(R u62 Z2780 62),(R (R (R Z7649 u28 28) u47 47) u111 111),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3866⟩,⟨⟨Z663,(R (R Z5695 u56 56) u120 120),Z663,Z663⟩,⟨Z1852,Z6506,Z1852,Z1852⟩,⟨(R (R Z3094 u28 28) u64 64),Z7832,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,Z4927⟩,⟨⟨Z917,(R (R (R (R Z5793 u56 56) u107 107) u109 109) u120 120),Z917,Z917⟩,⟨Z2198,(R (R Z6843 u28 28) u104 104),Z2198,Z2198⟩,Z3388,(R Z5181 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5374 u90 90) u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6004,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2632,(R (R Z7262 u47 47) u111 111),Z2632,Z2632⟩,Z3715⟩,⟨⟨(R u76 Z477 76),(R Z5599 u107 107),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u1 Z1672 1),Z6328,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2936 57),(R (R Z7727 u47 47) u111 111),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z4087 u107 107)⟩,⟨⟨Z703,(R Z5723 u107 107),Z703,Z703⟩,⟨(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R (R (R Z6560 u28 28) u47 47) u111 111),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117)⟩,(R u62 Z3181 62),(R Z5022 u107 107)⟩,⟨⟨(R Z994 u28 28),(R (R (R Z5814 u56 56) u107 107) u120 120),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R Z2266 u12 12),Z6958,(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3469,Z5233⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5395 u90 90) u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u91 Z1392 91),Z6060,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2665,(R (R Z7441 u47 47) u111 111),Z2665,Z2665⟩,Z3762⟩,⟨⟨(R u76 Z578 76),(R Z5630 u109 109),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1738,Z6397,Z1738,Z1738⟩,⟨(R u121 Z2953 121),(R Z7753 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4387 u107 107)⟩,⟨⟨(R Z781 u12 12),(R (R (R Z5751 u56 56) u120 120) u127 127),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u7 Z1984 7),(R Z6624 u98 98),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z3210 126),(R (R Z5069 u84 84) u117 117)⟩,⟨⟨Z1089,(R (R Z5840 u56 56) u120 120),Z1089,Z1089⟩,⟨(R Z2320 u46 46),(R Z7085 u28 28),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3528,Z5266⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5300 u56 56) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1128,(R (R Z5871 u117 117) u127 127),Z1128,Z1128⟩,⟨(R u57 Z2509 57),Z7195,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3615⟩,⟨⟨(R u7 Z336 7),(R (R Z5518 u56 56) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u126 Z1536 126),Z6190,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2716 u84 84),(R Z7544 u98 98),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3833⟩,⟨⟨Z609,(R (R Z5669 u56 56) u120 120),Z609,Z609⟩,⟨Z1827,Z6468,Z1827,Z1827⟩,⟨(R u57 Z3019 57),(R (R Z7808 u98 98) u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R (R Z4639 u56 56) u109 109) u120 120)⟩,⟨⟨Z873,Z5777,Z873,Z873⟩,⟨(R u121 Z2119 121),Z6789,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3351,(R (R (R Z5154 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5353 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1207 u23 23) u56 56),Z5980,(R (R Z1207 u23 23) u56 56),(R (R Z1207 u23 23) u56 56)⟩,⟨Z2582,Z7247,Z2582,Z2582⟩,Z3663⟩,⟨⟨(R u65 Z422 65),Z5575,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6260,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2792 62),(R (R Z7689 u28 28) u98 98),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3875⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5704 u117 117) u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1866 u98 98) u104 104),(R Z6516 u104 104),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z3117,(R (R (R Z7843 u47 47) u104 104) u111 111),Z3117,Z3117⟩,(R (R Z4976 u56 56) u120 120)⟩,⟨⟨(R u91 Z958 91),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z2215 u47 47),(R Z6856 u98 98),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3425,(R (R Z5188 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5380 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u91 Z1369 91),Z6014,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2643,(R Z7286 u104 104),Z2643,Z2643⟩,Z3722⟩,⟨⟨(R Z491 u90 90),(R Z5607 u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u65 Z1703 65),Z6350,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2941 57),(R Z7737 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4123 u84 84)⟩,⟨⟨(R u7 Z713 7),(R Z5730 u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1928,Z6574,Z1928,Z1928⟩,(R u126 Z3198 126),(R (R (R Z5033 u56 56) u109 109) u120 120)⟩,⟨⟨(R Z1046 u23 23),(R (R (R Z5820 u56 56) u109 109) u120 120),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2282,(R (R Z6993 u28 28) u98 98),Z2282,Z2282⟩,Z3473,(R (R Z5244 u56 56) u120 120)⟩⟩,⟨⟨⟨Z269,(R Z5401 u90 90),Z269,Z269⟩,⟨(R u91 (R u76 Z1430 76) 91),Z6098,(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨Z2670,(R (R Z7448 u28 28) u104 104),Z2670,Z2670⟩,Z3778⟩,⟨⟨(R u76 Z582 76),(R Z5639 u117 117),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1787,Z6406,Z1787,Z1787⟩,⟨(R u121 Z2957 121),(R (R Z7761 u28 28) u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4459 u56 56) u120 120)⟩,⟨⟨(R u76 Z797 76),(R Z5755 u107 107),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u7 Z1996 7),Z6646,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z3234 u47 47) u64 64),(R (R Z5081 u84 84) u90 90)⟩,⟨⟨(R Z1100 u30 30),(R (R Z5849 u117 117) u127 127),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u126 Z2391 126),(R (R Z7132 u28 28) u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3546,(R Z5273 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 (R u71 Z1165 71) 87),(R (R Z5942 u47 47) u111 111),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R u57 Z2522 57),Z7200,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3620⟩,⟨⟨(R u7 Z340 7),(R (R Z5539 u56 56) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1553,(R Z6202 u98 98),Z1553,Z1553⟩,⟨Z2722,Z7584,Z2722,Z2722⟩,Z3854⟩,⟨⟨Z631,(R (R (R Z5677 u56 56) u107 107) u120 120),Z631,Z631⟩,⟨Z1831,Z6486,Z1831,Z1831⟩,⟨(R u57 Z3030 57),(R Z7813 u98 98),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4699 u56 56) u120 120)⟩,⟨⟨Z879,(R (R (R Z5783 u56 56) u117 117) u120 120),Z879,Z879⟩,⟨(R Z2157 u46 46),Z6814,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3372,(R (R (R Z5161 u84 84) u107 107) u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5362 u90 90) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u57 Z1242 57),Z5988,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2608,(R (R Z7252 u28 28) u104 104),Z2608,Z2608⟩,Z3690⟩,⟨⟨Z436,(R (R Z5583 u117 117) u127 127),Z436,Z436⟩,⟨Z1654,(R (R Z6284 u47 47) u111 111),Z1654,Z1654⟩,⟨Z2825,(R (R (R Z7694 u28 28) u47 47) u111 111),Z2825,Z2825⟩,Z3879⟩,⟨⟨Z687,Z5712,Z687,Z687⟩,⟨Z1879,Z6530,Z1879,Z1879⟩,Z3121,(R Z4993 u107 107)⟩,⟨⟨Z976,(R (R (R Z5804 u56 56) u107 107) u120 120),Z976,Z976⟩,⟨Z2245,(R Z6864 u104 104),Z2245,Z2245⟩,Z3441,(R (R Z5192 u84 84) u127 127)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5384 u90 90) u107 107),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u91 Z1375 91),Z6028,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2649,Z7298,Z2649,Z2649⟩,Z3737⟩,⟨⟨(R (R Z517 u12 12) u27 27),Z5615,(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨Z1720,Z6359,Z1720,Z1720⟩,⟨(R u57 Z2945 57),(R (R (R Z7743 u28 28) u98 98) u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4267 u90 90)⟩,⟨⟨Z758,(R (R Z5740 u56 56) u120 120),Z758,Z758⟩,⟨Z1940,Z6588,Z1940,Z1940⟩,(R u126 Z3202 126),(R Z5050 u127 127)⟩,⟨⟨Z1054,(R (R (R Z5829 u56 56) u109 109) u120 120),Z1054,Z1054⟩,⟨(R u76 Z2286 76),(R Z7014 u98 98),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3503,(R Z5254 u117 117)⟩⟩,⟨⟨⟨Z292,(R Z5406 u90 90),Z292,Z292⟩,⟨Z1461,Z6116,Z1461,Z1461⟩,⟨Z2680,(R (R Z7458 u47 47) u111 111),Z2680,Z2680⟩,Z3787⟩,⟨⟨(R u76 Z586 76),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z6418 u98 98),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u121 Z2961 121),(R (R (R Z7766 u28 28) u47 47) u111 111),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4503 u56 56) u120 120)⟩,⟨⟨Z811,(R Z5759 u107 107),Z811,Z811⟩,⟨Z2045,(R Z6676 u104 104),Z2045,Z2045⟩,(R (R Z3315 u120 120) u127 127),(R (R Z5111 u84 84) u117 117)⟩,⟨⟨Z1105,(R (R (R Z5857 u56 56) u117 117) u120 120),Z1105,Z1105⟩,⟨Z2472,Z7162,Z2472,Z2472⟩,Z3564,(R (R Z5281 u107 107) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 (R u71 Z1172 71) 87),Z5962,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R u121 Z2547 121),(R Z7233 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3637⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5556 u56 56) u107 107) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1574 u23 23) u27 27),Z6212,(R (R Z1574 u23 23) u27 27),(R (R Z1574 u23 23) u27 27)⟩,⟨Z2741,(R Z7595 u28 28),Z2741,Z2741⟩,Z3861⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),(R (R Z5690 u56 56) u120 120),(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨Z1835,Z6498,Z1835,Z1835⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z7826 u104 104),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩,(R Z4904 u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5787 u56 56) u120 120) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2185,(R Z6834 u104 104),Z2185,Z2185⟩,Z3382,(R (R Z5174 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5369 u90 90) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5996,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2613,(R Z7257 u98 98),Z2613,Z2613⟩,Z3708⟩,⟨⟨Z459,(R Z5589 u107 107),Z459,Z459⟩,⟨Z1658,Z6304,Z1658,Z1658⟩,⟨Z2842,(R Z7711 u98 98),Z2842,Z2842⟩,Z3883⟩,⟨⟨Z699,(R Z5718 u107 107),Z699,Z699⟩,⟨Z1897,(R Z6542 u28 28),Z1897,Z1897⟩,(R u62 (R u57 Z3129 57) 62),(R (R Z5009 u56 56) u120 120)⟩,⟨⟨Z983,(R (R Z5810 u107 107) u127 127),Z983,Z983⟩,⟨Z2253,(R Z6876 u104 104),Z2253,Z2253⟩,Z3452,(R (R (R Z5205 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R (R Z5388 u90 90) u107 107),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R u91 Z1388 91),Z6050,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2658,Z7382,Z2658,Z2658⟩,Z3756⟩,⟨⟨(R u76 Z573 76),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1729,Z6368,Z1729,Z1729⟩,⟨(R u121 Z2949 121),(R (R Z7747 u28 28) u98 98),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4291 u90 90)⟩,⟨⟨Z774,(R (R (R Z5747 u56 56) u117 117) u120 120),Z774,Z774⟩,⟨(R (R Z1973 u98 98) u104 104),(R (R Z6610 u98 98) u104 104),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,(R u126 Z3206 126),(R (R (R Z5055 u56 56) u120 120) u127 127)⟩,⟨⟨Z1077,(R (R (R Z5834 u109 109) u117 117) u127 127),Z1077,Z1077⟩,⟨Z2313,(R Z7043 u28 28),Z2313,Z2313⟩,Z3515,Z5261⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z5411 u90 90) u127 127),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R Z1472 u30 30),(R Z6132 u28 28),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2691 u56 56),(R Z7491 u28 28),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3803⟩,⟨⟨(R u76 Z590 76),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1819,(R Z6430 u104 104),Z1819,Z1819⟩,⟨Z2965,Z7781,Z2965,Z2965⟩,Z4531⟩,⟨⟨(R u1 Z830 1),(R (R (R Z5765 u56 56) u109 109) u120 120),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z2055 u56 56),(R Z6688 u104 104),(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3320,(R (R (R Z5124 u56 56) u84 84) u120 120)⟩,⟨⟨Z1118,(R (R (R Z5861 u56 56) u120 120) u127 127),Z1118,Z1118⟩,⟨(R (R Z2480 u46 46) u64 64),Z7169,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3570,(R (R Z5288 u109 109) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5295 u56 56) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1125,(R Z5868 u127 127),Z1125,Z1125⟩,⟨(R (R Z2505 u104 104) u111 111),(R Z7192 u28 28),(R (R Z2505 u104 104) u111 111),(R (R Z2505 u104 104) u111 111)⟩,Z3611⟩,⟨⟨(R u7 Z315 7),(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1499,Z6180,Z1499,Z1499⟩,⟨(R Z2713 u120 120),(R (R Z7523 u28 28) u98 98),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3824⟩,⟨⟨(R u76 Z595 76),(R Z5663 u107 107),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1824,Z6450,Z1824,Z1824⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7799 u98 98),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4591 u107 107) u109 109)⟩,⟨⟨(R u65 Z849 65),(R Z5773 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u57 Z2097 57),(R (R Z6708 u47 47) u111 111),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3331,(R (R (R Z5145 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5348 u90 90) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1203 u23 23),Z5974,(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨Z2576,(R Z7243 u104 104),Z2576,Z2576⟩,Z3649⟩,⟨⟨(R u1 Z402 1),(R (R Z5569 u56 56) u120 120),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1614,Z6244,Z1614,Z1614⟩,⟨(R u62 Z2781 62),(R Z7666 u98 98),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3868⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5696,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1854,Z6508,Z1854,Z1854⟩,⟨(R (R Z3097 u28 28) u64 64),Z7838,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,(R (R Z4934 u56 56) u120 120)⟩,⟨⟨(R (R Z938 u23 23) u27 27),(R (R Z5794 u107 107) u109 109),(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,⟨(R Z2210 u47 47),(R Z6844 u28 28),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3390,(R (R (R Z5184 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z5375 u90 90),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6008,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2634,Z7263,Z2634,Z2634⟩,Z3716⟩,⟨⟨(R u76 Z479 76),(R Z5604 u117 117),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u65 Z1698 65),(R Z6332 u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2938 57),Z7729,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4091 u109 109)⟩,⟨⟨Z704,(R (R Z5724 u107 107) u127 127),Z704,Z704⟩,⟨Z1924,(R Z6562 u28 28),Z1924,Z1924⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R (R Z5026 u56 56) u107 107) u120 120)⟩,⟨⟨Z1023,(R (R (R (R Z5815 u56 56) u107 107) u120 120) u127 127),Z1023,Z1023⟩,⟨Z2279,(R Z6972 u28 28),Z2279,Z2279⟩,Z3470,Z5236⟩⟩,⟨⟨⟨Z247,(R (R (R Z5396 u90 90) u109 109) u127 127),Z247,Z247⟩,⟨(R u91 Z1393 91),Z6074,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2666,Z7443,Z2666,Z2666⟩,Z3763⟩,⟨⟨(R u76 Z579 76),(R (R Z5631 u109 109) u127 127),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1765,Z6398,Z1765,Z1765⟩,⟨(R u121 Z2954 121),(R (R Z7754 u28 28) u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4391 u109 109)⟩,⟨⟨(R Z783 u12 12),(R Z5752 u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u7 Z1987 7),(R Z6626 u98 98),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3229,(R (R (R Z5070 u56 56) u84 84) u120 120)⟩,⟨⟨Z1092,Z5841,Z1092,Z1092⟩,⟨(R u126 Z2386 126),(R (R Z7115 u47 47) u111 111),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3531,(R Z5268 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5301,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R (R (R Z5872 u56 56) u120 120) u127 127),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R u57 Z2512 57),(R Z7197 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3616⟩,⟨⟨(R u7 Z337 7),Z5519,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u126 Z1541 126),Z6192,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z7565 u47 47) u111 111),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3835⟩,⟨⟨Z615,Z5670,Z615,Z615⟩,⟨Z1828,Z6472,Z1828,Z1828⟩,⟨(R u57 Z3020 57),(R (R Z7810 u98 98) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4647 u109 109) u127 127)⟩,⟨⟨Z875,(R Z5778 u127 127),Z875,Z875⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z6796 u28 28),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,Z3353,(R Z5155 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5355 u90 90) u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z1210 87),Z5982,(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z2584,(R Z7248 u28 28),Z2584,Z2584⟩,Z3668⟩,⟨⟨(R u65 Z424 65),(R (R Z5578 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1638,(R Z6264 u98 98),Z1638,Z1638⟩,⟨(R u126 Z2815 126),(R Z7690 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3876⟩,⟨⟨Z679,(R (R Z5705 u56 56) u120 120),Z679,Z679⟩,⟨(R (R Z1867 u98 98) u104 104),(R (R Z6524 u47 47) u111 111),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z3118,(R Z7844 u104 104),Z3118,Z3118⟩,(R (R Z4988 u56 56) u120 120)⟩,⟨⟨(R u91 (R u87 Z961 87) 91),(R Z5800 u107 107),(R u91 (R u87 Z961 87) 91),(R u91 (R u87 Z961 87) 91)⟩,⟨Z2242,(R (R Z6858 u98 98) u104 104),Z2242,Z2242⟩,Z3427,(R (R (R Z5189 u84 84) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5381 u90 90) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 Z1370 91),(R (R Z6020 u47 47) u111 111),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2645,(R (R Z7287 u47 47) u111 111),Z2645,Z2645⟩,Z3732⟩,⟨⟨Z493,(R Z5608 u107 107),Z493,Z493⟩,⟨(R u65 Z1704 65),Z6352,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2942 57),(R (R (R Z7738 u28 28) u47 47) u111 111),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R (R Z4177 u56 56) u84 84) u120 120)⟩,⟨⟨(R u7 Z716 7),(R Z5734 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1931,Z6576,Z1931,Z1931⟩,(R u126 Z3199 126),(R (R Z5039 u56 56) u120 120)⟩,⟨⟨(R Z1047 u23 23),(R (R Z5824 u109 109) u117 117),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R u76 Z2283 76),(R Z6995 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3475,Z5245⟩⟩,⟨⟨⟨Z270,(R (R Z5402 u90 90) u127 127),Z270,Z270⟩,⟨(R u76 Z1439 76),Z6104,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2674,(R Z7449 u28 28),Z2674,Z2674⟩,Z3780⟩,⟨⟨(R u76 Z583 76),(R (R Z5640 u56 56) u120 120),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1788,Z6408,Z1788,Z1788⟩,⟨(R u121 Z2958 121),(R (R Z7762 u28 28) u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4461⟩,⟨⟨Z800,(R Z5756 u107 107),Z800,Z800⟩,⟨Z2032,Z6650,Z2032,Z2032⟩,(R u126 Z3302 126),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120)⟩,⟨⟨(R Z1101 u30 30),(R (R Z5850 u56 56) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u126 Z2393 126),(R (R (R Z7134 u28 28) u47 47) u111 111),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3548,(R (R Z5274 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5308 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 (R u71 Z1167 71) 87),Z5954,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R u121 Z2535 121),Z7201,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3632⟩,⟨⟨(R u7 Z341 7),(R Z5542 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1557,(R Z6204 u98 98),Z1557,Z1557⟩,⟨Z2723,(R Z7590 u28 28),Z2723,Z2723⟩,Z3858⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),(R Z5678 u107 107),(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨Z1832,Z6488,Z1832,Z1832⟩,⟨(R u57 Z3032 57),Z7822,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R (R Z4711 u56 56) u117 117) u120 120)⟩,⟨⟨Z882,(R Z5784 u117 117),Z882,Z882⟩,⟨(R Z2159 u46 46),(R Z6829 u28 28),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3373,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5363 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u57 Z1244 57),(R Z5990 u28 28),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2610 u98 98),(R Z7253 u28 28),(R Z2610 u98 98),(R Z2610 u98 98)⟩,Z3691⟩,⟨⟨Z440,(R (R Z5584 u56 56) u120 120),Z440,Z440⟩,⟨Z1655,Z6292,Z1655,Z1655⟩,⟨Z2836,(R Z7705 u98 98),Z2836,Z2836⟩,Z3880⟩,⟨⟨Z689,(R Z5713 u117 117),Z689,Z689⟩,⟨Z1888,Z6532,Z1888,Z1888⟩,Z3123,(R Z4994 u109 109)⟩,⟨⟨Z977,(R Z5805 u107 107),Z977,Z977⟩,⟨Z2247,Z6865,Z2247,Z2247⟩,Z3443,(R Z5197 u90 90)⟩⟩,⟨⟨⟨Z164,(R (R Z5385 u90 90) u107 107),Z164,Z164⟩,⟨(R u91 Z1376 91),Z6036,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2651,Z7306,Z2651,Z2651⟩,Z3738⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R Z5616 u127 127),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨Z1723,Z6360,Z1723,Z1723⟩,⟨(R u57 Z2946 57),(R (R Z7744 u28 28) u98 98),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4275 u90 90)⟩,⟨⟨Z762,Z5741,Z762,Z762⟩,⟨(R Z1945 u46 46),(R (R Z6592 u47 47) u111 111),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u126 Z3203 126),(R (R (R Z5051 u56 56) u117 117) u120 120)⟩,⟨⟨(R u87 Z1060 87),(R (R Z5831 u109 109) u127 127),(R u87 Z1060 87),(R u87 Z1060 87)⟩,⟨(R u76 Z2287 76),(R (R Z7035 u47 47) u111 111),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3505,(R (R Z5255 u56 56) u120 120)⟩⟩,⟨⟨⟨Z293,(R (R Z5407 u90 90) u127 127),Z293,Z293⟩,⟨(R Z1469 u30 30),Z6124,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2681,(R Z7466 u98 98),Z2681,Z2681⟩,Z3789⟩,⟨⟨(R u76 Z587 76),(R Z5648 u117 117),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),Z6422,(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,⟨(R u121 Z2962 121),(R (R (R Z7767 u28 28) u47 47) u111 111),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4511 u127 127)⟩,⟨⟨(R u1 Z814 1),(R (R Z5760 u107 107) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2048,(R (R (R Z6680 u47 47) u104 104) u111 111),Z2048,Z2048⟩,Z3317,(R (R (R Z5112 u56 56) u84 84) u120 120)⟩,⟨⟨Z1108,(R Z5858 u117 117),Z1108,Z1108⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z7163 u104 104),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3566,(R (R (R Z5282 u56 56) u107 107) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5312 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 (R u71 Z1174 71) 87),Z5964,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R u121 Z2548 121),(R Z7238 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3642⟩,⟨⟨Z387,(R Z5557 u107 107),Z387,Z387⟩,⟨(R (R Z1578 u23 23) u27 27),Z6220,(R (R Z1578 u23 23) u27 27),(R (R Z1578 u23 23) u27 27)⟩,⟨Z2744,(R Z7596 u28 28),Z2744,Z2744⟩,Z3862⟩,⟨⟨Z652,Z5691,Z652,Z652⟩,⟨Z1836,Z6500,Z1836,Z1836⟩,⟨Z3071,(R (R Z7827 u47 47) u111 111),Z3071,Z3071⟩,(R Z4910 u84 84)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5789 u107 107) u109 109),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z2186 u98 98),Z6835,(R Z2186 u98 98),(R Z2186 u98 98)⟩,Z3384,(R (R (R Z5175 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5370 u56 56) u90 90) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5998 u98 98),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2619,Z7258,Z2619,Z2619⟩,Z3710⟩,⟨⟨(R u76 Z467 76),Z5591,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1659,Z6308,Z1659,Z1659⟩,⟨(R (R Z2848 u23 23) u56 56),(R Z7713 u104 104),(R (R Z2848 u23 23) u56 56),(R (R Z2848 u23 23) u56 56)⟩,Z3885⟩,⟨⟨Z700,(R Z5719 u107 107),Z700,Z700⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R Z6550 u28 28) u104 104),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,(R u62 (R u57 Z3130 57) 62),(R Z5012 u107 107)⟩,⟨⟨Z986,(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),Z986,Z986⟩,⟨Z2254,(R (R Z6878 u47 47) u111 111),Z2254,Z2254⟩,Z3454,(R Z5206 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5389 u90 90) u107 107) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u91 Z1389 91),Z6052,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2660,(R (R Z7392 u47 47) u111 111),Z2660,Z2660⟩,Z3758⟩,⟨⟨(R u76 Z574 76),(R Z5623 u107 107),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1732,(R Z6370 u98 98),Z1732,Z1732⟩,⟨(R u121 Z2950 121),(R (R Z7749 u28 28) u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R (R Z4303 u56 56) u90 90) u120 120)⟩,⟨⟨Z778,(R Z5748 u117 117),Z778,Z778⟩,⟨(R Z1975 u98 98),(R (R (R Z6618 u47 47) u98 98) u111 111),(R Z1975 u98 98),(R Z1975 u98 98)⟩,(R u126 Z3207 126),(R (R Z5065 u84 84) u109 109)⟩,⟨⟨Z1079,(R (R (R Z5835 u56 56) u109 109) u120 120),Z1079,Z1079⟩,⟨(R (R Z2316 u46 46) u47 47),Z7044,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3517,Z5262⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1495,Z6162,Z1495,Z1495⟩,⟨Z2694,Z7497,Z2694,Z2694⟩,Z3805⟩,⟨⟨(R u76 Z591 76),(R Z5652 u127 127),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1820,Z6434,Z1820,Z1820⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R (R Z7788 u47 47) u104 104) u111 111),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4543 u56 56) u120 120)⟩,⟨⟨(R u65 Z840 65),Z5768,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2083,(R (R Z6690 u47 47) u111 111),Z2083,Z2083⟩,Z3322,(R Z5128 u84 84)⟩,⟨⟨Z1119,(R Z5862 u127 127),Z1119,Z1119⟩,⟨(R (R Z2501 u104 104) u111 111),Z7172,(R (R Z2501 u104 104) u111 111),(R (R Z2501 u104 104) u111 111)⟩,Z3589,(R (R (R Z5289 u56 56) u109 109) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5297 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1126,(R (R (R Z5869 u56 56) u117 117) u120 120),Z1126,Z1126⟩,⟨(R Z2506 u104 104),Z7193,(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3613⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R Z5417 u90 90) u127 127),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u126 Z1530 126),Z6184,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R (R Z7528 u28 28) u47 47) u111 111),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3825⟩,⟨⟨Z599,(R Z5664 u109 109),Z599,Z599⟩,⟨Z1825,Z6452,Z1825,Z1825⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7801 u98 98),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R (R Z4611 u56 56) u107 107) u120 120)⟩,⟨⟨Z859,(R Z5775 u117 117),Z859,Z859⟩,⟨(R u57 Z2099 57),Z6710,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3333,(R (R Z5148 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1205 u23 23) u56 56),Z5976,(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,⟨Z2579,Z7244,Z2579,Z2579⟩,Z3651⟩,⟨⟨(R u65 Z418 65),(R Z5573 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6248,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2789 62),Z7672,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3873⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5699 u56 56) u120 120),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1864,Z6512,Z1864,Z1864⟩,⟨Z3114,(R (R Z7841 u47 47) u111 111),Z3114,Z3114⟩,(R (R (R Z4949 u56 56) u90 90) u120 120)⟩,⟨⟨(R Z940 u23 23),(R Z5796 u107 107),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R Z2212 u47 47),(R (R (R Z6845 u28 28) u47 47) u111 111),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3422,(R (R Z5186 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5376 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1312 u28 28),(R Z6010 u104 104),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2635,Z7264,Z2635,Z2635⟩,Z3718⟩,⟨⟨(R u76 Z481 76),(R (R Z5605 u56 56) u120 120),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u65 Z1700 65),(R (R Z6340 u47 47) u111 111),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2939 57),(R (R Z7733 u28 28) u98 98),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4099⟩,⟨⟨(R u7 Z707 7),(R (R Z5728 u109 109) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1925,(R Z6564 u28 28),Z1925,Z1925⟩,(R u126 Z3195 126),(R Z5027 u107 107)⟩,⟨⟨Z1032,(R (R Z5816 u107 107) u127 127),Z1032,Z1032⟩,⟨Z2280,(R Z6982 u28 28),Z2280,Z2280⟩,Z3471,Z5240⟩⟩,⟨⟨⟨Z267,(R (R Z5399 u90 90) u117 117),Z267,Z267⟩,⟨(R u91 (R u76 Z1426 76) 91),Z6094,(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨Z2668,(R (R Z7445 u28 28) u98 98),Z2668,Z2668⟩,Z3764⟩,⟨⟨(R u76 Z580 76),(R (R Z5635 u56 56) u120 120),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1770,Z6402,Z1770,Z1770⟩,⟨(R u121 Z2955 121),(R (R Z7759 u28 28) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4399⟩,⟨⟨(R Z784 u12 12),(R (R Z5753 u107 107) u109 109),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u7 Z1990 7),(R Z6634 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z3232 u47 47) u64 64),(R Z5071 u84 84)⟩,⟨⟨Z1095,(R (R Z5844 u56 56) u120 120),Z1095,Z1095⟩,⟨(R u126 Z2388 126),Z7127,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3534,(R Z5269 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5302 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u87 (R u71 Z1161 71) 87),Z5875,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R u57 Z2518 57),Z7198,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3618⟩,⟨⟨(R u7 Z338 7),(R (R Z5529 u56 56) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u126 Z1542 126),(R Z6194 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2718 u84 84) u120 120),Z7566,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3837⟩,⟨⟨Z620,(R Z5671 u127 127),Z620,Z620⟩,⟨Z1829,(R Z6476 u104 104),Z1829,Z1829⟩,⟨(R u57 Z3021 57),(R (R Z7811 u98 98) u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4663 u56 56) u120 120)⟩,⟨⟨Z877,(R (R Z5780 u56 56) u120 120),Z877,Z877⟩,⟨Z2136,Z6802,Z2136,Z2136⟩,Z3357,(R (R Z5156 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5359 u90 90) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),Z5984,(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨Z2585,(R (R Z7249 u28 28) u98 98),Z2585,Z2585⟩,Z3675⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5581 u56 56) u117 117) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1649,Z6268,Z1649,Z1649⟩,⟨(R u126 Z2816 126),(R (R Z7692 u28 28) u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3877⟩,⟨⟨Z680,(R (R (R Z5706 u56 56) u120 120) u127 127),Z680,Z680⟩,⟨(R (R Z1870 u98 98) u104 104),Z6526,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z3119,(R Z7845 u104 104),Z3119,Z3119⟩,Z4989⟩,⟨⟨Z971,(R (R Z5801 u107 107) u127 127),Z971,Z971⟩,⟨Z2243,(R Z6859 u98 98),Z2243,Z2243⟩,Z3428,(R (R (R Z5190 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5382 u90 90) u107 107) u109 109),Z141,Z141⟩,⟨(R u91 Z1372 91),Z6022,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2646,Z7288,Z2646,Z2646⟩,Z3733⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z5609 u109 109),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R Z1706 u98 98),Z6356,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R u57 Z2943 57),(R (R Z7741 u28 28) u98 98),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R (R Z4179 u56 56) u84 84) u120 120)⟩,⟨⟨(R u7 Z719 7),(R (R Z5735 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1936,Z6580,Z1936,Z1936⟩,(R u126 Z3200 126),(R (R Z5044 u56 56) u120 120)⟩,⟨⟨(R Z1049 u23 23),(R (R (R Z5825 u56 56) u109 109) u120 120),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u76 Z2284 76),(R (R Z6996 u28 28) u104 104),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3498,Z5247⟩⟩,⟨⟨⟨Z290,(R (R Z5404 u90 90) u117 117),Z290,Z290⟩,⟨Z1447,Z6108,Z1447,Z1447⟩,⟨Z2675,(R (R (R Z7450 u28 28) u47 47) u111 111),Z2675,Z2675⟩,Z3782⟩,⟨⟨(R u76 Z584 76),Z5641,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1794,(R Z6412 u28 28),Z1794,Z1794⟩,⟨(R u121 Z2959 121),(R (R (R Z7763 u28 28) u47 47) u111 111),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4483 u109 109)⟩,⟨⟨(R u76 Z803 76),(R (R Z5757 u107 107) u117 117),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z2035,(R (R Z6664 u47 47) u111 111),Z2035,Z2035⟩,(R u126 Z3303 126),(R (R Z5086 u84 84) u90 90)⟩,⟨⟨(R Z1102 u30 30),(R (R (R Z5851 u56 56) u120 120) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u126 Z2394 126),Z7144,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3550,(R Z5276 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5309 u117 117) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 (R u71 Z1169 71) 87),Z5956,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R u121 Z2541 121),(R Z7205 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3633⟩,⟨⟨(R u7 Z342 7),(R Z5547 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1563,Z6206,Z1563,Z1563⟩,⟨Z2735,(R Z7593 u28 28),Z2735,Z2735⟩,Z3859⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),(R (R Z5679 u107 107) u127 127),(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨Z1833,(R Z6494 u28 28),Z1833,Z1833⟩,⟨(R u121 Z3046 121),(R Z7823 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4723 u56 56) u120 120)⟩,⟨⟨Z897,(R (R Z5785 u117 117) u127 127),Z897,Z897⟩,⟨(R Z2161 u46 46),(R Z6831 u98 98),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3375,(R (R (R Z5164 u84 84) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5365 u90 90) u109 109),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u57 Z1245 57),(R Z5992 u28 28),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2611 u98 98),(R (R (R Z7254 u28 28) u47 47) u111 111),(R Z2611 u98 98),(R Z2611 u98 98)⟩,Z3696⟩,⟨⟨Z446,(R (R (R Z5585 u56 56) u120 120) u127 127),Z446,Z446⟩,⟨Z1656,Z6296,Z1656,Z1656⟩,⟨Z2837,(R (R Z7707 u98 98) u104 104),Z2837,Z2837⟩,Z3881⟩,⟨⟨Z692,(R (R Z5714 u56 56) u120 120),Z692,Z692⟩,⟨Z1893,(R Z6536 u28 28),Z1893,Z1893⟩,Z3124,(R (R Z4999 u56 56) u120 120)⟩,⟨⟨Z980,(R (R Z5806 u107 107) u127 127),Z980,Z980⟩,⟨Z2248,Z6867,Z2248,Z2248⟩,Z3447,(R Z5201 u90 90)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (R Z5386 u90 90) u107 107) u117 117),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u91 Z1377 91),Z6044,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2655,(R (R Z7340 u47 47) u111 111),Z2655,Z2655⟩,Z3739⟩,⟨⟨(R Z519 u27 27),(R Z5618 u107 107),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1724,(R Z6362 u28 28),Z1724,Z1724⟩,⟨(R u57 Z2947 57),(R (R (R (R Z7745 u28 28) u47 47) u98 98) u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4279 u90 90) u107 107)⟩,⟨⟨Z768,(R Z5742 u127 127),Z768,Z768⟩,⟨(R (R Z1971 u98 98) u104 104),Z6594,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,(R u126 Z3204 126),(R (R Z5053 u117 117) u127 127)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R (R (R (R Z5832 u56 56) u109 109) u117 117) u120 120),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u76 Z2288 76),Z7038,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3509,Z5258⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R (R Z5409 u56 56) u90 90) u120 120),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1470 u30 30),Z6128,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2682,(R Z7467 u98 98),Z2682,Z2682⟩,Z3794⟩,⟨⟨(R u76 Z588 76),(R (R Z5649 u117 117) u127 127),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),Z6424,(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨(R u121 Z2963 121),(R Z7768 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4519 u107 107)⟩,⟨⟨(R u1 Z823 1),(R Z5761 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2052,(R Z6682 u104 104),Z2052,Z2052⟩,Z3318,(R Z5113 u84 84)⟩,⟨⟨Z1114,(R (R Z5859 u117 117) u127 127),Z1114,Z1114⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z7166 u104 104),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3568,(R Z5283 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5336 u90 90) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u87 (R u71 Z1175 71) 87),Z5968,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2560,Z7239,Z2560,Z2560⟩,Z3644⟩,⟨⟨(R u1 Z389 1),(R (R Z5562 u109 109) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1580 91),(R (R Z6224 u47 47) u111 111),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2772,(R Z7633 u28 28),Z2772,Z2772⟩,Z3863⟩,⟨⟨Z653,(R Z5692 u127 127),Z653,Z653⟩,⟨Z1837,(R Z6502 u98 98),Z1837,Z1837⟩,⟨(R Z3092 u64 64),Z7828,(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R (R Z4917 u84 84) u117 117)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5790 u107 107) u109 109),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z2187 u98 98),(R (R Z6840 u28 28) u98 98),(R Z2187 u98 98),(R Z2187 u98 98)⟩,Z3385,(R Z5176 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5371 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 Z1279 121),(R Z6000 u98 98),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2620,(R Z7260 u104 104),Z2620,Z2620⟩,Z3712⟩,⟨⟨(R u76 Z470 76),(R (R Z5595 u56 56) u120 120),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u1 Z1663 1),(R Z6310 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R Z7715 u47 47) u111 111),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127)⟩,Z3886⟩,⟨⟨Z701,(R (R Z5721 u107 107) u117 117),Z701,Z701⟩,⟨(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R Z6554 u28 28),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117)⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z5018 u56 56) u120 120)⟩,⟨⟨Z989,(R (R Z5812 u107 107) u117 117),Z989,Z989⟩,⟨Z2256,Z6879,Z2256,Z2256⟩,Z3456,(R Z5231 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5391 u90 90) u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u91 Z1390 91),Z6056,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2661,(R Z7401 u28 28),Z2661,Z2661⟩,Z3759⟩,⟨⟨(R u76 Z576 76),(R (R Z5624 u107 107) u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1735,Z6374,Z1735,Z1735⟩,⟨(R u121 Z2951 121),(R (R (R Z7751 u28 28) u47 47) u111 111),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4375⟩,⟨⟨(R Z779 u12 12),(R (R Z5749 u117 117) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1976 u98 98) u104 104),(R (R (R Z6620 u47 47) u98 98) u111 111),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,(R u126 Z3208 126),(R Z5066 u84 84)⟩,⟨⟨Z1082,(R (R (R (R Z5836 u56 56) u109 109) u120 120) u127 127),Z1082,Z1082⟩,⟨(R (R Z2318 u46 46) u47 47),Z7051,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3519,(R Z5264 u117 117)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z5413 u90 90) u117 117),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1496,Z6164,Z1496,Z1496⟩,⟨Z2695,(R Z7502 u28 28),Z2695,Z2695⟩,Z3806⟩,⟨⟨(R u76 Z592 76),(R Z5659 u117 117),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1821,(R (R Z6440 u47 47) u111 111),Z1821,Z1821⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7791 u47 47) u111 111),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4555 u107 107)⟩,⟨⟨(R u65 Z843 65),Z5769,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u57 Z2086 57),Z6694,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3323,(R (R Z5129 u84 84) u107 107)⟩,⟨⟨Z1121,(R (R (R Z5863 u56 56) u117 117) u120 120),Z1121,Z1121⟩,⟨(R (R Z2502 u104 104) u111 111),Z7173,(R (R Z2502 u104 104) u111 111),(R (R Z2502 u104 104) u111 111)⟩,Z3591,(R Z5290 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5299 u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1127,(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),Z1127,Z1127⟩,⟨Z2507,(R Z7194 u98 98),Z2507,Z2507⟩,Z3614⟩,⟨⟨(R u7 Z335 7),(R Z5517 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u126 Z1535 126),Z6188,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7530 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3830⟩,⟨⟨Z603,Z5665,Z603,Z603⟩,⟨Z1826,Z6460,Z1826,Z1826⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7802 u98 98),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R (R Z4637 u56 56) u109 109) u120 120)⟩,⟨⟨Z864,(R (R Z5776 u56 56) u120 120),Z864,Z864⟩,⟨(R u121 Z2117 121),Z6712,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3341,(R Z5150 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5350 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1206 u23 23) u56 56),Z5978,(R (R Z1206 u23 23) u56 56),(R (R Z1206 u23 23) u56 56)⟩,⟨Z2581,Z7246,Z2581,Z2581⟩,Z3661⟩,⟨⟨(R u65 Z421 65),(R (R Z5574 u56 56) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6252,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2790 62),Z7684,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3874⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5702 u56 56) u117 117) u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1865 u98 98) u104 104),(R Z6514 u104 104),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z3115,Z7842,Z3115,Z3115⟩,(R Z4975 u117 117)⟩,⟨⟨(R (R Z943 u23 23) u27 27),(R Z5797 u107 107),(R (R Z943 u23 23) u27 27),(R (R Z943 u23 23) u27 27)⟩,⟨(R Z2214 u47 47),(R Z6846 u28 28),(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3424,(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z6012 u104 104),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2637,(R Z7270 u98 98),Z2637,Z2637⟩,Z3719⟩,⟨⟨Z484,Z5606,Z484,Z484⟩,⟨(R u65 Z1701 65),Z6342,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2940 57),(R Z7734 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4111 u56 56) u120 120)⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5729 u56 56) u109 109) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1927,(R Z6570 u98 98),Z1927,Z1927⟩,(R u126 Z3197 126),(R (R Z5028 u107 107) u127 127)⟩,⟨⟨(R Z1044 u23 23),(R (R Z5819 u109 109) u117 117),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u76 Z2281 76),Z6991,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3472,(R Z5243 u117 117)⟩⟩,⟨⟨⟨Z268,(R (R (R Z5400 u56 56) u90 90) u120 120),Z268,Z268⟩,⟨(R u91 Z1427 91),Z6095,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2669,(R Z7446 u28 28),Z2669,Z2669⟩,Z3776⟩,⟨⟨(R u76 Z581 76),Z5636,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1773,Z6404,Z1773,Z1773⟩,⟨(R u121 Z2956 121),(R (R (R (R Z7760 u28 28) u47 47) u104 104) u111 111),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4411 u56 56) u120 120)⟩,⟨⟨(R u76 Z796 76),(R Z5754 u107 107),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u7 Z1993 7),(R (R Z6644 u47 47) u111 111),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z3233 u64 64),(R (R Z5072 u84 84) u127 127)⟩,⟨⟨(R Z1098 u30 30),(R (R (R Z5847 u56 56) u117 117) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u126 Z2390 126),(R (R Z7129 u28 28) u98 98),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3545,Z5272⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5304 u56 56) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u87 (R u71 Z1163 71) 87),Z5898,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R u57 Z2521 57),(R (R Z7199 u47 47) u111 111),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3619⟩,⟨⟨(R u7 Z339 7),(R Z5538 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u126 Z1546 126),Z6200,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2720,(R Z7578 u28 28),Z2720,Z2720⟩,Z3840⟩,⟨⟨Z625,(R (R Z5672 u107 107) u109 109),Z625,Z625⟩,⟨Z1830,(R (R Z6484 u47 47) u111 111),Z1830,Z1830⟩,⟨(R u57 Z3029 57),(R (R (R Z7812 u47 47) u98 98) u111 111),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4683 u56 56) u120 120)⟩,⟨⟨Z878,(R Z5782 u127 127),Z878,Z878⟩,⟨Z2151,(R Z6808 u28 28),Z2151,Z2151⟩,Z3359,(R (R Z5158 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5360 u56 56) u90 90) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1235,Z5986,Z1235,Z1235⟩,⟨(R Z2607 u98 98),(R Z7250 u28 28),(R Z2607 u98 98),(R Z2607 u98 98)⟩,Z3689⟩,⟨⟨(R u65 Z431 65),(R Z5582 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1653,Z6272,Z1653,Z1653⟩,⟨(R u126 Z2818 126),(R Z7693 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3878⟩,⟨⟨Z683,(R Z5707 u127 127),Z683,Z683⟩,⟨Z1871,Z6528,Z1871,Z1871⟩,⟨Z3120,(R (R Z7850 u47 47) u111 111),Z3120,Z3120⟩,(R Z4990 u127 127)⟩,⟨⟨Z973,(R (R Z5803 u107 107) u117 117),Z973,Z973⟩,⟨Z2244,(R Z6861 u98 98),Z2244,Z2244⟩,Z3430,(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5383 u90 90) u107 107),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u91 Z1373 91),Z6026,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2648,(R (R Z7291 u47 47) u111 111),Z2648,Z2648⟩,Z3735⟩,⟨⟨(R Z515 u12 12),(R (R Z5614 u56 56) u120 120),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1718,Z6358,Z1718,Z1718⟩,⟨(R u57 Z2944 57),(R (R Z7742 u28 28) u98 98),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4243 u56 56) u120 120)⟩,⟨⟨(R u7 Z722 7),(R Z5739 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1937,(R Z6584 u104 104),Z1937,Z1937⟩,(R u126 Z3201 126),(R (R Z5048 u56 56) u120 120)⟩,⟨⟨(R u87 Z1051 87),(R (R Z5827 u109 109) u127 127),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z2285,(R (R (R Z6998 u28 28) u47 47) u111 111),Z2285,Z2285⟩,Z3501,(R Z5249 u107 107)⟩⟩,⟨⟨⟨Z291,(R (R (R Z5405 u56 56) u90 90) u120 120),Z291,Z291⟩,⟨Z1458,Z6112,Z1458,Z1458⟩,⟨Z2676,(R Z7456 u104 104),Z2676,Z2676⟩,Z3786⟩,⟨⟨(R u76 Z585 76),(R (R Z5644 u56 56) u120 120),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),Z6416,(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,⟨(R u121 Z2960 121),(R Z7765 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4501 u56 56) u120 120)⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R (R (R Z5758 u56 56) u107 107) u120 120),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨Z2041,Z6666,Z2041,Z2041⟩,(R u126 Z3306 126),(R (R (R Z5087 u84 84) u90 90) u127 127)⟩,⟨⟨Z1103,(R (R Z5854 u56 56) u120 120),Z1103,Z1103⟩,⟨Z2454,Z7157,Z2454,Z2454⟩,Z3563,(R Z5278 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5310 u56 56) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 (R u71 Z1171 71) 87),Z5960,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R u121 Z2542 121),Z7227,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3635⟩,⟨⟨(R u7 Z343 7),(R (R Z5548 u56 56) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1569,Z6208,Z1569,Z1569⟩,⟨Z2740,(R (R (R Z7594 u28 28) u47 47) u111 111),Z2740,Z2740⟩,Z3860⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R (R (R Z5684 u56 56) u109 109) u120 120),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨Z1834,(R Z6496 u28 28),Z1834,Z1834⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z7825 u104 104),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩,(R (R (R Z4727 u56 56) u120 120) u127 127)⟩,⟨⟨Z909,(R (R Z5786 u56 56) u120 120),Z909,Z909⟩,⟨(R Z2183 u98 98),Z6832,(R Z2183 u98 98),(R Z2183 u98 98)⟩,Z3380,(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5367 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5994,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2612 u98 98),(R Z7256 u28 28),(R Z2612 u98 98),(R Z2612 u98 98)⟩,Z3707⟩,⟨⟨Z457,(R Z5586 u127 127),Z457,Z457⟩,⟨Z1657,Z6300,Z1657,Z1657⟩,⟨Z2839,(R Z7710 u98 98),Z2839,Z2839⟩,Z3882⟩,⟨⟨Z693,Z5715,Z693,Z693⟩,⟨Z1894,(R (R Z6538 u28 28) u98 98),Z1894,Z1894⟩,(R u62 (R u57 Z3125 57) 62),(R Z5001 u127 127)⟩,⟨⟨Z982,(R (R (R Z5808 u56 56) u107 107) u120 120),Z982,Z982⟩,⟨Z2250,(R Z6874 u104 104),Z2250,Z2250⟩,Z3451,(R (R Z5204 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u91 Z1384 91),Z6048,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2656,Z7342,Z2656,Z2656⟩,Z3741⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R (R Z5621 u107 107) u117 117),(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨Z1726,(R Z6364 u28 28),Z1726,Z1726⟩,⟨(R u57 Z2948 57),(R (R Z7746 u28 28) u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4283 u90 90) u109 109)⟩,⟨⟨Z773,(R (R Z5744 u56 56) u120 120),Z773,Z773⟩,⟨(R (R Z1972 u98 98) u104 104),(R Z6602 u98 98),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,(R u126 Z3205 126),(R (R Z5054 u56 56) u120 120)⟩,⟨⟨Z1076,(R (R Z5833 u109 109) u117 117),Z1076,Z1076⟩,⟨(R Z2289 u107 107),Z7042,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3512,(R Z5259 u107 107)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5410 u90 90),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R Z1471 u30 30),(R Z6130 u28 28),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2686,Z7473,Z2686,Z2686⟩,Z3801⟩,⟨⟨(R u76 Z589 76),(R (R Z5650 u56 56) u120 120),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1818,Z6428,Z1818,Z1818⟩,⟨(R u121 Z2964 121),(R Z7775 u98 98),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4523 u109 109)⟩,⟨⟨(R u1 Z828 1),(R (R Z5764 u109 109) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z2053 u56 56),(R Z6686 u104 104),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3319,(R (R Z5114 u84 84) u127 127)⟩,⟨⟨Z1115,(R (R Z5860 u56 56) u120 120),Z1115,Z1115⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z7167 u47 47) u111 111),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3569,(R (R Z5284 u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R Z5337 u56 56) u90 90) u120 120),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1182,Z5970,Z1182,Z1182⟩,⟨Z2567,(R Z7240 u98 98),Z2567,Z2567⟩,Z3645⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5563 u56 56) u109 109) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 (R u87 Z1590 87) 91),Z6226,(R u91 (R u87 Z1590 87) 91),(R u91 (R u87 Z1590 87) 91)⟩,⟨(R u62 Z2777 62),(R (R Z7647 u28 28) u104 104),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3864⟩,⟨⟨Z657,Z5693,Z657,Z657⟩,⟨Z1838,(R Z6504 u98 98),Z1838,Z1838⟩,⟨(R (R Z3093 u28 28) u64 64),Z7829,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R (R (R Z4918 u56 56) u84 84) u120 120)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5792 u107 107) u109 109) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z2188 u98 98),(R Z6841 u28 28),(R Z2188 u98 98),(R Z2188 u98 98)⟩,Z3386,(R (R (R Z5180 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5373 u90 90) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u121 Z1280 121),Z6002,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2623,Z7261,Z2623,Z2623⟩,Z3713⟩,⟨⟨Z473,Z5596,Z473,Z473⟩,⟨(R u1 Z1666 1),Z6316,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2935 57),Z7717,(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z4075⟩,⟨⟨Z702,(R (R (R Z5722 u56 56) u107 107) u120 120),Z702,Z702⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z6558 u28 28) u47 47) u111 111),(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,(R u126 (R u121 Z3157 121) 126),(R (R Z5021 u107 107) u109 109)⟩,⟨⟨(R Z992 u28 28),(R (R (R Z5813 u107 107) u117 117) u127 127),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2259,(R Z6949 u28 28),Z2259,Z2259⟩,Z3458,(R (R Z5232 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R (R Z5394 u56 56) u90 90) u109 109) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u91 Z1391 91),Z6058,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2663,(R Z7434 u28 28),Z2663,Z2663⟩,Z3760⟩,⟨⟨(R u76 Z577 76),(R (R (R Z5629 u56 56) u109 109) u120 120),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1736,Z6394,Z1736,Z1736⟩,⟨(R u121 Z2952 121),(R Z7752 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4383⟩,⟨⟨(R Z780 u12 12),(R (R Z5750 u56 56) u120 120),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u7 Z1981 7),(R Z6622 u98 98),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z3209 126),(R Z5068 u84 84)⟩,⟨⟨Z1088,(R Z5839 u117 117),Z1088,Z1088⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z7072 u28 28),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3524,(R (R Z5265 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1497,Z6172,Z1497,Z1497⟩,⟨Z2700,(R Z7512 u28 28),Z2700,Z2700⟩,Z3809⟩,⟨⟨(R u76 Z593 76),(R (R Z5660 u56 56) u120 120),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1822,Z6442,Z1822,Z1822⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7793,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4559 u109 109)⟩,⟨⟨(R u65 Z845 65),(R (R Z5771 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u57 Z2089 57),Z6695,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3324,(R (R (R Z5135 u56 56) u84 84) u120 120)⟩,⟨⟨Z1123,(R (R Z5866 u56 56) u120 120),Z1123,Z1123⟩,⟨(R Z2503 u111 111),Z7179,(R Z2503 u111 111),(R Z2503 u111 111)⟩,Z3595,(R (R Z5291 u109 109) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22968 ok22968)
