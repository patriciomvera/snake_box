import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s33073 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490139) (lf 6494001592850987663380) (lf 90117)) (node (lf 6644097059) (lf 85765531271196) (lf 7453340383171314171946) (lf 6644097059)) (node (lf 57730333745223) (lf 918836583665713206) (lf 57730333745223) (lf 57730333745223)) (node (lf 127008828350631) (lf 8190984947447971807240) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 79174032212100) (lf 954848888546885643) (lf 7453223278585886048278) (lf 79174032212100)) (node (lf 90068884532267570048622602) (lf 102258474123304) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449862223) (lf 123157785346106) (lf 7449862223) (lf 7449862223)) (node (lf 2007251) (lf 7969732104954111623176) (lf 2007251) (lf 2007251))) (node (node (lf 5436219409) (lf 9328836660) (lf 6494019610548032061466) (lf 5436219409)) (node (lf 97318457409680) (lf 954857684640104492) (lf 97318457409680) (lf 97318457409680)) (node (lf 47834326425623) (lf 8265096220299510841420) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105593) (lf 5534689831825006821388) (lf 2105593) (lf 2105593))) (node (node (lf 5972959241) (lf 136348770959432) (lf 6494001601647080685604) (lf 5972959241)) (node (lf 106115624272048) (lf 112155286749236) (lf 106115624272048) (lf 106115624272048)) (node (lf 53332690018337) (lf 136347495776346) (lf 53332690018337) (lf 53332690018337)) (node (lf 3440941) (lf 909828289194442764) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1335431) (lf 3228009) (lf 936849887495585812) (lf 1335431)) (node (lf 55528894308389) (lf 1026906483658768412) (lf 8560226095687728234544) (lf 55528894308389)) (node (lf 50033081294923) (lf 112155958018102) (lf 50033081294923) (lf 50033081294923)) (node (lf 57731273269289) (lf 8191020976244990836744) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 24740957888517) (lf 112159246352424) (lf 7305703369191469744150) (lf 24740957888517)) (node (lf 11068532859376786292772) (lf 126450682740776) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 53331750363153) (lf 105560230510656) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023543) (lf 7453250292487068925960) (lf 2023543) (lf 2023543))) (node (node (lf 5570256915) (lf 9328836662) (lf 747687700647411744) (lf 5570256915)) (node (lf 34638307581975) (lf 1116987273641377836) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120901719) (lf 9150593979034708475980) (lf 8120901719) (lf 8120901719)) (node (lf 3227913) (lf 8781316788803793485836) (lf 3227913) (lf 3227913))) (node (node (lf 837756402579759242) (lf 9328869462) (lf 882806693040783396) (lf 837756402579759242)) (node (lf 14161600707) (lf 12885426228) (lf 14161600707) (lf 14161600707)) (node (lf 140752589619408) (lf 1103463281693196296) (lf 140752589619408) (lf 140752589619408)) (node (lf 3522871) (lf 8191327223218675843084) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630618117) (lf 3539315) (lf 7674755343157132083220) (lf 4630618117)) (node (lf 56628540153895) (lf 918820091930968092) (lf 1044946176573243466) (lf 56628540153895)) (node (lf 51132458688525) (lf 7114244150) (lf 51132458688525) (lf 51132458688525)) (node (lf 109412288167125515646877738) (lf 8191029983444245594120) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 7527046280383705464964) (lf 94561624227851) (lf 7969876227838769135638) (lf 7527046280383705464964)) (node (lf 1062946280693858444) (lf 589864) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5704933395) (lf 112156226453576) (lf 5704933395) (lf 5704933395)) (node (lf 136905775456473) (lf 936849886690279432) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5704687637) (lf 954865384912748602) (lf 909823886718533664) (lf 5704687637)) (node (lf 11585104749883086422042) (lf 8265060173910305767468) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 16644833497) (lf 1117009263874228308) (lf 16644833497) (lf 16644833497)) (node (lf 3293463) (lf 7674539165976971395084) (lf 3293463) (lf 3293463))) (node (node (lf 86321998758028) (lf 15033171979) (lf 8191327236412815376420) (lf 86321998758028)) (node (lf 117111747289283) (lf 1117004865827602484) (lf 117111747289283) (lf 117111747289283)) (node (lf 107598678076773038304280612) (lf 1103489670777962516) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3547567) (lf 6051225691885624573972) (lf 3547567) (lf 3547567)))) (node (node (node (lf 73735) (lf 3506557) (lf 765694402843901974) (lf 73735)) (node (lf 57727112241161) (lf 8486511165991677591580) (lf 8560226106682844512324) (lf 57727112241161)) (node (lf 130305886822541) (lf 15435874358) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911023) (lf 101164196823048) (lf 16040911023) (lf 16040911023))) (node (node (lf 1433735) (lf 1026915279751708683) (lf 8560262110191096102934) (lf 1433735)) (node (lf 11745452199) (lf 7114276904) (lf 11745452199) (lf 11745452199)) (node (lf 102762974726248130400632852) (lf 136347495612488) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 893021) (lf 7453376393276635529224) (lf 893021) (lf 893021))) (node (node (lf 5838921751) (lf 9060433992) (lf 972885277557686304) (lf 5838921751)) (node (lf 106115691405487) (lf 1008900880974168108) (lf 106115691405487) (lf 106115691405487)) (node (lf 6241820749) (lf 123152416637014) (lf 6241820749) (lf 6241820749)) (node (lf 3326241) (lf 8560027917512914272268) (lf 3326241) (lf 3326241))) (node (node (lf 12819095703) (lf 85765531172892) (lf 7305793449980110340134) (lf 12819095703)) (node (lf 98530627489893313900199942) (lf 125351037190196) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074085041038983332) (lf 1103496271203270726) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3244369) (lf 792714901499150356) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 286731) (lf 3318163) (lf 7674593213570546450452) (lf 286731)) (node (lf 15235063971) (lf 85767947190300) (lf 1044936280431722544) (lf 15235063971)) (node (lf 57729796874309) (lf 1026922976333217846) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266394310) (lf 666607513789169672) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1138699) (lf 85771235835932) (lf 828753600967917590) (lf 1138699)) (node (lf 6862972516324592599178) (lf 5771788328) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040730831) (lf 136351925076026) (lf 16040730831) (lf 16040730831)) (node (lf 2023603) (lf 828753600028393480) (lf 2023603) (lf 2023603))) (node (node (lf 11879456905) (lf 136348770959412) (lf 7674611231267590848538) (lf 11879456905)) (node (lf 1466419) (lf 94565113954348) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 9150539935839179931724) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17249018049) (lf 6124985642184786214924) (lf 17249018049) (lf 17249018049))) (node (node (lf 1261056276323008520) (lf 112156226453515) (lf 7674593222366639472676) (lf 1261056276323008520)) (node (lf 140750441873584) (lf 123151745204276) (lf 140750441873584) (lf 140750441873584)) (node (lf 12986944728738600517664) (lf 126458870415456) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3244337) (lf 7453340366678639755276) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597579) (lf 3457387) (lf 7969849205141493235732) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 837755298638151708) (lf 909834889216999492) (lf 88255274378863047984037892)) (node (lf 99739700883462732043010058) (lf 1035940071326974006) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500509225) (lf 675614713043927048) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 81000833945388945089052676) (lf 9060401192) (lf 882806692101259286) (lf 81000833945388945089052676)) (node (lf 97318390292621) (lf 102259413696552) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396644407632502259728) (lf 105560230543424) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7986798679) (lf 828759097586614280) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161191059) (lf 123154362794038) (lf 909817289648668704) (lf 14161191059)) (node (lf 11437512780695877238806) (lf 837764095804915756) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526426865737) (lf 126457528238156) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244301) (lf 6493929530858903093260) (lf 3244301) (lf 3244301))) (node (node (lf 18143888236565) (lf 136348502523990) (lf 972878685588357156) (lf 18143888236565)) (node (lf 8338874188302428700867) (lf 6040387636) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7181492323) (lf 134702523547656) (lf 7181492323) (lf 7181492323)) (node (lf 3473723) (lf 6051207677487115059220) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9463472261) (lf 3424633) (lf 8191291198819703324692) (lf 9463472261)) (node (lf 88859811120685952419553286) (lf 112160655638556) (lf 1044953873154637912) (lf 88859811120685952419553286)) (node (lf 59928820162573) (lf 125351037190198) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315742765) (lf 6051225685288554807304) (lf 7315742765) (lf 7315742765))) (node (node (lf 385055) (lf 94567328710700) (lf 7674737329858134196246) (lf 385055)) (node (lf 4228259887) (lf 1008918473160097832) (lf 4228259887) (lf 4228259887)) (node (lf 6107586579) (lf 13690830920) (lf 6107586579) (lf 6107586579)) (node (lf 141303956185273) (lf 1071957875511640072) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 117108525670547) (lf 1026922976333217803) (lf 104465953177632) (lf 117108525670547)) (node (lf 102816351084699) (lf 9150503889449974857772) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584825608357357961290) (lf 125358553464916) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3195163) (lf 792710503452639244) (lf 3195163) (lf 3195163))) (node (node (lf 2214846487) (lf 15436144742) (lf 7305703377987562766374) (lf 2214846487)) (node (lf 117111747289221) (lf 1026937269984591924) (lf 117111747289221) (lf 117111747289221)) (node (lf 130307766132963) (lf 1103492969447112726) (lf 130307766132963) (lf 130307766132963)) (node (lf 3227975) (lf 828747003763834900) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1122439) (lf 9060286475) (lf 882787994900365334) (lf 1122439)) (node (lf 57727649128457) (lf 10469851164) (lf 7969930297422576746566) (lf 57727649128457)) (node (lf 1062962225558880396) (lf 954865381221662778) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1007735) (lf 936823494652723208) (lf 1007735) (lf 1007735))) (node (node (lf 1695919) (lf 1116987274648551468) (lf 765696601867157530) (lf 1695919)) (node (lf 16040452263) (lf 123152416636968) (lf 16040452263) (lf 16040452263)) (node (lf 119311307530437) (lf 136347495645256) (lf 119311307530437) (lf 119311307530437)) (node (lf 17181868268) (lf 8560181037701221892104) (lf 17181868268) (lf 17181868268))) (node (node (lf 86871553228934) (lf 123151745351691) (lf 936857579513495584) (lf 86871553228934)) (node (lf 12953575583) (lf 8412724198492798189612) (lf 12953575583) (lf 12953575583)) (node (lf 53332690034775) (lf 15301640278) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211559) (lf 828755799320117260) (lf 3211559) (lf 3211559))) (node (node (lf 4362346525) (lf 1008892084880736284) (lf 8560181054193896308774) (lf 4362346525)) (node (lf 113263053914246) (lf 1026943867054456884) (lf 113263053914246) (lf 113263053914246)) (node (lf 57731273252903) (lf 5460866824533992112136) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391829) (lf 891794094777696276) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548899) (lf 3490145) (lf 7969759133148945661972) (lf 548899)) (node (lf 12013887651) (lf 10469408796) (lf 7674728336952530599984) (lf 12013887651)) (node (lf 57729259970569) (lf 5771952182) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 6493920521460625080328) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 614411) (lf 10469212171) (lf 7674593214670058078230) (lf 614411)) (node (lf 837765199679471754) (lf 426024) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14966972615) (lf 1116998268757803072) (lf 14966972615) (lf 14966972615)) (node (lf 1108019663920054450) (lf 7674593206973476683784) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1204243) (lf 9060286518) (lf 909828290133966874) (lf 1204243)) (node (lf 12550824099) (lf 918828887084285996) (lf 12550824099) (lf 12550824099)) (node (lf 48934106603593) (lf 1026932871938129996) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227907) (lf 7010429357724455305228) (lf 3227907) (lf 3227907))) (node (node (lf 85231410240267290920763402) (lf 116557561380948) (lf 7305676355290286866468) (lf 85231410240267290920763402)) (node (lf 5570617411) (lf 442420) (lf 5570617411) (lf 5570617411)) (node (lf 123710025179345) (lf 126459138850916) (lf 123710025179345) (lf 123710025179345)) (node (lf 3375413) (lf 8560172032700990390284) (lf 3375413) (lf 3375413)))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 7969876226739257507860) (lf 7158066364012550996100)) (node (lf 125355869642914) (lf 918820090991411228) (lf 909835988728627270) (lf 125355869642914)) (node (lf 927853687049044106) (lf 1008922871206674486) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 136355080093924) (lf 6493929528659879837704) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 95118293082253) (lf 327687) (lf 972878684648833046) (lf 95118293082253)) (node (lf 97318390243469) (lf 1116994970222805032) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912791199888) (lf 123158187999296) (lf 114912791199888) (lf 114912791199888)) (node (lf 16712130791) (lf 7674638242969750470664) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 125353654517814) (lf 101166210138144) (lf 12013756563)) (node (lf 2031801) (lf 954857684640268332) (lf 2031801) (lf 2031801)) (node (lf 6510288969) (lf 1008922871206690900) (lf 6510288969) (lf 6510288969)) (node (lf 3162383) (lf 6051225687487578062860) (lf 3162383) (lf 3162383))) (node (node (lf 51129505521677) (lf 125353654517850) (lf 7305793448880598712356) (lf 51129505521677)) (node (lf 46734412161093) (lf 7114129460) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789603) (lf 1103496267042521096) (lf 15369789603) (lf 15369789603)) (node (lf 3277119) (lf 7010438369321756573716) (lf 3277119) (lf 3277119)))) (node (node (node (lf 10000375941) (lf 3539321) (lf 8560289130689348747284) (lf 10000375941)) (node (lf 126455045701766) (lf 954848890023739420) (lf 7674737355146901635140) (lf 126455045701766)) (node (lf 130306155323595) (lf 1026943867054456886) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906676941) (lf 7453178234893030866952) (lf 15906676941) (lf 15906676941))) (node (node (lf 1187975) (lf 954857688331354156) (lf 7674755344256643710998) (lf 1187975)) (node (lf 7449468971) (lf 1008922871206674472) (lf 7449468971) (lf 7449468971)) (node (lf 1744981) (lf 1026937269984591944) (lf 1744981) (lf 1744981)) (node (lf 9445854497302812360888) (lf 7969849198544423469064) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 116558702747794) (lf 105562176667712) (lf 114361557975072) (lf 116558702747794)) (node (lf 102816283967642) (lf 116559775957036) (lf 102816283967642) (lf 102816283967642)) (node (lf 104576584825607806998102042) (lf 1117009263874359380) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3391773) (lf 891789696731185164) (lf 3391773) (lf 3391773))) (node (node (lf 4228112411) (lf 1138794) (lf 882806693175001126) (lf 4228112411)) (node (lf 954875284410613892) (lf 1117009263874179124) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 130307766132933) (lf 792723702625468452) (lf 130307766132933) (lf 130307766132933)) (node (lf 3408201) (lf 7453178241490100633620) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1122313) (lf 774704900767711243) (lf 972859988789952534) (lf 1122313)) (node (lf 1400875) (lf 918828887084204072) (lf 8560226109981379395658) (lf 1400875)) (node (lf 5436465223) (lf 12482838586) (lf 5436465223) (lf 5436465223)) (node (lf 1007715) (lf 6125057697579801018376) (lf 1007715) (lf 1007715))) (node (node (lf 2214731789) (lf 102263909990452) (lf 891797393312579610) (lf 2214731789)) (node (lf 91880723694654925561987088) (lf 1117018059967332392) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1098997070630109380) (lf 1117015860944044104) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 17248805055) (lf 8560199052099731406856) (lf 17248805055) (lf 17248805055))) (node (node (lf 1543675913) (lf 9060565064) (lf 936859778536783904) (lf 1543675913)) (node (lf 1581121) (lf 9150593961442522431532) (lf 1581121) (lf 1581121)) (node (lf 12913153249393756454942) (lf 16643981398) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3457321) (lf 7674611223571009454092) (lf 3457321) (lf 3457321))) (node (node (lf 6510092321) (lf 774704901304713244) (lf 828759099868315690) (lf 6510092321)) (node (lf 1035941177349128326) (lf 125351439925300) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407277777123) (lf 6272523563778688778248) (lf 131407277777123) (lf 131407277777123)) (node (lf 3539285) (lf 1044916484389994516) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1204357) (lf 3424613) (lf 8560081965106489327636) (lf 1204357)) (node (lf 29140078338083) (lf 954848888547098652) (lf 7969885249331675054128) (lf 29140078338083)) (node (lf 57730333745161) (lf 7114129462) (lf 57730333745161) (lf 57730333745161)) (node (lf 57731273498697) (lf 7305577260705321746440) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1663115) (lf 9060139048) (lf 7453250300183650320406) (lf 1663115)) (node (lf 24741897609229) (lf 116553870131240) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 112163071557696) (lf 1712209) (lf 1712209)) (node (lf 958517) (lf 6494019600652427411464) (lf 958517) (lf 958517))) (node (node (lf 1812127763) (lf 112155286749195) (lf 7453340374375221149722) (lf 1812127763)) (node (lf 1387172460461703188) (lf 1008900880973873196) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 66526963769431) (lf 8412724216084984234060) (lf 66526963769431) (lf 66526963769431)) (node (lf 3350935) (lf 7674512144379207122956) (lf 3350935) (lf 3350935))) (node (node (lf 102815008792731) (lf 116555346771979) (lf 7305703376888051138596) (lf 102815008792731)) (node (lf 13624713411) (lf 1035930175722176564) (lf 13624713411) (lf 13624713411)) (node (lf 1153045214564909264) (lf 1117019159479009382) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3506485) (lf 7674755338759085572108) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483101701) (lf 3359091) (lf 7674737328758622568468) (lf 2483101701)) (node (lf 125355869642884) (lf 1008892084880998428) (lf 1044943977549987910) (lf 125355869642884)) (node (lf 1679437) (lf 6040502326) (lf 1679437) (lf 1679437)) (node (lf 59930565173323) (lf 7305586267904576503816) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 112710479093893) (lf 136348502523944) (lf 7969849206241004863510) (lf 112710479093893)) (node (lf 792728653582860428) (lf 5771952168) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1728595) (lf 1116998268758081600) (lf 1728595) (lf 1728595)) (node (lf 13872496543863466164312) (lf 855785093397463048) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3556941843) (lf 136348502523958) (lf 1044926379994693664) (lf 3556941843)) (node (lf 34638576050203) (lf 11543314476) (lf 34638576050203) (lf 34638576050203)) (node (lf 136354476007636) (lf 1008922871206723668) (lf 136354476007636) (lf 136354476007636)) (node (lf 3293455) (lf 7010456379322219577356) (lf 3293455) (lf 3293455))) (node (node (lf 86322065875085) (lf 1138778) (lf 7969885242734605287460) (lf 86322065875085)) (node (lf 55531042086981) (lf 112156226453556) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 792710508485935116) (lf 1876069) (lf 1876069)) (node (lf 3408193) (lf 7674521155976508391444) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221666949) (lf 3391869) (lf 7969687076654419230742) (lf 13221666949)) (node (lf 22542605918217) (lf 1116978477548617756) (lf 7969903274725300846660) (lf 22542605918217)) (node (lf 130305886871693) (lf 1117015860944044086) (lf 130305886871693) (lf 130305886871693)) (node (lf 1957999) (lf 8559982879317617229832) (lf 1957999) (lf 1957999))) (node (node (lf 1302667) (lf 94564040146955) (lf 8781559988681230073878) (lf 1302667)) (node (lf 11879702699) (lf 123151745466408) (lf 11879702699) (lf 11879702699)) (node (lf 51133264076821) (lf 6040502344) (lf 51133264076821) (lf 51133264076821)) (node (lf 1007707) (lf 7674728314962298044424) (lf 1007707) (lf 1007707))) (node (node (lf 3691175955) (lf 116557292929096) (lf 130854232637472) (lf 3691175955)) (node (lf 96111964126363120197550110) (lf 1026915279752052780) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6241869853) (lf 737366) (lf 6241869853) (lf 6241869853)) (node (lf 3178785) (lf 6125057699778824273932) (lf 3178785) (lf 3178785))) (node (node (lf 6375858207) (lf 16643981323) (lf 999900283486847014) (lf 6375858207)) (node (lf 47833655337027) (lf 126450683002932) (lf 47833655337027) (lf 47833655337027)) (node (lf 9003074085041039229124) (lf 134705745166440) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3457357) (lf 8559982885914686996500) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4899282953) (lf 837755301926486044) (lf 6125057705276382412822) (lf 4899282953)) (node (lf 58827831894059) (lf 94565113888808) (lf 8560289163674697580624) (lf 58827831894059)) (node (lf 6375989323) (lf 8265096210403906191418) (lf 6375989323) (lf 6375989323)) (node (lf 811059) (lf 7231862342004387381256) (lf 811059) (lf 811059))) (node (node (lf 3288473609) (lf 116557292929076) (lf 828752501724708890) (lf 3288473609)) (node (lf 106114751783085) (lf 94561624293420) (lf 106114751783085) (lf 106114751783085)) (node (lf 1098997070629994644) (lf 868424) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 140753999085758) (lf 8560226073697495678984) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 5972877321) (lf 1138760) (lf 972891874627551264) (lf 5972877321)) (node (lf 175926222913568) (lf 11543593004) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101321375) (lf 1117015860944044122) (lf 15101321375) (lf 15101321375)) (node (lf 3244331) (lf 7453277316283856453644) (lf 3244331) (lf 3244331))) (node (node (lf 2885984291) (lf 774704903854850076) (lf 891813892698193962) (lf 2885984291)) (node (lf 40136939708425) (lf 868404) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805324288199) (lf 7305541231908302716936) (lf 135805324288199) (lf 135805324288199)) (node (lf 3359067) (lf 7453223277486374420500) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 155653) (lf 3162463) (lf 828753600833699860) (lf 155653)) (node (lf 11208532131) (lf 85766739230748) (lf 7969876238833885413418) (lf 11208532131)) (node (lf 48933166964745) (lf 954865381221548086) (lf 48933166964745) (lf 48933166964745)) (node (lf 135805726941351) (lf 8559919828922833928200) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 9195012228) (lf 954848892238331932) (lf 7969732112650693017622) (lf 9195012228)) (node (lf 90068884532267569981440010) (lf 4832264232) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448523) (lf 1026922976736215098) (lf 14027448523) (lf 14027448523)) (node (lf 2007219) (lf 8560027915313891016712) (lf 2007219) (lf 2007219))) (node (node (lf 9731940489) (lf 6040223755) (lf 828755800259641370) (lf 9731940489)) (node (lf 864788446912544912) (lf 94563771777068) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232641372183) (lf 8486457149184428113996) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105569) (lf 5682263784414951669772) (lf 2105569) (lf 2105569))) (node (node (lf 1261056276323024916) (lf 954875276826345483) (lf 828753601907441700) (lf 1261056276323024916)) (node (lf 1153027620231119024) (lf 116553870131252) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 53332689952801) (lf 16643981402) (lf 53332689952801) (lf 53332689952801)) (node (lf 3457325) (lf 936849886958714892) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597575) (lf 3359083) (lf 972878684514615316) (lf 1597575)) (node (lf 55528894341157) (lf 10469425180) (lf 8191327243009885143088) (lf 55528894341157)) (node (lf 58829174317131) (lf 112156226453558) (lf 58829174317131) (lf 58829174317131)) (node (lf 66527500738633) (lf 8559955857719852957704) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 42333143932933) (lf 112155286634507) (lf 7453277321781414592534) (lf 42333143932933)) (node (lf 11068532857727317475340) (lf 7113981992) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 101553310987325458780586000) (lf 12885606464) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121147495) (lf 7969759126551875895304) (lf 8121147495) (lf 8121147495))) (node (node (lf 10134659219) (lf 9060433974) (lf 792723697592205344) (lf 10134659219)) (node (lf 65424633159703) (lf 837764094462738476) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287332425) (lf 1026932872340865100) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293449) (lf 5682272791614206427148) (lf 3293449) (lf 3293449))) (node (node (lf 837755303000948874) (lf 123154362794070) (lf 891813892295540772) (lf 837755303000948874)) (node (lf 15235342531) (lf 112155286896692) (lf 15235342531) (lf 15235342531)) (node (lf 1859683) (lf 666607519896076296) (lf 1859683) (lf 1859683)) (node (lf 3359035) (lf 8560262104693537964044) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483200005) (lf 3252619) (lf 8191264177221939052564) (lf 2483200005)) (node (lf 56628540137507) (lf 8412634117704157593628) (lf 972891881070067792) (lf 56628540137507)) (node (lf 59928551710733) (lf 704566) (lf 59928551710733) (lf 59928551710733)) (node (lf 1941613) (lf 8559964864919107715080) (lf 1941613) (lf 1941613))) (node (node (lf 7527046286980976582794) (lf 94567328563244) (lf 8191237156723686408214) (lf 7527046286980976582794)) (node (lf 1433647) (lf 136347495497768) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 1008918473160097864) (lf 6107619411) (lf 6107619411)) (node (lf 136905775456441) (lf 972878683709308936) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 46732801187861) (lf 102263641784378) (lf 936845484885409824) (lf 46732801187861)) (node (lf 105015911276715) (lf 8412634126500250615852) (lf 105015911276715) (lf 105015911276715)) (node (lf 136354476007636) (lf 1008922871877861460) (lf 136354476007636) (lf 136354476007636)) (node (lf 3408153) (lf 7969687071156861091852) (lf 3408153) (lf 3408153))) (node (node (lf 10537304204) (lf 15301640203) (lf 828755801064947750) (lf 10537304204)) (node (lf 125907840311491) (lf 116554004594740) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678058756990325784612) (lf 1103490770289606676) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3195205) (lf 6125012668180596998164) (lf 3195205) (lf 3195205)))) (node (node (node (lf 188423) (lf 3539325) (lf 792716001010778134) (lf 188423)) (node (lf 26940786647049) (lf 123155772080156) (lf 8191327254005001420868) (lf 26940786647049)) (node (lf 1062963875027697860) (lf 868406) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 131407076245678) (lf 882780298318970888) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695879) (lf 94567328989228) (lf 8560289131788860375062) (lf 1695879)) (node (lf 12819226795) (lf 737320) (lf 12819226795) (lf 12819226795)) (node (lf 102762974708232082422267924) (lf 123151745499208) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1711434936395595868) (lf 7674737322161552801800) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 47832447049751) (lf 6040387595) (lf 999906875724562464) (lf 47832447049751)) (node (lf 106115691405471) (lf 94565114265644) (lf 106115691405471) (lf 106115691405471)) (node (lf 6241820701) (lf 15033172054) (lf 6241820701) (lf 6241820701)) (node (lf 3227941) (lf 828753600296828940) (lf 3227941) (lf 3227941))) (node (node (lf 14966579351) (lf 864776894657396764) (lf 7969876236634862157862) (lf 14966579351)) (node (lf 98531217785703672605851654) (lf 7114276916) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 1103500669920936016) (lf 1892455) (lf 1892455)) (node (lf 3293521) (lf 101165002129428) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 548875) (lf 3342687) (lf 7969741118750436147220) (lf 548875)) (node (lf 11476983971) (lf 1008892084880834588) (lf 1071957878195994672) (lf 11476983971)) (node (lf 44535120437257) (lf 105557948629046) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266394278) (lf 6051198663690790535176) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 106507) (lf 1008892087766876188) (lf 7231871356900223533078) (lf 106507)) (node (lf 783720904639398026) (lf 6040223784) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13893198023) (lf 105558888218688) (lf 13893198023) (lf 13893198023)) (node (lf 1859795) (lf 7231871349203642138632) (lf 1859795) (lf 1859795))) (node (node (lf 14026940553) (lf 102263909990454) (lf 8191120065332397817882) (lf 14026940553)) (node (lf 3691421747) (lf 11543150636) (lf 3691421747) (lf 3691421747)) (node (lf 103367511405016791359471638) (lf 13690912844) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17248821441) (lf 6272559594774731063308) (lf 17248821441) (lf 17248821441))) (node (node (lf 1269787) (lf 1008918473160097803) (lf 7969741127546529169444) (lf 1269787)) (node (lf 1597507) (lf 125351036895284) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600452128) (lf 15033253984) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3260721) (lf 7305793435686459179020) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1335443) (lf 3506539) (lf 7305793440084505690132) (lf 1335443)) (node (lf 125905692565667) (lf 864776895194464284) (lf 936856486981271620) (lf 125905692565667)) (node (lf 99740291233317385788735498) (lf 112157300195382) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13282128667113555558440) (lf 6051207670890045292552) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 81000834017446539126980612) (lf 6040125451) (lf 891813891356016662) (lf 81000834017446539126980612)) (node (lf 130304007577771) (lf 1026922976333217832) (lf 130304007577771) (lf 130304007577771)) (node (lf 123709085573325) (lf 12885639232) (lf 123709085573325) (lf 123709085573325)) (node (lf 7986798647) (lf 7231916385199915925512) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403111059) (lf 123151745204235) (lf 972867685371379744) (lf 10403111059)) (node (lf 1573049) (lf 102266124582956) (lf 1573049) (lf 1573049)) (node (lf 5973385289) (lf 13691076684) (lf 5973385289) (lf 5973385289)) (node (lf 3260685) (lf 7453160222693544607756) (lf 3260685) (lf 3260685))) (node (node (lf 18143888236557) (lf 123154631229530) (lf 1044936279626416164) (lf 18143888236557)) (node (lf 1613893) (lf 123151745351732) (lf 1613893) (lf 1613893)) (node (lf 7181459523) (lf 1103489669972656136) (lf 7181459523) (lf 7181459523)) (node (lf 3506491) (lf 6272568606372032331796) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 8560226080294565445652) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 954848888949997596) (lf 1071975470918910040) (lf 88859811120685952352403462)) (node (lf 100344827939109294114947140) (lf 7114276918) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315693645) (lf 828747002958528520) (lf 7315693645) (lf 7315693645))) (node (node (lf 647215) (lf 918828891043889196) (lf 7969885235038023893014) (lf 647215)) (node (lf 7449485359) (lf 1026932871938015272) (lf 7449485359) (lf 7449485359)) (node (lf 14295916739) (lf 1117004865827602504) (lf 14295916739) (lf 14295916739)) (node (lf 141303956054201) (lf 7305766411889671651336) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 117108525670533) (lf 12482723851) (lf 107764488110112) (lf 117108525670533)) (node (lf 104466155454634) (lf 954857684774584364) (lf 104466155454634) (lf 104466155454634)) (node (lf 104576584825608357357961242) (lf 9150611997831264501844) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3244315) (lf 101164465258508) (lf 3244315) (lf 3244315))) (node (node (lf 4228128799) (lf 15435874315) (lf 7453277330577507614758) (lf 4228128799)) (node (lf 125907840311429) (lf 1035944469373550644) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108474425541) (lf 909809596355919894) (lf 128108474425541) (lf 128108474425541)) (node (lf 3260743) (lf 7010456383720266088468) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1237127) (lf 9060401163) (lf 891795194289324054) (lf 1237127)) (node (lf 10920940892388331929636) (lf 136349911810076) (lf 8560226107782356140102) (lf 10920940892388331929636)) (node (lf 1062963875027648652) (lf 102260353335354) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 974947) (lf 972852292208558088) (lf 974947) (lf 974947))) (node (node (lf 7600842271574581133446) (lf 1116987274916986924) (lf 101165404782618) (lf 7600842271574581133446)) (node (lf 16040583343) (lf 15033172008) (lf 16040583343) (lf 16040583343)) (node (lf 119311307530389) (lf 1035951066443415624) (lf 119311307530389) (lf 119311307530389)) (node (lf 17249001711) (lf 7674755336560062316552) (lf 17249001711) (lf 17249001711))) (node (node (lf 10134634630) (lf 125353386082376) (lf 972886377069330464) (lf 10134634630)) (node (lf 12819325103) (lf 8486511174787770613804) (lf 12819325103) (lf 12819325103)) (node (lf 53332690034719) (lf 15435874390) (lf 53332690034719) (lf 53332690034719)) (node (lf 3227943) (lf 7231889365801174908940) (lf 3227943) (lf 3227943))) (node (node (lf 6509830173) (lf 1026906483658653724) (lf 7969930279830390702118) (lf 6509830173)) (node (lf 1035941177349128326) (lf 123152416636980) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 56631493189671) (lf 630578716770140168) (lf 56631493189671) (lf 56631493189671)) (node (lf 3424597) (lf 909808493555613716) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 7453277320681902964756) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 1116978477548339228) (lf 7969876242132420296752) (lf 15235113123)) (node (lf 57730333810761) (lf 6040387638) (lf 57730333810761) (lf 57730333810761)) (node (lf 9076870067985174806694) (lf 828743704423596040) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1155211) (lf 10470121500) (lf 7969741119849947774998) (lf 1155211)) (node (lf 1417261) (lf 136347495333928) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 918839882871832640) (lf 16040714439) (lf 16040714439)) (node (lf 991349) (lf 7969741112153366380552) (lf 991349) (lf 991349))) (node (node (lf 1543675923) (lf 4832280587) (lf 936849887898239002) (lf 1543675923)) (node (lf 12550824083) (lf 954857684640120876) (lf 12550824083) (lf 12550824083)) (node (lf 66526426882133) (lf 112157300310092) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260675) (lf 7231790286609372577804) (lf 3260675) (lf 3260675))) (node (node (lf 85232590831888008332066826) (lf 116554273030155) (lf 7453250307880231714852) (lf 85232590831888008332066826)) (node (lf 6644359235) (lf 136347495350324) (lf 6644359235) (lf 6644359235)) (node (lf 141302345490649) (lf 15301689444) (lf 141302345490649) (lf 141302345490649)) (node (lf 3391797) (lf 7453376395475658784780) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1089541) (lf 3309935) (lf 8191237155624174780436) (lf 1089541)) (node (lf 1026915284114751620) (lf 954848888547246108) (lf 936857586492899398) (lf 1026915284114751620)) (node (lf 113263389532298) (lf 1035944469373550646) (lf 113263389532298) (lf 113263389532298)) (node (lf 15638249700) (lf 828744803935240200) (lf 15638249700) (lf 15638249700))) (node (node (lf 112710479126669) (lf 1105960) (lf 999900282413105174) (lf 112710479126669)) (node (lf 130304007577765) (lf 1008911876090232872) (lf 130304007577765) (lf 130304007577765)) (node (lf 1008921229322190992) (lf 9150593972437638709312) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023655) (lf 7969786148149640167432) (lf 2023655) (lf 2023655))) (node (node (lf 14161240211) (lf 1105974) (lf 909818389160312864) (lf 14161240211)) (node (lf 16644571321) (lf 94563771940908) (lf 16644571321) (lf 16644571321)) (node (lf 8120967257) (lf 1026937269984608340) (lf 8120967257) (lf 8120967257)) (node (lf 3211535) (lf 6125012663782550487052) (lf 3211535) (lf 3211535))) (node (node (lf 10478164982626875818004) (lf 7114276875) (lf 7674728330355460833316) (lf 10478164982626875818004)) (node (lf 55530505183301) (lf 589876) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007363) (lf 1103500665089097736) (lf 15504007363) (lf 15504007363)) (node (lf 3309887) (lf 7231799298206673846292) (lf 3309887) (lf 3309887)))) (node (node (node (lf 11074117765) (lf 3187075) (lf 693636808134836246) (lf 11074117765)) (node (lf 126455515504774) (lf 116558702215196) (lf 7969885260326791331908) (lf 126455515504774)) (node (lf 114912724082829) (lf 1035951066443415606) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676909) (lf 7674539163777948139528) (lf 15906676909) (lf 15906676909))) (node (node (lf 1302673) (lf 94567060389932) (lf 7969903249436533407766) (lf 1302673)) (node (lf 4228243495) (lf 1026937269984591912) (lf 4228243495) (lf 4228243495)) (node (lf 51132995625029) (lf 1035944469373550664) (lf 51132995625029) (lf 51132995625029)) (node (lf 9445854497302812229816) (lf 8560145008904202862600) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 116558232961156) (lf 12886007872) (lf 118759604551712) (lf 116558232961156)) (node (lf 1564735) (lf 9150539918246993887276) (lf 1564735) (lf 1564735)) (node (lf 6510321755) (lf 136353669906516) (lf 6510321755) (lf 6510321755)) (node (lf 3440925) (lf 909804095509102604) (lf 3440925) (lf 3440925))) (node (node (lf 6375596059) (lf 136348770959466) (lf 891813892429758502) (lf 6375596059)) (node (lf 1026932878448541828) (lf 6040502324) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 130307766132901) (lf 1103490771497566246) (lf 130307766132901) (lf 130307766132901)) (node (lf 3457353) (lf 7674539170375017906196) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1140924421) (lf 774704907143184412) (lf 999881586956828694) (lf 1140924421)) (node (lf 32438747504683) (lf 954857684640038952) (lf 8560262138778398425162) (lf 32438747504683)) (node (lf 6376005711) (lf 918836584605384762) (lf 6376005711) (lf 6376005711)) (node (lf 1007699) (lf 6272631650169745866760) (lf 1007699) (lf 1007699))) (node (node (lf 3288473613) (lf 9060286516) (lf 909811792090497050) (lf 3288473613)) (node (lf 11215841098488869093392) (lf 15435874344) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1098997070630109332) (lf 15301640264) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16577716415) (lf 8781559980984648679432) (lf 16577716415) (lf 16577716415))) (node (node (lf 5972877333) (lf 589831) (lf 972888576092618784) (lf 5972877333)) (node (lf 35738356162593) (lf 1026915280154820652) (lf 35738356162593) (lf 35738356162593)) (node (lf 12913153249393488019486) (lf 1026943867054456922) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3522857) (lf 8560054939110678544396) (lf 3522857) (lf 3522857))) (node (node (lf 87046201075363972919820304) (lf 774704901438930972) (lf 7305703380186586021930) (lf 87046201075363972919820304)) (node (lf 44535120453701) (lf 15301640244) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108608643271) (lf 6493884492663606050824) (lf 128108608643271) (lf 128108608643271)) (node (lf 3359063) (lf 6125057704176870785044) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335429) (lf 3457381) (lf 882806691967041556) (lf 1335429)) (node (lf 55528894275619) (lf 85767678771228) (lf 8191246178216592326704) (lf 55528894275619)) (node (lf 99135754527527676485877828) (lf 589878) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 57731273498665) (lf 7453151213295266594824) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1155085) (lf 9328574504) (lf 7969759134248457289750) (lf 1155085)) (node (lf 59926403964941) (lf 5771804712) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750412365) (lf 9150503900445091135552) (lf 53331750412365) (lf 53331750412365)) (node (lf 2040053) (lf 828755799051681800) (lf 2040053) (lf 2040053))) (node (node (lf 3422740499) (lf 116553870131211) (lf 7674728324857902694426) (lf 3422740499)) (node (lf 11363716796102272647188) (lf 1026915279751790636) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6510288983) (lf 8486511192379956658252) (lf 6510288983) (lf 6510288983)) (node (lf 3514795) (lf 7969660049559096819724) (lf 3514795) (lf 3514795))) (node (node (lf 102814874558611) (lf 14228185172) (lf 7453277329477995986980) (lf 102814874558611)) (node (lf 14161584323) (lf 102261695397940) (lf 14161584323) (lf 14161584323)) (node (lf 123709958062288) (lf 136354877866086) (lf 123709958062288) (lf 123709958062288)) (node (lf 3522869) (lf 8781559983183671934988) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630585349) (lf 3391859) (lf 7969885233938512265236) (lf 4630585349)) (node (lf 1368103) (lf 10469572636) (lf 1071965575314260038) (lf 1368103)) (node (lf 44535388921925) (lf 123151745466422) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030076604459) (lf 7453160220494521352200) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112711552966797) (lf 94561490010123) (lf 7305793441184017317910) (lf 112711552966797)) (node (lf 1062946280693907620) (lf 123151745351720) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5839167571) (lf 136352327729216) (lf 5839167571) (lf 5839167571)) (node (lf 1693419988264583272) (lf 882806691161735176) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 46732801122323) (lf 102263910105146) (lf 909820588183601184) (lf 46732801122323)) (node (lf 32439015923739) (lf 1116987273641525292) (lf 32439015923739) (lf 32439015923739)) (node (lf 15034163412) (lf 1026937269984641108) (lf 15034163412) (lf 15034163412)) (node (lf 3326223) (lf 7231817308207136849932) (lf 3326223) (lf 3326223))) (node (node (lf 86321998758028) (lf 136347495645191) (lf 8560181053094384680996) (lf 86321998758028)) (node (lf 46734412128261) (lf 1008918473160097844) (lf 46734412128261) (lf 46734412128261)) (node (lf 55531981545509) (lf 936825696562053132) (lf 55531981545509) (lf 55531981545509)) (node (lf 3440961) (lf 7969669061156398088212) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221798021) (lf 3416479) (lf 8559982887014198624278) (lf 13221798021)) (node (lf 57727112241189) (lf 1026906483659063324) (lf 8560199085085080240196) (lf 57727112241189)) (node (lf 130306155323589) (lf 1035953265466703926) (lf 130306155323589) (lf 130306155323589)) (node (lf 1648378493358686254) (lf 738665108095631368) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1433739) (lf 94567328858156) (lf 7969930271034297679894) (lf 1433739)) (node (lf 11879702695) (lf 125351037157416) (lf 11879702695) (lf 11879702695)) (node (lf 48933972254741) (lf 123151745466440) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007675) (lf 7969876220142187741192) (lf 1007675) (lf 1007675))) (node (node (lf 5838659603) (lf 116553870278667) (lf 909831583300042784) (lf 5838659603)) (node (lf 11732417495893935505438) (lf 94565114232876) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6510321749) (lf 136347495645270) (lf 6510321749) (lf 6510321749)) (node (lf 3211553) (lf 828752500785184780) (lf 3211553) (lf 3211553))) (node (node (lf 10671579287) (lf 16644137080) (lf 1044936279760633894) (lf 10671579287)) (node (lf 56629748359235) (lf 704564) (lf 56629748359235) (lf 56629748359235)) (node (lf 9003074085041039229092) (lf 127555697860712) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3490125) (lf 738671705165398036) (lf 3490125) (lf 3490125)))) (node (node (node (lf 79791760605864921497911300) (lf 85771235688476) (lf 6493992586751244533782) (lf 79791760605864921497911300)) (node (lf 58827831861283) (lf 11543085096) (lf 8560289168072744091736) (lf 58827831861283)) (node (lf 7449731147) (lf 116560715481146) (lf 7449731147) (lf 7449731147)) (node (lf 679987) (lf 7305649318299359805448) (lf 679987) (lf 679987))) (node (node (lf 5435957257) (lf 116553870114827) (lf 7453223280784909303834) (lf 5435957257)) (node (lf 106114751766673) (lf 837764092583641132) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232775721031) (lf 136347495776328) (lf 52232775721031) (lf 52232775721031)) (node (lf 140753998954686) (lf 8191327221019652587528) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 2214764553) (lf 136347495497735) (lf 1044949469739221024) (lf 2214764553)) (node (lf 106115691389105) (lf 1116987273641803820) (lf 106115691389105) (lf 106115691389105)) (node (lf 123160269275294) (lf 125351439925338) (lf 123160269275294) (lf 123160269275294)) (node (lf 3260715) (lf 8560081960708442816524) (lf 3260715) (lf 3260715))) (node (node (lf 6644080675) (lf 8264916049926136627228) (lf 909828291207708714) (lf 6644080675)) (node (lf 48933703852103) (lf 136347495776308) (lf 48933703852103) (lf 48933703852103)) (node (lf 128108608413863) (lf 7453115184498247565320) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391835) (lf 7674584206371291693076) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 286725) (lf 3244383) (lf 7231871355800711905300) (lf 286725)) (node (lf 11476967587) (lf 918820090991247388) (lf 891813893100847152) (lf 11476967587)) (node (lf 57729259986953) (lf 102260353220662) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407143297191) (lf 5534689829625983565832) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9664798854) (lf 85771235803164) (lf 8560027923010472411158) (lf 9664798854)) (node (lf 102815948431523) (lf 112155286732840) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027448519) (lf 125356808634426) (lf 14027448519) (lf 14027448519)) (node (lf 2023651) (lf 6272640657369000624136) (lf 2023651) (lf 2023651))) (node (node (lf 11879456909) (lf 9328869428) (lf 7010528444612839030810) (lf 11879456909)) (node (lf 105564995960976) (lf 94564040212524) (lf 105564995960976) (lf 105564995960976)) (node (lf 65426780905495) (lf 954875278302806092) (lf 65426780905495) (lf 65426780905495)) (node (lf 2105537) (lf 666609712812425228) (lf 2105537) (lf 2105537))) (node (node (lf 1261056275651919880) (lf 112159246434380) (lf 7305658340891777351716) (lf 1261056275651919880)) (node (lf 140750441922744) (lf 5771804724) (lf 140750441922744) (lf 140750441922744)) (node (lf 53332287299617) (lf 8486529217773582450784) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178801) (lf 972878683977744396) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1204363) (lf 3391851) (lf 1044936278552674324) (lf 1204363)) (node (lf 55528894275589) (lf 837755297430192156) (lf 1044939579503476798) (lf 55528894275589)) (node (lf 50032947060803) (lf 1008918473160097846) (lf 50032947060803) (lf 50032947060803)) (node (lf 66527500738601) (lf 8781316786604770230280) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 42334217805837) (lf 116557292929064) (lf 7674638250666331865110) (lf 42334217805837)) (node (lf 11068532859376786243596) (lf 442408) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12396576851988690042896) (lf 1116998268757917760) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8121147479) (lf 8191120055436793167880) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403094675) (lf 6040240139) (lf 101166075904032) (lf 10403094675)) (node (lf 11437512784544503578662) (lf 8412553061706957799468) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769429) (lf 125358016593996) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178765) (lf 675616912067182604) (lf 3178765) (lf 3178765))) (node (node (lf 837756402512576650) (lf 123154631229526) (lf 909828290805055524) (lf 837756402512576650)) (node (lf 14161633475) (lf 116553870278708) (lf 14161633475) (lf 14161633475)) (node (lf 6913040483) (lf 1103464381204840456) (lf 6913040483) (lf 6913040483)) (node (lf 3391803) (lf 5682272796012252938260) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630683653) (lf 3375481) (lf 8560199058696801173524) (lf 4630683653)) (node (lf 88858040197222780681601030) (lf 8486421093999130017820) (lf 999913478834339920) (lf 88858040197222780681601030)) (node (lf 44535388872717) (lf 136347495612470) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742821) (lf 8781325793804024987656) (lf 7315742821) (lf 7315742821))) (node (node (lf 7527046286980775231620) (lf 837764092583575563) (lf 8560172038198548529174) (lf 7527046286980775231620)) (node (lf 3288719403) (lf 954875276826345512) (lf 3288719403) (lf 3288719403)) (node (lf 5839151171) (lf 1026932871938015304) (lf 5839151171) (lf 5839151171)) (node (lf 136905775325369) (lf 999900281473581064) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 46732801122309) (lf 102263910219834) (lf 972874282441244704) (lf 46732801122309)) (node (lf 105015911276699) (lf 918828889097732140) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909905947) (lf 123159530176596) (lf 52232909905947) (lf 52232909905947)) (node (lf 3490073) (lf 738667307118886924) (lf 3490073) (lf 3490073))) (node (node (lf 1302559) (lf 15301959780) (lf 7453250308979743342630) (lf 1302559)) (node (lf 125908377182403) (lf 116554273030196) (lf 125908377182403) (lf 125908377182403)) (node (lf 107598678076771388835266596) (lf 1103489670912180246) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162439) (lf 6272586620770541846548) (lf 3162439) (lf 3162439)))) (node (node (node (lf 319495) (lf 3383707) (lf 101165136347158) (lf 319495)) (node (lf 57727649128485) (lf 125354795368476) (lf 8560262135479863541828) (lf 57727649128485)) (node (lf 936861435992506508) (lf 136347495776310) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 958563) (lf 891787497707929608) (lf 958563) (lf 958563))) (node (node (lf 1433759) (lf 11543085067) (lf 738675003700281370) (lf 1433759)) (node (lf 16040452267) (lf 1026943867054456872) (lf 16040452267) (lf 16040452267)) (node (lf 102762974726246480931749908) (lf 7114276936) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2105581) (lf 7969885227341442498568) (lf 2105581) (lf 2105581))) (node (node (lf 84023517546408279781031942) (lf 123151745351687) (lf 1044942872669356064) (lf 84023517546408279781031942)) (node (lf 12953575611) (lf 11543461932) (lf 12953575611) (lf 12953575611)) (node (lf 6241755165) (lf 1117015860944044118) (lf 6241755165) (lf 6241755165)) (node (lf 3309861) (lf 7453232280287582666764) (lf 3309861) (lf 3309861))) (node (node (lf 14966841503) (lf 918820090991149084) (lf 7674737338654227218470) (lf 14966841503)) (node (lf 98531217821735768226848774) (lf 737332) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61029942616135) (lf 972891876976427088) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342673) (lf 855765297221861396) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 286739) (lf 3408225) (lf 8560036929110215540756) (lf 286739)) (node (lf 12013854883) (lf 1026906483658752028) (lf 7453340386469849055280) (lf 12013854883)) (node (lf 57730333745221) (lf 12885426230) (lf 57730333745221) (lf 57730333745221)) (node (lf 8781695141208057757862) (lf 6124985639985762959368) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 221195) (lf 1026906486276390940) (lf 7305658333195195957270) (lf 221195)) (node (lf 837765199746654346) (lf 123151745187880) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14966972619) (lf 1008911876090298432) (lf 14966972619) (lf 14966972619)) (node (lf 1859763) (lf 7305658325498614562824) (lf 1859763) (lf 1859763))) (node (node (lf 14027202705) (lf 105562176487478) (lf 7453277323980437848090) (lf 14027202705)) (node (lf 3959857203) (lf 1116987273641361452) (lf 3959857203) (lf 3959857203)) (node (lf 1777753) (lf 1117004865827684428) (lf 1777753) (lf 1777753)) (node (lf 3187075) (lf 6493920523659648335884) (lf 3187075) (lf 3187075))) (node (node (lf 32437539397651) (lf 13691314252) (lf 8560036937906308562980) (lf 32437539397651)) (node (lf 4765294659) (lf 126450682740788) (lf 4765294659) (lf 4765294659)) (node (lf 12986944728738332016672) (lf 1117015860944126048) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3309873) (lf 7674728317161321299980) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597587) (lf 3162479) (lf 7453367392674450538516) (lf 1597587)) (node (lf 125905692565637) (lf 8486367050803601473564) (lf 999906881764573252) (lf 125905692565637)) (node (lf 113813212455107) (lf 13690830902) (lf 113813212455107) (lf 113813212455107)) (node (lf 136904835916005) (lf 6124994647185017716744) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 81000834017453136398098442) (lf 123154362794024) (lf 909828289865531414) (lf 81000834017453136398098442)) (node (lf 130303739125925) (lf 102261695397928) (lf 130303739125925) (lf 130303739125925)) (node (lf 123709085556881) (lf 1116998268757950528) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986667575) (lf 7305703361494888349704) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 123154631229494) (lf 1044925280483049504) (lf 12013723795)) (node (lf 16644571321) (lf 864785693569187884) (lf 16644571321) (lf 16644571321)) (node (lf 8120901717) (lf 1117004865827848268) (lf 8120901717) (lf 8120901717)) (node (lf 3293453) (lf 7969669056758351577100) (lf 3293453) (lf 3293453))) (node (node (lf 15944730714125) (lf 125353386082394) (lf 1071957877390688292) (lf 15944730714125)) (node (lf 46734412128323) (lf 125351037042740) (lf 46734412128323) (lf 46734412128323)) (node (lf 15504023779) (lf 1103490769484300296) (lf 15504023779) (lf 15504023779)) (node (lf 3522875) (lf 6493929535256949604372) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074084997) (lf 3473785) (lf 8191327227616722354196) (lf 11074084997)) (node (lf 95668720124038) (lf 8412670146501176623132) (lf 1044957171689521246) (lf 95668720124038)) (node (lf 100344827939109294114947084) (lf 737334) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315693613) (lf 7231817306008113594376) (lf 7315693613) (lf 7315693613))) (node (node (lf 81605370723245044590002182) (lf 918828887084204043) (lf 8191246163922941165590) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 112157300195368) (lf 3154468903) (lf 3154468903)) (node (lf 14295916691) (lf 116554004594760) (lf 14295916691) (lf 14295916691)) (node (lf 136904835801273) (lf 7453340364479616499720) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 85771907383428) (lf 12483387450) (lf 108863999754272) (lf 85771907383428)) (node (lf 104466155454618) (lf 8412670155297269645356) (lf 104466155454618) (lf 104466155454618)) (node (lf 104576584825608357357895706) (lf 126458065109076) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3277083) (lf 855760899175350284) (lf 3277083) (lf 3277083))) (node (node (lf 6375612447) (lf 15436177510) (lf 7969786164642314584102) (lf 6375612447)) (node (lf 125908377182341) (lf 116555346772020) (lf 125908377182341) (lf 125908377182341)) (node (lf 128108474425509) (lf 936831194120192022) (lf 128108474425509) (lf 128108474425509)) (node (lf 3293511) (lf 7231817312605183361044) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1368199) (lf 9328869383) (lf 909809593067241494) (lf 1368199)) (node (lf 10920940888539839889416) (lf 94561624227880) (lf 8191327255104513048646) (lf 10920940888539839889416)) (node (lf 1695823) (lf 102260621770810) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 999873890375434248) (lf 974931) (lf 974931))) (node (node (lf 1187857) (lf 9060139060) (lf 855768595756744730) (lf 1187857)) (node (lf 1450033) (lf 125351439925288) (lf 1450033) (lf 1450033)) (node (lf 117112149942421) (lf 123152416637000) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249001695) (lf 7969903241739952013320) (lf 17249001695) (lf 17249001695))) (node (node (lf 10604437638) (lf 125351037042699) (lf 999907975236206624) (lf 10604437638)) (node (lf 12819325087) (lf 1008900881645305900) (lf 12819325087) (lf 12819325087)) (node (lf 53332690001999) (lf 868438) (lf 53332690001999) (lf 53332690001999)) (node (lf 3309863) (lf 7305676342096147333132) (lf 3309863) (lf 3309863))) (node (node (lf 53330676293661) (lf 85769020833820) (lf 8560226090190170095654) (lf 53330676293661)) (node (lf 126457193447558) (lf 15033172020) (lf 126457193447558) (lf 126457193447558)) (node (lf 61029808136231) (lf 6051162634893771505672) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473749) (lf 936830091722489876) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1106053) (lf 3375461) (lf 7674638249566820237332) (lf 1106053)) (node (lf 8338730055520019054755) (lf 837755296490635292) (lf 8560172052492199690288) (lf 8338730055520019054755)) (node (lf 48933703852041) (lf 123151745351734) (lf 48933703852041) (lf 48933703852041)) (node (lf 1908841) (lf 7010429355525432049672) (lf 1908841) (lf 1908841))) (node (node (lf 1269899) (lf 94567060045864) (lf 8560036930209727168534) (lf 1269899)) (node (lf 26941055131685) (lf 102258474139688) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 918839883140268096) (lf 16040845519) (lf 16040845519)) (node (lf 958565) (lf 8191102041038283653128) (lf 958565) (lf 958565))) (node (node (lf 1812111379) (lf 9328721974) (lf 999900282681540634) (lf 1812111379)) (node (lf 102266595197074) (lf 94563771793452) (lf 102266595197074) (lf 102266595197074)) (node (lf 5973401685) (lf 13690945612) (lf 5973401685) (lf 5973401685)) (node (lf 3293443) (lf 7305577262904345001996) (lf 3293443) (lf 3293443))) (node (node (lf 85232590957989897477251082) (lf 116557561413716) (lf 8560054952304818077732) (lf 85232590957989897477251082)) (node (lf 6644392003) (lf 102259413696564) (lf 6644392003) (lf 6644392003)) (node (lf 141302345490641) (lf 1117018059967381604) (lf 141302345490641) (lf 141302345490641)) (node (lf 3424565) (lf 7674737324360576057356) (lf 3424565) (lf 3424565)))) (node (node (node (lf 872488965) (lf 3342703) (lf 8560172037099036901396) (lf 872488965)) (node (lf 125355399856260) (lf 85767678918684) (lf 972886383511928902) (lf 125355399856260)) (node (lf 112163810721930) (lf 14227767350) (lf 112163810721930) (lf 112163810721930)) (node (lf 16644907238) (lf 7010438362724686807048) (lf 16644907238) (lf 16644907238))) (node (node (lf 112711552868493) (lf 327691) (lf 1044936278686892054) (lf 112711552868493)) (node (lf 130304007577741) (lf 12885426216) (lf 130304007577741) (lf 130304007577741)) (node (lf 123159329751184) (lf 125357211287616) (lf 123159329751184) (lf 123159329751184)) (node (lf 2039929) (lf 8191147077034557440008) (lf 2039929) (lf 2039929))) (node (node (lf 7748434236364146507923) (lf 442379) (lf 936839987327189024) (lf 7748434236364146507923)) (node (lf 16644571321) (lf 1008900880974020652) (lf 16644571321) (lf 16644571321)) (node (lf 8120901705) (lf 14227783764) (lf 8120901705) (lf 8120901705)) (node (lf 3244303) (lf 6272586616372495335436) (lf 3244303) (lf 3244303))) (node (node (lf 10478164980977407000588) (lf 9329000538) (lf 8560172045895129923620) (lf 10478164980977407000588)) (node (lf 42336097181701) (lf 136347495497780) (lf 42336097181701) (lf 42336097181701)) (node (lf 15504007331) (lf 1103503963624030216) (lf 15504007331) (lf 15504007331)) (node (lf 3350935) (lf 7305586274501646270484) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 3219847) (lf 828747003898052630) (lf 13221601413)) (node (lf 1035923583015338118) (lf 9150539909450900865052) (lf 8560181070686570725444) (lf 1035923583015338118)) (node (lf 130305886871749) (lf 123152416636982) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906480301) (lf 7969687068957837836296) (lf 15906480301) (lf 15906480301))) (node (node (lf 1433745) (lf 94563771711499) (lf 8191264178321450680342) (lf 1433745)) (node (lf 7449468967) (lf 116555346772008) (lf 7449468967) (lf 7449468967)) (node (lf 51132995624981) (lf 14227767368) (lf 51132995624981) (lf 51132995624981)) (node (lf 9445854496202495295672) (lf 7305793433487435923464) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 116558702747780) (lf 12885426187) (lf 122058139484192) (lf 116558702747780)) (node (lf 35738356244535) (lf 94564040491052) (lf 35738356244535) (lf 35738356244535)) (node (lf 6241869909) (lf 123151745499222) (lf 6241869909) (lf 6241869909)) (node (lf 3490077) (lf 936825693675978764) (lf 3490077) (lf 3490077))) (node (node (lf 4228112407) (lf 16643981319) (lf 909828290939273254) (lf 4228112407)) (node (lf 1026937276495052932) (lf 123151745466420) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 128108474179749) (lf 114361558327376) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195211) (lf 7969687075554907602964) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4899020805) (lf 85771235524636) (lf 1044917583901622294) (lf 4899020805)) (node (lf 32438613270563) (lf 1008900880973791272) (lf 8191327260602071187536) (lf 32438613270563)) (node (lf 7449747535) (lf 112162668904506) (lf 7449747535) (lf 7449747535)) (node (lf 1007667) (lf 6493992579054663139336) (lf 1007667) (lf 1007667))) (node (node (lf 5435957261) (lf 9328721972) (lf 936833390257373210) (lf 5435957261)) (node (lf 11215908654132681342992) (lf 868392) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9002984002601856041108) (lf 1117018059967332424) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16040845503) (lf 7969930263337716285448) (lf 16040845503) (lf 16040845503))) (node (node (lf 2214780937) (lf 1105992) (lf 999910174259494944) (lf 2214780937)) (node (lf 175926223028272) (lf 125355869110316) (lf 175926223028272) (lf 175926223028272)) (node (lf 12913148743045081579550) (lf 123152416637018) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3162411) (lf 828759097855049740) (lf 3162411) (lf 3162411))) (node (node (lf 1335331) (lf 7527046286976412385308) (lf 7453277332776530870314) (lf 1335331)) (node (lf 48933166964805) (lf 1117018059967332404) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407277777095) (lf 828739306377019400) (lf 131407277777095) (lf 131407277777095)) (node (lf 3424599) (lf 828752501322055700) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597573) (lf 3506533) (lf 891813891221798932) (lf 1597573)) (node (lf 29140078370853) (lf 85767947206684) (lf 8560181059691454447664) (lf 29140078370853)) (node (lf 99135754527527676485861384) (lf 136347495497782) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66527500755017) (lf 7674512142180183867400) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 24740957921293) (lf 9060286504) (lf 828759098526138390) (lf 24740957921293)) (node (lf 26941055082509) (lf 123151745204264) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750395977) (lf 116561118134336) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007269) (lf 7231889363602151653384) (lf 2007269) (lf 2007269))) (node (node (lf 5570224147) (lf 116557561364534) (lf 8560172040397571784730) (lf 5570224147)) (node (lf 1387172460461588500) (lf 94565113970732) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 66526426882121) (lf 1008918473831350348) (lf 66526426882121) (lf 66526426882121)) (node (lf 3547567) (lf 8191020978444014092300) (lf 3547567) (lf 3547567))) (node (node (lf 6862900449933387776138) (lf 14227767307) (lf 7969786163542802956324) (lf 6862900449933387776138)) (node (lf 15235326147) (lf 12482723892) (lf 15235326147) (lf 15235326147)) (node (lf 140752589668568) (lf 16643981418) (lf 140752589668568) (lf 140752589668568)) (node (lf 3359031) (lf 7969930265536739541004) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409392645) (lf 3424627) (lf 8191246162823429537812) (lf 1409392645)) (node (lf 56627600613411) (lf 1116978477548503068) (lf 936859785516154954) (lf 56627600613411)) (node (lf 44535388921869) (lf 125351037157430) (lf 44535388921869) (lf 44535388921869)) (node (lf 109412288176133265261609034) (lf 7674521149379438624776) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 6346382602072256233604) (lf 94567328546860) (lf 7453367393773962166294) (lf 6346382602072256233604)) (node (lf 1062946280693907596) (lf 125351037042728) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107603027) (lf 954875276826345544) (lf 6107603027) (lf 6107603027)) (node (lf 1693419988264583256) (lf 891813890416492552) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 3557007381) (lf 918836583665713163) (lf 882802288551657504) (lf 3557007381)) (node (lf 11585104751532957909034) (lf 7822338316140471222316) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 136354476007636) (lf 116555346821204) (lf 136354476007636) (lf 136354476007636)) (node (lf 3227925) (lf 7305604284502109274124) (lf 3227925) (lf 3227925))) (node (node (lf 10537353364) (lf 136347495645195) (lf 7969930278730879074340) (lf 10537353364)) (node (lf 97926090784102505085681668) (lf 112157300195380) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731139018789) (lf 675621316220600340) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473729) (lf 8191029990041315360788) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7231862348606289805445) (lf 3441021) (lf 738672804677025814) (lf 7231862348606289805445)) (node (lf 26940786663433) (lf 10469720092) (lf 7969930296323065118788) (lf 26940786663433)) (node (lf 114912724033677) (lf 125351439925302) (lf 114912724033677) (lf 114912724033677)) (node (lf 13503516619794991923246) (lf 747672307484590088) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1695883) (lf 1008900883591462956) (lf 8560226081394077073430) (lf 1695883)) (node (lf 12819243183) (lf 704552) (lf 12819243183) (lf 12819243183)) (node (lf 51132995510293) (lf 7114244168) (lf 51132995510293) (lf 51132995510293)) (node (lf 1007725) (lf 8191237149027105013768) (lf 1007725) (lf 1007725))) (node (node (lf 3691241495) (lf 9060401224) (lf 891820483057057824) (lf 3691241495)) (node (lf 11732417495893667069982) (lf 11543429164) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6510321741) (lf 1026943867054456918) (lf 6510321741) (lf 6510321741)) (node (lf 3244321) (lf 7305649320498383061004) (lf 3244321) (lf 3244321))) (node (node (lf 12819095707) (lf 774704900767809564) (lf 1071957877524906022) (lf 12819095707)) (node (lf 56630151028807) (lf 136347495612468) (lf 56630151028807) (lf 56630151028807)) (node (lf 9003056068993060733092) (lf 1103490773510832196) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3178833) (lf 747678904554356756) (lf 3178833) (lf 3178833)))) (node (node (node (lf 79174032212100) (lf 918820094950866972) (lf 828752501456273430) (lf 79174032212100)) (node (lf 90067113590792198824411146) (lf 1116987273641295912) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989319) (lf 1008908577555529786) (lf 6375989319) (lf 6375989319)) (node (lf 111830139851395718072385586) (lf 7453223270889304653832) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3288604689) (lf 116557561364532) (lf 828753601236353050) (lf 3288604689)) (node (lf 864788446912544912) (lf 94562832252972) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232775720983) (lf 16643981384) (lf 52232775720983) (lf 52232775720983)) (node (lf 140753462083774) (lf 8560262102494514708488) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 5972959253) (lf 136348502523976) (lf 999917870841004064) (lf 5972959253)) (node (lf 141300197744825) (lf 136350985551916) (lf 141300197744825) (lf 141300197744825)) (node (lf 1843297) (lf 15301640282) (lf 1843297) (lf 1843297)) (node (lf 3309867) (lf 882806691430170636) (lf 3309867) (lf 3309867))) (node (node (lf 2886000675) (lf 8412490002516081475612) (lf 972878685991010346) (lf 2886000675)) (node (lf 57729796874311) (lf 16643981364) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407143526599) (lf 7674476113383164837896) (lf 131407143526599) (lf 131407143526599)) (node (lf 3440987) (lf 7969732111551181389844) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 548869) (lf 3277151) (lf 7453232284685629177876) (lf 548869)) (node (lf 12013838499) (lf 954848888547082268) (lf 909828291610361904) (lf 12013838499)) (node (lf 48933703852101) (lf 1008908577555300406) (lf 48933703852101) (lf 48933703852101)) (node (lf 135805189808295) (lf 5682263782215928414216) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 9664798852) (lf 85767946993675) (lf 6494001593950499291158) (lf 9664798852)) (node (lf 102816082649251) (lf 116553870114856) (lf 102816082649251) (lf 102816082649251)) (node (lf 14966989007) (lf 1116994970223198266) (lf 14966989007) (lf 14966989007)) (node (lf 2023635) (lf 6494001586253917896712) (lf 2023635) (lf 2023635))) (node (node (lf 14026940557) (lf 425995) (lf 7453250302382673575962) (lf 14026940557)) (node (lf 105564995944592) (lf 1008900880973856812) (lf 105564995944592) (lf 105564995944592)) (node (lf 103367511432038939215151174) (lf 116561923440716) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17249018081) (lf 6051198665889813790732) (lf 17249018081) (lf 17249018081))) (node (node (lf 1261056276323024904) (lf 112155958018059) (lf 7453232293481722200100) (lf 1261056276323024904)) (node (lf 140750441922736) (lf 6040240180) (lf 140750441922736) (lf 140750441922736)) (node (lf 12986944728738600517712) (lf 125359358771296) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211569) (lf 1044936278015803404) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335435) (lf 3441003) (lf 7453340371076686266388) (lf 1335435)) (node (lf 88253503491431971867082756) (lf 7527109337371195686940) (lf 891820490707484740) (lf 88253503491431971867082756)) (node (lf 58829979623499) (lf 1026932871938015286) (lf 58829979623499) (lf 58829979623499)) (node (lf 57731139051561) (lf 5682272789415183171592) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 80999653353768227677749252) (lf 116553870016523) (lf 7969786155846221561878) (lf 80999653353768227677749252)) (node (lf 97318390292645) (lf 136347495350312) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396644407632502292496) (lf 1008911876090445888) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8121147447) (lf 8560054936911655288840) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 9328869430) (lf 882795691481792544) (lf 12013707411)) (node (lf 11437512784544503578646) (lf 8486340038001930223660) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510288981) (lf 9150611993433217990732) (lf 6510288981) (lf 6510288981)) (node (lf 3195149) (lf 6124994649384040972300) (lf 3195149) (lf 3195149))) (node (node (lf 1286173) (lf 1106006) (lf 936849888569327652) (lf 1286173)) (node (lf 15235375299) (lf 5771952180) (lf 15235375299) (lf 15235375299)) (node (lf 7181475939) (lf 1103473177297993736) (lf 7181475939) (lf 7181475939)) (node (lf 3440955) (lf 675621310113693716) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630814725) (lf 3408249) (lf 7969930269934786052116) (lf 4630814725)) (node (lf 88859811084653856798556166) (lf 918820093004709916) (lf 1044949475108126800) (lf 88859811084653856798556166)) (node (lf 51132727140365) (lf 123151745499190) (lf 51132727140365) (lf 51132727140365)) (node (lf 7315742797) (lf 693629111553441800) (lf 7315742797) (lf 7315742797))) (node (node (lf 253969) (lf 94567060275244) (lf 7453376400973216923670) (lf 253969)) (node (lf 3288719399) (lf 112156226453544) (lf 3288719399) (lf 3288719399)) (node (lf 6107586627) (lf 112157300195400) (lf 6107586627) (lf 6107586627)) (node (lf 141303956185305) (lf 1044936277747367944) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 83418980840616371454885892) (lf 102260621656075) (lf 1044931877552914464) (lf 83418980840616371454885892)) (node (lf 105015911211163) (lf 112161729380396) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909840411) (lf 9150593983432754987092) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162395) (lf 765688905285763084) (lf 3162395) (lf 3162395))) (node (node (lf 2214846491) (lf 1117018060974129252) (lf 828759099599880230) (lf 2214846491)) (node (lf 125908377247941) (lf 1008922871206674484) (lf 125908377247941) (lf 125908377247941)) (node (lf 107598678076773038304034852) (lf 909809595953266710) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3211591) (lf 6493947549655459119124) (lf 3211591) (lf 3211591)))) (node (node (node (lf 581639) (lf 9060024331) (lf 855766396733489174) (lf 581639)) (node (lf 57727112224777) (lf 126454307012636) (lf 8560289157077627813956) (lf 57727112224777)) (node (lf 1062963875027697804) (lf 16643981366) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 958547) (lf 909801896485847048) (lf 958547) (lf 958547))) (node (node (lf 1695903) (lf 11543863340) (lf 747682203089240090) (lf 1695903)) (node (lf 12819226791) (lf 1035951066443415592) (lf 12819226791) (lf 12819226791)) (node (lf 102762974726248130400518164) (lf 737352) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2007277) (lf 8191246156226359771144) (lf 2007277) (lf 2007277))) (node (node (lf 86871553228934) (lf 123154362794056) (lf 909835981346619424) (lf 86871553228934)) (node (lf 12953575599) (lf 1116987273641672748) (lf 12953575599) (lf 12953575599)) (node (lf 1826911) (lf 125351439925334) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 8560036924712169029644) (lf 3162407) (lf 3162407))) (node (node (lf 999903581552459926) (lf 954848888546983964) (lf 7969885243834116915238) (lf 999903581552459926)) (node (lf 98531217821735768159698950) (lf 136347495645236) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029942616103) (lf 1044949471014486096) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375445) (lf 882786895388737556) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548883) (lf 3440993) (lf 7453250299084138692628) (lf 548883)) (node (lf 15235080355) (lf 1035913683047710748) (lf 7305793455477668479024) (lf 15235080355)) (node (lf 48933166948361) (lf 112155286896694) (lf 48933166948361) (lf 48933166948361)) (node (lf 9076843046387410583718) (lf 6272559592575707807752) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 352267) (lf 85771235967004) (lf 7453232285785140805654) (lf 352267)) (node (lf 837764100167843978) (lf 125351036878888) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 16040714443) (lf 12885491776) (lf 16040714443) (lf 16040714443)) (node (lf 1728691) (lf 7453232278088559411208) (lf 1728691) (lf 1728691))) (node (node (lf 936845489248239752) (lf 4832280583) (lf 882806692369694746) (lf 936845489248239752)) (node (lf 3959873587) (lf 94562832269356) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348821) (lf 1008918473160212556) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195139) (lf 828743704692031500) (lf 3195139) (lf 3195139))) (node (node (lf 50031738724379) (lf 13690830859) (lf 828755800930730020) (lf 50031738724379)) (node (lf 5033746499) (lf 7113982004) (lf 5033746499) (lf 5033746499)) (node (lf 12986944727638820388896) (lf 136354475212896) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3326257) (lf 7969876222341210996748) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1597603) (lf 3244399) (lf 7674728321559367811092) (lf 1597603)) (node (lf 94569074278532) (lf 105563585773596) (lf 1044942878038360132) (lf 94569074278532)) (node (lf 927853687049044106) (lf 1117004865827602486) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 136355080093924) (lf 6272568599774962565128) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 86321394720901) (lf 123151745089547) (lf 936849887629803542) (lf 86321394720901)) (node (lf 130303739125901) (lf 12482723880) (lf 130303739125901) (lf 130303739125901)) (node (lf 123159329751244) (lf 8486511185782886891584) (lf 123159329751244) (lf 123159329751244)) (node (lf 2040055) (lf 7453277314084833198088) (lf 2040055) (lf 2040055))) (node (node (lf 14161207443) (lf 125353386082358) (lf 792724797103849504) (lf 14161207443)) (node (lf 16644571321) (lf 105564659515436) (lf 16644571321) (lf 16644571321)) (node (lf 66526963769417) (lf 136353133035596) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326221) (lf 8559964867118130970636) (lf 3326221) (lf 3326221))) (node (node (lf 18143888187405) (lf 125351037190155) (lf 7453340379872779288612) (lf 18143888187405)) (node (lf 55531042021443) (lf 126450682888244) (lf 55531042021443) (lf 55531042021443)) (node (lf 15369789635) (lf 1103492968507588616) (lf 15369789635) (lf 15369789635)) (node (lf 3211583) (lf 828744804740546580) (lf 3211583) (lf 3211583)))) (node (node (node (lf 13221568645) (lf 3506553) (lf 8560262109091584475156) (lf 13221568645)) (node (lf 1035923583015338118) (lf 8486457122796149047324) (lf 1071984267011932264) (lf 1035923583015338118)) (node (lf 114912724082885) (lf 136347495645238) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315497005) (lf 7305604282303086018568) (lf 7315497005) (lf 7315497005))) (node (node (lf 1187979) (lf 954857684640038923) (lf 8560181045397803286550) (lf 1187979)) (node (lf 4228243499) (lf 13690830888) (lf 4228243499) (lf 4228243499)) (node (lf 116562394103954) (lf 1008922871206674504) (lf 116562394103954) (lf 116562394103954)) (node (lf 9445854497302812360920) (lf 7674701293364533772296) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 954848892909928580) (lf 105562176553024) (lf 111063023042592) (lf 954848892909928580)) (node (lf 104466155389082) (lf 954857686116761644) (lf 104466155389082) (lf 104466155389082)) (node (lf 104576584816600607743361050) (lf 14227947604) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293467) (lf 882782497342226444) (lf 3293467) (lf 3293467))) (node (node (lf 2080595991) (lf 868363) (lf 8560081975002093977638) (lf 2080595991)) (node (lf 1026937276964839618) (lf 14227767348) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 130307497681061) (lf 134703730999328) (lf 130307497681061) (lf 130307497681061)) (node (lf 3342663) (lf 7305604288900155785236) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1630343) (lf 85771235426332) (lf 936831191234117654) (lf 1630343)) (node (lf 10920940892388331913224) (lf 837764092583575592) (lf 8560262136579375169606) (lf 10920940892388331913224)) (node (lf 5436465227) (lf 1008908577555415098) (lf 5436465227) (lf 5436465227)) (node (lf 974899) (lf 1044909887320227848) (lf 974899) (lf 974899))) (node (node (lf 1140957193) (lf 9328574516) (lf 882790193923620890) (lf 1140957193)) (node (lf 35737416605737) (lf 15301640232) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311307415701) (lf 15033172040) (lf 119311307415701) (lf 119311307415701)) (node (lf 17249001663) (lf 8191264170624869285896) (lf 17249001663) (lf 17249001663))) (node (node (lf 2214780949) (lf 126452897726536) (lf 1044943972181000224) (lf 2214780949)) (node (lf 864796144299262110) (lf 123156845821996) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 52232909938767) (lf 136347495776342) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326247) (lf 7453250294686092181516) (lf 3326247) (lf 3326247))) (node (node (lf 4362346513) (lf 10469310492) (lf 8191327237512327004198) (lf 4362346513)) (node (lf 126457663250566) (lf 1117015860944044084) (lf 126457663250566) (lf 126457663250566)) (node (lf 65427854647335) (lf 6124949611188743929864) (lf 65427854647335) (lf 65427854647335)) (node (lf 3490133) (lf 972858889278324756) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1138821) (lf 3391845) (lf 7969786154746709934100) (lf 1138821)) (node (lf 1351717) (lf 918820090991263772) (lf 7674737344151785357360) (lf 1351717)) (node (lf 57729796874249) (lf 126450682888246) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500755045) (lf 7231790284410349322248) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1400971) (lf 9328558120) (lf 828755799991205910) (lf 1400971)) (node (lf 26941055131661) (lf 112155286749224) (lf 26941055131661) (lf 26941055131661)) (node (lf 8781650092566125297862) (lf 8265060184905422045248) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 958549) (lf 8560036922513145774088) (lf 958549) (lf 958549))) (node (node (lf 5570207763) (lf 112159246352438) (lf 1044936278955327514) (lf 5570207763)) (node (lf 1387172460461703204) (lf 94564040228908) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 53332287348809) (lf 1117004865827717196) (lf 53332287348809) (lf 53332287348809)) (node (lf 3318163) (lf 7453151215494289850380) (lf 3318163) (lf 3318163))) (node (node (lf 85232590957989897410068490) (lf 1026937269984591883) (lf 828759099465662500) (lf 85232590957989897410068490)) (node (lf 13356277955) (lf 1026922976333217844) (lf 13356277955) (lf 13356277955)) (node (lf 141302345441489) (lf 136354743648356) (lf 141302345441489) (lf 141302345441489)) (node (lf 3473717) (lf 8560181039900245147660) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 7453376399873705295892) (lf 1409359877)) (node (lf 1026915284114751620) (lf 85767947354140) (lf 999907981276201030) (lf 1026915284114751620)) (node (lf 113263322349706) (lf 1117009263874179126) (lf 113263322349706) (lf 113263322349706)) (node (lf 16644907236) (lf 7231799291609604079624) (lf 16644907236) (lf 16644907236))) (node (node (lf 95118293049477) (lf 1138728) (lf 7453340372176197894166) (lf 95118293049477)) (node (lf 130303739076749) (lf 112155286896680) (lf 130303739076749) (lf 130303739076749)) (node (lf 123159329734800) (lf 12885770304) (lf 123159329734800) (lf 123159329734800)) (node (lf 66528440295513) (lf 8560081958509419560968) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1220629) (lf 1138742) (lf 972868784883023904) (lf 1220629)) (node (lf 1531963) (lf 94565114118188) (lf 1531963) (lf 1531963)) (node (lf 136904298930389) (lf 1117009263874195540) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260687) (lf 828747003226963980) (lf 3260687) (lf 3260687))) (node (node (lf 10478164982626875768844) (lf 737291) (lf 7674737337554715590692) (lf 10478164982626875768844)) (node (lf 55531042054213) (lf 954875276826345524) (lf 55531042054213) (lf 55531042054213)) (node (lf 1035953273856082082) (lf 1103463281961631756) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3375425) (lf 7453160227091591118868) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074183301) (lf 3375485) (lf 7453178242589612261398) (lf 11074183301)) (node (lf 26940786663461) (lf 10469687324) (lf 7674755369545411149892) (lf 26940786663461)) (node (lf 112713566560397) (lf 15033172022) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307430383788) (lf 8191047997842755108872) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1695889) (lf 94567328825388) (lf 8560199059796312801302) (lf 1695889)) (node (lf 7449600047) (lf 14227767336) (lf 7449600047) (lf 7449600047)) (node (lf 51133264076869) (lf 1117009263874179144) (lf 51133264076869) (lf 51133264076869)) (node (lf 1007723) (lf 7453367386077380771848) (lf 1007723) (lf 1007723))) (node (node (lf 1237015) (lf 112155286896651) (lf 127555697704992) (lf 1237015)) (node (lf 35738356211743) (lf 1008900880974135340) (lf 35738356211743) (lf 35738356211743)) (node (lf 6241869901) (lf 7114276950) (lf 6241869901) (lf 6241869901)) (node (lf 3522845) (lf 972854491231813644) (lf 3522845) (lf 3522845))) (node (node (lf 6375596055) (lf 16644104312) (lf 936849888703545382) (lf 6375596055)) (node (lf 1026937276964839556) (lf 125351037157428) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 130307497435301) (lf 118759604838488) (lf 130307497435301) (lf 130307497435301)) (node (lf 3244363) (lf 8191048004439824875540) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2751602697) (lf 85771235541020) (lf 1071939182068498454) (lf 2751602697)) (node (lf 58827831877675) (lf 1035922479140667432) (lf 8560262142076933308496) (lf 58827831877675)) (node (lf 5302214727) (lf 954865381624414266) (lf 5302214727) (lf 5302214727)) (node (lf 811091) (lf 828752500516749320) (lf 811091) (lf 811091))) (node (node (lf 2214731785) (lf 112155286732811) (lf 972862187813208090) (lf 2214731785)) (node (lf 11215908654132681310224) (lf 16643981352) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1098995421161226388) (lf 15435874376) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140753999085790) (lf 8191291192222633558024) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 5972959255) (lf 589835) (lf 1071967769371164704) (lf 5972959255)) (node (lf 175926223028256) (lf 9150611975841031946284) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101321423) (lf 15033172058) (lf 15101321423) (lf 15101321423)) (node (lf 3195179) (lf 7305703363693911605260) (lf 3195179) (lf 3195179))) (node (node (lf 2617548835) (lf 7822194192156302082076) (lf 8560081977201117233194) (lf 2617548835)) (node (lf 57729259987013) (lf 15435874356) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407277777063) (lf 7231754255613330292744) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490135) (lf 7305649324896429572116) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204359) (lf 3539301) (lf 909828289731313684) (lf 1204359)) (node (lf 55528357437477) (lf 1008892084880850972) (lf 7969930285327948841008) (lf 55528357437477)) (node (lf 1663051) (lf 954875276826345526) (lf 1663051) (lf 1663051)) (node (lf 66527500754985) (lf 7969660047360073564168) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 42333143965709) (lf 4832165899) (lf 7231916392896497319958) (lf 42333143965709)) (node (lf 11068262641749675245580) (lf 125351036895272) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 53331750395921) (lf 1008911876090413120) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007253) (lf 7305676339897124077576) (lf 2007253) (lf 2007253))) (node (node (lf 3422773267) (lf 9060401206) (lf 8560226083593100328986) (lf 3422773267)) (node (lf 30239992635415) (lf 11543167020) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973401673) (lf 123158993305676) (lf 5973401673) (lf 5973401673)) (node (lf 3178761) (lf 8559955859918876213260) (lf 3178761) (lf 3178761))) (node (node (lf 711654513434574986) (lf 6040502283) (lf 8560081973902582349860) (lf 711654513434574986)) (node (lf 13624729795) (lf 1116994970222805044) (lf 13624729795) (lf 13624729795)) (node (lf 140752589668560) (lf 666607519493423112) (lf 140752589668560) (lf 140752589668560)) (node (lf 3408183) (lf 8560226075896518934540) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483134469) (lf 3506547) (lf 8560181044298291658772) (lf 2483134469)) (node (lf 56628003282983) (lf 7822338307344378200092) (lf 972888582535184458) (lf 56628003282983)) (node (lf 42336231399437) (lf 126450683002934) (lf 42336231399437) (lf 42336231399437)) (node (lf 109412288176133265261609002) (lf 7969669054559328321544) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 7526974222789667537028) (lf 94567060127788) (lf 7674728322658879438870) (lf 7526974222789667537028)) (node (lf 1062944631225090188) (lf 7114129448) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5704933443) (lf 112155958018120) (lf 5704933443) (lf 5704933443)) (node (lf 1693419988130267224) (lf 909828288926007304) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 5704491029) (lf 954865381221548043) (lf 891809487940616224) (lf 5704491029)) (node (lf 11585104751532957909018) (lf 918828888023990316) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16644776148) (lf 14227816532) (lf 16644776148) (lf 16644776148)) (node (lf 3227927) (lf 7453178237092054122508) (lf 3227927) (lf 3227927))) (node (node (lf 10537353356) (lf 15033491552) (lf 8560226089090658467876) (lf 10537353356)) (node (lf 97926681079912863791333380) (lf 13690830900) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076773038304280644) (lf 693635714730115092) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522881) (lf 8559964871516177481748) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1105927) (lf 3473789) (lf 747680004065984534) (lf 1105927)) (node (lf 57727649128487) (lf 8412724189696705167388) (lf 8191291225207982391364) (lf 57727649128487)) (node (lf 130306155323533) (lf 15301640246) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911055) (lf 792708304429383688) (lf 16040911055) (lf 16040911055))) (node (node (lf 1302663) (lf 1008900880973791243) (lf 8191327228716233981974) (lf 1302663)) (node (lf 16040468655) (lf 123151745499176) (lf 16040468655) (lf 16040468655)) (node (lf 102762974726248130400632900) (lf 704584) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1007709) (lf 8560172030501967134728) (lf 1007709) (lf 1007709))) (node (node (lf 5838725143) (lf 9328836680) (lf 936856480001851424) (lf 5838725143)) (node (lf 11732412989545260630046) (lf 1116987273641639980) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6510321693) (lf 1035951066443415638) (lf 6510321693) (lf 6510321693)) (node (lf 3277089) (lf 7453223273088327909388) (lf 3277089) (lf 3277089))) (node (node (lf 14966579355) (lf 85765396955164) (lf 7453340380972290916390) (lf 14966579355)) (node (lf 56630687899719) (lf 123151745499188) (lf 56630687899719) (lf 56630687899719)) (node (lf 9003074083391570215076) (lf 1103500669115629636) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211601) (lf 765693303332274196) (lf 3211601) (lf 3211601)))) (node (node (node (lf 79174032212100) (lf 918820090991050763) (lf 7231862349700968775702) (lf 79174032212100)) (node (lf 90068884478223274941366282) (lf 3624304680) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731143) (lf 102261695660090) (lf 7449731143) (lf 7449731143)) (node (lf 2023669) (lf 7674584199774221926408) (lf 2023669) (lf 2023669))) (node (node (lf 5436088337) (lf 9060401204) (lf 7453232287984164061210) (lf 5436088337)) (node (lf 105564995961004) (lf 918828887084269612) (lf 105564995961004) (lf 105564995961004)) (node (lf 48934106488855) (lf 954875277229064268) (lf 48934106488855) (lf 48934106488855)) (node (lf 135255903944894) (lf 8560289124092278980616) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 5972860937) (lf 136347495497739) (lf 1044953867785797664) (lf 5972860937)) (node (lf 141300197695665) (lf 4832280628) (lf 141300197695665) (lf 141300197695665)) (node (lf 53332690018385) (lf 868442) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375405) (lf 891813890684928012) (lf 3375405) (lf 3375405))) (node (node (lf 3422871587) (lf 94568469331996) (lf 1044936280029069354) (lf 3422871587)) (node (lf 44535120453641) (lf 102259413696566) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407143526567) (lf 7969624018563054534664) (lf 131407143526567) (lf 131407143526567)) (node (lf 3473755) (lf 8560027921910960783380) (lf 3473755) (lf 3473755)))))))
set_option maxRecDepth 524288 in
private def p33073 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ca439853e58f8a1c7a124c24901994f8e166933a8fab21543ea53e1812e0b640754433813210ca9efc061019a1cc4429871f00f6001499e4437813210da9eec06d05b603aa9edc0d701d20c029ecc6ad253d4d769ae835aa7af00d405553d581ae0c1239ac73501994f4e04b82e5052200bc24784368e6b1cd49bb807a8e771cec06653d189de150a9e7c0d301ca0c029e6c583256d4f2e39880cca67b4cf412353c1a78203329e4c0cd0e62214c3c282f69077216c41d867ca78f015c0a653c586720d629e1c37305ed4d761b8830484934d7412453c18e6e1ec641887b0a77f0a4c17e534d802603349a6870ea77b20243be53bb82464eda9dcc0e909694ede03581e302d105ae035816aa76b0dec182476d8eda03329d9c205045d4ec639980cca69f0ce4066934f03214ade06684a9256e1cc29d7c7bb06f14eb61988384a70b015c9c253ab8d6a0cc29d4c123270509f619c827ca74f154c26185690a954e7e072939ea74b023c13e53a385de0de23d2c85b0f494e86418877aa73f034c18252bb80d2012c95d539d8d9a0cd29cdc7e50f6a1cba1f4c06f090a0e5c1f453998efa2024396536f81260414158936e8f7721243dd47178e2e1f9238ac77d0026202438a424d85b609329cbc6bb272b1b8c423885b10b11dc641b8770a7271b34198535f81a6037c9af539180d64e3e091816a8d7b1a4c25e852d0aaa1af29c6c4b70b111fee42d87faa7171a9c35d832504be0dd2424c84b10911ce639c80cc8fd3216c3f452db8d320c3418c47758eea4b6c1785389861a0c5a9c3c48901d51d9e0818766a70b080c11753718d324dc29c1c06b03c2059a9b8c30d26e14e06066934d0eed4dfe4298774a6fb0134974537b90861daa9bcc1e102d94dde421872082db01ac0b6537580d2012c041537386e20bda39fc063019a1cfc0b25371862e1c6c19f47a390ca1e8a9b0c77726c20bca393c8550e4d4cde99b82f2a53f19f4371929f10714d1633e934510294dbe02980bca6db21543bb535da6ba1daa9adc06526d11f3e06680a90edb1cc442987248ecf024c02480bc8e331f3c38bc0cd0e321cea386c7670eda1c3438b871f0f9a4d6a9b5c73501994d6e9ad807a8f93210c3e4536983fa091a9b3c38f0a060f9a9b2c04d25714d8e05382f10e4e4d8642a8786a6bf012c03e473f8e7e4d7642187348f1b1c5c3c6535b800e0f8a9acc22116154d5e173935580da09329a9c8310e994d461108d5ca68f4d1c3b3474990aa1d223e2c8530f894d3e3a4934d90aa1cca0d0c09503414d2e081807ca693048c0b3534790a61c7a9a2c865107108e604b8238a597026496553438e2e1db29a0c04900f9209642d8824a67f0b740828300a67b1db406687170e7108e6171828c846308c400d8238a67707f4122533985e24cde066878510a61cc299ac06d05ce080c126533389de054a998c06f072e0fb2991c01d005e08ba42bc04f00fd1e8642b86e2834b02540d2471d8e3a1e8238dd3230f45083e106820f0d211af627087ef0d7a1c6c427532f8d3e1ba2996c18f03654c4e98987a2a657211c3c9c85b0f254ca638687dd09494c9e1038030a64b07c41bb47b78f6e1e76432879ca64721943c847958632082637182090f294c8634986bca63f0584193531d86160904192483d907a19f23a9c7530fd7212c3f5531b8d5e1be298cc1310d211d1638d8744a62f01e428f8e3ea62b1f9c3fcc8650ff14c4e4328844a6231f9c3f9c8650fe54c3e1a6834f06220a2a986c7532617212c3ca5309805600b42db530784260b941455305816606fa981c6ad0a364c060b08508a5ff0b8c14452fd85c20a2a97dc651078e118a97cc6b925ef161c25bc8491096203a257c4af01ae12da97ac69d09e14bce38086d0a5e31a5c28884bb09bd4bbe00c802d07a14bb61a68351012e0814171828aa5d70d941a652e980d2020a973c127029910be1cf842ea5cb0264245839f086d4b8e091814ca5c34b8477a83fd1dc91b5638386d4a5c34b4c77c84011dc54b7e0a6802b04694b76179876725b7214c3c252d981a64b5e06b857aa5ab1c1437452d388260fec77452d180de0fa22fcc5f30bf21a42967c0dd01c600c2966c6e310320826425885c840f081c1048690a597123421b52c98d9a150a963c65516e94b1624a80eaa58704a4267480390a6200a960c69b0d5e1b4a95fc48709694af603492bb8212020295cc06901014ade42987dca56b1abc359862e885f0264245842ea567165437452b18e161ba2956c09907324ab2957c069090a0faa03fc069021601fa956c44f090610ba955c48507d14aa6371837510b2216c3dc52a78d4e14cc35e52a58aae1b64213864725471524950c6e30ff24a7e4328856a53b0b94146529b8d261aec2e09299908e205e42d8816a52f0a8494ac6e30f0620dc42f52938caa1ba2948c6d90aae109c2a7528f8aa6152a946c6930d4a148435e528b8266067a944c68b0d0e183c30482e904994a169428d45250f144c6b152858a32149469a52838d2618a429786bea5031a4c35386bca4ff132c2668030a4fb1a4c35e866f062d32ce36d830f06aa0cf212ac20b05c2095264fc5530db215a42618548991b327c28c851d1919327e645852f193d32966528c110a5e30ea652c5190a3a3052648cca51966145c648426b848209aa35cc6930d71) (ReplayFast.packedGroup 6 0xc7634c831c89c71a5c27144e78d2e139a272c69709c9138634b84e0862f1a6418b4283811e0a0a215c09108551aee34986ba867b1b6c19e454f8db2153a2a5c6d90a9520ce36c928e86831b6c1a0433f8db60cfa35fc6930d7d137e34b84de8b8f1a542e345bf8d2a16fa2e0c6950b8120c6425883c8feb212c3fa481990962062416c85b10b11d4642d87508e23210c3884821908620823b1c8430ec51cf6421873c9027214c9e547c190a620b23dfc7c10f7d1eb63e087ac8f371f043cd47738f821dca3abc7c10ead204640988109003204c40047f790261fda3f7c8130fdd1f6e40987da8eab204c3aa4829906e20a23ecc8370fb11f4e41b87d2903720dc40d471390ca1c4a411c86510451ed63da883490171ed440547e58f6a1f92404c80910651d964048764900f20c4403475f90621d7a387c8550e1d1f0e42a87c28dc7218c371485d90c21b8a42cc8590dc5210642f86e2907f2174371467d908219f241cc83f0cf91c4e41c867c80271c4c00947118e22004a387c70f00250d6619c81d1059e0d628c9c06527c501f60e3807c849b01b412651198d324e2285bc6d9274d1e1e04b93068f07025c97e477d812e4bfa3bbc69b25e51b5634d86d48eeb1944963476b80ae4b9a3a7c06f2555031604980c48183024c06045db8d3a176a218c099086110d604c843484a301b4128424f80da093a129c06d04a50a4604b82908513025c144428b812e0a2a146c09705190a3e04b828e8d9f1a6c36744f38d3e13ca042c069010902fe04980be817b024c05e40c38126030a0b4c06b02d1176634e85d88bc31a742f045dd8d3a17722efc69d0bbd13e634f84f889eb1a7c27a44f18d3e13c227bc69f09ed1b4634d86d08da71a6c3694733812a4a2a0cfc095033d067604a819c834702540d143ed80de0fb21f7c06f07dd1c86085936484ab01b412a43eb88be1ba21aec7030dd100de1ae803723be483488c9201058e02340fe915b01fa0fac7c48297035609fc3be88090e5a029c019803525d23b321f5d15b216e3b340bd9391204d0a063ba827e82cf194437440cd80d64d2201bc35d006e44348e591f5011a074419c82d303fa0a0c3be88090e9e450403e9391202501f604681150352064201bc07d06ba00dc750913b02f64e448074083906e1e0a01bc07d06ba01ac04180371ca243cc0bd938f1fa100de0358037271e059a01bc2c9011e07f419c82830eee2154399877910861dac390871103a2019408a934b0352399c07c825d006e03349b4801300f611b42f1838b07b60fac8b341678592023c0fe833905061ddc42a87871c363fac07c825d2785020e0358e8f226605ec9c7900680fb0d74035807d221a472c8fa808d03a20ce416981fd05061df4404874f216e3de40b3914103564d2c08a80832025059e0468111024606440d6901280fb0d74164828100fa441c046913b01fa0dcc85b8f6f03564ba4019804d2326095c14e936281074d7c0b3407d859201ac04781fd216e01f479f90f3052e09fc3bb88550f0e0bc412b90fb009a020a03ec2c903fa500c03592e304ae059c069935f00fa4f14026934b022a3fe2a01c11102464d2c9e2d3c5035606a478b53c59ea606b47f552e38592023c0fe833905061ddc42a878725c60a5c7a980fd27854b8e164808f06720a0c3bb88550f0e0bc47a980f3278206b4971804b1fd54f06047833905061df4404872d2696000c05342f185920bc2971c1a71ea606b49718fea85e303f41b982f0a697023c0e88339280a0642140c2c9238a43fc04781d1067244cc07e90b71eca0a5c0d582810efa2024396874f278142de024806b269515be385929286bb15bc1ae91df241a446490082c7011a07f48ad80fd27e63e2414b81ab04fe1df4404872d014e1ebe01992e886bb0d7488691cb23ea428c04681d10672046416981fd06420a0c3bb877d10aa20243d7874f278a06440f4914086bb0b249f990b706ba42647b7832128064df48c9540381e601940fb8257053a4b74122435d8592023c0fe835d20ae3cac0e8833901e60a5c141877d10121cb43a7906d03564f06053800303210d760fe808f0592075419093c11e7e43cc14b837304fe1ddc42a87af06b94f0619081d503fa023c164833905061ddc42a87af278a0dc41b9933b8656453a85bc2c9238a43fc8478f65011e074419c8119052e0a043be88090e9e50340c847b38caa118a2b7c56f1d9a1d0685b817522b5065e04681968adf4ceca0541658ade05943a087b306bd15be2b793c106bd4cee169933b0642415c8518e3b2132023412e80f9067207f4141877710aa1e1c9e1906ca6774cec728905702ea43ca99dc2d300ca02340e89409067207f414187790eee210c42a876b0f5e4cec9e2940306e20caaa06c1ab2265502e747908f02ea44ca1f8c06f07e1502684c8ea1280f05d489d4197832e50163a68282a7431b342a0474da7421d323d9c8090f65500e903825d1d7d1d1e39288530e8d500604580f3053a00fc05353ff857e4ff60828304a7f7088494d53f984064fde1749354a7eb080c1195381a7020a0a95ec04d25794a7604b929ca6730a7407993388e6f1cdc06653f3809201a49a553f181a6037c04253ef821a121407553ed821a121c07553eb8042006c03e53e98eda02aa043c04f010d4f9e16f8304a653041c0e14731819a)) (q (ReplayFast.packedGroup 6 0x4fcc75f817b02ea407c9d490ac8ed70e5c140c49125a102b601b8281015a47d48a0910d0ed63aba886cf7923960b348869141035603c4851937d2335428e14c92fea10300d407792fc815b0a0401b8e7d058e420405691071e7e07f48518fd12752415c8bb81751ca145de16391071e7e07f485193751fa1428e07e81af007a428a056c0ad22ee05ec0ba900f275242628e2c30d067945de16381fd22ee00d485e517782f63c5c9d481751e5502b60568ea122ee42649c1801925d145de0b79375201d1ebe22280a8815b471401980ad25d245da056d1c5006607f407e82c702de05dc3d78dfb1c363bb414b81ab008209fc76b93bd09de1cb40a980ad005a10e41e851c583fa0b1c85e8dfb238a4de479551c5858e07f485e816f26ea3c5a8bbcdfb1c7600f49d48e1aa17b03f40d590a3852e4bf2840d0f3267644ea809c3d50ca2119a779c4bb26d139f687f930723890a0601b93f305023abc3b591409b9f17546d7c3d3005e08d23b5c17b02ea404c9d490a287d717541bec6cd0c6d0a069f9803705023a841be900f2752501c84c437d82f644ea140d3f3006e4dcc140810707d6095c12e825f1cfa36bc7288ef100a64cec9d893a91c7605dc77686cd066a0df49c4471f856e1ba21f5d3f3006e373c8bb82811b9e03f49b980371de64f249d4818102ea434c9d48051020e12649b0829301824f5c1f54281a6e64fcc01b828101a61c7c12b825d04be39f46d78e671de2014c9cc8e1b275238ec0bb876b1dda02c43668231066a174c6e4c37d0dd11c7e9f980371b9e45dc1408dcf26e600dc38f8ef28e470e5c968471f81da07f43918051275206040ba8dc921a2434c970908126c20a4c9bf90bd00761c7c9c990d68e3f03b406980d5058a105c38f807aa6ff13bc0a9802b046e175c9f45363846e4b7e01783d28e47034c0bd817502da3eda38fc71f26fe1c8a140d37303fa0194162808f27e6024c01b828104ae097412f8e7d1ca23bac77880532676071c080940310261ce43ac93bd04fe0a4c17780bd034e07cc2be858527423bb2140d3f3006e373c14091779ca205ec7e893a902ea415a140cdcf26e600dc7798281003201449c1817b02ea3eda140c0fd03fa023c8bb93c9275206040ba8dc921a61b349709081066a0dc41be92df05014d2e366853ea2ef45dc9d4934b02ea435a9a5d3a9038e03f40fe8065058a023c049817521a2105c9a58293018210e4398846d08e211d423990c721b24d8c86a53c982f605d49bc8fb6a2ef45dc14993709b9f373c87952dd858e179c96e8246a6e74c1c87f53398b2212d2779d33b260e00dc99c80d501a6040c0838eeb01fa071c0fe8065058a023c7798739277a1e34141833726e60dba779c47308ea3bbc37a8ef2a67300dc983933b27924ea49e58e3b01fa071c0bb8eed26723bac6d7805126c20a4c9f780c0a67336bc028809303fa0194162808f28061ce49de827f05260a540608e7d26724f8aa01c46d08e611c423a8eef1dc23bcc9b1c1e500de4d8a9e5c05125714e660b79398a6ff1e349b9937ea7934fcc9d8ce1b02de4de471d53a7a74e0dba9b8c1bd01794cee9838dcf04ae0974733937d2251373e98381fd267603e46e793711ea54dfe0fe937f05064db619b836ea2ef03e49b04dcfa67603e4983803727963fac8a78dcf01aa034c0839171275241b40e781fd00ca0b14047936d05060cdc1b7837122ee4f229b6d36d22ee4ec26e7c037260e4cec9e58feb275241b40bc8dcf22e54fbe22f93e9a7ae1ba26e7c0511b9e03e49b08293052a030489493d727c71ba4328823086770cec94f53d786fa1b2c19753cb82e24de4836474d83221d3414153c3a2e245de23a847322ee1bd48ba53c1840e08da9b4c7130f214cee98381fd011e4da47a9829701e64cea8c9d1930ef14e269c486e8a74f0bac37b539982da38ea9c7c38d07c54e2615b845f01814cee140837126754dc614b934aa6d34fcc73352e1858a0a549705367a59a17121f5cdc907d643429b1c2eb01d54d860fe934b858a4b829a4c5d507a94d063fc85488ed721643b5814d0b9a04a434886c306614c1e8998037260e3a3c0bd9007275205d4847533d8e3a19f299cc37d0e020cba983d13327e63d940d582c5226603f47b2829725fe4df48c352ff807e07e497ec0a7273209fa979c6e30f7e0dda1cec39d07361a42973c70125814b8e3ce8790a5c34d8413f52df8dd20a4c2e98230a5a7012c95c52c7835a4a2a955c2c704ae4806079803f053a48028c9d37b23254a3e3668634a5170454431416583b20592140c2c50501483616793c0a403022c9b14c9181164ce2646c08b27d12196032933c84930194124470d80ce1c32431c2cf269509f6047827c90c30b249e1485f88f24d9a42dc61525c1216602b92de90ab3234648408180de0202429c1092681212e03793ee9087022c9eb483d8db64dc241bc057045d20d620a92d280f7018403d46418dae190231fc6d70c7d18f636b863c8aa31b642a8454d8db215322a4c6d90a91170e34a85c28b8b1a542e24191811a0642122c065048902ae04580aa84ff023c13f4193811a064a1f1c06707c5029e04580a687c3019c1f043e780ce0f9a1f2c06707c90656046819484970194125424780ca091a214c091085102a604580a8815b022c056431b8d320c6a18cc6990631) (ReplayFast.packedGroup 6 0x4b6a863c513203e1382856c80d0b0d415e1d584f0a04f16c4018501f8fde213c9905007811a024439684bd0ffa3fe63f584e08fbf1f0c3ef4feb908e4c827e8c69d02cd3e6e0a584f69f3316c42d780309f2714942708f2b826e070a396c5550e591eee3dd83769d9b130c2a84e8f828606d26e5c5130ec5371e414884090c70d4c1bb48538dc619a4990484ba72a1ae23d8c30d06811dee048808f0e811d8e9ca93208e9b42dc3fe884926411d062d386408e5b12f42a7444780ca1f343e4934326d60024123435f812211ec409435b803208ba1acc433086e0e6423542fd80ae08d2141c3e327ca01ea13fc69d0469089e0f79219081e483a0f7c3f90806484a0f3cf9b0bda3e4a0cbc2df02cb12243314121812a15dc075801f033d02b632a846880e70b741804033806601cc9b68ea1227605ec0ba900f2722426203bc30101d212c2039c0331d1e048407680ad00ee03dc07d807301de45c47a9914f21e60b340fe8165032e4e448364197832e4f5c8ad4197859a07f419c832123250596879928b1fd605948ad938325fa04b41a84165822a0ce44318283034e04f43bc936f0ec644a41138293017a031e00c816a815b048401980ad1ca243cc03480f110a63cfa056c1211d1e00cc0568165018e3afc09080ed25a5031e06382cd03fa4aec73381ef032e38ec9d492e11d99065e95d835927ae3b320b2c2cd03fa1d340b280ed257201249cc416580d203b442993c522ee4e22056c12100663e640b280ad01fe3baa0b2ce67015a3e62090cff9024243cc0bd81751fa24e4482b41219ff23a3c019901f024205949d482dd27c605d49e590ac82cb00cc7478ff90242407c0b28196839f04341804197832e4e440f34197819a47d408682cd03fa01943a08339230e0a0c23693bd0e5a065c0ba90d5090211f486c90c705be212c04984b11e5610e401a81ab0151065e19c82cd03fa0194047906d21fe45d20b2d1f500663a3c7fc8121203e065c0f1874103fa0b34072936106720a0c3bd87b102c9065e066848723ea1d041af818102ea434c2c8857a82430b340fe8065011e048416e819701a607140f081e504fe05d48569007039d09fe16e808f269e453c0e7c73906f60bf20cbc121203e065c06682dd059a07f4032808f039e0d6c0ba90ad200e09fa1adc2dd059a07f4032808f269e453c13fc73906f64cea0cbd01f2776048416e82cd03fa019404781cf032e1ce49de827f0526111c0ba835b2159111e0fe82cd011e019439c93bd04fe0a4c16e914f06b70dec17f4197a78605d437a91328243407c9c8901f024247d416681fd0e820ce4141877b0f624e7c0b2c37106b5048606691f5059a07f4032808f0e820ce48c38121200e04640ba8321032e05948ba412183fa0b343a0833905064ef4396877b26a647d4032918708da159c813837106be05d40f490d11b96371c8998863032a11c416f80030242431c8d781051e564834054829b088e4a8a8d7c06f01d6024c8d78f2a86bf07f4166833905061dec3d8906d06420d7a813c2cd03fa4b8280fc1fd059a409c195901ea69f45c42399174a04f407c1b8837b23ea409c970c33905061dec3d8835aa03f407c0bd914ea04f409c0bd915aa5174a2c836817b1f6d4a2e0b881751fd546be9df920c85fb4ef417e5133a1a211d486c50a381260702803d0d108e643527fcce8f059a07f40198ff91ca2399c3a68ebf1ca2401c08690a322ee3b32851d007059a071c0fe833906b20a0c71d877b0f620b34091908f021a4d72847c0e502d1401e75f8eeb200e3b3416e82cd038e07f41bd93a91c7604648bb80d3020a37ec0d592e0a00f071c0fe8065230e11cc7778359277638ea1acc1fd059a0ce4141877b0f620464190886303d20d623a6ce67038e386c9bf816f0e9a4a2a7fcce8f059a00cc7fc92bb21453fe608492d3257a0b340fe908f257a04240348853278a3fe48bb9006a1f74fcc0dd50a3a57a43cc7e890fb015a3cfc0d790a2a11f4fcc9e2908ea1ff04641908165032d423e7c090a32349401e7c490a3235d3fe64318ff9022a428c78b4e8fa1fe3a3c899817b02ea401c9c8908ea60f0e8c1d08690a3bf023c167934ea1ff00cc95d90fea30f023c1678339270143fe01992bd230e07e408490ff200e0454899816f0352423c431930723bd4d1e9a38246a7c7453c9ebc2dd27970dec9b053c9873a0f429d8c48507e13e669d880f101fe3e629d8cf5301ea45c29cccf8101e2453a9c9c8310ffa15229c4d389022a218c7c480f122b54e267f580f11e2d4a2e766928b1c35464e8c98282a6ff386c0d48e66a6e74dec122536d821202129b0c10d06094cee9de827f05260bfa963c02b02994b163f284a89ff33d7c9638ff88e9b38ec75f93a925fa386c19b81150e990bf696282fca60f4e0c97fc01925714bf60f082dd06f60dba0e7c1c7039e41b2970d36d0e994b16149827ea40f0b7c17e51fb85be0c028fac1d1038e456a8e5c10d0961466e0f2836ea2ef0dec16e8304a2830d8c075511185ba07949f64e7d83ca39f2056c06910a500ce0568033240d443602d83d0a17b05a401692d0806702b401991faa103091c00883e29d5f12441f84e7d85d64b1201bc49107dd00ce05691111cfa07f41638037052e02b499d81ab217a420401992e91d7d00de0569111015a3e0499d80ad006e))) (q (q (ReplayFast.packedGroup 6 0x3e947db854711b50276437905321ce0274442888f04ee025c0b09096813b21bc3859053013a063c9608025002e14dc0a7941e867b02640498029002e404c232409d90de1c2c873809d067a09dc4da409d86a62504829809c867b0c3c19e87a70fd61abc36989a10a6e26542b6c563027e50ca14dc29b13b509d635585a9253d06361a986f881430a747b44033853600cc4ed4089843e171a019d05300660224437888501ba036404a89a10af62642019c08910de02840c689a11282026404a80970066151c04a89a5122a22120c6c9a111ae025c04a8277110a063c88140a190de1c2435786d10ace024c04a81c10e121a6c374886f01ba036c36980a10cc61bda050c0dd019e0264049862d0cae12d447384ef08c90226437870901121abc36886d30a761a6c04c8093004a009c04a81c10dd2251427584ef08ca0c5434885c90cad02760128017029a21e2044c0dd01b215ec49b886f21ce00a404a92d11372058482a8089111615a4444408983a602640498089012e063c0c688db10da26ac2b681eb20c23c94836906b04e609d404e80a1071e4d324dcc161216526460c79114928b037406784b49283036c013935491cf03740678099012600a400b88e701ba033c04c80930ca25062473c4b507aa1192449c3150d211eb69cc8588853724dc873886f11ce414c44989b90d26036c0498097004e02542ac818f061e1b6c8818f3720aa0a6c37187ad067e0c849aa90fc925b1fbc26f4927884e327a490c57b0df924767f18fc903563c3a48ac1eb21d5242e18c88978f362144990487990f23d3419c8896920b024c04b82bd0572194ca1049018b8223f640d879691e30c2c09e831891df0c2c18c489b9fb606ac7834425884210949a64897812602547918f4c9107082488c487b8b4e1702437c86f066121e604b942310f206ac0d68fde90f3508c04980971e1606a47a3486fa0a621ba43bc4bd09c121d609b81c090df439c441887510de21dc09e88ee90ef005c06792b9027a23c444b8905031e21dc0b0890090ef0254713807911e921be00b80cf257221dc43788fd110a058498b887a90eb009400b814d21ce025c04a889b10ee21e443a830f06321e443ce8885061e3eaa47ec88901ba036429b887b110a15ec445807902c215a4720489b9136009400b814d21ce024c04a8945286a226e4418025002e053406792b921ce024c04a890b11de226ca1b830d06321e643a2875511fa156449348fd91fa24540f58175125a14dc70f4915831201e448a48fd82ee06cc0c789269107220c4a0890b10ee23bc48e830d06321e643f7856328662482441c883027e04f447e488390ea0504441494192823f942b18555111125060128017029a439c04b8095128223f418783190f221e744c88fab8d5a05847d583269fcb009400b814d01b6009c9aa80cf2572439c04b8095287221e443a886f061e0c643c887990f3a1fbc7f2943b1c0a0584442543b861e05d40c08fab064e19b42704fe59fba38247d3832104ba3f941bd8fe0a873009400b814d21ce50d40498095128b50dc0b08944a86b009400b814d286950de7d28f0103563e9aa1ad0e701b6009c9aa830f012e0254a1b83190f2250d47d58161064226840c78fc29f573eac19c8fa4a86f02544828901031e05847d25435861e1e743d1833f031e268498fc6ad263d50ce25d851509c150c62b186ad02c2145409f850926221382a17c55d107d50b62138640a8571384a14c319284f1e6c3f85053812602540df4f33802e009c1174f239e660c847d29053035e3c8a873c0d9004a05a2799c093012a439c7e181af1e655096420881b0b7d508e0498097012a3cd487481af1f89508600b8027046950766e3863ea8271b6c416540f8db6503a4e2c9c50c8a27427a6c093012a3ce67a68f38a1db1a9ca0e4f4da8263f940d68f4c9e733ce487654158f365052a0fc093012a43ac79b81af1f915076193871da6421c74428541b909e4a02a0cc4b508cd505e1868794a5c71a9c187831925c60c9a7a0c1af03523d027fccff9107d44ce89984dea82b214435d4f399f9606bc79c5413835206ac7884f57835a3d5aa08c0550181503e32482770f421e8c19e42118422084c34845858bda0f922c0c5810b0a3bdaa06c051020a0aa4060540b83ba0d1c0ce445588aa1ba2a04d0210816406aa03c49307dd50163118cf6a8074a6435d53ef8b4e17129f4d38901d602541a853e5887a10ec78953e38aae4f5e34993cba72a4a029e2c32b0da54f0e20a840b21814efe02b8152a77b18141275399902221729c4c09705c603aa9c0c45f22e14dfe09881a4a6df016c2ea8234a6bb11fc2f283e2a69f03a406b93eb049d04ae0ed812b02d145de2459176a67707741a382e306dd203e2ad8587101a203c3f4884909ce13841fb866d0d714bf615a8307820a030217fc30701aa0bfa970c0bb03854aee5fe928b952218945f95213871244442d0520d8b4a17028fac4bb0a1e13828d7c7090dd10556092819c82a3055400c8150a32713c434585d8a30f041c2595177873e0fc28bac819104d0f5e18d86790b890f3e1e7801d07ad45c608380c0a2b7015422b839907a1453e185879b062d44ce3f7885ca25319143bd50ff8fd2205c2df867709bd43ce3858598a1b3210441486408eff208c3bf50d5878e177a868c7a72616) (ReplayFast.packedGroup 6 0x3aec1ea88b30baa0c14859471992de3af22c2c89911da0a0c366906100de01b4035806900be21a48f68911229a44c4730906522aa11c419080fb02ba05848a486f522b20b5438c85848e1b01bc0348e2307fa3862141c89911da01b44868933050605d40b889c9129e23cc89a84ef113a25ac18e87930f720de4176826913690a0e499890d113241848f680fb00de01b4035907320ea41ac82f826108e217a4386800512a2091a002c011000a0a0a4a8c2d505a641dc37a90669267243444c806b00d224cc8f68e28926724348818932921b2264830909520aa254491381611219489e037806b00d2390c1fe8e38a12b01bc035841707fe41e6867817522dd415603780691cde0ff473247778d5e1dda4b5c217044208744b59055118d02263268088a05701bc83c83ff081640aa83cc06f00d238641f98e16a02701ac0349422913323b444c86cd20c22724809897507fe102c037806b2156489c0b884ef2039404e44c89a71266058447686cd00d601a471949c98a7623b20acc15d02b24d324b7c3ff0816489a44cc70911da4184035806912de41e484a83ff07fa390c44c806b212a0ffc03483fd1c860fcc76f86c5004600544e4901307aa13bc711926d82de39ba4e4c069212a0ff403683ff1d2e272412083df123d4256362806f00da01a400a8021212a3a34774926d0c42096c73d823520262722936c06900de01ac44c8e38a12b01bc035841700f2226486750798d5e1b424b7c91100d601a488187090d360384068806d002a008444e896f212a38b41348267210e41e41808235210b194c374496f91e601ac034801500422274120896f0d62404c4b58235044242141308e2a91db24bc38488ed12a71abc36748ed9166254ca1f806d00d62444476944d2206424a476c8b311da50fc00a8021046a510412c9446a0db0504273492f86564b9a476c953287e01a497386af0e021b3c47691ed1cd523b603580691c7e226403680691d2601ac71f8015004241b411a8e8104ae3acc1bd8ed1064223b4110892e92a701a4a1f90610d360344037806d00d6008c00a802125ce1abc38086cf12a6515c71f8ee51d260fcc76d8899289a08d41e98e8104ae3acc1bd931b0dd219548fd4953a8ae01a473589bf03e2254a77dc06f00d23bec1ff926ca8af01bc03583ff28ab432ca29c17522d55136316944ca39313fc83c5185a30a098c8e4545180de01b403483fb082a3a32a27d369062d41b6316906ca89b24cc12089c8a897095c12c8eb2a89323f418b544780d601a4a22d0831d0205d489554439c6205cc708544180da01ac0348e93226f424c0ba9136a0c34184a1fd43f134614c44ae543f8a36147c4b35061a0c2038c0688069287e12d477a543fa0c23da4035943da1b605d48bc5223a6c2488a90dd361243550ee037806b00d23bec72084ff1dcd50e627f89a6a86f42c40ba9152a86b3b0c0bb8e32a8473ebca118e1300d601a4a15c16f1c65508e0358faf284301a47304fafa84205d40bd8faea8433f8c988c17120c944d60378fe91fe244d4988541f9c7a05bc70e5347803e00540a95311880a22727a6c55b1e993ade12b8eb69253005401086510caa08da486c92903e22432960c793063147b64b381f1129d43f60ba817b1f7125464d181f112a1418683086cd00de01ac87e889d1ed247b444c90c9080a43728f6c06b00d2226471e50fda0c21b3435780e301a212d487e510382c2257287ec06f00da01a400a802121fa08d480991031dc63be474885e91391440e036806b00f224444b78241212205d488151c381c20344182518986ca0e1a89ac06d00d23fc47ee82611c11406680c8e1104c2400288ad42725b5440e03680691cd244d4130917aa1fb01b403490fd220646241308e7ea20701b4034825b04ce3a4287ec06d00d23be48f68259237d439e037806b00d242ac75e81752299418607180d1096a418244cc8a902c22262859ce7704ae3aa284bc25d04b2465a836c911048225ba830c06b00d242bc760817522a1415632985e0a02701bc0368ff78b5a183a7f2c06f00d23af47efc25d24093eae00a802104693da607180d109693d3625d8f4d26224c0a7a6c14123e93d1e00d93549e4b0b1c43249958e1a091a3dbc7b706ed1ebe345868f04291d1e07a81d3035a151c3d7874713293c8e1c683f507c127460fb82d5048d273602792e889eb00740118029005e49fc27a49b989260fc24dad14704ba44e24d5c2e105560c024d2c45713430e642184995822a06b40c94991841e4d524bcc06303ae1ce24a2c3a70d212506166824a926f07c43dd86be922b12b42cf48e7837e070c09281a491b71a943538c428fff20a43ff48d191a204f40a08a4c91a3283409f8bc8916f3fdc7fe84ff1f51222635986f689c7192c44443d7876e0f5c27186770cf6171447e831887af1fb43f8881b0f360f5a447c5a70b7d222e336866f285522261d986230b7d22163728386910706fc0de8051018121e632a80bb057921ce02a80c490db1a6444147eb81b6009c9aa886f01ba026404b8663126e22dc4e689d10482470c8ea863b23b91b4e45b862912f1172635887090da10a6e41f930b062d053e9a3807a806700cc4a6409d8fe61422019c86f21ce24dc019870b20a60a6c04e88d7258221cc04c8025002e025429b814f11a212ec09f81612862)) (q (ReplayFast.packedGroup 6 0x9fe00a8021125209fc959487d8a0202fc1da845b084a4aca2f7c06d00d20b1c1628e848a0f50544774505852e0a7473944258046005434f869d07a90ed6a1d89a68243116c25840bf8a02003c03780690a0a02fc2c885971d8a3b9c73683b51dfe0fdc09043b580d236d436683b51d6a091437443b580d601a472081c91b6a038c06880fd096217ac76e86e9087201a40368e95058e01bc77380e100be008444b865508be3bbc1458e0108ee3a940208323852e323205fc505001e01a419180bf1dee0fcc090c5eb1db902fe00785010a0a0c8c2838593017e0fcc03483b5024217ac75d43b580da01a42f58e8a82430ed406f80d100d200540908edf0d9a18dc32886530ba6030473c803f1bed0ed6035806901be048476f8e371cc6072407f86cd08e201a402f83b51d3a023c16688130e4a18dc07180d100d2008c00a86510ca6174c06084311cf237dc76b8299087a02aa1dac0e100420a2c3298636824313bc2f740df803e00549978152817f14042c9850500d236c437483230a0a01a40078ec10a0e3be436685850a0a01a40078501268e13bc76c8e6900d638f4071802308623bac05f80df00d2038c01184311dd602440358e3d039201b474880d100be00541d983b5087e37f40dc92fd0182394c75882b70ca6046416380fd1cfe26b40fb842481bf26140b08916817f038406f80d100d2005409080bf1ca637f40d5843f10f9141e03483fd07ee17ac76c43238a0a003c03780691dc60c8c20485eb1da90c8e191850500d201bc75e8ee90d9a01ac71c850d13ae1a9435c88450fe6141c261816112450c8e282806900de3af477486cd13521414034806f1d7a3ba4366806d1d1a01ac71c850d123e0c8c19086b91d96211c3c988ff065e4b6c1b2894290ef155443b45058a0201bc035850508160fe445690c902ea45a2456c06f00d61644866817522d9225e07180d108a212c2282c00f0a0a1402386c89725b517be011801507aa19441e845eb89de4d1a2e1c4b10b0b194431b4505803e0054999806f00d614141ff894f2175141628290bf02ea457a282c591218605d48b145018b0a26fa1c9c66f06310e46423879311dd0c7e037806d23ce51448f2424b8496105420b926e849749a420c926a801f003c100c06f00d238640358fb502ea3fa2007c0e301a2003c1ff840508060804827904b26724142100c00f0b0a08047b483f907fe40bc125896b1ff5092e036900904b222b2100c00f07f2100c1ff806b0402092c87e8fec849701ac2c88fbb02ea3fba100cdc1209a4124819811b8b2e046c08ec45b0dd1046e07180d10961003e0348e21001e0a0ca1f85411c3d003e034806d1c1a01ac7028e1301c6017c70481c902ee387c2c88e1d20561c3423883fd07e603fc366800f07be1404282811b03fe047404580911bd2269470d41ff80d201b470680e101a20b4c1638e15276a384208ec1c90e724d0c08e411b80d2387c70986cd1b4601b47068d9f03ee080408d8e0b102a21142ea85c30d72271a08ec1610495046e10081ff0e25003e0348da300da38340358e051b3e017c43589a9063e0e44169832126d61cfc3e4800f023604741f385ef0bd6419a1c8c06920ca389218fc5ed05aa4dac3e483e7001e0e4c1c8873f06460c7c833c6b90e262112832c6f51c29243625a8e1c8b0b15f4141890d0b093f963cb877104d93d461fb8ed88b0b0a0c459858501c6034403484b50a823bd275bc5a70c8a1702407c5ad0bb5184675b8e968b1b18dc31a85ad0bbd091607080d10c6e194c1804159858e017c39c934302b209122c2c585101e18544598f510806184435f884f10223f942c650618b4a16fa7f2c0e301a201ac25a817521b518467a8840307f2203c30888b30506038c068806d004212d48f5925d1f5646f412c88b89f57175417e4f518506243445980e301a201bc7f2480f8c2222cc07180d100de203c7a8841908223eac7f2c4b524d13eae14180e301a201bc9e884b524a13d46141890d00de0a0c2a0926e901f0a0c1fc84050806203c2a09264901f100c202861111660a0c07180d127a212d493b46119166038c068880f0c221014452c4b5209522863c9831c8c2322cc07180d100de2282306c6110d0a1832407c8b301c60344037880f114312d481c480f91660fe42018f69205e203c45082830c6d228603690090c2a0a0c1e385d51ff6096445c88a10d7e157497b480f88060fe47b4902f00da402414188a51ff609644074dc18046005434f869d07aa370279ec1c91e013bee7b489b4939342a40ba914a936b48cc4cdc3f92455229601180152691203e45c880f114925ae2ea8faa92a3254487881ad1ea125460d781a91e7922ce45984150506038c06f85410af63bea4a7c17522b924ce037806b20d605c47f448b3850622cc486c52f0a2e26a2459c06f116601a42c28ee491db195405d846a91670a0c1fd83fd07e6275c35f88470fd222cc4cd855b25e2269a459c8b305060fec24e898d07e60ffc03485851db60f1c31b48b385060ff41fd83f307fe01a477e92271dbe4f44711816f20a9227642388998f260c5a434c5d107a516162a0828380d24184476889905061b342c28869113a0ffc1f98ebb09de404a44ec6cd21cd21a607080d100de01b443491d311660c147f2486981c203440368069004600541ff83f31d12) (q (ReplayFast.packedGroup 6 0x3c36681ff0403038c06885c283ff1b942b3859f0a8102ae14e80aa82b301d4006806f1129046e2d685d881f3213435f4075801a01ac1fc89c900f20ffc1fc800f001a01ac03a83b5217d01d61fc800d00d601d47d981751fcd01d608e80f90b2e01d420283f9001a003c2c0806b218a1b342c280de81f310141ff83f9001a047403580f9023605d49d090c482373da48af40f980de3bea03ac00d07f20ffc07180d100d601d425890be80eb01e41da800e801b04740118015001a0f44277800f0402038c068806b00ea0ffc25885811f7101d608e80150046003403483d109de0804007806b11fd003608e801f002a4ccc0078201084a04740ff807501f200340ac84050236412a0acc50303ae15f423e806d00d2017c70e8e0d1c46113c2f48e1b10be1f2c4038572801b003c100811d04fe07fc03a80f90a060eac28686150d9a003420e87d3109a1afc4d4400d823a09fc366800f040207fc03a80f90a06075c23e842500da09140ac824308ba115c8049015208202441c7800c848705d47824159884a10e407c86cd048a03bc01a81d700da017c31b85d502b201e40ba8fdd07ba3f6a0acc1751fc103e6212806b02363ee203ac1ff0402003c03580750a063da47dc407583fe003c100847d04fe109408e806d00d61414202857f1ed23ee480481d70d923c6422b846120820e3c38b901501220036163825d01f2017c9b580750f9205641f3800d04861cfa364c4251ed21b3421c86c9202a09161228717a3860dfe1bf86e88d9303bc01a806d2012017c00a802104ba0b1c1ee8c8d1ff60a4c2ea82328aff038c06888a48a0b01a407180d1121907fe007820108fa09fc08e806907fe0ff47118505078e07fc2be92c883ff01a42bf81ff00d638140eb843900be17ac07f8e088bd71c5c253457f811602446f484571c35141610083ff04fe0ff40348e2306fa0472100c2010bd6047213fc425023a038c068827f024212d4191c5970dd109fe08e806f00d209fc277831f9c2640741ff902084ff047413f85eb204109fe13f801500d2007c1ff81531c2509fe08e806f0bd640720f7c6a526410476007856703de248c282827f0afe047419187030b3104762bf811d0ace13ec18f943e8aff01bc034885b0ace01ac7718ee51c723ba42bf84fd13460c7e2cc86c90a6a26a213fc06f00d609fc18f8985082a432490b84fd12512616037806b28a9248e0f7800f01c60344035805f0042248c4c283f9080a100c4d289a71f76429c86090e101f209747d59083096241c401c843908ba07341ee8f2c934f003c2c08984934b01b4035858121252616491806f00d62614865818120d52616491806f02f2514a4a7c6bb12874cac18c492984ba22a2491c00f00de01ac03489231dca160471f4923801e01bc0358069124638e427e89a6924713ec4d348ff8b0238122cad2b109690ed628188a883df01ac03481ef0b2a38cc1da8ec28b2b01bc0358595246a05e4855459580d6100ca1b450580de14142ca840307fe490a2cad235082a48ca08ec06f00d202fc42d811d07f63be20f7c00f03de0dfc8e145818a06269a280cde1081637720f7c5670b3a07ba05fc403017d07be7b481ef04fe50fc191c06b00d239ac77a8e3f0b06140c4d1427f80d60ffc201943c83df3da403781ef287e515c93441ef8ace01bc03580691cca3b942c08e3909fa268a08ec06f00d2216c77e40bf87fe101493b400f801e140405f827f0b2a04740f785a107f2100c2ca832301c6038406888ff096107be13f811d001e140405f81ee923f07f443245ef91fa171a0f7c3f908060c8c2ca81ef0bdd0c8e2128dde83df100c1fc80e301c20344036806b00be008437481212182478c0f7889701f20b1c8b084b124b2072421c865508be11dc1458f8f0646480a2f7c403080a0fe41ff806d00d6017c0118015004249dc8f58de324ba436c90f86e91f5603e412e85d1237a0f4c01c84390caa11847ce829d0bde0f7208ec00f0a0202fc13f8595023a168248bc2cd26b5047613f80bf00d601bc08e94548243038c0688120823b09fc207806f023a225644a915c91ff4a4c180489580de01ac0ba90ba864700d4191411d81a2038c2588501001e02fc13f8595084a04722cac0e100de1c2c44a88ff122e165490d491780de470c90b8415243123fe38580e107fe100c47f85952386487a47fd22324e9225607180d100da01ac02f802101f222541ff83f9080a100c47f825d122e498c93a90df24f63eac25891c122fa10e422e803903920f747d0491780d61654a1e48ffa3de16548f5489580de225491a9237082a165491948958e0e1c2c196427f817e140413f887d8e0616822f7c15f11a5141603780691d7a3b0c1fd8ec0876b05dc730427f81c603442588501017e0ed443e850504fd0f7616381f7053a323405583dd0e524dec123450580de01a46d98dad07ea36aa13fc27f0872165407080d100de01ac034805f004222547728e3f1cd63a0476d81c9008e1ba444b865508be3bb4180828b1bfe11dc75985ef01e21414646489584fe165447f92b300d201bc73d806d1d1a038406880210caa117c180828b1bf23ab42828257112923fe07080d100da01ac03483f508023a2c71b8e631cf23b7c0fb81c90dd2225c328865508be3b5c31983011bee024423b85e31d5603c4456c2571e49) (ReplayFast.packedGroup 6 0xa8c10e88b48f074c3418c477b8dae190c32989c31b8e1dea3b2c22305451d1e316860b0c120b9c24887230bba1cbe10193548e5314dc4b683b912b51c5e0a0943285b70b6c12946c98056006411a45c384060942002c005132916560fe89408b271c0c37d45058aaa14122bfc57f1b26192c695457f8c8e191469245058ac6158452045018afe3d5c87b445787fe0b3205fc0bf10b5092e05f8ef9106a3bf205fc0bf049510962ac932c87cf1a441ce83bf8b6a00c21dec5f513710ed61058782848b04cc0d24201a30a09741004047808e10242de83be83ff07fc12289f1044227f2122c21d043e28320ffc9dd13d6088c4ef41598592040495b412180aa02f2071c407088a010407a8471071a038c79187c70f921f0c3f083bd0a4e128a071c407088a010407a85150a360ef43ef84a280df145428d806b8a42351a02fc08525d2035c00e92d0802b192c2df400f86164a7a006c00f002a01bc006806b00be100c06fc17b20e1017e035806900da38fc71683fb07ea100471e8e371c8604841f38e311ed2017c72084fb12d638ac12b88a880bf01ac0348da52565003e0358069002a01bc02f800f1c52038c06884b507fe01ac837400f801a05ec034801500d6017c7b4800f1c79017e00a806f001a017c06f83f902b2165c03586e9024205ec834415980d610946e240df80be01ac03480150a0201bc6d280df0645045e2a38e3a81bf048406f405f802a07fc03580691c7a489c037815900be25ac715405f80d6005403481ff1c7a14040378159084a489c366800d048a38c408083fd08e201b4716850d00be010c0fb82571172219c45482c707be0f643528f25048e1ae43b48845109e1c3c3f98745022e061c0e6850883ff01bc00a806b001a04dc1ff90fd20dd056603583b507f20ffc85f4015801a05c400a8505001a1404037816f0b2a164c29f869f03fe164c03485970b2239b473183f702b2115a2cac5410b2701a4366845707ee398a1eec555097a137a00ac0150a0a00341ee817100d2164c2e181211cd1164e07180d100d2164c2ca45c3884a1ba22c9c5971cd1115e0348e6e87bb05bc0064015801a05bc00a415d83ee22b200ac06f07fe141428080152742415200ac15d00de14142808015001908a62e88636802b11c41ff842501a201b40348023002a397482a8deb0d9a091472f8101058e0f741e980c10b7217442ea82931cb61ba402181f704ae164c1148e6d0eca140c435897887bb01a41ff8deb08ae415436684990c6e4bec29f415d80de0ffc24c8505001a1404034803d01ea170c1ee86c90a6e4154733843d02ba4bec31b415d80d201b472e842500be008c00a83d30ba2175472d815d0e2e397a364c3ff0046005482a86cd0e520f4c2e886c88e53126497d83ff0c6e4152364c01500460f4c04d842500d241542ea82451cb60b0472f829d11ba127446543dd8046038c21b415d83ee0b1c12b80ab07ba1ca40ae93728b874d2c1ff90548b2b12d47344585a732163a2c0c22f0bbd15fe0d781a91e85141600681710a0a50e4037450580d200340b78e6a8a03003409b901287cf048421280e301c203442ca9360859b0b34205841124d50b36928841724a901be00682cd026e24cc03742cd801a05ec037420184b2466208ec1af01e202a203ac0450e8d01be034806f00d638e4006816f1cc900ee34584f6801f003c2c189be801f22cc4df400d81c6034400784b500760034037806900ea3af475d83f31d8101d6006803b00ea04720ffc06f00d2398c73483f31cc904760378069023a3b5477184091dd1047613f8edf07e63be203ac11d2742003e01d800d023a003c037806900ea07fc73280691cc601a416683f71cde1b342cb820102b31ba42b38158859b0fcc0348e6883ff01d401d942080eb01d42be803b001a0474007806f00d207340ff8da91d7a3aec23e83f31d82140416683e71be90b3639780e301a201a402f801f011603c4020873b05a60b342588eb91d3610e405481a70356502c725450180d201bc75e806b1c66140c23e841d901615ca0ffc0750076003408e800f00de01a4100841d1daa1414774806f00d23b540ff8df9008203c40e685670afe165c280457f80d201bc6fc8ed50b3e3b8c372844508d626320ffc56707ce167c37281fe87cf165c1f3450580de01a42048ee30b2e14146fc83e787ce1ba2282c06900de10247718597039a03c402085018dd2038c07080d100de01a402f8021096210e432a845105163b8474f8479059a323414b83011d59107608e800d0076003c2c080de87cf038c068845f09610ed603580691c6e0fcc71e427f87fa3d42100c069003e005434f81531b41056637282010b3d037e03580691b4a38dc1f983f71c7a390c2cb86cd01bd01d601d800d023a01bc03680691d1a3a2474583f307ee3a4474b85970d9a01a40368da701bd00ee08e806f00da01d40ac840b082200ec8e991e51ba647a436693a10b2e037e10086e8807701d408e803b04fe0ed42cb806f01be370c37443b59ed209fe01d81590822102c03a800d023a01bc919850124d607fe36683352562150201dc1ff02b200ec2058075001a003c07180e101a201bc035805f004226d4855889703ae12c4918914d0872195422f847901ee0a2c7bf91f9059a323414b8301240907fe0ac841100ea01bc0359079023a))))) (q (q (q (ReplayFast.packedGroup 6 0x155c68f5193a6421aec2868615232550c6307860b2847124c96854218826112aa0bc0e503ca4c3a491c6a71245502e2ae85531a293a6e74d84f6a813311c2ab8c24a80b081c117480b874a202a6d4cda90f0121d634c883f10824c2c041831b0546026c43a5403826e06f29fdc21d20f14fbe3539032a35f1b648d753d1905a1ee41bc53bd8d660f9a9dac03106220f9a695cd2b0c9e2de29d7c39908694e8683c8c648feb1fd43fe50ad8e0242b29ccc4f709e204dc28689a6a6e7364c3268b78a6b71a9481949a7934e19a433a890a91334a6c423867911314d2e33794488497092c35f5077844641da6cccd9516f633ec6cc8c650446193430c907911fa48329a4c5190a5e337295bc223256d29d6111822114e94d1e5b39095189d35e66bc85570aa634826bccd790aba345a99cc1b9069d488e1119222a667088c1108a7ca65b2eec2ab8bdea6370d441a6931585c60a2a4d3c693134d4c46185890aa5ef0584111907ca5bb1a4c3b14ca7893a161a64bcc95192e155c6534c958aa6157464a52cd826e4b02425c69310950e4e349883f261613c427b850d026e0e4c81952c9882610342009250a56f20fc9858819063649642e24783861604f43c181b4a5670eac90152a7a5321ae293ac05907a52dae09b88ee95cf2dac10e8ae6934f40cc41f866f134d2b9610e8ae4a4c7440c4525259875604dc27b523792020c7268ccd190aba157c52152318aca27a268ccd190aca297a505d2311776159450552318aba157c502522780b6015c27b52238d3241da90fd30b20f1271e4e3828aa437130c5a552058f3e211c19286bb04761854306502b8aa640aa901c6452806223a8fcc4c31a6d47d61118b1c925b24b440e51ef897a47b625d8d5a9fbb3f7435c51e9a59a223a4e3c5b1138d46163cd9184a3cb0ee486c51df8d2e4a828e1c05b07a94706324885ca37b062c1388350a35f12f486c4feb861620ec7f551858cde0c5a8b1c5550ab62f7a687c5550ac2156c6874dc78282371a8afc01d25714566015828aa2ab088c80a4ad3843a2b4a8a7c2710e8145260ae8f089de70c2c77951358ab6287a899c30b0d561c4a813c5e10bb60f2c8134a73844229ca881c8fd063943de0f88584a1cf1efc9d150d98d2e44ca866c697217e2172864c2231ff73fec94050c784462276185889d2641430e9908847102e1e4c45284dd063942fe3f78716a17750a438b50b3831606ca856c6af0ded41263519048a153014c0625095844641e61858316928b0e944a24b438c8a2d0a57fc6490c8e2bfa83bd14f0dc541ce3cd831a968b41cc326864b168941ce5b9864f1a452d0e3248647168541ae29281431b8d41a60f692f2a0cf23f418d4dc79116371a832d32b0d71415e110920ca0ab1a2497550498c2e1aea819c6990ec536863238da0a0570c2c261929e92cf00344b350158dae169c3229007a59a17027fdc30b1139113e227848309e2132c21b4fdd908e1fec64f4fb9890612d27d9d2db06320c2c6044d579aea14646ab4fa18d8e15027cec24b26413e6e04c927f09e213cc1cc8f93829200c27c7c62317653dfe21b848308d53da67b48f2d9e5a14cc6764f6999f6363428b8d6e9eaf0f247cd4f518a1a415a7a1c12502993cb6297851d1ac13c96380896c9e4700344be4971801a25c277dc6a512453ae63fd90ac9d6b00b400e81529d3f00ac0d24e9d83823a6e09b83189d2b0c2c18d4e8582820c6273fc69b0e0e1ba2700d3af26411d0632287409bfb12644764df9831607026fbc3a7086d37ae42387e91f25378e38286f693471acc2d686128fa71b6c34c94168ccf1fbc40e46658fa6199433386410ffe153a3e9c7a113461fe43e94de1a5421cb2109c213040a176a6efc5250a2635826eec5130a52337a6e9c51317b5371e9908dc5908e254e3c987e912a5370e10b83ab0bbd370644e86be9b6b20b441f884726160e4c35d4db38c5a16b46d6411b8c5a046a6d8c6cd1cc136b635886089b5750247094da9a6160c726d3c791062d36960b093169b4316a44d14ccd8a3214bc666424b9142211a05fc0bf0495323625e872d262a137a5cdc62527f526d625d89b48d7b04fc35e4a41803a08d24fec67f0dd1275e34d91ae8e371ec438d9118938f08142ef49bf876e4bc24dac1430d4a431a4d6c05b08d50e461c892809287250c94047bb8f764a02116c22d0bbd26a653581431aa5269e9858318934b1a4c34b8bd093471b5c86c48f3801a23ca4cac8470d7126362738985a84e0c724acc00d12b1250634a894092db1abc37d496b83da32ea4adc5230a4a143c67049418dae19144a0495389c219ec18c49418b4e436249bd3950d7d24ce36d86d7173524a629185251769248e28c8762921b2fcc3228bf891ff0edc47948dd8a6624da465c1d123bd22e608082f688af097c96e40ab8932115a01fc03f015522ce0bd931084ff101413f48ad8c2e5012454c4bb286109f6167827c90c303f4430420d841a094208ec03d0239229632293ee912f0ba49de48958ab647d2421c555200d0206084808081df03bc421486b8d264a9a122c1df0489219e380895290bf077c399485b8e024c6a41ac5530aba2622405c39909ed1f7e2f680048fa719dc2a747cb811a023c3d8477b939e1dec48347c7892a0b94075477b8d321dec36b864311ca2104045808f0106) (ReplayFast.packedGroup 6 0x1247c98f6917fa01246af80d11af234ac96e4f699af234ac7b44cad831632b27c9cc2117de146c5ee4f69a65a2fbc4a192dc9af31b6436b8be29abf1a9c3528b84995314c428d8ba6924f2f6c5df8be5124e2fe264dc0e1051530862998bec977b2a443148bb291671a4c49b4435a8b25174328868b0d1e132c86a92ed03723dfa13ac64f177903462ae85531771012602483cd078a0f1c34e80d104ea10d402483c71a56150461088b3026e32a42998d79193533b61a6834f012e0e4a65cc51b16bd32a609b8ca91af204dc6958c9a995b159c82a4c9ba8de1a6464d8794995334aca0589a69843518c65d4975812a025c1a748b389e61a1c4ba9466886b01241e683c5078e1a7421a80d18e021abc37485d110ce50f4277945701a110d602483c5078e09d469586990a8210d47b486d70a6635e437187a10f361fe4610443586e20cbc2a084351a561a6491f8dd728161b8c3d0879b0ff222cc610cc21026e0c6464dc67b061651b2610c4f3097251cca3848b3a0661a9c3528c411842109c61c427580920f1c69582750dae363c4d189431165324e1c9803115cf066c98d49a38a4214d466d4975838606f4a08819925ad22ce8c990328de300344ba43a98db235fa068c283038606f4a08819b01a200c21c9c311062600c2141c095214509d66768d8c82bb15743ca404984ea159c02486af05060574a2b941709ee052c0a480dd091a12449678f9307510576378804904ea1abc0ae84b90d1613344d1816b03ca0d942bd8ae701ae13ac0de81c303164fcc06080530bba1b346958699192607c47d78e608093012437883928f770d3c1a680970d12357a024c6f104ea159c0ae84b9099a268c1a981e506ca15ec0b480d70092518c34c8cb9195a4a9464d40499a561a64024813728ea0c2ca3b40499a5613e428687bb19420cbc0e180c1009207c44594c95906a1dea3ddcd2b0d3219d4185945b28c251b2378c2751fa21c0437889a328b909d60ae869d04ea13dc09b814902961eeca3d86af1e4a42b4a33945706a60dac9028691061234aca3a8c9519521e5634c8794a8eb0c643c99474a8f71eec13a839382ba34ac1c95055a0aa519a1c9c4f7026e13c4286839319431a6418c8ca10f364c2c3348851107e35e4940945aa8f30d941c2543f86ca4eb21c9c6990cea19ec185945b072651b2650c6990632242c9858d7928de20fa3ddc27509e23f44380854084eb057425c86870d161334a33943f02d609d41a9836b0f7642b457384eb037a062c695869928f2324e64a8cab0db21e843fc90b70a9e324c2138ca0a8f334ac34c9477061607c41bb87b90f2641e418c82170bba18b4366866301ae0214459c8b31cc151dea2d945f105a51d63dc93248f7750fc25c815d0d321eeca368d790d3234aca37883f26160c2c18c813728b11eee3439467287e05743dd94638a66518a3ddc27506a614cc3dd5473831606f2a31cd2b0d32325460686a719521d8a3ddd46303e21eea13ac68f0d0e09d2a38cd9d1b064a4485b8d0ca8df1b6436b8d80a8db313c6228c2f18ca15a49524ca98db21b5c65454639a56516ca2f9461a0661a94621545f8db21b5c625485390a2214aa2dc55d0aa6308aa1fc4cb0d1e1a2c3288fd121aa1c04976945b1eff3dfc234543785b20a2aa0bc57b20a637060ef941682bb05746e084f7026e34ac34c8d8b0dae315c18583190f36464c37152058b5e16b4967866284eb517c37f415d9b821a2c25c815d1a56363c6c58c57232609d2573c701278909d618586d70d321b8c13a879b062e085c2ee862d15cd464ea1b8d769b8305747e887011b1d357e3828365261e0d3c64bc2e50df1250e35286a7187505760ae84f10a1a3704695894282bb464c34c84b928da34ac4d1835303ca1bd42bd849102ba143427c813719da1b5c62b830b0d4e0c643c8879b0f261c4c42892050b524a346af415d9a560574a3149a38d1e1a1c1a5834d03be15ec0748495138e1b9437c415d8dae1a641a981e50dea0d942bd8c5708da1244a1f90ed0d4e51840e487632642325c423884510a21e4c41d879d0f7e0c5c2d4832506ea08ec07e89a313960572a36c68f0d1619447e890d50de24bb41a581df138e4e66074857aa3273704695919309e214344a1d4630dae13dc09b84f10a1a4e64a1f8943281151a61a587870d21464e6e08d2b0d321a1ca33946909f204dc67686d718ae0c2c353831912161e443cd87930f3a214437187b92326325c37286fb06a60c9ca35c17706ed51a635a8540a8bf0d2c172945ea8cf1c141b286faa8cb1e843fc9290a8c71a6468e8d7518aa1b642ab93caa8c31a9c3dd8c970ec5517e34786870df60d2c37289c6a87f1a64337830b28121d8a676cd1d1aea33b46b085570db250fa6e0c6b51b8251762a084f09b83194435a868b0d1e43549768dc108d2516e0dc94598a8213e26e0c68f0ca21a2c86a92ed0bb2185410b84cb086e120c23581b909f214346e0830b18ad515e34e83110b621a4275cc5691d72327a695cd2b0c8e19245a35455893a339a87bc53121ed33662978cd8a8a735fc3248b64a8a336743248b7ca89b51343238649169151365bd864f1a59511e69586471a29510628684f89d3712e433d8e9aa87f1a9428e9032a87b1a1c27486ce9f271a2c2d885af1f2613daa1dc21d062d50e6143927ea86f)) (q (ReplayFast.packedGroup 6 0x2e0601784cf04212cf634a90149677199c2e34b11828250a257fc05102a5249e17489908e9b14ac28a8cda81c31b5c8e0404980923f4438080e083231a943a64049809206445f6813b124e2f3a3a3c5ad0e8d26f632c85672159249e34b8d791a561e843fc8926937703a4172892092ff12542bd49218e0a24824bec12f02d525ee35986f88967039c259496983e2439c3714965891a10ca4adc4830865248e3fc854a832303846e0819089cf34d428b8cd4832303843808fd109ce01240c888229227159c1a98f2490470cac3bb43a9898615a49814213884e4a442a686770ace18f432c90ac832304ec3168d2b0d320ea436b86e30f3606446268b650616244a0c8c191193a32641098c8e83231a6436b86e30f36248c213895b10462d440c88b3892b7353467b8191897a0642411c4270d321b5c3d0882310ba2004371879b0b52368431e8659215a216c2b383530a924aa433d8295062d248e5a38c2d27f62b3a1d4c3a91a561a64371879b16f22bd49fd8c62922750ec571490f8aa634fa402c02b005e133a2bac1412175139e07087011fa2347434c80491b161b5c2ba86e30f362dbc62b830b09cd15d67e885748fb705043ca47d9979a2e0c5e186d71245161e94285868f770d943dd474b891a10c2339c3b125e1161e6a78aff186915d66a285611a3d15ae9e58b908a474f2c5c744e7862e087457544bf86161e520fcc1f90e221de49d24497840a50da226c52d1b8d112e10b83bb8b5a17721d6c6a51b9505162b386fa80270454009413b9a1e3ae2070c0e1027609d40248497075a03441dd8bc1176a2f445f38bfb097a109c0a243bb8276038402483ad04ea125c6bc89a50776112c5c380d12795112e06882751af22694225844d27962dfa226c4bd076205141ee84270fde506c5c7444b84ea4f2c5c044238a9232b42a743bb8276038402483ad01a209d424b8d79134a4e549408b82875b125c5dd8bab17122fbc5e3895b17bd04ee070813a842712f421381918a4605161d8849d09be112c3ec87ec82770cdc0d38049089a084c687869907765134a37882d10ba1b8c40687db0fde1e6c09d8ce9189e36044dd89bd16ce345c29183b1093a436427392f10b0a161c22584bf098205140e684230aea19cc402413ba89a1a64371879b10ba20043f78049034e34bc03584bd0d320cdc27091af027605141d883ad183a25fc4bd8b3b19f64a94948856b03221d2c339c711043241e21ddcd0f0d3214944b283bb288e19cc42392810a4a1a64a2f8c1310ba0ec43f7897d0cda40ca1ddc9650a4a1b644b484bd0db2149434c83370ce646bc42e86e327de211c1dd83b1075a1fbc400879b1226243c60c8b0f09c24a44952813b0ad606443a5927d04321c424b2c52512ca511c6898c2315ff1b5c9f749658a4a1b644b289698c862c443538c2a92cb1b6429293ef1859256e1d886a7203d084e6c78d751a1e1a6468e86e30f36217440090130a52377c1098cc319c62cd44b28969084e0c2c35384bd0e5a1e5418b92a5253e04540a2821903a616ac009444d80922bfc59e8ccd19ae2d4c684849d0a62350475c869912b621746848d51084e1f6c226809b186e0c2c371879b20f2328414c81371bf21992666cb3d1d72256c66693ef18692bfe59e8eb912b61a646808d471862333c69c8d430d4e109c3b1885d105a1f6c4238aff0d752c46588864f0c8e2c72615c4bd0d320c2c99088470f261fa441d831707ba168c6e14b1198561924588501fa03e0f72009c19126a6004a809cd0f0d3221743f793ef184a305462383b107b92cf659e864f0c8e2d3a59ecd050c922cf257fc40d284109d657f8275161120ce25e88329ed312f49484ce5803600bc1e846738fd220b436c86730dae339426f4d758db21b5c6ba4eb99d7215742a98cfe9d7334042ab8d38997b32f42ae8cce8cdf214c3cd83170cea19bc3b14d1d9a3a191c3248b409a3b34743278b6c99cb344c1d88ce492c300344b04d3d9a9e19245a8497d87ba137c2ad8c4692b71b6436b8d3c92530c441a546eb86161a9c192437585de0dd224bc497176a2fbc2918bd0892f125c494852f1749125e5d58529178d084e6188529182903867e8865100921a7407083c30796125c961896712b60e4c64986eb0056084c9de863492cf024c04c80cf01ba50624adc06b12e223cc00689590dae259c4ae88c712fa156c35286492065125e24b8fd10e0a0cb2376c4bb21b11bae1c98c9306961bbc4ad449781c2404c1e183cb05063f4402483931926256c35986ed0dde1bac1f68ced0696066414381c30166456c22e849701d532362aa8c8c993749dc8bf858324f5256e01584cf28ad16061c9834a80df008410a828701d501ae035895b0a6601bc69b406b80d64a1c2c049c79936324a035c06b1a6110d604a8027263503867e8865100921c1421a8f7f01c202e400f8153065e404a2c0ccf10a223592070cfd10ca23dfc2c0809301721a2437780e1069516063288f7f0b02024c05c9457192503864e380e1050e324a2c0c68b0d1e133c2ef819b25d910d6017801d0b5e1602024c049086a0f1c7b44ca98d2620b25e9cbe70a322f4a21ac43500931c047e8804917da32a475c4dc18d5e0d94a33885b092a15ec06c8dc09d7303445ed8bbf17ca2fe45d98427093a3ae27c9c48d091e42b221ac4351ed3) (ReplayFast.packedGroup 6 0x136c184868f0a1e1b7c2a98b050a6636a2582c695256d143e8158b051bf2143a582cb05160614645e9450fa056218c5aa85330a1d0a6e36b8695053542ee31e87ff0a9940ae43192630b4e191436b869521762c845af86ad20562d9a85dd26309b61a3c1d688630612088c18b8797103622945a2c3ab28b9136e26d8b451b1542de36b855728c9428e09b87949fd7188c29a920324b2242a7a8d34b0b81355e26186d70a4224da5a2c5a70dae136c85d43bf8b660efa574c62515d1148e1e084f689b7136c2998d570a462d1426d80491ea13e769f78b1c9ea3154c36c8f5116b637049ad4f518d2a19347f54d578a462d1426d86450aa636a43228d569b531b649ad93ef1629355e34a8fea991b51cc85b452389b614cc5a284db0d2a3234584864d0aa61b642914c8d968a143c26d4bd396062be42b484c3250221143f993028a1f19142a986d90a1d03e607c85c0813b02744224b878446193434a9155097217125aacbd3170d171611186a706160c5c3cb879b103621442e28f5126412d165f283ad09b6514c36fcb450dbe2d545b24c39a56613da5aad28504462d5464685a7187212e433d84f707563366a2488a4991b4a146258d57218d30e634a915518992d56942813719b23e725a2d285168a350c5aa851920652d165c385191aae30e436b922290eb1a54111883f10324c2c18e8317026e19e46d484f69067088c18590a289b749f4431926309b6062c43a44db8aa61b6426c869510662d141118b5f0986136a419c4d90cee169c4198d6e968b154c36c84d90d2a20fc90f8c8c90eb218c93e92630aa61b6426c869506a209c443a85a7250e088c5908b4516bd21d626c8b7b10ea3192943d2630aa61b6443184d90d2a20fc985928720f22c82943c695107e4c2c6504bb197622f9a8f4c64523d1064628c8190a50b1a943538c3899b3146466c527d90c6360a931c86317f91366326864516f50eb626c83ad240b01246c343ada40a13640248d490ab6498c5b986d70d260eb45ac5263a40a012426c8d490a4a156c93143ad9b820eb2931cd930d261b5c32493cb17164d6c61e520589b201248a7c8631b2d430e08084a4970f193434a8b871fd7088c3374b879af24f2c5c34ca197fa42546334c479782425461740f9903603e249bc6a71fd520cea37869509b6169c6508d8089b720fc42e8eb9100242dc62744d989b63514419893721861b5c32284d9188d430e5b68d6118aa088c2898ffa89b31b7c4a186950b4e135c1118b571632144c25d8fea89af430c26b84d924c5311e34a883f075a4c2c5ab9095187524de26d8d4517aa20cc2898beb0b4e191436b8b070d2a2e2462393ca9067218c6c745878976169c32286d70d2a0c2c356914f001d136e0248dc10b0e156c34a84db0a4a20cc33782231a860eb45ae48338b0e136c292855b0d2a218c0248d79257624da287c6950ad5136e2c3855b0d2a218ca378833107e4c2c40c92050a1e35bc5af8223114a136c18e52058d2a156c431946f106620fc9859347240a46bc2d385bb2741481634a855b28de20fc985885d0fde4d1c25e84e1026e481483c8eb904462d7a902d473191920ce2ad8695161a2f745f38bfb01c215a43f78801106622543ecc18b2805161e4318d530092370448786950b0e1f628f4c6b9253221ea8ded1bd2521470634a92a0991b31945908c45191a313a284c6ad02c214228c9c6ad061620e28b1c3b9076e332285dd0bb16dd1426284854aa2b7121c2bd50e7a6822052431c8630092361c43190e71b154556185944ea29f169c36b869509761c4c40a8791114a137418d50e790c6439a573c02b15cd439e8738b6ea1ef35dc2aa8d44a1cf169c36b90bb8d2a315c6bb8bed1ac6088c18584c321471ab49b49078a0ab1c4c40a887a95bf2b242ab8ade9de71c044b687f50af5355675c883e988f1a548b185550446355462390790d5a3bca411c6151045407e356830b26d13a161858e84a02b20fc9858b65212a3132809c6430dd121d6111830b10e93ae618586ad106137e62a98be49bbf04ac0b5802b06264c6a6e5ca7f02c22a226e1c171214d37069b986490c8a2dd26d4c3ab0b8936862d3863e9aeb154c6be4d13844636a41514cb7844223f25f7c6d723d1218e6e08862921f156c48743939eae0f041c948638e021a6c37486430092344c34c8cb71a1e35d45f78cf310c635f26bac6990e022d944318b3897df343c1118d750aa635fc6738c4d11fa14c40f890790f2e1e6440d8745114a35642088bee9aeb088c34c883f2616206483c8c6318364554452840921ed351e3c98e9b107523f683c88fd10f5350e36c86d716c532de68986990e021a6c3748643009232d465b8b2f181a1b5c111830b062e1e6c3718553195534e61118d1da89221ea689c7010d361ba432180491af22e845f98bb317ca1a54431c53103e2154c41687ad0f72218a4b4c9691581343e36c86d71afd340636c86d71af53336172885a995b1e4c3a14ca1a54242da646d0b7100203823fac70110b612544b645098fea1422615c48d0af50a6e111829a983b08745764bef82c2061a431c56710c625b25d8c22316c92cde60c8b3720ee2ec25e6c3b7235d2f1e21383b907ba32343f6818b1052453c1a846ed87721bb25a2c30b09864f625a1cb4316892e0698d835100562e025ddd30707e1))) (q (q (ReplayFast.packedGroup 6 0xdb41a2930520a606fc0758577074d136e347828309b511662db84350092008c34f87030dd2195c29b8f230aa224e41a581c30172118422c84f72872214a49cc023009214dc2a884350d3e1c0c37486571e4620ae1b585b703862b9c059857727d11546024802326ea13bc2758231086a1a7c38186e90cae14dc1978f231bbe25641a6834b166a062c0dc82710d6624e44b08bb115ce159c2c88465083e1d04413882b261620042a884c31d362f72573c5b70e06168c5aa49619cee41f40ba912492b3012401184ef09d614dc2db84350d3e1c0c37486571e460dac1d689230de6167a49ccd9917f5248e02484350b6e0eb4381869110a6167c2468df691ff188c3128ac091f347042a548d397f22de48648c62917f012444ec70b287d1d8e010828a8dcf15545f244d782c242c2011cdc100461a5446d8d0f0dce22fc26b8763113a35fa45fcb0b16ca22762aa903289af343c34a87630446135c81947639a1e2f942aa87628dcf236c5a88bcf0446227461a42a39a7e155c683429b91b64c82011c02305360a8a26cc3b91a5d0e9e374845f0b3d0a8e18484d90d2a51bc41986e705462dec6c08c650aaa41da151c4d910661b9ca3785a705462d8c1d342a39ab612ec15146e7a8de34dc5a98d51186e350426186e6906751bc34a8be717a22fec5ee8b9316c615542d393d88b0f01e4740429b8536012473f86431a9e35fc36c8555097a20ca14dc8bf009239fc32183090b0e0a6c58584bd0aaa169c36b8695235e20fc1db8b331d722c3a14dc555053612f42aa85a70dae1a545e68ba727b22dfa2c3cb6517ca088c46985871ab1234e60983b702822c1245fcb511a7e169c36b8bcf1a6a30d4452c4c30a9d129e9cd84a690eb2df41118bfc90671a5486c83b7166d1e1e5b38be7189e33a4111830b076e3362070c6ad01c11bb649187a08a13189c57140e18b4e1a54111830b20a901be2618508804701bc01180e1040b08142aa85571a1108166a085611a2d008e03780231b0615546a9402380922b9c21a869b0d5e2e04011820512c215544ac420580921c0c34d86af166a0dac10286908dcf169c2a745b786da06641a6454f8d2a20ca044c3b30c4e02221d3c6951b3a2df46b88ca118ce169c80f42a38d2a313c80f9346840b066434d843500920e9c5c785b700360f5443a406f80de081407082a316a62dec5e38b488547081403780e116c61b645a186950a9e169c15186e3107e1e6c3738bc7188d1b9e5b186d91a6e3ae461b454f9aa2479469642a3840a01bc0708bd1178e2f02102c06f16860384a378d411ab61bb468b40e18092195c73f406f81c201bc3578ae916c61abca3784d90d421a541028b7b1642169c00742058d2a1abca3784d90dc61e6c3d087f915d201243818435044608140c581990a96153c2b3841f05460eac2d18853212a24e22d1c36b06960b9437e42a38d2a210440d90d9114a3542102c0490e0610d41a6931b06d60db4379802116a901be024870315ce10d403780e1040a1b642d184d905462d4c8668b5e85471b6426c86950f421fe4420808316c60124381843504460a8c0c581990a96159c37d836b0b3e3c8c1d642a380921c0c21a834d26360d449828b8106d60db4010827127121b9c1d682a30aee026c37b848f08cd168e36c804915ce10d434a869b1702008c6e086910b461e1c47f88f911a6355445f48f980921a6c6e0843515ce2e0401186910b4606643818b3506d61e1c47f83a7171e16dc00d88f891ff12f490d48f983161b6434a87a10ff2153c20f83d510a51e1e36c86950446210440d88230b81081607094531afe1b5c34a901481c323e4070406f8f760d94a33838703320d2c37c8577076a0b643c3828b004200bc102806f075a133c21b80b3166a1b9c23348f98d5e2ff2070cbe517fa2c2c02487030d3610d45738b8100462cd41b581990316370434a88f917f22f6c5e780e1098646bc400854f0756107c42948f991f223fc8d74b8f809206641d685b5192602e45b685771bee070c02c885296db1c0c2cf4b63897a47e25aac3ad0b3d0e9e1ce83a710a52cd6a3486f895d31abc6c1487590a63e4c21b402383321c0c34384cf00460e741d2885310c70dac64b834a90a71c0c1d684650166167c2bb80ea875b12b425580ea87271a3c1c94049875a0124902450f8ffe4a42024c3ad10c601242878d9510a614646b348538092218c1d6850f1b2a2dcc62e8bf1183a3fea287c0491b82143c36b83ad1aea17146b446df86161b7c9f745c58d263bea287c049075a453a26dc39309ed0eb643184db0612143c1d68beb1b1a2db462a8223062e1e6c42886a715d21aea1d6c50f09b60c2434783ad10a6171428684f309e204dc1d58875160a2c2629a8b3490eb1714429850f0a6a2eaa2e2c87510a60eb42d386450a1e136c34786950b8a2c645b08d5716ad17162e28c5690eb136c287885306122e243538bdf0b4e1b5c34a9321108e20ec2618bd490a7218c6c7850f90c6143c42993490a6233ea429c50f161221d44298553189643245b1485389b6143c5848875061201246e0869510a61e6c18b82231a863e7243acb090a1e218c5bd84db09b20eb4347946f1b02154c43a4b098a1e2c24326886317f62e3c34a8d7917c6154c9e54b058446419c45246df8a1a428c279450f875a40ac2d386450dae) (ReplayFast.packedGroup 6 0x1a640074bcd8d264e2a3a3c6b10e8d2f1e17d82f901d52f062ab883e96231c5c1868b108b6716cc968496d8d5e1bdc175896c97631acc33086f8832f065c37e46738ac219ca5cfc05907a12e4e21d9178971f15e42cf4425884a2e1e98692da97031be41728863069e04c40cf4b7b827a242a5b8c36906ce03aa442c70306ce1be416f888496cf36743238d2e96c7015402c81ba8133024c04c846896bf45dc9d8846296ab1a1c344813481a303449964b538b5e0f142ec4b498bc2176c2d783d0966f05ec0b78e30966b32f42ad856119852cce26681a4966316c411585da960b04a40e04ae9838606fc09293be95cf00c40cd8cec854309dc1504a7399722dc24e9cfaf1cc250ac70949c7878e11aa4d2c3c5099613da1a8c095012e0d42050d1f10142463a4d1ce9f051125c6327849d0aba16124b0c1a5037d0e6604c839892bb07941a642d985b20a32259c0d30965256602d85d8927307740d2435b80560d6a1ccc3990061234e4698c6f0a5231e2469c52511a5037e06f8fef1c3e248e0ba8fba81bf244406f8e3e922305bc0b88e6a917b22f45864909874a10c247ec699134923e6173824e91e73ac490883f9242d23ae5b191ed1a8123a62818cda906720cc81448e38d0e50c2415c82b1cee425c8c148d78a66268a469c52f18d1232610e9118918f04bc34848bd973e09dc5fd482b917a20aa461c2e9049d22fe2ae849d0b1d22f613182571d112296763920904ba476a43dd27f006205242794833a17205c476844e78a4e139a415d1c7212e3aa23edc31507391e1e02c8152824f049c09486908bdf0cac36844e389c6471c1308ea88b4704940df456b81d602c447344e384be09a474444518962166a1b0c36122810036011800d0a1a012438585a1095a0d941c38451117d136e16f86f888a347ec42d443597b614745d9442d844648da1acc35908cd0e4e6a985151ae10d661ac842d25950036011800d06860e4c290853516650e4e29083930a6a33721c9c5350b4e1b5c6088ba70d4e2e1a1a1cddd0a4234d2143c2870a52144c59942879696147459840e188a21ba2006c0230a1a0a1c00688e911d60d0c07083930d1e13c2006c2871b82008c28688670c2a003426d843501c21a3c27883931192147c46b4435969e2c045898a7311f90a1e6e08023050e367428684e30dae354c21a830910661e1c2aa87da886b012428684e30dae17bc79184ab095a354c38184350b6e15ac1d687870316168c5b185550ace23e22f7c0490e0614342d0456b869a4c6c49c835089c70384347830909e613c4791813707560e4c4e98b0512110a1e011850d00921c0c35793c481c3038414344db8a561454599434396a614545af43038bde0c5a14dc6b5117d008e02480230d3e0a6c38586e90cae0124181853711390c0e024869f0e161ba42d0845b09e21a3c1b282868537008c02483430d6a0c0c3478311053613cc278814b065e08dc26d91a90446138c34f88c689c70c2434784e3001a0e4a271c8c31192238c3538fea89b7008c1a183030d1e0a6c27886b509e60cbc188814b046e46a426d84e31686375c34a856a89c723cc1c944db812e024c45e91fd05323e121d3cc8b02c2302a14dcdc100460124181830906861a7c38186e90cae0e9c43d84db259a211c14d43a780921c0c34488f31abe3e3c1d384db0d721bec37c84ef108e164432c882512b22fe225cc5a709c50c0e41583030686008c34f80490e061ba432b887b097120ae18183430d6a3e3c1978637249112e621a80490b6e0a1c1b589608607008c34f8049118e0d0c4698343105622942d386d70686008c1818dc10d2a0a6c07c88470446088440b888f075613dc25c893714d922962d386d70c4622b466f8ce7114a306a415cbf900460c0c02483431f1e357c35c8847102e370444783ab09ee1a1c41288f3086a1c0c415834b0df209c432c8da086070124011869f0606231e32b835c915b188c59c456b8ad62f942ab8bbe801b00344634303826e0d0c1818bf9115a1e6c428829a915b0c6418e830b23e90c0e0118ddf06861ad419784ef09d6052c34f830310f6248c35992b5115a42d48ab817525d23b1a43dc00d1222432446343038092008c34f84eb09de0d0c4798923256a357c7c785a70d6a0cbc0a58dc1086a1ae44238817104a21ec10b830303722b9c3798591069611943b1c2710ec50c0e6ef90b5069a0d44982836b076a4ae41818dcb23b6425c763492380921c0c59a836b124524e601093888ec7107c32044598c6e18221a1c4590092008c34f87030dd2195c1a182870d1e13c422d85a0850f012438184350b6e0d2c3b1828705ca1be434384f11eae0f044e347638ec625821a1c04900461a7c38186e90cae11641b680e10d1e0c44189834309e23d5c11b816908aa116c2cc86f512ba0cbc8fe8939249618ec91f495d8d124f12070c36d06d6012434f87030dd210d44b086430e0616742d086f308b63c8c27886cf09721854479800d12e224444ae88c70dae03824b0c703075a16822a8d18f235a18ec8d244598046012429b832f1e46377c34f87030dd2190c32b84590d1e0c2434483111eae08dc26d813709de0e9c37d86f90b22196449c855112b3214c6d0841f04e24ce4232493996f62fec63292f71add214e2d3863c8aa3209c985831917f90e9e381869f06d6)) (q (ReplayFast.packedGroup 6 0x5ec00140358a3a1a9431486b9265650ea001c9cd003e1c2c00185a10a6e00d408f870b0b3e1dac62a8d8c8327412c1ff903e823f2734001870b0b3e3154702869f139a007c001870b0b4214dc01a859f0afa0dc407881c903e61d6c39381571c3a1dac70c83fd1c46274c1be85d10baa0dfc70594011c2100d6385859f0b421dac28685670136070c07883710afa28d451e80351c3a3864238811f1c0a07240f992c50ec1047e3b58e1908e203c40958e07038e07cc3b087e5094610e421e8e1b013b12344d0403582ea1a9451b84c30139000e00f809b038628ec07889cd0136070c00f870b06e215f434f800302563aa429b8591023e36a40f980350eb23814710880308fa140c2b94035823e101401a8067025603c4045837103e61d6c3ac8727014e0a4c0ba8fbd08fa1cec40982291f7d047e09583e91c3205d47da400387d203c44e6801f06e215f434f81b1038e07cc3ac88030006386408f903d255a40dc23c8380823f16440c0903a80070dc4078801f0afa1a7c4e681b1038e07cc3ad87270faa1d2420e83531246000c2c884771b31000e6cf8e21255a11f470d838f0a8e10ac0c981950852000c08f8441281e029a491c41d06e203c400f857d0d3e27340d881c703e61d644018923255a05d49bc81c71f7a3edc23e83809247100c4e6859110d311dc06f441d86e203c400f857d0d3e27340d881c703e61d6c3a48c9110d210742c88d990806248a6ccce1f1b0305dc70248699b0204640c992ad10d216446cc8e1f0802388a6ccc403080a413a6c0ce05080a3efa648c37101e2007c2be869f139a06c40e381f30eb61d2423b841d255a21a40c98111822205aa434c869080a38842a38e1a90d341442a3904488ef16440f184f3099a05a220ec06706e203c400f857d038e07cc3ad87270eb22734045870b0d3e167429b92ad10d23884821803508ee029c20e881290d3019c1b880f1038e07cc3ac808b08fa204c16188691c2a0b4c16b82cf1c1a389470789ab841617dc127486986e203c40e381f30eb61c9c01a80a7083b0a4c11443818a8e15c2114c2c3070208a41c34381839e0e020d8c3e901e2022c38583710afa381c7e7806108063f542c88fd7039a11f40f98759102636049bc8fcb13560e1200fc41d003e06c46cc8c91035606bc385869f10d24de40ba8fa49b5307340e48fbc90d3069c0d7873b83ba04ac1f481751f6a10147df819f0dd20064016845b10d1107600f8d9907d203c44e68c91034e06ac0d7870b1c32381c0958e0503923aa42c88e210a0636a41f48e190b22388423e8067011615f41bd8e111e72107439d4f3985860b141638e0f1c1a0d1c10582909b3332444e681a7035613bc6cc812500b20532791c05907a6195c01782fd05713bee2ea82368efb08443be4d99a7523662768c6b50c6d32463858c9107093aa62ce885f09e532464e681a70362007c385869f1d52167429b84ef07d23244758837f1b7a116c07480e70342067c0158019005a04c41e9834b0ca60a2a758c70b070d32460d581af01360dc47eb8e071e723f3c0e6847d00c210147ec8079135608a47e38c9107d63f02114c22906fd26ae16482d3059e3f1c7e18fc5021a26ac1bf4ea98e161a7c00f8e9f890e36f41c34df987a600b40a64dbd8dd2116c8e541b1836213bc02c89cd1b7936fe2ce8487239536f60d38f430356069c0a681231b3336640c081771c4d366672a817520b106c634f92b11b7e13cc28689cd1b7a190c0d781b10356366496e8df78d4e1a946084ddf82da375e06980e7096136fe4e681af0356069c38584e90b3a217c70381811fa936f60d781ab034e27343858cfd0a6e16742798c5510be36026c6c17521fa0ffc7da401f8d3e4ac438585a109de167c0d781ab034e273404d85791b7a067c00f8d8c9b7b31546c04da38032359a6cccda31b7e05d40958dbc9b1b15dc2bc870b0342067c1b28d9900560c4c1a58095286e36326e5cb0b25b62caa6d4c9d302563f226ccc1df0ca619546cc83d31b4300b40cf4d9983be00640cf4d8d821e0d841c34c5583c605b259bcc55166e38426c0cfa502ea381a6bac05b00620f1411b4d6f811e023479a4d67805a0f4a3edc02f005a1f6a6adc16f1e1d355e08580849aab013411a822f14c3194c2ec4a2d94c207c45164d518e0e1682170c20b05c24d526a1cc6504a604bc8474d418096054a69bc16d02d6034c97f4447888e0f8c005801110c91976240865c9a5b018c03283289a2f0ba41294cfb82824b02674c52d0ac64b7244cc8990cd63d4244cc8990d7524de34c893699bb14347fd4cbd88de129211bc05b046d32e6372811a9943157c3d64c97a4fe13c2229c453230d324e2f685e72471322e57a8c798c8e2b3a634c34d0d060d3c04b86e90caa4c3a39ac0610e6931961078250808f10ec0234c5d812e0b840754115822a071c0c94c5582f605d47d647d18fd21f42627c1752105312e96d9427112905161a981448e1b1a943864c478a8213ca61bc14311dd3076186833e813b02740f74c1387f24982605c17124d92fee3c986db061a3a6c3894bf19d1217b475e4325861e0d541924beb8ca600ec2ef48b9859622e25f3c70528f12f8e05d80ac90a719144294bdf8c8a36825eac70b0b3d223e322888e97a7194486a403f81e600fa4b6c70112d92cc63298b30801f) (q (ReplayFast.packedGroup 6 0xb2c080847100ce0ff471780071172097c1328f091e0e4cd47828f11039600449ae838b00160e3c0ac87311e2e160c21c874a802338bc00388b904ca3c1c782825f1e124cd478881cb02020b2c17a829308e2019c3e4936b011e0ed2003c00704be09947848f07266a3c141b98f10800f17941fe82cb08e2001c1f187cd1012196a003c2cb0bca11c4003882f0cb5001e1c68f130022001c16581011c5e0bcc14985e507fa4ddc9bd882100f6091c3158de91e1216e402793f51e0e0a541dac3b51e1538be2f282cb08e21f063c287c10cb51d2e3a58f1c9c4b04ac78142f1a1a230720cac2f106e6072c0ca4e218162070a63fcc7f1db60ffc92e4c7f87e60fe477a491d8dae31fa064c0c91239383e0bc817f03023e9a4fbce0f02e638ba4f8ce2113ee05044f84e21827a04fc5804c7f8db21b6c63f49c993923aea70dd3e5205d38467089041087e3c62708c44508763c5a44bc493112e181401783f09c0f00741f84cbd887632f2702c2d504c24f7a252d39b0949283e50791ab23b609647634a0f941e098412d8e76941f460c1338e88914b293c0a08a0e89c7138c4524df39aae18426f8cdf12242098472d4df184ce096c72e4ab38ab6157c4f349e3956607c40f589e295672acc0f489e892a340644a88e2304ba40326ccc131033925466cc825f1c1918463088df312a237c43088df312a239d26f9c61104ca099c12d8e869be3097c7384dbd87fe0fcc76f4d03881249a211bc3d5005e08da659c5630aca340a411c647216d026632880988a034a049898cb284e714041394099878e0262369c6d3104536a634993d09b3f105c208902e9b33098413490009b1b1cbc15c4c918d121a343044c4f8abe41a2166c615080a0b3244dc89b1f812fd67a290e5035a3f6a5f7c1e9027a3f6a4a8c26104d2099c8c0421992a208625c5cb8b17de37b414a8df297df0a5c14c8e7481b7036c06c803306dd16f678385bd1e252fa606780172571276e3e483e290472fa44ed8097012a18543bb8823069e21ba5f4cbe90c2a1ddc4ed4be986560d944374b8b9be239cc14e8e9896d31944813431b9fca0c6a592c02f005a0c52583c6510bb12be632386d70d32130c2138eb9104e18f201dc3c700762f4a572c6d70c8e15944164ad98c8a32da549d2a7111d1d663128758845b194c1e6822c951b16c41158bd2889f1a7432986e9078e02ec4768be3089e165c7bf8fa116a529d62af882c94ab0ee44474a3d8d4e505483c4a35951a2fa410f8b06942729d45728b6893434d4456c46798cf20c5a4cacbc7070d25769ca90488ec319343b04923a68a16fa434c64517dd200e52a814114251f7e3128d688fab191c213855721750d06186827706811e2e1b28382831b19640c64761844622623afd0ff13291d7600d92de8eb70b9c4c84759844222623a4c6530bb51d1e42d874721591cf61e384f08e77077c4ae46118e761844741473b8e76097412c919e8e77463413191ce8e57018403180671c711c9e856911110b5185e352856925f115ce029917089a32c9457d822114dd11062aa84bd0b4e0ee400a842721cd07ce02c84f08193110406481f288ef19442f04441835e07ca215c47f0fbd108633184950df5107624283ee87030e048d5920904ae476a1c0c38104ca096c8e34381a32e097c8c1437d8e0a2dc437d42fd8d2e158c41642cf8e0e14dc3674289851206b40d48f4e85133cec0d790ee8433086478a42739e363f540d58fee84533f340d58fe684333fa40d58fce83e73d2c0d48f36819306b4875403d819200f457b41b195e22a4c1118a7c81e3087410f8bf4819303240788aee823f047c5c5821d1635047e110821f15f103c630b8af28193187c3128d90807b365c30d8d9a803f189c6cb40038e160dc42be869f01e2273400f800309de13b401e811f0dd206c408a821906f60474a0092ab01921cac13182650ebe07cc0e48e431c5a174431982e713221ac41984219800613bc34f870b0b3a3a7c2d041b18e16175c0d88387056608c20d8c5d7023e1c2c2d0805906f606c42eb845b26c506c622d809b055a3c8a0cac1f30ebe1e2a08fd435030205d4858411d823a06040ba90a6823b04747184115822a060462740c981e25004900872b01921d7c0f9411d82ee3aca08ace8102ee38aa088c02907a5029e06a84b0813b049c0a6407d840e0bf201ec70b000613bc9dd859c80072734385800302fa00f42d088690b3900f600189cd02de047c34f803d0b221dac62a80f10e1615f471e8e3908e201f471d843d094e047203ec455013900f600180f1139a007c04d81c3007a15f41b8816f023e022c385869f0b3e0fa403e8e411c72274c0e6806708fa07cc3ad87590e921c9c40980a70222389c08a8e2f022e38d416b82c91c8a2cdc2448dbc822f07741a381a0822b0b3c14b8e3506f62cda088ce41022a4ab408b407d8e16167c1f4800301e2273400f803d0afa0dc408f808b255a04440e381f30eb61d643a48727022a01f405480a70362086403381951025086677385471dc106c62108eef08fa3b820cac293066e0b0c13981951d4a151c75041958512051e015816a822303c44e6812b0006047c01e801f01161c2c1b8857d0d3e134472b8e4f1ca20734033838f03e61d743ad873d0e4e029c14981110e22051c0fa82191c9208dc2eb86e8823f) (ReplayFast.packedGroup 6 0x4249ee406180123c2439082f500f63c7c36980611e0a01fc9ab8f1080ff12043e08860801301ec78f86d300c23c1403f8f1d039a002478881591e1a15c40e2886082b301fc78e8f05039a120403d8f1f0da60184034800102124f84785891708ae1dbc07f87b51e32197431d81588013120403d8f1f0da63c1400080091e1a0b7441041c580ca01ec78f86d300d2082c3c4878526f60d7c12389d11e2e07d4783839f009a00c20a7cf05041621849c18f1082030b1c23883fd0bd212a43f087c926f6420203dc07b1e42040478a83bd003a4ba2080c07b1e424db4786874b1aae3c6407f8f0503c23c040e4806308e205dc78d8d5b139a4df47898f0707e604049b587c903a6076c0e28f088203023c44f8f0b04ae3c242fb825480f74db47868f0503c23c0403d89ab1e2a355c78c814f1e120ed4080407b838e0bd46ab8f1901fe11d40f08f0100c64db4786874b1e0a07242c185eb00f6355c78c89cd27c90bd603f8f1c85c7123c16f8820851b3c141058583276e3c720edc47107e64e3a0a7cf0509463c5c238936d010a273497481d31e1a035c789801d0f920fcc3f0814f2185040678a80071e3e076c78482f50bda3c1c4e8937b0f1204020edc0071e3e04043c487c903a711c404289cd25d20354789801b07e60e3412785e307c5040645c8371273a3c3a01ccf0508e2125478e847f0b0612a2008cf1501ae3c240088f0700723c84171828c80230b1c03380ff08da082c00082f51e42123c24a8f171e3a02441c781db03a64dac3e4801107c100e6163848f1e2e125478e81db012203fc23681011bd200e40e9873483c7078c6f44147821a051a105c01903c64ba46f441e383c2082a099c1310266078a16ac10b00fe3c642398f1c849303a412742438002097c1308f0d104237a20f1c6010c0e1a420f0c00102d9076e1ff847f1bd10206249800105be208400b8080808f0b1c07e81f7048e1da49a187c3008e3c742398979038f024403d4047892600dc972876b25a217d478b8f130716011c78f41c58bc617a49478f1e828f0b7c9c340f785be198a03fc281003a03dc78f807f003a0204786839f1e2e024478c846f1e0a03f40e387cd26fa3c1a07bc281073e0e5c78980f708ca384478c8409199103de140810b22bd018600082c305962084786400584b6097c78392bd1e190006121800101ee3c640028f1501ce102c403400181ee3c64000846f1e2e0014315400184863c14000808d1e06076c48f400181ee3c6407f81e1028e3c240e280011e3e098441793de8003001478a80011e4217d4787928f00c103fe07f8f0483c3178c0028f1501ce0fba002c1471e12092478081e11e220b4c0e281db1e06023407b8f191e0a03fc03293f11bd20ffc238936b0f920b540f1800507c60964130838d1e0e3c3c78f83eb1e25078e1248f01028e3c240f081e30bc617a478f8f250c690b5607b8f1904923c0478281e31e3a160c78d859b07f613ec66d42499e0a05d412140f781ee090e9f88de881ef202c1218f011e0a03dc0ed8f03011a078c78e81471e120b4c1248f1f00ca07140738db7000201847908f0f0d9a0b5478a847d10261e1423c8f0d04ba218223ccdd701ce034c25a91fb0caa0c8a124c24901ee3c12124c479028e3c2413081c504923c542f48405088e20be169880b90163c42124c1471e12098423c81c525ca3c5c04880011e42202c78882491e02508c016816a84930b4c19082490bc6501a405c1e10415201e3918f128e6f084414844798e6e3c7423e84791e291cde0f1820a88f311e403d457181fa3c120a3c57101ca051a2b8c0e526aa034c00d92b91e0a20bc780428d810a37a2000c00100c33c6c0c08f0480033c1414680011e3e05d47808f0f0d9a03dc0e2806103c23c4416b81db1e06023439b880703c63c7478181c501ce150429f857d0ae2151c78b880b086d0b5639192d10a7e0b161d084f680030a3407280011e12090c0a38f008003098416a81c51e0a03dc00084050822105c78a8f1307d23c62105c2431e0100861058f0b005e009c01082d11e420b1473e8f1d0a063c5430289b8858b0b144328f0c828f051c9aa4e05a2be4aba4d5c1771e35247e0ba8f00918f05a409688c687e30fc412748659e0a0424417c1751bd10fc601780d707e100462818010904301a408480ea90134c1c3a744a388fe4db4786846f01fe019c048874b09463c740e693cc8947071c3a58067012211bc07f881308de02449be8f070f9a3c54251857d25b202123e6c0370bc617ec8a444a388de1f744e68f1327ca0fcc251474b85860b1416382cb1e163c244d58f2088ff0fcc4e68f1282030b1c23880670202035c24a848f1e3a3c5c0488f05039a160c40987dd0e960fcc23f474b88e210ae25181d7810e4f920e9c1d703a610aa398c1c3033d1c869f580d7005e4b42254c1010951196e3978f068c574b9478a447f810e3c4a22bc08f123d071e0e481c70857389478043b584ae09747838de905ea1c8478c42f585c64df46f442e382020b5412e83ff0855002607e81cd00110a3623f847508f63c5478c81599e2e0e7c3a740098bce097c0ac808f011a00247858f0308ae0d1c171829305190566163806510ca4cdc0fa81fd05264c5478540018bce0004702414f887210c2000c0010012053a03dd2e51e2d00460b48f00800f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x191468e466f8d3219ba3c6c6491a711e2e34c8eb88ecb19343b247898c9a344a3c2c36713750e4e0b9891086870d0c1c9476f8ac641aa3afc70b12290b161cb82c48e9b4b941f484668e97015c9934735868e034c06a893913460494710408181021c8663f840307f60fd476c408181021c8420784071dc51c8692884151da9020604092528e331c6491946ed8a6e1c1c2cc46d5829605241df469785ce094a33cc55d077214943af465d86aa18aa32dd293009107be9c681ee8c771ac46d98ff727f2203a315c30f263d04be29b84f28247048c09784f28c0f1c2c90980fe8c0b15640c786ec8c07195499745ff8b5a2f4a2f5c69d2109135e29084d6816b02d41ac4081810249a22e0c1430ac606ca2dfc48909690a960528565252a0a922dec21d043e2fca2dac6950d2e33422cdc5b5052115c63278a7489cf139c3a68ccf0a3e34c21dec4ef0779143e12081610651060e0b0818282a7016427792ef02a513ee881920c895344c484481751d11128e2e88632891f14dc36a448b884e143c31e447f8d4e11f6349939688f31c143c544738db60c3c41d446d8d322104371881b0f36111a22bc64d0446205c3c984478cf21702215c14116990fc68b18cd50766341a1f5c55d194d0c0e186830287cb17dc68b43e38d6615dc32f86f687c31c141c243bd80b23ad41ea409b81360a5c05043b5a60e4b421d1c2e723350e7e015802f19ca2da41ea438f914a04fc09e8bca87171acc37d435fa74e1bea17bc1bf00a206f217ac05700a60702179c83f0ce216fa172c125033d060e09e8183195a23ba171c66d10950b56a2a8d14858f18643108aee851b19fc2b742438a4a212a105c20b0486397c12c912e8487098c12b8e5c8417448c72d825d224107f636d92dc83c70d943fa41e1877200520edc6712535075e33686690ac63fe20e9c655058107362b18a36838f00b400e814c838b071409f814114210716529813d179d002e0058f7b1ec20a547b9415994d604f45fe406780c6019c7da414f83be30aa080c1df034903fe3858384810331fc2058ee480ff1954258407b821a4afa034c30b16f5019632985de80c308249fd404d89760ee42b084de808f0c2c67d8847251900e6018927f0a45008608380bc802305444e9400b801647dc14c919e80170a7414b9194801307740dd4007896215bc25a4005841e093a000c1e3008e178c005800100ca3c32000c0070016011c2f180091e2a0014790807b1e3e1b4c034800108e20ff400882e901d6123c01c8f170fc20e3c4ed400b80f63c7c06a81091e1a0134784800b04ca196a005c047000a3c840268f090c0617fc0008db70016231c780400b809a3c2403d8f1f02123c340858f1900123c541fe847101da011c2f180671e0a01a410581c900c212a43f087e30fba1f243c683e303b60f94430800b071e3c4c78888131e2e013c010839880c3011c0028f2102163c640848f0d01da178c0048f1500f63c7c78285831e3a018416486f51e2101860e483fd08e2019c03087c51026002c1f140618f0a07c417b404d80123c5403d8f1f02163c641fe847102123c3407680d701aa011c2f186d31e0a090c16380610201011e0048f1500f63c7c3698f05008e3c242f4804d01aa035c07681090216090c7868f1902020b1c23883fd00c30a3479e8446809b002478a807b1e3e011c78485e9000a3c843698f0500d20004008804d1e1900467848009000a3c8403d8f1f0da601a4000825f00c203ac24480111e31018603d8f1f04be002478a85e9000a3c8478282e505d63c2c7888061122d01960048f15000a3c8403d8f1f0da63c140348001009b051c16f82e31e3203ac78b80ff08e20ff424a838f1e3a0f8c2c187c90fc210aa023c0051a2e3c82004c009000a501c790400980f63c7c0028f2101023c34004810b1e3215c436980690416178c3028f09058e097c02387890f1e4dec3f2824703ea07dc783804d00620e5c1cf8f131e2e102465e404780ca3c2c0028f2101023c3403d8f1f0c0a3c2412f82c70bc600240858f190ae23c140a782f31e020a4c03f80471e0d01fe02693b280cb001479080811e1a01ec78f86051e12097c16385e3001215c4782891726f61e240a78f0103920b5422b4009800a3c840408f0d092601ec78f86d31e0a01a400080eb05860ba417282eb1e123c2c788825f03fa00242f1824700c34dec3c4886080133c140028f2105d63c440e582e51e16023c0408f0d00f63c7c1748f0904be0194161857100123c644308785102611bc78b839f1371001603d8f1f000a179478a85e71e12178c03080d507e1018603d8f1f000a178c2f28f150bce3c2495c934f1c0d00260858e04800b0014003cd571e3100160028f1500f63c7c003936d1e19001603d8f1f0012035c242848b1e323c5c0308f0d000a4af40438f1308ca4f941dd85bd08123312002c00900f63c7c0308f0d00fe00149a78f0880ff2bcc2458f17090a3c6406b807b1e3e4af404385bd08ca4f941dd8aca80c300242458f1701223c142488f1d039a121478c858301fe11b406b82cb00c222c40eb85ea80c3035c03d8f1f04ca4d94783400980f63c7c3698069041600240308f0d04be09947848f07009a080c018839707463552030c00900f63c7c369800102124f740028f08801301ec78f86d30002002478480611e1a) (ReplayFast.packedGroup 6 0xcd431b869f0dd2359c1b780d505ce0b7404284e31581359e0ee88230b3e117c0df4ca189ee070c0de846100aa359c0d2497f86ca1c14a33897f0df1029e38287c50ede16842bb80a6989f217c0cf831328d11dbe3e2887d0af21dba489cca11226313a061c105018532f60b090c08de31bc465e47c78de21f1a3a5c6f10e951b5637886d48c0f1bc4303439f8de20e7a1dfc6f1077d051e378814680731bc401c49958de226526bac6f11f310df6378837c8e4f1bc43934cf58de235d264bc6f1192d16063788580978f1bc45e34b718de22dc2573c6f115cd0e66378839886c31bc41b0487b8de221ea1d6c6f1075915ae378856a99db1bc46764cd78de24ed2665c6f11f350f9e37883e6966b1bc49c449858de239f23b7c6f127d903ae37880ea80631bc401844418de249fa19dc6f12511073666a833b039a1c0434d8cf31476158c5d9814308824a4c59c8cdf0446261438b4441867633cc1f88cdf14762ecc0a18563097613943f8879b11de306a1a8c1e906f10cee19d81cd19e61a6c3808b05199233e42208ce683df15a40f741cd839a0d4467e8a3b19de1dbc5d9435199be07341a88cf300d612ec66b8ccb136a33f459a8cee99af156c6774ccb839a01ac67e86a5073640cc5d94b35817637ac9408c1a86a333cc0358a3506a2337a51ac64b19910d4659a8a34839b0d440e649bd8c8a33e24dac64d167107360e68cdf19fa2ecc4da8a3a86a31bc46798703067626f458286830cfe0d442db8863075a14fc43e4b05a52600324deccdf0afe12ec4de8cf307e20d0c1cd90d8946b12ec1cd8a3519964d6c5d14a35873647924dec5550ac233024b4c39b12d124b63ce862a90d3058466f482f8de22f540a38e249047375c2cf47ed8caa4b5233cc39b116519b637886b307c60df2302c65513ad00562b083b90cf219ac336892d0029163e6fe858e88db08842d2830b2266369a0e6c55503990cee66a86050d5e1c0419d861518e2339c5d98141105d0cee302833b0d6e339c2aa8cf316722ecc3268223073611b235bc7010d364a4a302ccd519fa31c46738bb30a5a1812289c51319bd16d637888e701a6039c2bc837c857f195405d82be86770cec66445498de20f841b48bc707110cee6738cf3067633e466a8441884e155c1dc84bd08821854433850d07ba1fb43f388290ff2214c4de854888830ee42138441137a28d219dccc919aa15fc2da839b18e233cc6738cf919fa169c21384bd0772158486c88691046250435b833a945718cc3bb47d1820e12c2333d26724b6151c88e40c5818a21cc02884f689b3335c26c8cf4809b0784333804c874b28ac3e8439b8db2339a056c28501762c141cd83a501592c163788ae700620d1c5824e518ca211aa727c63310cd392636c92a29c8b0f042784e41821a4f72386c5210e1938be10b8ffa9c4b1c2c1c44e1586622f9a703c69d0ca64ac26e1c56508f9082e6e19016823b082c08e818102ee045412b8e2c9c0b09648434df1859e14dc34384f29bd337c48968e6f04b244e26dec653265d36de0b090709b6b0c2c2ba4bc18db22f020e9c0bb03a536663298e7e92f71c0c4bd46798c9619e26b7c55708f93246277878698271564a09492784c63a4a055c0ab1df2304c93547cd8d461a9c550468d8d1a1a24347860f124e3242055c0ab0f9a3ba26adcc5517eb4de4792498d8dc2263245cc5b10406176a187c30f117103be21e80ee946b223c8ba88529137284c51a41ab97ea226a0d4c1a9035a06ac7f641a9800206a47aa4d558f661d9a5facbf5035e06a47984d39803e3762698cf87035e455a00fc01f1a3b23fc6798d138c522bba00fccfd003e2bda681c2951eb533c66f1836e99c30fdc6814cdba4ca49bc1f992769213022c0488f3e891b12344844cd185de2df2667c08f011602447b74cbda4fe13da653cca70af532b63818bb080eb431486e8f2f20b63efc871807521ad329e38186f899274d840748a7498ff1c0c2ce4c5d80a608d25e8c55d24612f2e6478a3b03da33ba5c3c591095d202e4058a490abe347a3e3c0970f8d2e060ee83451b31001e08691fb0912001c9f34b7b982a314c1ef8c3a96d3034c07384b4954f0d941a54a9da49e324c8ed4a75821a12d2515c8d70a3633c24edca9d154e149454c49d1811e022c7b649bb8e0a46223e8c8d719c214c46b245118d121a34305441b8a224bc43e8841a8c270ed430949ab8e7a1a2c5e9482f8d9e143441749a3a84e21da4bcc35528e918160a0882e85c70b8c302496ba0ca4b6a48fc6931b69245e29288768223005c088480d827a28aa2c4cd4f0c8e341a0a2c80d0f7207c499281450b11245609e8a24922328bc09e8ba0861f0d5418786a70f3e1ee4193816f06ed22e61aa830f25c60c643c987b928d5229670a81791f61227e04982b890cb191c5df4025804a0532430cc750c9632122e0c18f02861702420c221060520be88a88769007200c09f813d17a1202e2ae856514c5201e7f88c0b20e91f9618682210f1d1f8e9f989cd1aae11aa2e0cb870b811f866c7896b14d51f764ba930e8f9b0ff46de42a18c920a82006c5b90019008e2dc80228f0b03943c247c98ac63a3a2dfc10d0b7d1f16385859c8f87043490344538906114a036c06d18b90f8e38183e28f83022c6b747b586d62e02109c5570425199636c86648f1f)) (q (ReplayFast.packedGroup 6 0x1c1437480a703c6216c29b89bb01260b7c18080d31de5024e4dd836512ea024c0df8199178d029e03d8e1501dd024e15a89ba80f703bc0e6869f0e0a1ba404980a70c0a01ec4338615046205e40e1937502b905e6118846127e613e40aed391167205742468115822a0604895817920b9123610e821f1759060608a8e5a82bb2af4541848d155101ee04980ef039a029c30286af0e0a1a7c29b8181029613bc27593c1167205740df818b0b0a053c232807b070e0e241a986cd0eb637cc24f4585839a03bc049815d037e060435781490e0a28d224fcabd15062aa4111883c82bb03bc04980a70c0a1c14059815d071201ce039838482bb0734077809327e6029c05981810c0a1a7c0a586af09d64f04382815d0c5e216a0aec6af039a1a7c3ad86cd06f60572246cabf056f0c343c64181814e024c35780ef039a1a7c38286e90506070c0de80b908c21bc427b802b12d105763088ac0814f024c35781cd093e05240ae87b7014e23a40df40a7839a03bc04986af02ba029c257849f0f6e13b443386150e0a4e449ba8e4f20a6052c34f86e90c864bf41c383690e4a12342bd80d701820adc5608585030225ac0bc81771cce398c21d8e6892d725ac0ba8edb1dea10ec776496ba2c22e4c8b94585998a303c5d18cb7198d06062c281811c6e38f421d8e3a83030604831826320b9161686d90c10876434a053c0a70b091c9635790ad0cbe195c058837c82bb0734077849f02921c140ae81bf0e4a24e41c24725839a03bc049815d037e14dc257849f09d6414c0a4937502021c924b0c10f16e11c96792872506f6043a0aec1cd093e13ac0498537029604dc07786af0d3e1c14374864307364fcc97e838707120d9c366899100fa18445418aa9156e2aec186815c887b25844b5843d08763df24b5d229088a3e024b0cf83247a10fc915449f8126073424f84cd037a23a612289391e49127e357869f09ee127c0e147258d5e1c1434f90ad06fa197c51a93092631127e02a8724812703bc0e68705093e25840a4809311d21a1c4b548e9839a03bc24f8961029226d434f87050dd22b0c35992b5272215041d2945d007a4cc4937845b21c223a437993ac91d3326c474927a95870734077849f12c2024c0df81490e0a040451ac9390df5116606d8b7081270734077849f12c205244da869f0e0a1fb404980b327e628d4343868b09d60e9456184590df218be8fd838688b303bc9bc8b710dea124422c862e95870e9438286f706fa4e4432f862f807a18bc8bf8efd02ea438251ac69f0e0a1ba4230945c936b1a7c38286e912ee06fc49c81a5136a15e41c549b59272069407280e7130315e433186fc92f324e40d285790b2525de82980b308be2f542bb8b7112e70cc407f49618d3e1c14374896103861184a2c4961838606f4230845f09ee09145ea449f839a03bc24f8584927713cc27c84cb126f0f4c02a81c2893f127c25781cd126e052c49d86870d664ad49c88541074a517401e927721c21d74665927312c23e8c21e8cbf02c2303a4b0d3f322fe05d477e493b839a24dc0a480ef0e0a24ec4b0896b837e25a649c82450df525860e680ef0d3e1c1437482b512bf0cc41c4493b839a127c2a087b6926f127c0e689370d0e311a49bc49f039a51640e181cd0d3e02dc392449f81de073424f858490fb375c8b889608b0b1a7c38286570dd1127e0e680ef0e0a1a7c37480a70a1a161435086b318e233f45d9803d093e04dc4b540a7a0a61c1405387c5070e204e2bb85790f5b0d9c2b5449f893e070a2dac579178d161634f87050dd2414c2da849f856a07661988e2481df323c24f8cef039a1a7c07781d90e02196c4098cf2893f073430b81d889370a0c075932910f90cbe34c92a083232eac5d381911751076607781cd03b233cc6478cfd167226d41978cef0936154c673449b8d2a25a2197c69f07361c0c46d8b05126e337a164cbb50a422e9a0eccc8f052607346798cfd176624ec677853303e2076460d8ffb0d4e085c1978e0083b31a544b98977073628d466487590aba36a497985850f5a0b2424f849b03b24cda49dc69f07361c0c1ae88db2526337c321893799ce3324290855725b923d6477813725c1232e1d5870d9d3624da077cc8f0e1a33cc0778701039a1a7c6388bb319de07c440992931672088c88c87930f724e8c56048138d2a1abc380839b146a332466f855d0a3620b40a247b78d3e13cc278814b0e4b1f6c1e9470d81de073430bc537125d140e1aa81f10f6e18aa237c30d12f10e9e2a98616865f0bb40e940ef81de0cbc1d285410c6e007c92442c3a7fe0aea077c01f01dd0466307943101f72c941da40ef839a1c0c650813711ea1c342818579029206940b4814b0aee0cbc31b9225216a445c03181d5074e0464077915706e60bfc90440ef811a069c34f829325264cbc2b5896501aa0b0c92092b900fe3b1c92380fb08de204c465872523fe03bc1578f8691eb1b4c49d898112be23d418686a5129d1c3628181cd1942052c09b8579065e0e8c1b780d505ba4ae431b84e315522a0c561870d157132862818579039a1c0c65046138d161a3c3094ca18d3e1ba46508b330379140e3818d6707161bf401e862f280e0cbc912924d2472140c6fed0b51bd74e44635c12b0379140e1d3850318d60d546084da7a7e6070a6b3c1cd0e06) (ReplayFast.packedGroup 6 0x46616683dd0c2a046462381e301de046430a85ad07ba2cc4369822d0882194c5a9869f03221acc1f1869125a21a320c8c0ef02320c4c16683dd0b5a18543298b530e92085c623819105922ef464790791ff61e6c3c98851061e144a0c8c6b50b5a08b410b8325039a0d4c676818b03220e947fd43258736306460a8c0f1822191c2e241cd864a2fe45d1864703990c9635a830b20f23fec3c8879b0f262154525879d10a21ee45e6431387ba185407781190ca6311c1668325014e0f7416680ef023218542d68749042e311c1cd8693177a0c4c60d43258d3e4ac2189d0790f362afc37142c9873630645bf8c0f17fe191c4364119859a01ea077c3dd01de0b3430a807b188e127c6418c6f0d660f8c381811917520b2434783250b6e218c47184ed09350b262d6869f0da6515c34883130592143447181f3078a335a164c6d307220b2409b8353134a13dc1e68ae68233127c3598c6f19060b341ee80ef0c2a01ec6238119099a25e45d4832511c613b40de43258a1a13a42258ffa82330b3403d85ad093e0f8c359861507ba1a7c08c80ef0d22083c18a8127026206f2164c30b0d4e3fec38e90ed04b61eda077c2cd0c2a0f7403d8c4703c603bc63782cd07ba185463a8df717860e6c34987a125ba1e742868585177903be16683dd0c2a01ec62381e318de0b341ee86150d6a01ec43e8df717860e6c34987a10dc64b743ce879b0a1a238c3598ac3047603bc1648325101a4b6a43ecc8107ba0b3435a8c6f093e385434f835d0d6622141f186b500f61854623870b0b5a046411d897306a60da4496850d11c6168424d83cd10f924b635393210e3a21145d3892d1729127e64183dd0c2a0b3403d8c472816127c6714c83859a2f0c1cd8c6f0d4e4b74166862e99030b3430a83dd00f6311c0f18c750e160f741668c6f0d4e185403d85ad17860e6c34f86d30d660f8c627811925ba14344718c7f078a15e496886090dea1684720838691c716b430a83bb09f24bd49c2932311c531d61668c6f16721a9c166861507ba01ec62380a717860e6c96e861500f6311c0538bb307361a4c371879b27f6292a637c2cd18352ea65d1855717510b3629a8c6f0c52185416685ad0e922a947178bbc98df14d431483dd0c2a0b346238aa51a56343c56793e315c531b66368a490aae2972636c5650ab2345262ecbf916162e842808b9c90fb052443e471d8e3a1baa627c70b0d660d943dd94670df2077c6274c478b5a2af2611c91d1a562e7463a855d27dd0b363118d1284ff0b3413f8ed508123b8a5efc5650ab2308a521ca5b0aae290a30fc5591a210f7668e85ad07ba2ef430f8cd51a3a16b41ee8615177a187c2d68749042e306c6ee8ffa8c3f18543a482170c52187c7fd8aa487bb0f7466a83dd0c522b5a289cc6f10d62ffa26ac69d0ca20d721eec3dd09aa144a1eecbbd1a3a135460d8b3907ba08747fd44d5977a14a43148d1d07bb18546e388db2642211c3f48aa51ff64c4410b84dd09aa203c32883dc979701246c58cb118ae2dbc2808c808fb71f6c1e84bc399f2192459c49e98ac6156c4f44bb58ac644d2280c2770a012eb6072939897571b6c36b8b28972715dc0754b0793723abc37b4ae586b64c8c11784cf040d2b16029805703852b0e2d68ff7072e50c255fccf90c8e332255ec3c7160d137e5df8bf9084e2f921eec3dd09be2aee2b08d14957304a43c34ab7958a15944f3474b8ac2279230fc52915ad187630e8ac10c3e33da30ec6290c3a2bca305c2ff021d17863058ad68bb300641e685e10c2a2d4c34e86d30bb21a2c342874a955310141fe8e1c950707a45164a4b9572146455d45e18da618542f085db148b0f346ba4a399d86408c0bd9152946f4df44e685e08a5b14842968d32946b15845224a318aba4b72512c019018124ee36d893a8c17156c2b08ac88b671a2c36a84f2857b183430584910b650aee15d8c5d057926f65728bc1149507ce0f984f28e971d2c27b49b59ba614845e141d7827e075a0f7c55303dd0a9632782a4934f158c2aa8a5a8cc3198432f80ea889b156c226496ba1660d3249dc6d7190519e60828e2483c719e40f18a36922b0cc492449138f3a1baa001c1b3000606d2474c0bb037d20f6970893a8c0f414c30387c48f6f058455c428f84220a3a392cda30de1127e2ab8cc283df14640f741cd87362eac2e28ba682bb196413b8bde80f7306c03d8a3b02ba33bc5d98cdf030707ac28d818282bb33cc24f81cd02ba306c35782cf0c2a2b045d98cb719f11b7e1d58137288118be2908cde8843108437c449f893e1c1431781cc8b0b1acc36f868b0d1e132ca18823b0dd631fc1a9885f0699127e24f892f02bb01ec0ae8cf3147633f46778533137a16120aec1cd0e0605743178cfd1766337c673813d0a4215644d340ef873603bc5ca8bff122a12fa33cc5590aca330224fcc8f039a33cc24f87010c5e14dc03d86950a1a0e6c0ae8bcb122633ba317c643265d127e24f85408b0b33bc2af8cfd003e19e224fc15d0a1a073434f839b0e0633f446d901325ba156467341e38aae28c20c0c6b3077e1a420aec07b147503be512855918d9029e05385650abe330a053ca390aba28c203dc1cd0d3e03bc38286e900f60d944ba815d1376029c0f1885b01260b7c3b7804882f3015497e415d81de01ec1b281cd0d3e))) (q (q (ReplayFast.packedGroup 6 0x1a4c0c4cacd17822b820c3c22120f1011e0c38047181a2e440778aa5163e1afc42887bf109a1dc417793a3043a09bc0bd824a830f03bc0eb8187008e2e4435f88510f7e213c3a28a23154a07a41a8813d0496098c0c44187830e194c34e804701de0dd41ae83790dc2091c5c8844d18690de635f88470dae1a4c496882c86eb061c329869d03ae011c1ae80ef0d7e213c40883750dc2191c62b8c2d03e20f1c2c7437581de1afc42386d70d2620b462b85531899061e0778047154a2e440c38c5e83af011c60641878b4e191411080f88273085c09b803a808f0dd402381d701de1a9c35c884f0e8a211c3c98139030e23c49fd89fe86eb011c0778aba83af011c0eb80ef0a160dd20c3cbb3142201e40f4818702c22f6a1bac6b506661a9c35c88470f262444549835583d21c3209cc9ef11e22a42023c13901de1a9c35c88470f26011c1aa80ef0d4e1ae442387930dae296c23f86e7179d0d567428ad727f62d42023c0470a16075a023c139008e1ad429e84d717b5011e09c80ef0d4e1ae442387930dae011c742850111ea162409d9032827304e41aa83790d6a0ccc0eb80ef0d4e1ae442887bf108e1e4c42486930b76142c17f8b0b18ba0bbc1ba920906a62f6c31a8161195a427409587dc8b7741e447793fb042e04dc01d850b168e34ac5e08b648a171a7422c41398d6a0ccc07786a70d721a4c4238793152222d4477813715822b740b0813907be178c28544b9a0f223bc10b81370b750d561bc81d701de1a9c35c88510f7e211c3c986d709720d545f681f127462c2c2278865145e2efa1aac0ef0d4e1ae435a8333108e1e4c83c88ef042e04dc01d85bb00922f2c1aa8c228b772fac63584d3939a274a25cc6d715d62a4483c88ef042e04dc01d8c79145e2b3a1bcc1d706f21a7407786a70d72211c3c98ab517424fec59784598ca60d721bccab503ae03bc35386b9108e1e4c5d093fb165e0de452888ef20f20f1c09b821717d50de65d08cb103ae03bc35386b9108e1e4c36b93ef11de41e42ae8137042e00ec64c41d783ae12e407786a70d72211c3c98a6511e22fca0ebc37901de12e435386b9108e1e4c40b8eb71516191436b8bcf03ae28421bcc0ef0d4e1ae44238817111e3adc32284b90f261b5c48886a70d72211c3c984590b7628441bc855927ad12e607784b90d6a0ccc6b481610c6e37f225cc4d301de1a9c35c8847102e3adc10f86450eb21a9c35c8847102e20945858763177e12e403d44d381de232c56b84d315212aee35386b9108e1e4c4884ab9a7e64dd40e148cb91962a4255bc25100364ba2559c16b13a52ab60a581491ae92a6e01d8bd30296052404c8d749517088426988f113cd0de635386b910a21efc0f483790d4e1ae4427874502c2061c1318a8a952715048a948dd8abe22ca26bc6b50666135c46e812b272243ea534ce85169d24465d0891111dd140602486d70d4e03bc5e58501048619241aa8b2a94b7192469e8e85161529463238c9889a7191494088450dae1a9c18584d320651d8e3228762940704fc0a08a029473191c6164763a3d2169c549821707561d8a517c55d08fd011e0238c9c91bb135c9c88a3886ab0d5446e4139908e1e4c4229079027223ba285c8450fe6211c3c9850b1d364cc463590aa8e1b28bc0f88a628b772f6c22ccffb075616ec38641db86ca116200ac5250029065633481da804f009c0ca43a78a320e9a527c70b0b4113b62768ab89213023448445238996148a525c69917f5257634c895c8f6b1b5ca0e42f38d2a0bca121c55b048517be38385ee8c7703943da42138c8e084a245c62d0c750e7e323848a83b71b740ed40698d4e01a204dc2ed0135065600d839e81fb03f40ca4a478d3244ca436c6db10d916064ba8580804703bc35f88450f3a1d840118b2c8273010c3ce830b1a5a1b5c09c4763857e1d8c5f1402380462c745ad865d1651232e35f88470f26205c36b85a71196223a521c5591771184e3438612946b4b942314a2180d649224f5c0ef123a04ec45949e98d220e742768b9e93cb0edc60f494381720172269c6930b4e480c2698712925b315c2ad8c348a03327461a8d4f16a2140463d48e382e2438243ec5530abe296a431ca210ab2312217ecb1305fa27ca3b4c0ef08fd1c3e459847d0a66250a2d5c3650841168e2d181c2898b0cc430342478f6e2e246e38c3083af1a4c0eb8ce8827304e43ce8161263e0ca40fb82d3048e1da438785ab098a1c4a42ac5551575011e5d0804719450c1e15883068fbf1f7c56e4123824605aa406c6a71535187e52185650c3d0e2e382836507151ede62b852518691d2e4788a688e3b156467f43cd879a32cc51a468d8d1a29442b08a468d1b158c2b28d048d0727ac2b28aca832f065c1c345d998be189455245c595d616de28c8adc8b0b121c2448cf08a272fb42928bce8a231a943538c3c893f1a3c34489910a21126e35386a318b5112e341868c87bb1b6c36b8aac83231a8c0c843cd9966293a1e2cc530a4a30ca166c2cd0abe15946124325976a30c42af8a1886272f44564855f13c90c3e2908c7c859b285c2ae8a1e85932adc2b1874a83c72b342b289ec839b27a45598ad083231a943538c3e81df03bc30e4119833606f2077c0ef059a0f743698615023201ec2d68653166217643a48b53042e21ec5de8cdd1835) (ReplayFast.packedGroup 6 0x1b645b042cd895e1afc4238793059a202c5b78b39168e22cc24e8de487d730841f54571818612bc0fe80ef0a1a1afc42387930ae234ac166866f10162ce45a3849d0a1a1ad445983311ba919be0618b6e859b08749fd82cd0cdd15c628683eb8d2603bc35f884707d6282c6bc88b287d71b745f68a11161615c45df41fd81860c4c07784af144e07f45758ac1154a14bc4f68de508fd07f607780c3144e12bc18980230d6a143435f880d109e20445758ac1159e0fac4f688b303fa159c6f38aaf071618d2061c0230e1617ac07786b516e6030c9b688db17120cc4a0a8b4f167e08749fd831d027a288a59fca11177e2ecc0528b3e941f0b6c31a8331141d2e2654889ef027a236c552850715212dce011870b00461ad44af406995822a9454889ef0a6a01a2121cbf9179e2fb45c886d704852d6e2bc80ea96a7087451e4b4f961627fc4788b1e967f01e46fa4b37816206fa598c0ab00f52ca65948af6940f281c57a4a73a7e6355c2324215842a1a424b3c9670881085610a844093032604539484d909a01ea597c489090e1bf24b7c96f1da52cb61008e8d04ae3ab2594ccd119752c760b08c3495bf01ac45947b785b60e1a0c6c277281e06343da430780a60c1a338c67115bd1da669580ef123a04ec3b487b710950f161e288b2958f2b1c5774b138e0a0d9c5d843c5878a11f2584cd290c9636423b4c91d0ed10c3e299830e901b1a944064aed8fce1e741944ad58c9630b2563c64b159d13f627e8328944f29ec3278ace930314cc58446718aa6157456341e18d7611f442386d90ce21b6c49d881718ee078463949618e0a25841c3487d8e0a0394073836913010de643e837891e74cf432e427f91e6289c13f4ad19b3a19146cb47538ea615b2566c94508d12b2e25e8e4894a325b433144d994a21362564c69526cd28be5178d2e851314dc9734229851208a40004abfa1fa507a55dc6db0dae321a549d29d04721be2545c939034a077c37e4a69a6f2315437d4a5f834207740ef86fa8d1b2cdc7f08e5f02e2418a282cd870c96347a226c68d0a0a211c424844c949b05d47d446a38cd629321e2c6a30d4e0f124d2c3ab09ed243e48790f68327064c711464d8c9a2df2209c413134a388a1ccc39908cd296e7dc846894ab070c06080d303491d0e52a8d96830b1d0c0c243f594b64b241fa926107f6495252dccdb19c249741fe925287eb101c1fa926a94ab192c6974a5194a2352c1d883b71a4d29461d983b71a11293634a90068b8f171c90683b91a51290e68f85251a0d28be1dc8d5294533b1c8ab8175216919363268d968e6f1cdc15c45438c6e007c2a14a21a7b629d22a1c5431441090e3538242942f36fc2d048e3a09e238c77e48cba88a096489b48078a8e3bc2209c80702f605d47df440d942e232c20c840d08263b624cdc99b1c85289e20583ff241d28767088e1b2059285e4658a17081e101c77c4a179dbe10549304a078c8a2bba4fcc02d07a927b6575849d159d27968b28edf02ea43124ded0db278638fa465c8cb137a10242058efc937b3bd42089276934f124c6f149a59816390a0cbcb71032d266e86e840b218925be72183211d2d24464888e888f7f016c1e943a58f7e0e924b4c4f1013211023dfc8d70f7d24b676d8dff088a3bd22f4ce8d07ea3a2a2f2c5e50bce17a491d45e5a3a617948ee4927a48e48bc2228f869247479c8f183f323d524468e983ff23ad23d64f28c269197499492e84171db509361269357070d22fe45f944b1d0209748ce48bfa39a249c8c5420b917e097410548bfa01605c4849488fa3460ffc8d342378baa08da429c8531d25089e113825d10a7478c1fc91e6892f0a9c24b484da5a2020213fceab07e63ab2055c27f01551c66243859c80ef043403b46f18e321bc44cd8ec08f7f14c428f8d648ec70f1c257474b8ca24cba3a2c4af01011d0601b940721591c7624e8d2e8de325bc1f98eba8dcf39bc6d88e6a88370ec41ef841a8547215415140bd817a00ea370c4cd12d102f604c83c70ca226947bf80530de22a3405e80d7020e10dc97d444d889a1c7451f435786ae1594521462f8c5e15942ab89f88c5f27d42ac8b3e8b7716ec2b28557145116ee6398559144d163e2c78a090aaa281a2c7c5630ab22f122c6c9a71a76156452644b78a5e22fc25b92828b132f7c50b8557143914f63ac89da8a03516ca0440159806301c60480151801135e4f6814315a90bce35d88471092205c17944b98db611fa23bc6db08f9113632389bc85a3206452a41f9a252214c3a082d103f10de66b9855914bd0dd63248b0a86af28142ab8a08864f28442ac8be482c70d5c0b1832686a3159423f426f8dae169c49142478ca2163423b41d78d4e1b5c23e41898c8e2f02011c023008f14d43174023808e318c011804701de1a9c35c88470f261d2c5fc402383ae03bc35386b9108e1e4c0238bf91d0a008c53493fb15a9008e07786a70d72211c3c9804717f241e410b802311de04dc01d81d710921a4c695818927f62de2011c1d701de1a9c35c88470f26011c5fc802315da4fec5b941d7808e2fe407786a70d72211c3c980471d0a353c35a80ef0d4e1ae4423879303ae0ccc25c41d781de1a9c35c88470f2623d442480470d2615fc0eb81871a462f046bd41d781de1a9c35c88470f2623d4023857f1092)) (q (ReplayFast.packedGroup 6 0x2b521e2c3c50c4a11dc56743c588f211b410b8a3d08da085c56a8898832b0f140ca4479977e11de236821708f2192c23b889888f34a2c325846d042e0d5c0ca436187721392179c2f306c21b7c45944778c4601ea236c01500450bce34982f30cd619a4a1243dd8c96290a1e2c62f17e50e063158b9c86c3247c3348675129d0a1e143852d0ec226d21a8c4f303e637e427843418e062e3a168c3c712d1090e2658e4483c31b649c941d7819e265209dc37115050466829876e815b025c05641178d3211b206dc735022d005607781d701b60c4c00a813b05f6078432f811883c31c1405380ef03ae036c1898365027600541c0837b0dea0da43f5882f06c104ee00a80db0e0a1ad448282d10cbe0cc42a44015814e03bc0eb80db06260d941a0870507020d44121811907c615fc09d801503c10d4638280a701de075c06d831306ca0d041c0837b06d21ad43188dd906a20d821c0d32f056a078a1b0c57f01de1ad43188ddb02760f121a8c8e7056a4ac21a0c0a701de075c06d831306ca090c1a987050d6a24145b8857f05a20f8c444896509220cc41a8823b05c20d0435286a7101a357c2888c41044215421a8c6370c190d0635d88450f3a0d0406886eb0a010d0648e870e802b1a9c4068d5f0a221c6400a42d186260d9405380ef123a15fc35a86310d2e0764198838105a1090e05881e3837e070c09289388233414c5b840db814e03bc0eb86b51686036c32b80c306260da41b286f503c6090c08c89eb0d4e276a0f1c8e703c62f52189c6b50e0a4eb2121c657018604ec48e8b4301de0c4c3538015115a090a189c13b1686078206dc0a701de195c06180db02761ad41898365123a2d0c56f40db8d6a029c07781d70cae036c189c70506c21be49e793db0cfe0d7449042d18ce21f3423e40db86ca036c1b488e703c62f542bb83310cf20d020f1c10722e2220c00c893883af029c0f181d7158e0c4c1688aa30dae203423e42d1958e0c4c23f82c98db21b5c57041d7814e15fc0f181d70eb2029c0f18bf90dae282c2bf857083af029c2bf8d1918be075c6c941e386a2029c23c8ac708ee2a442da83dd0592203435d847d108e21142dd81e30b4e1da490142c98d260b2423f883f18c62a5c1688a988b6b2a4435a836512ea257432c8ae3154a2b3c56e8af50b4e2be223bcac7151e1a0c54f888b0d4e11dc5554479814e277423c85b511b61aec42382210f26446443087588b6b277431784791266357c2da462f8c962efa2dac35708f911e64ee83510d6a029c23c862f0afe19643ff82210b6a18c44f645b586ca25d42da47ff86ae2fe42d38bdb17ca137c261863d0ffe108a4eec0a706a22fcc44585110afe24ec30f847c92bb1c1437e85770af22f1c1b0488b8d6a0d9423c89750c5e19646928c5f1ad235f46c98af90b5236442dac3e30b6a0e2a317c36512ea1c144bd86fd10fa15dc5e344b98ec229ea1a8c88b014e21dc5a18351141e1d843178a6f097229b21a8c0a7168621dc4ae8a8114fe2a144ef86db06a125764ae86b310ee1ad444587051616087c5f28a5f173a28440c7833121f125760538b4310ee222c4fd8a230ec229bc53b8a7113ba1b6c2b2895c944727ec507c0a716861d6444549fb814e2d0c43b89fb0f9a2a0454289df0db6370a4fdc6b5014e18c44458b0b043e27b619891aa913b0c2c1868a949117029c5f98b430d6a227449d861f111624ec5a18c85115b11fc08f886c913b0d943dd8479279e067c0158019005a50dc2c04479866211e2445c47d0d4a2b6a43bc6b51c29213e2d3864501f11da61d58a4a8e33088443646a38afe11f20cac1950d4611f21c1c8ad16e90d8619883828683220c1b0834085d70bac1c346e1843a465a0b2c7030dee05942cf466f8e3216822f0c91d1165113634986bb089a11f2262c201165a39ea22cc68b155a13da1a0c939144a239a166c6870dc1029e05380ef28be0b3461688db1ade3132151c5011059030e382932e814f030c05386a701de343c3388c8b08f9046669583dd0bc211f2018c87b006213bc08c40a7814e0a8c28680232756181a151c69d08b2029c01180ef0d4e1ae4423879301861ad45488af516d61e940de818b14f60d0444e8aae85370cc44e9418984ea2f945e08bbe81870a6c06180ef0d4e1aec42485330311030e14d80a7004621dc077869d1116030a032c065155a2faa0c4c6931b1635dc0c48d1e81871a9c35c8849018601245d58d2b0d262dbca178b468537029c011829b0d6a1c2c19883851c4a4db416e8dbd109d0a6e01181fd05460a6c35387688547029c011887701de1ad415180c30a1a1312151c0ef0cde14343e285671a561a4c5bc8b4716a22d941518427159519be353866f0d710a6e053829b004519be42387e90ff62de45a38b510cde2d9243bc69d004621dc445c65325a921de43b8c21177e1a9c43b8bf910ca2fe436b8a3117d921de05380230d6a0cc407f8e2526da0b74427ca0f060204142d181bf113a1acc4bc466f9ed21f6443b41438286222c6e286b889fb1e7c27e45719abe11f2297c143123d0fae5a88c3713fd0b0608482c083fb194c0fe42cd9472318a053c0a70ca6008c0fec69d25a9030e353906527f5029e0fe80c301de15c469583eb059a029c5a98ca4814f19bc297839b014e11fc587466f93f62c645a0856508fe) (q (ReplayFast.packedGroup 6 0x1c0403d892f0a6e33bc66f8183147636f402445278ab60504293895302891c6660d807b0e8e18b467b8ac117661c043558241061a01ec38c87910f3a1c723a3cac117660c3419b86af0e0201ec34d8c1b0e321e443ce8cdf0d5a4c7c0b0835306521fd411d824101f63fdc67b473584821aac38ec86906511c66742871919a909ae1b88c1b17661abc03d93fb043a0bbc2f787970c2a18b43b8826b19ed1c664648dbd16711c4609e81eb08491c3e39780e90e451c363a3807a888f111c65a46f787f638640b98e388b0f147c2c346eb838606fc0928d408dbf1c241c3413b945a04ec0f58cae86ab1c340f5835519611af6316874887470f941d14683969a2b4c5e446799d7e3b142a38e4a8b6316c41fb84111cc9146628c8fdc817302e411a46758e163f4207dc0fb25a119a63ae936e8c6311943d993708c4b17d4a03462382a23f8a297c34526fd13fe4028206840314bc100862304ae2cb427f8e2c8c4739ec27f8e2a84030804131825d2391037e06f8e0f0c460e4c0be8e288c47383c6c08e088b7f2d441778c9c8b7716ec85090a51e52038c84f45bb82ee16ea297c52f09fe41ec7028e308b77450c7a4913d01c644fa08ec11d117d08a61da8809045116e68088ea302e2426a2dac08525d203547a343a390b60e8c85645b1a2ba1014731458f81d24f520bfc833114a05fc0b98e348ae3355c6a8420b92a215c4105817302fe38c412f8e2c8417082c749825f1d6515c6471817302fe390a2a8c01913f115264a28430858f152416386271b2115261638af285834fcc16080848a87021408585a08a7b0b7442d452f965a4662292c6971a2e216a283cfed1cd205c4837450187de0fb406b915e89eb407470983f9203513962df872689bb04ac0dd44d7806e501c37b44c1968e12745b744ab891242b215bc14b056d124e01d80a688f3408480d83f3203911de27589d288af18b4368444795de0bbc5ba42298922167a10cca51215906a6114821907e606a487a81a91e823f4a21cc8f91186216a115cce50ca616c411585de845b1a2c11684408853071c27a4065878e019213fca3504fd0fae8bb841d2662118a1eec29923e50f165228458800b093c4028004875f088459e438185de2c2a19fc33f26b229ea19fc21f04462a42193ca5b095d0c960e382c486270334635430f8dca0e22121c24310f60f240a584f88043014c01042fda5ca1d3423442e59b1e1c7467e42b78792250a112d3f326ca042c2354097812e227a10dc7930f4a086a0ecc181004502e605c89ac830323fc0ec82250d3e1fb40c0428785fa06f20c0c2250d3e076406586b50e0a030c582818112ee0b942bc88e683030c4c0ec80cb044a1c1434f8b0506d20adc19286bf108a1e7442387a506ce0d4c01986b50b720cc41c4830101664c140e1818b166604dc0a4814b050e0604184830f0442047c10f8afb0c562c0a187c80d067e242c54042b78d6a0c3c7968981056e3082192c2250d3e032c0ec86bf108e205c0618705160a0da41a98643064a41841938137037a2ccc4d24327908a1e7442387931b96115c5c8838117b50c96422879d108e0c945c68bd90c562e62192c7a50f26115c10d8b2685fb2ccc27b42f98922124c37e42f39d6a1e1c7bf42258d6a08942dc83310a85089606581d905e602ec32a828d023208942c8835885e7032c35a800d05ca15dc2bc88e70166076c4b942e5a0a61c2c5ea875f0cda12ac0cb4225a0a62f543af84ab06f9076606585b9002a03e410b870503b2089434f871f11ae0a1e35f884f108e2fe479588a0844b005410b81d9044a0b9428942258d7e211c3c98015042e089440b8477088d089600a8217109e2fe20ecc5b901f2005435a822501860acc0ec4225819616e407c80150d6a0a1a08cc22505f20462172c3dd11310ac60178a40850f0cc457482b11c49089682987c51d6226ec409421ba5b61f6460e41f98e3e2ba20c8c1df104503e611880148197008c47f83c501f2195406180ca81f3032c07c819109ae191436b876108f20bca0c8c3c501961a7c3f680cb0d3e135c0fc8c4f0f76064443e82e50e6630e20fcc0f90196135c2d386d70d2a07e4353830b0d76480c42383ab1a8d07e607c80cb09ae1b5c32282f30ec214042ac8b16839b0b9427b40f989ae357c32286d7064d032e26b84dd0a0e0a1c17e80cb0b4e191436b80f90d4e2e6c0e6847e81f3191436b86b51862139450c40cb85260cdc2d386450dae0f1421c869501f21a9c18586bb2536480c4238845044a086c1d7882510761e7489484bd098234b438881f90ef21f5c21480cb08f64e9431f40f98b4e191436b83250a5e287c29283eb01f1141e26e83c50e160d944ba8287051a519c2bc85771329139629e88dc89bb135c17e84e50a0e137456c8ad68a0f191436b85070eb22a62283c5630a5d139617e84d709ca294c26ec6a70c8a1b5c23f850709ba480a272ca15061a1e3c1f5c22113c10bf626b86450dae1542143c4d70c8a1b5c2dc84e50ec20a1c35f88470f260fac17e450193e60adc50a44d78a02135c34f87ed0789135e2a48c630d4e28f4283822109ad15462c785708a932f3c50888db0d7a2f92280c5b917f237043b0875914f10c9e193847c89cb16e4143858f0d7e2f3c5f28847097a1fa40e284e088f32dbc2af89fe878b16e41e24477947a) (ReplayFast.packedGroup 6 0x15b42ba87f106121d5c4b5427995d627bc552812f83062b72034c06915ed000e55289ef15222b7418588f1027a1e443cc879d0eaa1fbc98f856d06a62b5c29b812f09f21a3c57185590006062c0c7834d155d088e31683ba83a34db41c341cb8d26122a0dac311057505de34b8e5d1d2605f40bb8e0d275238b20d6c647285903ce4478e7681471ac43168ac30bb9027e2138647031e109417892db03961e5c3c8879910521fe43d18755252215343d881b50cee131c264827904f6028c04f863d09024d32022c2230b4e1924186827722321c6c66c87970f22011404188290f461d94150863f0c82471407981ad087e0b5c23d81d10f9d1796825840b206913d60e284f48bc3299c30c8a648bb702ac10945d98de2084a065c803019623422d7d16f22ca0fe4737452197a6029a28cc491134d137e3e28a4f0af245c447344db8e0a0d940248a17070d12f631687c689732c4c29b8c7f1aa215e41d644b78b5a203c2538ae489530f7c3b443b18ac250cc83683b119bd129e4ac85da894b096c6f742599ec23d9c12c8e02893316bc2ef447586c60e1a239c5e51539111e08f8a7f14da088c54f41438ac6050a21ad39112fa13da20fc49d18590dd62048e16859704fc09e8b8284eb06fc17b81ed820e0b2a0c4d3f30dd5059e0778bf902ce2e740c48bcf17ca12f434981ed10ca0dd4508818f1abe1aec42387fb0e5a18e42398b9083db06245e78be50aaa1b640ca416797f206240b3851317da03bc5e78be50d7e211c3f4891703da09d41ba81c484eb059c5f28189179e144c07786bf108e155436c8ca883db06240b3851301de1afc42387fb00462f3c5f28555097a137c21141678046111c34e870b02ce137c4328189179e2f942aa84bd0db21a4c3d087f90845065646d847c8313107c5df818917da15742368217177a07b40ca8bf283db084c0c48bed083e2efc21a827514222a4425b81ed1742194c0614275977a107c21a846d14222efc0c48bed0aba09d458590a9014a30845d984af093a36ec4594435977a008c21a8bf3083e2efc0c48bed0aba1c1406185eb0c8614cc02485e0886b06045ed8ba103122fb40f88474831310d45f2870311b6107c3499321109212645f985eb0311126620f8bbf0d2618bc5e0441f883e111e0ec8bf2883f1944223932e874f1a9407783a70a32126420f92fa88eb07bc5f2437597f224340328374888f1c140114383a7b611d212ecec904ba482a1c0cbf11d910b069be82c080c31a64030432d9512087c58140f1846203c45ba8bf3066a111a078c32d01e20cfc1c08b0b147a2c7a1c0c0f1065a0e0c19f823105fe129c5d083810949129e078832d0ec10e0e25c8a90865b03c4118838325760cb42ec8447219214843ef444785fe111c3708aee81e30bfc594823101e2129619a919688eb1c141808b7109b50c6644e83188877094c359899087f726e45928bba80e71b94039830e8597117c03f917083931274109406388e211141f9806282530fec10941039aaa119201fc03f226103b60a8814d025213c2066c079042502a620b821280c703d425280a8807f018c744803f0109018e038817b20064e44254403f842603348eb80d7101a00fc8ed840900c500fe4068625101a035c8ee803f00c71c8c8e8403f80c6476406691d708ea03b42058e890212040c8e38f632262111401f8583094d018e06691d708ea203407680d701a61dac97291d123aa4b442058091087600b47448109020605a489891c71ec6422401f82cb00c607243b6480d819a475c48891d307e627348e8403f807e4df48c140cd82163a2489880d3095205ec0669002901322e49fb47ff8d361c0432d47eba6460d6c26747d98d9a48623ebc2ff0462465a3e6c6b10a7d1f1e35886ce8dc7280c519813d1749152e4f3813d150d113e7ff8e2304b240321caca5707be299a0fdcb350f8e329a032c06525c223a4092844f277d0196829806525c223a409280bb0ca60bca009c30b0db21a6400786e30f421e5472483950f361fe418b854b03f6010c00947b389861e2a3d2c64f0d3220fa3c7c55310ba20046464787903e0c2c83943d7828226341eb41f983f208c23bcc5d5079d080610088be8edf18dc69c476982c21dbc36687790ed234dc9c88ee522d605ec81d47798a024cc41f6841d005a05ac4de476f8ede140499883ed083a00b40b5899a8edf1da49c88d3722de40fc0bd8ee88ed3433c36690ca834729540d1475980364b1a3a6c01700520f423a4cc670302317a0d8c147092a167a078c0f103611c76562822e81e31c74078933316191d1e04082128e6b4f3c1c3471d95e203c45bb470f8d3a1c140b34213842633f4077870f0426008c67e4719850a0122387c21319fa306c03d869d0e0a059c0538217147a2eca245c6e3230a11f222bc0471ff50e6e358845684d709ac32993230b5a18b435894310e5e03a417492d11b6509ae358862d0b5a046c24583970e1e50c2109cbb300f6306c1858ac10e3a2ce49fd87910f3a084c39a8cf6842709ac647871918e21abc5608c1b00f61c7459c93fb0f221fe43cb882906ca519c58987dd19f2062c1cd86511992084c673471d8e021a6c842439b82361dac245426b95821d1c59c871d19aa306c34c839b04d64fec677879b0ab62f0c37147478d361c04842807a8e3b0dc460d871918e2))))) (q (q (q (ReplayFast.packedGroup 6 0x1b0c61d82411c1a350c06f41d999be4db44e693f3010a4dd49be85011a6e355c06a825303b20b041208257187614c47fe42c1a012402c203900484db2f6c66f80791ad61884160830304da2c52181cc4106360c743cb881b1d6e0c0a18dc2210607381c61e42c199be01e46b5862104820c2c18d822105821c242f58d6885830c2c66f862100f2090418d821d16b908ae4e6937509f107462eb8230823b31846c88d4d161208840a087870b8d02be08e8709015e1b3c3588d6a815f337c30a80af157207444eb86550ca208c403c822b0a623a04160832d17ad0b06110830284572fb461d8d6115b235720e8ce7f015e293c384866f0f8a414c32882750c66077c58983ac815f4b9c361870903a2293c3378e7f142e09d405786df024a0d944bc41d1895e337c55c80791ac614c477a849d1a1504762f18cdf10ce18cc03c811c817f02fc998840c823b047466f85e30e121a6c0328653265e0b0495884e7045612bc1288ef51d26090420f8c3a823b178c38483a70d0e25f436786331fa207442b88e7f142e07b42e9811c83a30e9c38485e30d0e1b3c3198fd119be2f6c03c84af084a2c545ab84c1048214c40e844258c42087462182411fca4fea1d3ccdf25ce2f6c03c8621084a10fc1d3826c887f13cc66f86210bc61a6c58a8b4b048214ac0a0904f20161b0c632442599be2f6c03c8621026e2d74136c21d063a1e5c3b8826d0482310a0f6c6970f6d02be5278e7f038612c405781ec83a347ac77a869703a10ca61108c351a0e1aac185824106510e9e09b8141074d0ca6325920d102a207c3ce87730f360ca413681711d29108e28d8c56881f1b249df43bb88b612ba1dcc8530bd2103c20191e084930fb41f7802f04910c1e1dc8b3b060d0e9e2798d3487232fcc7a68c5e864b0c9496843378c32084a0e5c47d0396357a18cc0ef03962fe2181c21d16b10a8608c84db09bd0656077819484f3429c0b88eb284d717d414090ac84bf0b7c29e41ef8c2201120ecc5bb228a429c0b79016836f06dc0ec912f04ca44e20ecc25b04ae451a0dbd1232242097c89640a39636060459040278b5a18b4589826b0bba028c0139354830f16940c382210c362402076c0ed09f106ce13582d6831f088402241638a9604fc0a089de82bb23441d983b7147e04f45db41499056011202cc059038e053493a85cb024d04be2d885ae808b2a94022812f13dd004e02289ef01e22bac0f58a91002604dc1dd8013026e03c457587990fde05242128ad68293004c09b804513de03c4575855f0f321d540d981b710221e443fc806f02ba2b3c0a484430892162c571818f0a8a108c5574149959e4c2c0a48a9082bb1a7c3f6806f80de01160ae8045191505765528a91002604dc477930b008a2b3c0a4c69917822b8a080c0f1002604dc5488aeb0b6e0e42022c013026e2a440788aeb008a2abc55283190f2e1e443cd88290f3a21444358af708de2ad457a810106a61adc387885b14f6057457741018c562b72022c0f1008a1ffc57b40459522004c09b80f115d614cc1c88aa4802703c4080869f008a052400981630cb61c2457b818104f22bba0b1c013008a0524078816315ee1abc4bf81990379058e0098aa515220764717801480272b740788aeb008a052455a8ae30aa61b645488aa50616069c19b8699116a22c435684c30ad207bc009882d0f3e058a0f7c1010c864cbc0f7870115ed07be55a80f115d607c40f7427981e22b8c0808aeb074e2b72097ca9101e204bc5754149952203c413c406f956a27bc0a48a90808b2b8c0788aeb155e0c0c4f78add0ad20a840228671154a51cc0374303952203c43888aea8543084c0788aeb0a2e2b720ecc0f10b89011655780f115d62a940ec8af715ba10fc022850315690116080803b15de2a9456e8a910d3e22d44588709054205843f68a6914f60cfc7d4804515e90a86577810104262a4434386b109ee181415082c707560cfc181443f842e2a9454890790f221fcc56e80f115d60ea457141d9954a040454881d915de00ec10b8456884b225456e43bb91de2a921bbc9a311dd09be34a826e86c31a04309431187ca2022183c56106c10bc64e68a72846f039c11b41cf8e16073a096c12d02d50b5e2d686bc8593059c5fe42bb83ba14ba0cbc705032d0a264b384f284f701c4465426f8c8a09ba11bc0e90b09075e02d823682c71ab40b141cf81a6075a0a4c13d04f5018e020806281e32b8c381821302922bdc46d80f115ae15542949321108e2b743f489bf0ce62bbc7e88ace81e3000c0a48af711b61a4c1098ae30e062b7428e932110924cbc3218bc1159e195432880f082932b8c0a4828915ae155456e8a911b6a2a920a4c32b0007000c198800315ee2a4416b8ad70d3e1c2c71280ff05ba4ac40c08aef0bd61d2c05385d30bae03bc0e78acf060e249a001c0030a6e040656b82d71521000e0018a9105ae2b5c034c8670f8a293c2438c550c0e1b0c6ab80df029239fc034810104e901a6527870b023222140e7918880072a444f78ae30ab201a40018aa5026e0b2415d84be85af0b5c2aa8ae285af2a94185857515b90aee50386430d3a4ac2150c6430302275c57b427b80d20dc413c827b0c2e2b5a13dc9ef03d209ec55785c115c509ee15087b904f50a864f787e90ada2b7213dc9ef03d20ddc1a98add0ac6) (ReplayFast.packedGroup 6 0x55c38484f10d0e1b3c0348633095e07ae03d826b010105de15881570f7d012e025937d0096055c0bb805b1b9e012c0bb8709287a13cc42c85d713ad05de214804b00d2055c384821302e6216427c4173897a05ca091c4bd024505ce1f6874482470fb4257874681db092435885fb0d9d016644d81eb03fd012e02c8045015e4b9c384869b10ce1abc79290ad28ce29a41bd83e5024608044e692e700b23c941bd80af0e121abc534804510ce42b41f2869b28ce048c10084f9009603b2091c5190bea0fea02cd2e718aa01a40ab870900b2132c96c812306f63bcc3fa885b096647ec2f5822b109a13b406f412380d201645d684cb02461cbc9aa81730eb213e2091c06900b21c2434386cf25b2132c266815702ee4f1c09184f90bd619a20bbc0af05023154022817304024b4c27c4173815e31540ab80450e12273414082010a4a12f4589875d26a9048e11893c70baa13e202cc4f309e2055c384869b0d5e016436740698e121674034817302ae1c242d0866f142e12c406a8123020e073c70386f506a21a1c367863306c20b846c641238e1205cc2d0866f02ae12c406a80af024608ac0348325142e011412884bd04a608041ad93c71be205dc27c42518e1205cc33781570d364b9c0578123045601a41928a17008a0d44118868704021b3c1f2885b0cae3722034c06902e7055c3848173149e19bc12887d1038509460b987090cde293c3e281570d364ac450b8275070e049437a89bb151505ce0ab817302da315406980e708a105ce0ab80af0e12094425e83cf04da1b8c0b9815d0a3e32f2136c15104260114057870904e509461288037083a43ca128c15102ae0114057870904a20e3c1e6826d04e7150c12c426d975e334c6da8c1684b301e428f8e1e84a309446ab815101bd09460ab8045015e1c2412c89cd19ca094410980bf07be1de450b84c484b31c2410985430101038e0b9838f04820584849908d21163c9c0719090844f09641138ded04c23d62113c26709490766706825b1c15067608f816104da00040ec8fad0a2a0a7458041578e12055c2a1819c841719443f1419d8e123f441058709015e055c16080450c0a089c0ce82cb0b0e2dfa0cec11f1b4a123457e415782ae4fc40ce815718560bc20abc0af25ce082c5f6851b033a315430280450e121a6c96c86af0d9e1c3c11882730cb621bc1c188bf0a4a0f943868157262d09ce1188c5505a109b64f8821f11a106761398ab90c0a02bc139819d046237ac022826d022909ce057820b17da18140228273272205443ac883713564dd4168c51b022a07fc08f81eb1b6d09ce057820b17da146c38482d127e634dc19c85690d5e519c5048a5f04e50ce682690df02de45f2168cbf501bd082e302820a84db0b2c08f420b84161c242ce820b06720b4413682270e1202bc16080450ace0e9c0a88393038a22da1d3c3a704160b441368709077213c40768687002e1b3c25c86328773116c4eb43a784161c242d04393844207fc08f88a90d050ce610587090b42017c168820b0e120b043a781c701bd0b46384820b04da1f14527869b1c9e1ac43379053256209d40ef888507590b0662a859c84db19d410542278cea08c2105c60505a209b41608045015e1c24273820b044e0cb419c8ffd02e60e3c37183df048246e4124918a867308744f8901704c6095c70f8ab720150cb625e831d03fe047c0c18a12863b07147fe422784da18149b693cf02da037a105d2e70d3608c4328837f26461c2411884bd07da170c9be835b02d6011410581d709ce084c1138e1f072638fa18dc5150a363512168c26d25c20114160819d0e1202bc136869b0cb637ac168831b046205046a2851b163a420a18dc21d044210aa168c23105a2139c7fe42db83120542168c21d0442284c2688c4b169909b6160819d0d361c2416880af2722011427393750c0a09b49ba831a85a34efc949835a85830b0416d8759063a0b4402b89aa863b0b0416d80af272208ac02288590c0a045418dc21d023e369459c430381aa4ee216dc4f309f20f1c3028231015e25f411580450596108c08f8ffd210605c474042d98a3e084a160c2c1015e37ac11580450597369410942c18e123f441158045015e108c3018231023e0334740427d843a08845ba4279a7e64d7c59981be84db4e44a22423982c209ec71f421b921e060c6da8d44841b18ac10d879e82af05840ab8447288a44ac969816f03b107d611c82d90dbd07661188fbb1ffa0584223419d8e123f42057c045015e1c2435886cf0c2a2f6c0ce8c4315b235b20cec0af0e121ac4367862d1ad105fe110861b09f505f612a820d0d2e0d2a0bbc5d50c6505ce1658a1902822802057ccdf1ad602bc03c81d904da09040bb89cd010a140469b8d5701aa094c491817d02e6417a0bbc13719be05dc1608255041a09442e1825305b609241a5802b03ea035407280e9033a05ac0bf872b13ae0c0c7728e3f04f216e47408e5507b6044c047829500861c5413e4303826e337c0b989f728861bdc7138e2b052a38f419c807f16450b06749817d1cb909b65c2813d1435076666f80791ad6188405792e704da076416081c707da1d6412883030482286c61d853103d639aa181c75902a2337c34d83b91d2e3a4c3618fab0a6201647388bed13562682160c0790c421a6c70f8e230a62)) (q (ReplayFast.packedGroup 6 0x3f607a80f127a642b207ac0f101120234045808f01ea077c0f289091e6a4f4c42d40f581e2022461586af0d3624240d2937f048a00ac348857b011602440478f6f01d21254248859b01ea272a078c7ff01120244045808f01e23dbc484834704a103d60f3824f1ec903c67c9843281db0fcc1094089938202ec4c78835011a024404789cf136e191c332406d8d36038c3838089252601b4076870701e101b634d8707252636640368ccf085e2744383808b011e25949d7895b1ed63dc42cc83f30e52255a036c70700da03c629b812280db1c1c2ce808b012203c44848e7f055a3d7c1558f7905261c1c99d8f891212077c04580910afa069c07a8f651ea619bc2d080fd00da098c0858dfa81eb15f40d380910116095c07e8f5281e31a6c383929312ca256c376812281db1c1c6a8866f0fa102264838e7f0ef603b4383869b01e202247e8898f0aae26da044c9c30e0e1a6c045808f0eca2c143c0930b0112425448c40898116023c3b287811032155c4b18089115503c607a88e1160a03c207acfd101e323342ab88d881db03b4078808d0122235446287cb0f56200446c8ecd0ace31fa078c94b011a023c38d821d01e103b629b87071cfe1dec48380f5023a15840a080ed118a24f47e88114823b023404788cf127e1c6c10e88a6822b022c04781410f1203b44a440f59cfe14dc383869b120e1dec08a88cf01ea260c2ab8992822b1dec2b0855513123f4458289ae81c7038c38589d90d3600042868537023a047c09188cf1176050473f884301da1dec4628561119a2c1408a41238d3639fc949877b133a15844c7411f81c6276408f8907023a000428681230c0a052c0964123811a022c438812311a9052e046808b0282210c1d888870fe21d5c3e4412d811a022c43f898702471d4c3e4411f81c627640008537023a023404588fb119e220448d87830ab215943028988823b000429b811d133903d67e8899901ea265a08ec90700021434045808f02821e2442181150ac21dec73f4115935e1c2c7e889888223477c39640f58116023c894877f0ec9038e4e089d901c6154c3bd80010e124cbc29d40e381c6267a076d0d10f95038e4818709011a023c071899301da251c3e5871b0f4e1ea410b930b10524b6c09b80f5007626cc89489ae81eb20d43bd932e81db240c07189930e121a6c4928183110e4cbc32d8c9481c7156c38b87f10f363a1449240df8bee230a012c017004902fe05d832711d902be55f8506810336241208c5680d316046d0834e80cf2f1c1874051a44e08d2026c33f16e9012e5688b6700ca5142020c8d113e2087c0b140018e12000425e80410d9205ac9be80508083010402681c30e120004033936d015e34dc026804100d2012c27384bd008a0204196819d06390206033808501aa4ba400d936d009a0ae44dd829080cf1c2400086b114d2014602080de809b01049f9804d02d6037a026c04b00d200049f981570e1212bc25e83cf0d621b3c01681ea808301a402587090002139c25e8157008a4dd4207804115fe01444eb802b25fa093445f40418082012c3848001097a01a49ba8157095e0f3c040404180961c2400084bd081e4dd4057939102ae01a425783cf09ce011413d8239125a3b6c47a8c0e8003012c02682db015e013402f8d57139a1494034804b063634dc9f98157008a02fc07180011f76411c80590312076019c045815f02c2056c07a8445008211c41c68c29047a08fc9a640bf9b4e0136025806902ae011405792e70e1202fc30a804d01da04446a2890f0e2e05043f3879d022a305467586ad0616143a08ac2591d6a2e7c0b94111a5ce02bc022815700d2012c05f86150d8603b427384af0d360444109821b1b4a1da4095812d0e420e545b193c8822302fc30a8c6102ae01a4025890f015e084c61a8c2d083e106a076c4e717ee2e442548212809b012c0768bcf17e603b45fb80af01da01a4025831b02ae02fc30a85a5009a2efa076c0af008a055c034804b017e185448781150222169408e84bb0e2e03b43f386dd148e2b5208ec04b008a055c05f8615022a0ca4088c04b1a924b9c057804502ae01a402580bf0c2a0444361890f07222c442b39467190904560228157009602fc30a811c82232fb46a28505097604446c28d1b0442050418341118a0a243c35480ed18a21c5c185816104822bb2076c90f20ae42fc40e40bf82ae01a405f404b822a1c2408884f10d0e1b3c265806902ae012c257822b03d5020610980ed0101012e0bb804b022213c427c814b20a6325c38481ed0f5e01a438c81770096044427884f90296414c64b870903da1ebc99784cb0d0e02bc6f5804504f207d41558b070401045603481110e1213c40ab822b0996048a088c70903fe04442e8932e8223044438481570eba0932088d2e7015e055c03482490e12012c25e811503fe1b0c08885b31b461a6c08f868f03e6335c1cb932f139a05dc0228deb04024bf40df837b04a30664779411f93d20e7449b4115809609240ab8709097a04442d992e703fe27343618177015e37ac03480450d36368c3ae8315022a27a441e811e849307fc38484a3265d047e08f889b0a3608e20ffc9cd02ae01a438486cf0d6202fe10984af017d05de384817703fe13c42eb85d513fa1b3a0ffc1770e121a1c36785d3265d05de158817726fa) (q (ReplayFast.packedGroup 6 0xda439a40358d6a1c1403d8ed100d200d40658365022a1a2497581430c060a34088853901ce2cbc17c819f0aa20fd20a1c0cb00d204543448aa708da125c4dd41158e0a18ec2d540cb830200d438280cb0c0614b401a80cb0e0a180c0c080690d6a00f4532816702863522065c1810e0a00d408a806909361ad401e893b0d4502d616f82ea806b060403d86b50e922dd40b3830b1ad200d402240a3873a2b32034c0b501962c4c051836507161f742bc8068814706040e58d0101de02d46e0865903ce028c0f681eb08fe30220f6c0ef08fe318a0f5c69301de09dc3da866b08f9028e35a847f0145079e0c080ef1b82218c35380470d72211c3c981ed03d5072e0c080b50d663b4438288890df20d4c1b282bd0a2208ec07780471b82072c43186b9108e211448981ea8397011c077893b0a22370442540b581960f8c58986b31da21c140e781810396045444486f90ace15e415e81f301d64cd4236865503ce02d20f9c18112761a4c36989c5129a26c4446804705c5072e3828181022a072a0e7c3e316260d941c58975039e2d6a08ac1150c3d072e0c08d0101de072c49889c508fd072e0c08d0101de032c1f186b30e0a07941c386f516e21d7c2bf80cb07c61c1435981e5070e2dc43af846d042e072a0f2cbc705f60792065c07b03020de435a853502ce385407786bf108e1e4c0c08d010d6a3ecc45980cb0c86030a0f6cfb3027a29920f5c69317c228346098b9683cf0f8c58986b3095a0eb40f2c57906f9048e349866b0d421a943538d5f063230140918b1483bf1ad448a413f940a04fc5db41b98bae4cba0d3d0391c32105c81f41a599222aca0d1c62d0d6217ba0cec4030425065e9be89cd0bbd027e32889c680d3067c8ac806880c3018404f418f80c24d320c6c0610e710616030873e8307165c191871f270105de2bb81fa82e73f44319415f83ba077c792414b8d9a1bc20a3c1470e4d05163ec921c80773b943668ee88007084c5f2815f189a0c2c01d81450002000c286853700f2356469f8161028233ec0c24145989a2f9449785371ab236d469f403b989a057c5f28699029635f438086af042635dc29881731956149c0a281f11a7e1e4c47790791ab229a409b821702c236f401d8b651a2a12bc16a8dcd12e105ce6bb8c4d029635f45f287010d5e084c57180791ab229a40b0818314ba1c3c55c84af05aa38f20afc15f1a7e052c6be81730a6e04b20b9c7011aee15747e88d1482bf052c6be87011fa221520a5cbe50426052c69f83b70a56063c1eb415b8a6e00020abd1a71aae39da0a7c603095d052e0968d590a6e35dc1098c4d1ab60584284814b029e12bc16a86cd215d053e0968d59189a05846ad85371aee052c25782d521b9052e5f2830b0e02180c5b2878d1afd04b697380010655048e324830d031904061b287050bd6040208fc0d501ae15aa08ac6030b1904463448aa70f0a1acc1b287050cc61bf439d892082033ac424b89290e3903f614b829d2321026e050809b0532465a07ac05f010a042c92393f31f0e48e49ba89cd204a48bc698806281e30b1c10940e39d0646fc1ff91ba812303941b1819908ea06f40df8c69281a0d3a047c70b17aa023c64482c901224cbc07180e7033209d2071c08f19122f54829870b0139023e0478bd50e160e1c08690530cda2cbc0cb409d86ca1bf40a389ba8123354c0a08d530f8a14346c1837718cd023e16483531ae20834633408da8de47bc86c40698342067c00c806881171c2c343868f110a022c00d82f705162a9c166408b899a0a8427581c3037a068c97e89ba8113092c16440838ca21a74191406f88c206fc0e1812519210186030806f06e2008a037c06100de011446d86bb0c52084a037c95500de01840c089c280df211c3c9875100c2241c49a806f11ca4fec080406f80c20234045907911de085c09b80a700ca00ec44887c9133901b60a8869f01390186071895500da0184472406d80da038c037406d80da0874483406d85de01b4045808f053e07a404187bd274501864ec80890e021a6c030929318d902263bd89d90e021a6c374406d912201864ec80e300da26dc07887ff0e02022404680910db203f42a9877b265e044434c80611182246407a891a82231b640468091117623dc47d864f02210186078870101121ffc07e85530ef64cbc36c8115119e260c3278061114d045634c87010ffe03f42a986d9011a024439687fd10024c2c42e88e527f6193c45140fd811a024446f892b17da262c2ab877b265e351439687fd26164fec45740f58c9e3782078c089011a023c357870101e203d407e8a93221643a43e0808d011e114c8848583138103f607a8089011a023c07e811521d2023c0469105011a023c17f910106e6255208ac0f103ca3e4c2bd40fd8e021abc54940f581e2053c792896d03ba0dba078c7010d5e022434d8091011e03c407a80fd03720774374877b121e2ccc189877d2132403c0b7913a81fb022438086af011a02440478a93220d03d6044808d0122023c42d80f5253a441a07ac85b1e4a02240788091011e06e40ef929d201e44ec189816f213103c638086af0122022c0478a931edd0226048808b011e022407880f501fa3dbc4848f2512da045449c411d8ca6046a08ac02b052103f67c980f501121a6c07e87c10d5e1adc79282bb0a91) (ReplayFast.packedGroup 6 0x14dc0318017021a042406b80d301b61c8c96890bd1d6a388410985370022071410f40db80e2084c03180170a6e04340848707011217ac1e74097838a01ea008c6cd002101c60318017021a354200bc06304be005c0008304802f018c00b80dd0aee01c200bc2130a6e097c04b801700522fa496880db07a212c404440db83960c1204bc25f0d5e03ac0f2939e80ff1784109407192da1c1c091807101d601fc1a04071a15a1c1c07381b080c71abc38381650572018c03890ad012e12242cf4097812e059435782b900c601c4856859304420df41a0836d00fe4f4c2588469010e06b2038c57902ed018e09680630a6e035c069816505721abc08785910b26036c59b80ef0d9a01c2077d0ad0d5e1ddc10c85f103be0042038c2b905c207ba031c70702464ba400e80d702ca08ac218821326ea27346ab8e21003214dc267807101aa1abc32981f313760cac0778063087a050409f422b8caa1f8a031c53700c63272114d21507fa483a110c0eb166a333210fc21f1b3e0dd470e421f8bca388a10ac5370389059638380f902c906b6357832b0bde0e8c0a44165812e04b40b293f30a6e1c1c108859f0aee06b402a83cf19ca194c16b8b4908721b340a441ad84261abc04481ad0c7603ea0d6c21301121d0435781ad042a07ac10dc6cd0bf6052210ac6630bea225c0f742118b22041c25584b082cb4fcc29b86af0e0e17ac05886b7079e083c2c884b112da0f8c0b2420f84261abc3838341041e0f8c33080eb10b62c4c1b5832b01f61bc2107c2130c66135c05540a3827a49d204ec09d0145083604e9404840f02743ed4205813a10ea100c09d096d07e604e81f883ff027411440e1813a03820fdc09d09fd03ee04e80fa800b027400241f5813a08520f9c09d0e6d07b604e85f883d7027424f41e7813a313a0f0c09d051d077e04e88c6839702743f64007813a001a0dcc09d0cb506b604e83b48267027409941a7813a0d7203ec09d00f9065604e875a832702746324187813a4f220c1c09d0645060604e83e682e302741bf4167813a4ac20aec09d041d055e04e8990829b0274108414b813a11520a1c09d0e3d04f604e839c824f02741034123813a1ba208fc09d0d2104665ee813d14b1045e04e92272781045604e856e822348e41308ebc82032ae471940038006008c6c140f9813a4a4a077ce1300be27346ab8478813b027434e869b0edd0346205821281970b2413e8044814f0ffc10940a185624b4204ec69b0661026e195848e811b4fcc96981c280f7064c55481a680f3467c9b68e8280c701ec1b88d4915ae2f3c110808d00f2018c158937d23863aec35b83f080c739dc0ab93f3139a017c9ba8f5b2342468c5f78062811b16fc3eb408b82a246840ae8ff4806700cc33f808d011619541ae408b8d5e1acc01188eb013a0b246cd808b28de0282046c6af0592008c3578b67040a1acc6cd809d011651bc475809b11fa1a846ce8d9718ce35c46c18d2f145e0c2c2138af9011a09bc41d81e10bce13f2050cd9718ce35c42a78b7c813b1abc3598d9b28de36742d486af00660b243598d9b11d6319c52387910a162df49fd8af681371abc035c0231aa500ce03580238066008a045c5a50b523652035c6af05921abc6a9808b0d5e1acc6cd806b121e23f43508689008a319c6b8830b0976026c6ce86d70b5220c441d88390cfa209c3cf87ef0f364c7427093fb06a626a45be834b00ca09c46c181ad1a5d026e3578d7116223222045c08b0d5e365a045c08b0d5e2bdc35786b31b3623ac08b86dd030d022e3578c6680d71abc0354089829602aa034c541095e0b941d29242808f028404d8d031ee900d611881ee802725440094033806a07f404e88770066022401a80a700d21a74065804706ba2b14045820701a1011e02380351a5621dc48e80ef014e085c38280f90246212a07cc3571ff61622065c877006a029c034869d09fe1c7469588db0195022643b891d0112202c6958194811300d4053887706b63ccc10b80f9078a022207cc035014e21dc077835b00d21a7435a833107c224e407c80c30ba60bd40de940509d6011c0ef40f9806a029c43b835b00d21a7427f87eb1125034634e80c30882175c2e784f7024e224a044cd2b123a03bc04486bf108e059c3c98693062e0c2c1514089921e144c43688d280d301a404440cb923a0342034c035013a029c03486b30d3a0d740808ac510fa239c8b892fd17aa1bcc7584089806a027405380690d661a2434386b501f2489c088887d0c6a06840b6804701de1a1c05382170d0a1ad4044813716aa13dc2eb8a37019504469d98aa681f3027435086b506622f9c48e8d2b01a303bc22640cb8d6a0cc430e8635094e42d4763814d02e2409204ec70f006901a602386a100d2343c04e92dc80d3011c0778685006a243c0348521026e085c125870f01a1027601a870f1a5501a634380350e0a243c24981b909ed00d601a804701de060435a86bf108a1fcc6c387491afa0ea46b44035806a1ad4382905300d2032c04e8bd50aee2f1c4dd87ad070d027635a803500d2032c08c90530e0a164404e811f01f21bec11b837c81f300d482980690232164435a80cb0e0a027447380b7017619fc0c1801481970da44b94069806a414c07c806901960d9c1b283ad11ce2f540598b9281971ad44b940698e0a)))) (q (q (ReplayFast.packedGroup 6 0x16470582611fe50596093805080e346447ae82972331015602a827700e1058e35688f28047008c6cb411980460462034c02300d1023e011808e82bf008c6cd4159804622f20a9c02310e9052e0118aba828b008c3a141418046193209fc023165104b601187e0823b008c401411b80460562087c02328a104360118ad08213008c4ea4103804635c2079c023188903be0118bdc81c7008c65d40df804630ba05fc0231a1902ce0118d2e8157008c69040a1804629aa04bc0231b39022e0118d8e8113008c62c407b80463222038c023156101560118a7c809f008c5b3404b804600347e88d96808f008c02540418046319a018c02316f900be32883c3093100b60e98655057e0a14121800911da060c08680be80130f04004402983360bca013c213170e02aa00ac05b1b5d004e7038013004e005415a89d6802b3ac401380011572056c38581f90026005436286cd03de09344028194804f004c19880159c4a0ad40b340139572045438585a3037e0644009816902b6007c31b83311451004e00281150e1607e400a83cf037e06442d18ab9003e18dc26c816913c90046015872480130f240184007a45a48a42a3910e800b04b41098007000a00440448027002200240098281005e00741d080290d5e08bc0f78897032a216a014c12d00120a0400e802f006e009c00880130d9a18b42fd82330291009e00880050012001c09682130112009c0148280804f097c00485790aee03ac0828011000a04b400382130a6e004c0448037050200bc016801d1d6a01c40dd8027023608bc1114027825a14dc00480050022001c109808905023ad401b807b00261b343168dab04620102008c0090aee15e45f4801104be2082008c12d27e6004c00886cd26fa017c013808525d2011c06a801b05150106020808a804f04b400886cd025a4fcc0028007042614dc00992e926ea11e400c802713e1004609693f3000a01ec0048577000e084c29b850d00261ddc9be805f00224ba49ba8019003a01c421881bb035227c450e89f480230044027840907e63e5c8dd829d0289013e11480a107fa3e4414e91b48023004402783f7242246cc14e8f8c809f48848df829d1f3d00467ca9217053a46da002c00527e6004c03d8005282203540084005800a01ec09681530a6e4bbc013c07103750046096807b0a6e0f3c002874d0012054c2bb8579000e004c357870701d6004417f810f00aa061c0d186af08420aec0de4011825a01ec29b83cf000a054c35787070386009c2d58055040d001609680090a6e01ec97793b7079e001c0098707012e0354008804f139a4c8c002404f90e62734305401181aa21cc1e783d1221a013c08782ff000b1abc013800500221ddc0848044812f021c03d812d001214dc1e7876b000e084c0d385d1012d01ee09680090aee001c29b8013067a01ec06a825f0166037c3b58121010e03bc233865112c2084c19580e281df037c383814a81bf02cc03d812d0a6e001c00485770e0e035410986af0c76297c06f92e5086e007495c808881bf054410981030c6200749688088816701ec06a812d0a6e001c19e80b301be19440c4820e81bf02cc09680070426118c23592e527e60222059c12d00de069a03dc12d0a6e001c19e80090aee15e4075807b0166037c037835881bf02cc23281c31d6a4b2a03dc12d0a6e001c19e80090af215dc07580df00f604b436680090aee001c1098537002608c407780e3006e1c8c9728465020a086a071c23102a203cc020831e80f7037c096853702a200242bb80070426004c11880ef02361dac03d88d102c6010431380e2823708c40a8821f11a2058c0208627237e3a0c20591b481df27349748103003a10da04bc151012d037e32880df01de1ddc1e5812d00121dac29b8151000e084c00986af0e0e082c100800500f6058c08481fb045d0426308842106f60bfa077c12d0a6e172c6ad81970021037e328812d0012001c10980131ca2046c3b380370111002600387070b3d001e0038008812b37cc0224007800e04b429b8eb5258605442c890ad091225b4357859300260db473f905304ea0eb415d811f043216b432b4009800e04b429b8591215a1abc0a884890b2200240928275030500260a8859315fe078a003c0df025a1abc2c880070b2625b4004845f030500260dd8009012a0eb206fc12d000e08440e1400780261abc09685910b2642b40778537000e4de46ab84130d1a0714022895104d2099499a8e0a800f04b42c890ad0a6e1b34312800701bd03be244810d03b61f0a06fc2131aae13d2003c12d0b221b3429b801310ae037c0eb800707a213541ea4007825a1b342c890ad0036001a06fc857215a00bc77d8007800e037c0a440db96ea2c2c4208b2a814346c414e8f8a80e3057c39840179c9a151c76b4013825a005c9be80170a6e1c1c0a18ae90026381c29b81511ab60cac4e940138a6e005c383814315d2054403880130d9a356c4e9407181f20f3a009c2150a6e054400b80710b22028410980131c4640d41fc903e80271abc03885910b261c1c00b853701f24cd40a886d31bae051c00940a1a15a1d041f4874f0c4a17f453082b080e301c43a083e30e46047400b80710e820f8c0504071802e1c1c0a186af0a6e07ec10985eb01120f3c02d85510caa0e6200bc01700c719540d3401780e2) (ReplayFast.packedGroup 6 0x1f688f92790a8e49c2034ceeb0a8e3bda023c0a505fe04fc6dc82a4806f449c73c817520fd00ce3728009009500be991802e805b002402440298012069c024400f80620026004836506d6003c32a80bb01f21bbc0168347068a21e404e858f26c200a2016c8e9001d00a621b8466801f00241b2800f066601a2007c00906ca011c1b5836d001e0ccc62a82c90aee1bcc011905301d602c471081bf068a028c55c802c801f0b24023800f00120db41b2802302da00a45b68333005a042c046402d8d2a274c4e481370322037c04780be80530ccc5b688571b46069463f400f808e008c04b85a70c8a0b2434a8003020602ac36b84c3001e109c41f8e490f1615a4044400f81be1ab400740099c2a01f400482ab034e09c415482a70052025c164804700460454001402992ea00b447480290385002603e803703a6018c05d8655050a25d44748ac506922b9c056809d00660024a2e403780fa025c1648047018e000c1388023006e1bf43818114806f008c138811512f61c0c0af82550df24ad401b833308e5045605585a70c8a1b5c34a883f1282109c0a040c780fa09c40238023012e169c32286d70592196431f8827018e062c0018141022a0e7a0a0c0df0f6602fa063c0c7008e008c04b86450b4e01f413886590c7e209c98582c9069a0c2409182af1d39031e0238023012e19142d3807d04e2196434a8703000602ac3da407d808e008c04b85a705920d3c1a5818b00061a2403e8879018e1b940da40c78dae1bec37c85670cb21f5406f80bf09861ab40d682d90fee4c0203ec34b0d120d3c001818b008e008c04b85a700fa1b9432a86fb0df2159c32c80c680fb069c1a586890d1e0d3c0cc804702824ff4161807d0385050607482df0af61bfa095c55500d504562618102818f1f540594087819a0112032c0872479011e0018097022a019432981a701560b2402381a7018d045603280b2818f109c36b832f018d041e82290510a8e3f6207fc107022a00f40af802300a6050407f410780460514022815f00a605fc16440ff8b4a00c421682c881830cc40a9408f8006130c36c830b11de1ab43c887130b4e025a03bc1510a7e0d0c811405380a603fc0e24053826e014c009870b0386167c08387c502ce049422f93f3018215cc00d808f0d9a01dc12681ee811f023c029c0050e1604dc0e18053020a257a029c137037a070c0dd805302564fcc14d405383861c2c092819d1572414c4c2801303861c2c1bd86cd0d8a059c02981ef0d2e065417381eb0d1607fc6d640538462014c32880c08377004c07f870b070e0c040dd816680f301e48df80a7237506ee0198884833b181c000833082a7032c31b8231003e46aa092c3890246041415a807281ff054c09b81250386389407f8013267d054e0ad8330827b3bfc4038e58826b04d48b4917b03e639a209ac135014e080473741359cca02a48b7412582b6046a08bc5a702a62b2204dd0af02de4542043d2450a8e444a015c6b11fee36cc2d6844b06221b94a1e811e8023185404d80870d620b3c3b183e90056067404d86d3022e0efc36a801108ba070a08bc087022e185404d86b10c12183c174815680e32e2c0f98070822f021c30a8701287900ae043802b090e185404d86b1059e2da42bd402b87d2021c0ce809b0d62185401583d3089604f2015c1250056021c09a8117000104d630a808701361ac41678354822f13bc274845b010e067430a809b0d621b4c2e4860502e2112c08b8181026a06ec0b6409582ae0252015c087033a185404d86b10da600aa092c087033a185404d86b10da60494015c02b00021c24274844b0302368c22d81228377011407281571be5049642b8003255a06ec09281f322ce151c87841259c8e151c733402b87d21854043809b0d620b3c25783bb16d206740cf802b024a0a2442b8355265e1b2c8a681f31cc106ee73681f322d9067630a808701361ac416783c9095d021e0ce86150662021a0cec763003d03c603d87d30591031e0458c9f0205021e06380868137026c3b180f082f7078c6c8412982520cdc0f28a9e82532a840f18c5a81371854094815b013504a60af80f583ca0112063c4ef10ae274c0638615091e1b4c277885713a604a442b89d3025603d40088dd702d104a61e38dde81eb117406481bb0141021e42b808701ea3b0c0f983e9246903d642b8087039e079c1f48ebc810f021c42b8ec701ea49240ce83e9247103d642b817b1d8d021e92380871d8e075c0539249247203d49984087a2ae4fcc923848f010e48e4094924901ea13bc0af9025036205bc08c84dd216903d607a820e82f705ec8ab420b814e491a043d3310e46035c1058087041f3b1c8ab817b0a7e1c1c107417b89de05ec812420f8a7e1f34368420ba48e49240eb80f51d8d02ae2a985570155081e1ec821284030ff410941fb8942084a0fcc3f9042507ce202821283cf100410941e58c42084a0f1c6270425077e204821283b70fdc10941d98822084a0ebc4150425073e20c821283630f7c10941ad8d32464a0d4c1cf03cd068e00287fe83371b643c7419784fe084a07ec0a10ab2000a038c07101fa3db414a8f7681fb03f41ee41918766084a0c4d14d0d9a45aa097c12f0425061e6f48413030e05ec0b78e2b04b638b20c3c1d904ce29320c1c3bd09a505de1188de9089e)) (q (ReplayFast.packedGroup 6 0x12bc00487090ca203e49ed8034801f00240ad8709001e009c11b8387029e2882013c00b001e039c21a802309ee05542ed92e50922005c00140238012000400580e70e12132c00184eb0e66008c1408b310e96009a011c01725ca008c057400f801e00c2010c00904a6055c3458dac801f0024005832502b6275c3848b69095e19440e580e1025e08c402c915b0012056c0058b690e1229a419281a10006003c09e866703f246ea007c03703b2076c73d400b801200040ad87090016003c01086c5157200ac073809116d200c607d85da8047008c05481df04023b52011c0231dbe03b4774402d80121c240ae824c80570024829800100421b14007800b02b61c24015802d028e12bc36f89bb01f20a1c1b3823109d60252016c0090056030c000802115721b14007800b02b62cc428c80fb01260122015c0090186414c00080210d8a003c005815b0e12194c22c85dd00922b1410684eb059a06f200bc02b005a005c01881d900d2394a018d2570a8e446a00bc0a903be005a016c02d0152077c76e402d9dee076492f402b827a199c068807c8053064c308402381a2029c92a402180121ddc007c00902b61c24003800f02e612ba007c00900022ae438486cd000e002c2ec83ef07124f6c6de8632801700244eb8009000213bc274815b0046003c36280290016194c2d68ac3005606f4024811f02ba04cc18a400b801200a40108001001e2ae436280230c8613bc14184e90756056c3848165005a06e407c8461056e07840e080310262047c02286110c02002c03881e30ee9002e00580da8063148c01c83bf02ba50c2016c0090002368c274800f0d8a05940108ab90046195c01680e902ae07ba016c009000213a400786c50052008c27782830e46112c0c080b7038500a601680288043002400084ef004100b60048001001e1b14274802303262ae41bd806f008a18442eb801480530024000800f0d8a1c243fa86f901ee1b7a008c72b032600440168029029a3a5c7118e4312de3be4769805102262dec23881d505a63a0c0fd8185008607dc103818e805b1cac00880291d2e388c721896f1df23b4c753811316f611c40ea82d303f606340c2934303621652014c12904023a4476783211c790046004803b1c723a3476583210251003e00480230b924cc40ad8ab900220eec046800f247100467638ebd00220232011c009000e128a010c1c300de05e200fc3550c45004e00486b10c5a0e6c5618cb8801f02a4919400d807e04442718c930119002600f8009001a022a004c013001e0264004400d8026003c00680090e060f1c5468247045a050c39e8083013d007e2be8013001a003c0048099151a08b4019400d805a000c0878009003e00a4009865102060284006815f07d606c419881e9229900360078013078e194400685ff027e00bc11282ff032e00840188468803f007c03d80fd0026003c00482c91536085c88c879102061e7432e8040803f0024164807b0db20c34009800f0f2a04e443640138206007c0608097001203e4381801300461a5432280030116154c0cd813701e100b600680e2803f03f400980230d2a04340a582c9107e4c2c03d811b25b5004e04b86d7021a002401480fd002603cc0778119097d004e009800900520b6400f80630181007e006854100b9004e19a800d801e00b400481cb012e043c36b870f0046007c00680130f760e2c07e811710be2d1200fc02d0d661c1400481cb1526025c11880cb003e18dc8ca8055012e00240e580cb0046007c01686b30e0a2a4c1188637232a05643f2807a8067150439e4031890610da016c02d001e0024382874a805b00b407e803d0592008c02283af012d00b607f803d0592008c016804500f61f9404b4029806600a2007c2c9020601ac007890f1b6a0102007c0030256003a009c0090e06048c0d4865101fd003e007811d066201da007c0090e0603e4025806b162201ea004c1030592003c08d8009001e03f402787d2801f02cc007855d0012013c16486990fa604dc0cd8002801f040c05980030aae0b2434c80090db6013c104800f00620b2400488c90089003e04587030026025c2f580230b4e038c00184c300120b241868699001e0102009c0b30116000c2ab82c90212002402980130142018404b400f8db6058a004c00900f602cc70a8065009e011c00780970006011416485570dae1a643d2821d10ba4c2c18b9297100219ec18491bc808f019417f8031059201140508699043a0a9402390a91ba1019617689bb027d002603d809700ca002416480fd0dae013c04440658012046a02ec12d22a5001e0ad8007000212bc3028a210e121b341c440078002001c032862d013a1b3438489d700e6180c6d181a4800f019404e80010d9a1c2435885d925ca0e241c282dd00ba13ac09281ed00ce071c5c08281000d019e82981bf03ba1464075405d80021c24366805d024a070a02ec70900021b34358809d00ca17642fd85f300ce0e2427b832513ae049434780dd05660aac02e81f480cf01cc9974007800e000a032c62d013a00043668709019e034c06b806509de1764972932f00ce0494232865680cb0004366862d013a01940c180d302d9019606b85d9058a4b42003c065000e034433c409d8002023e366870926da0e22046c08d03e60804760408d84163b1a044c4bf0081) (q (ReplayFast.packedGroup 5 0x17b47ef404394c60724524400d8ca218ca000c00100190106000813a8013068c004403d8002163a01dc6b7001100e62928008806f000464940359ab60022019c00106bd00c600089e2805b4b9c004402b8eee0022014c7010011009e3608008804b1ac400440238d5e0022010c62d0011007e0008c0c8037000417f40178d8e002200ac00119450046008937525d20214810801901a605a404d4011810e3b02007c0090a1a04bc30a86cd03121b9c0fc914a8017000419540058002071400f400394560022000c00900060004002853a800f001400440038012002c00080070d9a1b1400184e90e12003c0748723016a00b4306400f80120004003800b001e06cc00187090c06368c0b586c509d2059436689cd09de055c00b400f8012002c0018001000e1b3436284e902b61c245898205001e0044306865f002a0dec9e7857b0df500564e681ee8023002400080070d8a000c28c8722801f016c106400b8012000c0ad800b0776275a005c009001600040018007139a1b3436284e90e12180c0c985eb002a07bc0048001000e002c38486cd0006273499886030bd6368c0b586c509d213bc0ad850d06f6021c008400b80164f3c0048001000613a400386c50016036436689cd01ca094c007400b801600240008003000e275c0e8817d02da273436684ef002f061c022400b8012001c0008003139a1b3436284e910de064c005800f83de0d6c0938cf48017002400380010d8a000c27486cd139a05b40078027032613bc1768171008a002c2eb8186801700240018001000e27343669331026a1b14274819300160314277815b046201640bb801b044d003e00480070002000c4e686cd0d8a13a41e38231002e116c0b8800e802f0024000800b000613a427780070d8a1b3499883c70462005c4e6815b032604d402280590c2205dc11382ed003706bc03f8078802f27340908105001f00a402240078012000c4eb800709461dda003c009000e1722001c0090002000c04780090002003c00180070d9a002c0ad87410c66176405e84ae801f0024001800700021b34005815b038e1d6401283ed087218cc2ec81fd001e20dc0a4400f89ca0022001c0090016056c384800f27e64dd49748d57010a34dc9b6805f26fa000c00d801901aa034c06b857b033e4d5427b868b0676177400b8603086601140db802101ea05ea010c07502de041a00bc045036e01640d5801703c6299200bd1b5237e03b48dd400f8012000400786c50eed003e0058435001e176c97283250922000c0738023039a005a007c00902b6275c007802114ea26ea013c00902b612ba010c00902b603a424284890042) (ReplayFast.packedGroup 4 0x2c01a8045000a2ae40038001019a38cc62b81611ac500060228005000e00042578011019a07246858c2d02c20402000c005005a001c0018009008a14ec010800f0456195405d932f001a0bf400b8000801b000c0048045000e0014016853b0042003c32a82e1001a0afc10180b8801f08c402381f1224900360168007000614ec01283031aae11dc0ab4009803e001400a804502c203340804003800e000c2578011002600e401f4003800a001c007802b000600e401d800d003600bc022882b0baa00245af85d880130024014802316d2456c01940138026011469482411859004e0e480810089003e9ba93f3038600160038019002600b40028007007a035406b825307de274c277801d0bb2003c01b80311056138c02b85cd004e01b201ec013000e00144e9802d038e13bc02583ed0bb2003c01b84b5091201040184013805a0014003804d002600644e981c709de216400e89c9007a20ac018800f0092398200ec019005a071c277885925a217640078037105600c200cd3f326ea02144e692e91aae034c06b8019003a00440cf80c9008610dc232404d8b6a001c00289d3009700b43ac84ef26aa03540748325096a1762010c5ad00422af2002c007000901263a780d10021011e2de804c8083010401f825d0702)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33073 : (runProg 6 (evenMask 217) (s33073,get4 s33073 0) p33073).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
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
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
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
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6211 := (m.poolC false [10, 36] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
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
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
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
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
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
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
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
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h56 h64 h76 h80 h84 h90 h91 h94 h100 h107 h109 h110 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s33073 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3739,Z7096,(R u1 Z4 1)⟩,⟨(R u1 Z827 1),(R (R Z4937 u90 90) u91 91),Z7654,(R u1 Z827 1)⟩,⟨Z1826,(R Z5420 u91 91),Z1826,Z1826⟩,⟨Z2655,Z6728,Z2655,Z2655⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z4083,Z7209,(R (R Z190 u84 84) u100 100)⟩,⟨Z1047,(R (R Z5074 u84 84) u90 90),Z1047,Z1047⟩,⟨(R u7 Z1997 7),(R (R Z5569 u56 56) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2952 121),Z6802,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4280 u90 90) u107 107),Z7332,(R u7 Z344 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5198 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2204,Z5710,Z2204,Z2204⟩,⟨(R u127 (R u126 Z3291 126) 127),Z6884,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u12 Z564 12),(R Z4508 u100 100),Z7490,(R u12 Z564 12)⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z5316 u90 90) u91 91),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2461,(R (R Z5833 u109 109) u117 117),Z2461,Z2461⟩,⟨Z3530,(R Z6995 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3795,(R Z7132 u28 28),(R u65 Z26 65)⟩,⟨Z879,(R Z4960 u91 91),Z7725,Z879⟩,⟨Z1873,(R (R Z5455 u91 91) u107 107),Z1873,Z1873⟩,⟨Z2676,Z6745,Z2676,Z2676⟩⟩,⟨⟨Z264,(R Z4146 u84 84),Z7241,Z264⟩,⟨(R Z1098 u30 30),(R (R Z5097 u84 84) u91 91),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2048,(R (R Z5621 u107 107) u117 117),Z2048,Z2048⟩,⟨Z3018,Z6823,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4336 u91 91) u107 107),(R Z7398 u80 80),(R u1 Z405 1)⟩,⟨Z1358,(R Z5220 u91 91),Z1358,Z1358⟩,⟨(R u12 Z2252 12),Z5736,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3353,Z6900,Z3353,Z3353⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z4592 u107 107) u109 109),(R Z7523 u28 28),(R Z649 u109 109)⟩,⟨(R u65 Z1700 65),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2506 u80 80) u110 110),Z5958,(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3579,Z7031,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3841,Z7158,(R u1 Z42 1)⟩,⟨Z926,(R Z5004 u109 109),(R Z7757 u28 28),Z926⟩,⟨Z1933,(R (R (R Z5477 u91 91) u107 107) u117 117),Z1933,Z1933⟩,⟨Z2744,Z6761,Z2744,Z2744⟩⟩,⟨⟨Z296,(R Z4195 u91 91),Z7268,Z296⟩,⟨(R Z1128 u94 94),(R (R (R (R Z5135 u56 56) u84 84) u100 100) u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2093 57),(R (R Z5655 u100 100) u109 109),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3105,(R Z6843 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R u12 Z456 12),Z4384,(R Z7438 u80 80),(R u12 Z456 12)⟩,⟨(R Z1472 u30 30),Z5261,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R Z5766 u109 109),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3428,Z6927,Z3428,Z3428⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z4663 u56 56) u120 120),Z7561,(R (R Z703 u94 94) u110 110)⟩,⟨Z1743,(R Z5371 u90 90),Z1743,Z1743⟩,⟨Z2582,Z6138,Z2582,Z2582⟩,⟨Z3620,Z7054,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3878,(R Z7190 u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨Z980,Z5037,Z7810,Z980⟩,⟨Z1969,(R (R (R Z5500 u56 56) u91 91) u120 120),Z1969,Z1969⟩,⟨(R u127 Z2869 127),(R (R Z6783 u28 28) u80 80),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z328 71),Z4231,Z7288,(R u71 Z328 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2159,(R (R Z5678 u100 100) u107 107),Z2159,Z2159⟩,⟨(R u62 Z3191 62),Z6863,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z4482 u100 100) u109 109),(R Z7464 u80 80),(R u12 Z503 12)⟩,⟨Z1581,(R Z5285 u109 109),Z1581,Z1581⟩,⟨(R u62 Z2365 62),(R (R Z5798 u107 107) u117 117),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3475,Z6957,Z3475,Z3475⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4906 u84 84) u91 91),Z7605,(R u71 Z748 71)⟩,⟨Z1787,(R (R Z5391 u90 90) u109 109),Z1787,Z1787⟩,⟨Z2612,Z6634,Z2612,Z2612⟩,⟨Z3691,(R Z7071 u80 80),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3756,Z7102,(R u1 Z13 1)⟩,⟨(R u65 Z847 65),(R (R Z4944 u90 90) u109 109),(R Z7695 u28 28),(R u65 Z847 65)⟩,⟨Z1830,(R Z5425 u91 91),Z1830,Z1830⟩,⟨Z2660,(R Z6733 u80 80),Z2660,Z2660⟩⟩,⟨⟨Z194,(R Z4092 u109 109),(R Z7217 u28 28),Z194⟩,⟨Z1070,(R (R (R Z5079 u84 84) u90 90) u107 107),Z1070,Z1070⟩,⟨(R u71 Z2013 71),(R (R Z5584 u56 56) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2957 121),(R Z6808 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4308 u90 90),Z7338,(R u71 Z366 71)⟩,⟨Z1235,(R (R Z5204 u90 90) u117 117),Z1235,Z1235⟩,⟨Z2212,Z5715,Z2212,Z2212⟩,⟨(R u126 Z3303 126),Z6888,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z4523 u109 109),Z7496,(R (R u12 Z572 12) u28 28)⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R Z5320 u90 90) u91 91),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R Z2477 u64 64),(R (R Z5844 u56 56) u120 120),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3547,Z7003,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3806,Z7141,(R u65 Z30 65)⟩,⟨Z887,(R Z4971 u109 109),(R Z7742 u28 28),Z887⟩,⟨Z1893,(R Z5459 u91 91),Z1893,Z1893⟩,⟨Z2686,(R Z6749 u80 80),Z2686,Z2686⟩⟩,⟨⟨Z269,(R (R Z4154 u84 84) u107 107),(R Z7249 u28 28),Z269⟩,⟨Z1105,(R (R Z5103 u84 84) u100 100),Z1105,Z1105⟩,⟨(R Z2055 u56 56),(R (R Z5628 u109 109) u117 117),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3032 57),(R Z6829 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4342 u91 91),(R Z7405 u80 80),(R u65 Z422 65)⟩,⟨(R Z1365 u28 28),(R Z5231 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2256,(R (R Z5744 u56 56) u120 120),Z2256,Z2256⟩,⟨Z3375,Z6906,Z3375,Z3375⟩⟩,⟨⟨Z653,(R Z4614 u107 107),(R Z7527 u28 28),Z653⟩,⟨Z1706,(R (R (R Z5355 u90 90) u100 100) u109 109),Z1706,Z1706⟩,⟨(R u57 Z2518 57),(R Z5990 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3594,Z7039,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3860,Z7164,(R u65 Z62 65)⟩,⟨Z942,(R (R Z5009 u56 56) u120 120),(R Z7764 u28 28),Z942⟩,⟨Z1940,(R (R Z5482 u91 91) u109 109),Z1940,Z1940⟩,⟨(R u62 Z2781 62),Z6765,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4208 u100 100),Z7273,(R u7 Z314 7)⟩,⟨(R u7 Z1137 7),(R Z5141 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2102 57),(R (R (R Z5660 u56 56) u100 100) u120 120),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3115,(R Z6847 u28 28),Z3115,Z3115⟩⟩,⟨⟨Z473,Z4399,(R (R Z7444 u28 28) u80 80),Z473⟩,⟨Z1490,Z5266,Z1490,Z1490⟩,⟨Z2316,(R (R Z5776 u56 56) u120 120),Z2316,Z2316⟩,⟨Z3443,(R Z6935 u80 80),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4698 u56 56) u120 120),Z7581,(R u7 Z710 7)⟩,⟨Z1756,(R Z5376 u90 90),Z1756,Z1756⟩,⟨Z2587,Z6210,Z2587,Z2587⟩,⟨Z3645,(R Z7058 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3927 u100 100),(R Z7194 u80 80),(R u71 (R u65 Z115 65) 71)⟩,⟨Z989,(R (R (R Z5051 u56 56) u117 117) u120 120),Z7823,Z989⟩,⟨(R Z1975 u110 110),(R Z5522 u100 100),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2938 57),(R Z6788 u80 80),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4246,(R Z7295 u80 80),(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),(R (R Z5174 u84 84) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2164,(R (R Z5685 u100 100) u109 109),Z2164,Z2164⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),Z6867,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4487 u100 100),(R Z7469 u80 80),(R (R Z541 u76 76) u107 107)⟩,⟨(R u127 Z1589 127),Z5292,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2402,(R (R (R Z5804 u56 56) u107 107) u120 120),Z2402,Z2402⟩,⟨Z3500,(R Z6972 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u12 Z770 12),(R Z4914 u84 84),Z7616,(R u12 Z770 12)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5397 u90 90),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2623,Z6713,Z2623,Z2623⟩,⟨Z3708,(R Z7075 u80 80),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3762,Z7114,(R u1 Z17 1)⟩,⟨(R u65 Z854 65),(R (R (R Z4949 u56 56) u90 90) u120 120),Z7707,(R u65 Z854 65)⟩,⟨Z1834,(R (R (R Z5445 u91 91) u100 100) u107 107),Z1834,Z1834⟩,⟨Z2664,Z6737,Z2664,Z2664⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4111 u56 56) u120 120),Z7222,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1075 u117 117),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2021 71),(R Z5596 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6813,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z387,(R (R Z4322 u91 91) u100 100),(R Z7356 u28 28),Z387⟩,⟨(R u121 Z1279 121),(R Z5211 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2244,(R Z5726 u109 109),Z2244,Z2244⟩,⟨Z3321,Z6892,Z3321,Z3321⟩⟩,⟨⟨Z620,(R Z4556 u107 107),Z7505,Z620⟩,⟨(R u1 Z1674 1),(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2485,(R (R Z5854 u56 56) u120 120),Z2485,Z2485⟩,⟨Z3563,Z7014,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3823,Z7148,(R u65 Z34 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4991 u100 100),(R Z7748 u28 28),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1920 u117 117),(R Z5466 u91 91),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6753,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z287,(R (R (R Z4177 u56 56) u84 84) u120 120),(R Z7253 u28 28),Z287⟩,⟨Z1114,(R Z5113 u84 84),Z1114,Z1114⟩,⟨(R (R Z2079 u100 100) u120 120),(R (R Z5635 u56 56) u120 120),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u121 Z3046 121),Z6834,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4348 u91 91),(R (R Z7413 u28 28) u80 80),(R u65 Z430 65)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z5248 u100 100),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u12 Z2260 12),(R Z5754 u107 107),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3382,Z6918,Z3382,Z3382⟩⟩,⟨⟨Z667,(R Z4628 u109 109),Z7539,Z667⟩,⟨Z1723,(R (R (R Z5359 u90 90) u100 100) u117 117),Z1723,Z1723⟩,⟨(R u121 Z2542 121),Z6010,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3610,Z7044,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3864,Z7170,(R u65 Z66 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5017 u117 117),Z7798,(R (R Z967 u84 84) u91 91)⟩,⟨Z1953,(R Z5488 u91 91),Z1953,Z1953⟩,⟨(R u126 Z2815 126),Z6773,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4216,Z7278,(R u71 Z319 71)⟩,⟨(R u7 Z1145 7),(R Z5150 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2136,(R Z5666 u100 100),Z2136,Z2136⟩,⟨Z3119,Z6852,Z3119,Z3119⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4434 u107 107),(R (R Z7448 u28 28) u80 80),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5274 u56 56) u120 120),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2321,(R Z5784 u117 117),Z2321,Z2321⟩,⟨Z3452,(R Z6939 u80 80),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4712 u56 56) u117 117) u120 120),(R Z7589 u28 28),(R u7 Z719 7)⟩,⟨(R Z1760 u100 100),(R Z5380 u90 90),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2598,Z6359,Z2598,Z2598⟩,⟨Z3653,Z7062,Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z141,Z4055,(R Z7198 u80 80),Z141⟩,⟨Z1023,(R Z5062 u84 84),Z7835,Z1023⟩,⟨(R u7 Z1984 7),(R (R (R Z5529 u56 56) u100 100) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2942 57),Z6793,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4260 u90 90),(R Z7300 u80 80),(R u7 Z336 7)⟩,⟨Z1203,(R Z5181 u84 84),Z1203,Z1203⟩,⟨(R Z2183 u110 110),(R Z5691 u100 100),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u127 Z3247 127),Z6872,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z4498 u100 100) u117 117),(R Z7474 u80 80),(R u12 Z548 12)⟩,⟨Z1606,Z5296,Z1606,Z1606⟩,⟨(R Z2425 u63 63),(R (R (R Z5814 u56 56) u107 107) u120 120),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3512,Z6977,Z3512,Z3512⟩⟩,⟨⟨(R u12 Z777 12),(R Z4921 u90 90),(R Z7633 u28 28),(R u12 Z777 12)⟩,⟨(R Z1817 u107 107),(R (R Z5404 u90 90) u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2640,Z6719,Z2640,Z2640⟩,⟨Z3715,(R Z7080 u80 80),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3778,Z7126,(R u65 Z21 65)⟩,⟨Z869,(R Z4956 u91 91),Z7714,Z869⟩,⟨Z1838,(R (R (R Z5450 u91 91) u100 100) u117 117),Z1838,Z1838⟩,⟨Z2669,Z6741,Z2669,Z2669⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4130 u84 84) u91 91),Z7232,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1082,(R (R Z5092 u84 84) u91 91),Z1082,Z1082⟩,⟨Z2030,(R (R Z5605 u56 56) u120 120),Z2030,Z2030⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6818,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4327 u91 91),Z7364,(R u1 Z398 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5215 u91 91),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2248,Z5732,Z2248,Z2248⟩,⟨Z3328,Z6896,Z3328,Z3328⟩⟩,⟨⟨Z628,(R Z4575 u117 117),Z7515,Z628⟩,⟨(R u65 Z1692 65),(R Z5335 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2501 u110 110),(R Z5864 u117 117),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3569,Z7022,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3833,Z7153,(R u1 Z38 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4995 u100 100),(R Z7752 u28 28),(R (R Z916 u84 84) u90 90)⟩,⟨Z1924,(R (R (R Z5473 u91 91) u107 107) u109 109),Z1924,Z1924⟩,⟨Z2725,Z6757,Z2725,Z2725⟩⟩,⟨⟨Z291,(R Z4182 u84 84),Z7261,Z291⟩,⟨(R Z1123 u94 94),(R (R (R Z5129 u84 84) u100 100) u107 107),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2083,(R Z5648 u117 117),Z2083,Z2083⟩,⟨(R Z3092 u64 64),(R Z6839 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u12 Z443 12),(R Z4362 u91 91),(R Z7421 u80 80),(R u12 Z443 12)⟩,⟨Z1461,(R (R (R Z5255 u56 56) u100 100) u120 120),Z1461,Z1461⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z5761 u109 109),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3388,Z6923,Z3388,Z3388⟩⟩,⟨⟨Z683,(R (R (R Z4640 u56 56) u109 109) u120 120),Z7548,Z683⟩,⟨Z1729,(R (R Z5365 u90 90) u109 109),Z1729,Z1729⟩,⟨Z2560,Z6059,Z2560,Z2560⟩,⟨Z3615,Z7048,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,Z7184,(R u65 Z70 65)⟩,⟨Z973,(R Z5027 u107 107),Z7804,Z973⟩,⟨Z1960,(R Z5492 u91 91),Z1960,Z1960⟩,⟨Z2825,Z6777,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z324 71),(R Z4223 u109 109),Z7282,(R u71 Z324 71)⟩,⟨(R u71 Z1158 71),(R (R Z5158 u84 84) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2149,(R (R (R Z5672 u100 100) u107 107) u109 109),Z2149,Z2149⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6858,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u12 Z496 12),(R Z4474 u100 100),(R (R Z7452 u28 28) u80 80),(R u12 Z496 12)⟩,⟨Z1574,(R Z5279 u107 107),Z1574,Z1574⟩,⟨(R u62 Z2358 62),(R (R (R (R Z5793 u56 56) u107 107) u109 109) u120 120),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3469,Z6946,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4723 u56 56) u120 120),(R Z7594 u28 28),(R u7 Z725 7)⟩,⟨Z1767,(R (R Z5385 u90 90) u107 107),Z1767,Z1767⟩,⟨Z2607,(R Z6562 u28 28),Z2607,Z2607⟩,⟨Z3675,Z7066,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4068,Z7202,(R u12 Z161 12)⟩,⟨Z1038,(R (R Z5069 u84 84) u117 117),Z7846,Z1038⟩,⟨(R u7 Z1992 7),Z5544,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2946 57),Z6798,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4274 u90 90),(R Z7310 u28 28),(R u7 Z340 7)⟩,⟨Z1210,(R (R Z5193 u90 90) u91 91),Z1210,Z1210⟩,⟨(R Z2188 u110 110),(R (R (R (R Z5702 u56 56) u100 100) u117 117) u120 120),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u127 (R Z3259 u125 125) 127),Z6876,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R u12 Z555 12),(R (R (R Z4504 u56 56) u100 100) u120 120),(R Z7479 u80 80),(R u12 Z555 12)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5307 u56 56) u117 117) u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2437 127),(R Z5821 u109 109),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3521,Z6986,Z3521,Z3521⟩⟩,⟨⟨(R u1 Z817 1),(R Z4929 u109 109),(R Z7645 u28 28),(R u1 Z817 1)⟩,⟨Z1822,(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),Z1822,Z1822⟩,⟨Z2647,Z6724,Z2647,Z2647⟩,⟨Z3733,Z7089,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3750,(R Z7097 u28 28),(R u1 Z5 1)⟩,⟨(R u65 Z840 65),(R (R Z4940 u90 90) u100 100),Z7663,(R u65 Z840 65)⟩,⟨Z1827,(R Z5421 u91 91),Z1827,Z1827⟩,⟨Z2657,Z6729,Z2657,Z2657⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z4084,Z7211,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1049,(R (R (R Z5076 u84 84) u90 90) u100 100),Z1049,Z1049⟩,⟨(R u71 Z2007 71),(R Z5573 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2953 121),Z6804,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4283 u90 90) u109 109),(R Z7333 u28 28),(R u71 Z361 71)⟩,⟨(R Z1232 u120 120),(R (R Z5199 u90 90) u107 107),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2207,Z5712,Z2207,Z2207⟩,⟨(R u127 (R u126 Z3293 126) 127),Z6885,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4515,(R Z7491 u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R Z1654 u94 94),(R (R Z5317 u90 90) u91 91),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2463,(R (R (R Z5835 u56 56) u109 109) u120 120),Z2463,Z2463⟩,⟨Z3531,(R Z6996 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3801,(R Z7133 u28 28),(R u65 Z27 65)⟩,⟨Z882,(R (R (R Z4963 u56 56) u91 91) u120 120),Z7727,Z882⟩,⟨Z1874,(R (R Z5456 u91 91) u109 109),Z1874,Z1874⟩,⟨Z2680,Z6746,Z2680,Z2680⟩⟩,⟨⟨Z265,(R Z4147 u84 84),Z7242,Z265⟩,⟨(R Z1101 u30 30),(R (R (R Z5098 u84 84) u91 91) u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2052,(R (R (R Z5622 u56 56) u107 107) u120 120),Z2052,Z2052⟩,⟨(R u57 Z3020 57),Z6825,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4338 u91 91) u109 109),(R Z7400 u80 80),(R u65 Z415 65)⟩,⟨Z1361,(R Z5226 u107 107),Z1361,Z1361⟩,⟨Z2253,(R Z5739 u117 117),Z2253,Z2253⟩,⟨Z3357,Z6901,Z3357,Z3357⟩⟩,⟨⟨(R Z650 u109 109),(R Z4594 u107 107),(R Z7524 u28 28),(R Z650 u109 109)⟩,⟨(R u65 Z1701 65),(R (R Z5352 u90 90) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2507,Z5959,Z2507,Z2507⟩,⟨Z3589,Z7032,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3854,Z7160,(R u1 Z43 1)⟩,⟨Z932,Z5006,(R Z7759 u28 28),Z932⟩,⟨Z1934,(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),Z1934,Z1934⟩,⟨Z2772,Z6762,Z2772,Z2772⟩⟩,⟨⟨Z297,(R Z4196 u91 91),Z7269,Z297⟩,⟨Z1129,(R (R Z5136 u84 84) u100 100),Z1129,Z1129⟩,⟨(R u57 Z2095 57),(R Z5656 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3106,(R Z6844 u28 28),Z3106,Z3106⟩⟩,⟨⟨Z459,(R Z4386 u107 107),(R Z7439 u80 80),Z459⟩,⟨Z1484,Z5262,Z1484,Z1484⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z5770 u117 117),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3433,Z6928,Z3433,Z3433⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R (R Z4683 u56 56) u120 120),(R Z7568 u28 28),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1744,(R (R Z5373 u90 90) u107 107),Z1744,Z1744⟩,⟨Z2584,Z6142,Z2584,Z2584⟩,⟨Z3633,Z7055,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3879,(R Z7191 u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨Z982,(R (R Z5039 u56 56) u120 120),Z7812,Z982⟩,⟨(R Z1971 u110 110),(R (R (R (R Z5503 u56 56) u91 91) u117 117) u120 120),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6785 u80 80),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4240 u117 117),Z7290,(R u71 Z329 71)⟩,⟨(R u71 Z1169 71),(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2160,(R (R Z5680 u100 100) u109 109),Z2160,Z2160⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6864,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z512,(R (R Z4483 u100 100) u109 109),(R Z7465 u80 80),Z512⟩,⟨Z1582,(R (R Z5288 u109 109) u117 117),Z1582,Z1582⟩,⟨(R u62 Z2367 62),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3491,(R Z6961 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z749 71),(R Z4908 u84 84),Z7608,(R u71 Z749 71)⟩,⟨Z1788,(R (R (R Z5393 u90 90) u109 109) u117 117),Z1788,Z1788⟩,⟨Z2613,Z6674,Z2613,Z2613⟩,⟨Z3694,(R (R Z7072 u28 28) u80 80),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3757,Z7103,(R u1 Z14 1)⟩,⟨(R u65 Z849 65),(R Z4945 u90 90),(R Z7696 u28 28),(R u65 Z849 65)⟩,⟨Z1831,(R (R Z5431 u91 91) u100 100),Z1831,Z1831⟩,⟨Z2661,Z6734,Z2661,Z2661⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4096,Z7219,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1072 u117 117),(R (R (R Z5080 u84 84) u90 90) u109 109),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2016 71),(R (R Z5589 u100 100) u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2961 121),Z6810,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4316 u91 91),Z7340,(R u71 Z367 71)⟩,⟨(R u57 Z1239 57),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2213,(R (R (R Z5722 u56 56) u107 107) u120 120),Z2213,Z2213⟩,⟨(R u126 Z3306 126),Z6889,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z599,Z4527,Z7497,Z599⟩,⟨Z1659,(R (R Z5321 u90 90) u91 91),Z1659,Z1659⟩,⟨(R Z2478 u64 64),(R (R (R Z5847 u56 56) u117 117) u120 120),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3548,Z7009,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3808,Z7145,(R u65 Z31 65)⟩,⟨Z897,(R Z4979 u100 100),(R Z7743 u28 28),Z897⟩,⟨Z1897,(R (R Z5460 u91 91) u117 117),Z1897,Z1897⟩,⟨(R Z2689 u56 56),Z6750,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨Z270,(R (R Z4159 u84 84) u109 109),(R Z7250 u28 28),Z270⟩,⟨Z1106,(R Z5109 u84 84),Z1106,Z1106⟩,⟨Z2058,(R (R (R Z5629 u56 56) u109 109) u120 120),Z2058,Z2058⟩,⟨(R u57 Z3033 57),Z6831,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4343 u91 91),(R Z7407 u80 80),(R u65 Z424 65)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R Z5232 u56 56) u120 120),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u12 Z2257 12),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3376,Z6911,Z3376,Z3376⟩⟩,⟨⟨Z654,(R Z4624 u109 109),(R Z7529 u28 28),Z654⟩,⟨Z1712,(R (R Z5356 u90 90) u100 100),Z1712,Z1712⟩,⟨(R u57 Z2524 57),Z5998,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3595,Z7041,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,Z7165,(R u65 Z63 65)⟩,⟨Z943,(R Z5013 u109 109),(R Z7765 u28 28),Z943⟩,⟨Z1945,(R (R (R Z5484 u91 91) u109 109) u117 117),Z1945,Z1945⟩,⟨(R u62 Z2789 62),(R Z6769 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z316 7),Z4210,Z7274,(R u7 Z316 7)⟩,⟨(R u7 Z1139 7),(R Z5142 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2117 121),(R Z5661 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3116,Z6849,Z3116,Z3116⟩⟩,⟨⟨Z484,(R (R Z4411 u56 56) u120 120),(R (R Z7445 u28 28) u80 80),Z484⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5268 u107 107),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2318,Z5777,Z2318,Z2318⟩,⟨Z3445,(R (R Z6936 u28 28) u80 80),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4699 u56 56) u120 120),Z7582,(R u7 Z713 7)⟩,⟨Z1757,(R Z5377 u90 90),Z1757,Z1757⟩,⟨Z2589,Z6211,Z2589,Z2589⟩,⟨Z3647,Z7059,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3939 u107 107),(R Z7195 u80 80),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z992 u28 28),(R (R Z5054 u56 56) u120 120),Z7825,(R Z992 u28 28)⟩,⟨(R Z1976 u110 110),(R (R Z5523 u100 100) u107 107),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z2939 57),(R Z6789 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4248,(R (R Z7297 u28 28) u80 80),(R u71 Z333 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2166,(R Z5688 u100 100),Z2166,Z2166⟩,⟨(R u127 Z3242 127),Z6869,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z4490 u100 100),(R Z7470 u80 80),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R u127 Z1594 127),Z5293,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2405,(R (R (R Z5808 u56 56) u107 107) u120 120),Z2405,Z2405⟩,⟨Z3501,Z6974,Z3501,Z3501⟩⟩,⟨⟨(R u12 Z771 12),(R Z4915 u84 84),Z7623,(R u12 Z771 12)⟩,⟨(R Z1814 u100 100),(R (R Z5399 u90 90) u117 117),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2629,(R Z6716 u80 80),Z2629,Z2629⟩,⟨Z3710,(R Z7076 u80 80),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,Z7122,(R u1 Z18 1)⟩,⟨(R u65 Z856 65),(R Z4950 u90 90),Z7708,(R u65 Z856 65)⟩,⟨Z1835,(R (R (R Z5446 u91 91) u100 100) u109 109),Z1835,Z1835⟩,⟨Z2665,(R Z6738 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4112 u56 56) u120 120),Z7223,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1076,(R (R Z5086 u84 84) u90 90),Z1076,Z1076⟩,⟨(R u71 Z2022 71),(R Z5599 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6814,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4323 u91 91) u100 100),(R Z7357 u28 28),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),(R Z5212 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2245,(R (R Z5728 u109 109) u117 117),Z2245,Z2245⟩,⟨Z3323,Z6893,Z3323,Z3323⟩⟩,⟨⟨Z621,(R Z4559 u109 109),Z7506,Z621⟩,⟨(R u1 Z1675 1),(R (R Z5325 u90 90) u91 91),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2486,(R (R (R Z5857 u56 56) u117 117) u120 120),Z2486,Z2486⟩,⟨Z3564,Z7016,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z35,Z3824,Z7149,Z35⟩,⟨(R Z913 u84 84),(R Z4992 u100 100),(R Z7749 u28 28),(R Z913 u84 84)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5468 u91 91),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z6754 u28 28),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z288,(R (R (R Z4178 u56 56) u84 84) u120 120),(R Z7254 u28 28),Z288⟩,⟨Z1115,(R Z5120 u84 84),Z1115,Z1115⟩,⟨(R Z2080 u120 120),Z5636,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6835,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4358 u56 56) u91 91) u120 120),(R Z7417 u80 80),(R u65 Z431 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R Z5249 u100 100) u107 107),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R u12 Z2261 12),(R Z5755 u107 107),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3384,Z6919,Z3384,Z3384⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z4635 u109 109) u117 117),Z7541,(R Z675 u30 30)⟩,⟨Z1724,(R (R (R (R Z5360 u56 56) u90 90) u100 100) u120 120),Z1724,Z1724⟩,⟨(R u121 Z2547 121),Z6014,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3611,Z7045,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,(R Z7173 u80 80),(R u65 Z67 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z5018 u56 56) u120 120),Z7799,(R (R Z968 u84 84) u91 91)⟩,⟨Z1954,(R Z5489 u91 91),Z1954,Z1954⟩,⟨(R u126 Z2816 126),Z6774,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4218 u107 107),Z7279,(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),(R Z5151 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2141,(R Z5667 u100 100),Z2141,Z2141⟩,⟨Z3120,Z6854,Z3120,Z3120⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4458 u56 56) u120 120),(R (R Z7449 u28 28) u80 80),(R (R Z490 u76 76) u90 90)⟩,⟨Z1553,Z5275,Z1553,Z1553⟩,⟨(R u62 Z2351 62),(R (R Z5786 u56 56) u120 120),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3454,(R Z6940 u80 80),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z720 7),(R Z4716 u117 117),(R Z7590 u28 28),(R u7 Z720 7)⟩,⟨(R Z1761 u100 100),(R (R (R Z5382 u90 90) u107 107) u109 109),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2599,Z6422,Z2599,Z2599⟩,⟨Z3656,Z7063,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4056,(R Z7199 u80 80),(R u12 Z152 12)⟩,⟨Z1025,(R Z5063 u84 84),Z7838,Z1025⟩,⟨(R u7 Z1986 7),(R Z5534 u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2943 57),Z6794,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4266 u90 90) u100 100),(R Z7301 u80 80),(R u7 Z337 7)⟩,⟨(R Z1205 u56 56),(R (R (R Z5184 u56 56) u84 84) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2185 u110 110),(R (R (R Z5695 u56 56) u100 100) u120 120),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u127 Z3256 127),Z6873,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u12 Z550 12),(R (R (R Z4501 u56 56) u100 100) u120 120),(R Z7475 u80 80),(R u12 Z550 12)⟩,⟨Z1614,(R Z5299 u117 117),Z1614,Z1614⟩,⟨(R Z2426 u63 63),(R Z5817 u109 109),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3515,Z6980,Z3515,Z3515⟩⟩,⟨⟨Z782,(R Z4922 u91 91),Z7636,Z782⟩,⟨Z1819,(R (R (R Z5405 u56 56) u90 90) u120 120),Z1819,Z1819⟩,⟨Z2642,Z6720,Z2642,Z2642⟩,⟨Z3716,Z7082,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3780,(R Z7129 u28 28),(R u65 Z22 65)⟩,⟨Z873,(R (R Z4957 u91 91) u107 107),Z7715,Z873⟩,⟨Z1839,(R (R (R (R Z5451 u56 56) u91 91) u100 100) u120 120),Z1839,Z1839⟩,⟨Z2670,Z6742,Z2670,Z2670⟩⟩,⟨⟨Z247,(R (R Z4132 u84 84) u91 91),Z7234,Z247⟩,⟨Z1086,(R (R (R Z5093 u84 84) u91 91) u107 107),Z1086,Z1086⟩,⟨Z2032,Z5606,Z2032,Z2032⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6819 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4331 u91 91),Z7372,(R u1 Z401 1)⟩,⟨(R Z1312 u28 28),(R Z5216 u91 91),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u12 Z2249 12),Z5733,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3337,Z6897,Z3337,Z3337⟩⟩,⟨⟨Z631,(R (R Z4578 u56 56) u120 120),Z7516,Z631⟩,⟨(R u65 Z1694 65),(R (R Z5336 u90 90) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2502 u80 80) u110 110),(R (R Z5866 u56 56) u120 120),(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z3570,Z7026,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3835,Z7154,(R u1 Z39 1)⟩,⟨Z917,(R (R (R Z4999 u56 56) u100 100) u120 120),(R Z7753 u28 28),Z917⟩,⟨Z1925,(R (R Z5474 u91 91) u107 107),Z1925,Z1925⟩,⟨Z2735,Z6758,Z2735,Z2735⟩⟩,⟨⟨Z293,(R Z4191 u90 90),Z7265,Z293⟩,⟨(R Z1124 u94 94),(R (R Z5131 u84 84) u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2086 57),(R (R Z5650 u56 56) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6840 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z450,(R Z4376 u100 100),(R Z7428 u80 80),Z450⟩,⟨Z1464,(R Z5256 u100 100),Z1464,Z1464⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),(R Z5762 u109 109),(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3390,Z6924,Z3390,Z3390⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z4641 u109 109),Z7550,(R (R Z700 u80 80) u110 110)⟩,⟨Z1730,(R Z5366 u90 90),Z1730,Z1730⟩,⟨Z2570,Z6083,Z2570,Z2570⟩,⟨Z3616,Z7049,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,Z7186,(R u65 Z71 65)⟩,⟨Z974,(R Z5030 u109 109),Z7806,Z974⟩,⟨Z1962,(R Z5494 u91 91),Z1962,Z1962⟩,⟨(R (R Z2850 u56 56) u63 63),(R Z6779 u80 80),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4224 u109 109),Z7283,(R u71 Z325 71)⟩,⟨(R u71 Z1161 71),(R (R Z5159 u84 84) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2151,(R (R Z5673 u100 100) u107 107),Z2151,Z2151⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6859,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u12 Z497 12),(R Z4475 u100 100),(R Z7455 u80 80),(R u12 Z497 12)⟩,⟨(R Z1577 u63 63),(R (R Z5281 u107 107) u117 117),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u62 Z2360 62),(R (R Z5794 u107 107) u109 109),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3470,(R Z6949 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4724 u56 56) u120 120),(R Z7595 u28 28),(R u71 Z742 71)⟩,⟨Z1768,(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),Z1768,Z1768⟩,⟨Z2608,(R Z6563 u28 28),Z2608,Z2608⟩,⟨Z3677,(R Z7068 u80 80),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z164,(R Z4076 u100 100),Z7204,Z164⟩,⟨Z1041,(R (R (R Z5070 u56 56) u84 84) u120 120),Z7849,Z1041⟩,⟨(R u7 Z1993 7),(R (R Z5548 u56 56) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2947 57),Z6799,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4275 u90 90),Z7314,(R u7 Z341 7)⟩,⟨Z1222,(R Z5194 u90 90),Z1222,Z1222⟩,⟨Z2194,(R (R Z5703 u100 100) u117 117),Z2194,Z2194⟩,⟨(R u127 (R Z3260 u125 125) 127),Z6878,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨(R u12 Z557 12),(R Z4505 u100 100),(R Z7481 u80 80),(R u12 Z557 12)⟩,⟨Z1637,(R Z5308 u117 117),Z1637,Z1637⟩,⟨(R (R Z2449 u107 107) u109 109),(R (R Z5824 u109 109) u117 117),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3522,Z6990,Z3522,Z3522⟩⟩,⟨⟨(R u1 Z821 1),Z4930,(R Z7646 u28 28),(R u1 Z821 1)⟩,⟨Z1823,(R (R Z5413 u90 90) u117 117),Z1823,Z1823⟩,⟨Z2649,Z6725,Z2649,Z2649⟩,⟨Z3735,Z7090,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3753,Z7099,(R u1 Z6 1)⟩,⟨(R u65 Z843 65),(R Z4941 u90 90),(R Z7690 u28 28),(R u65 Z843 65)⟩,⟨Z1828,(R (R Z5422 u91 91) u107 107),Z1828,Z1828⟩,⟨Z2658,Z6731,Z2658,Z2658⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z4088 u107 107),Z7213,(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1054,(R (R Z5077 u84 84) u90 90),Z1054,Z1054⟩,⟨(R u71 Z2010 71),(R (R Z5574 u56 56) u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2955 121),Z6806,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4284 u90 90) u109 109),Z7334,(R u71 Z363 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5200 u90 90) u109 109),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2209,(R Z5713 u117 117),Z2209,Z2209⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z6886 u80 80),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z4518 u107 107),Z7494,(R (R u12 Z570 12) u28 28)⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R (R Z5318 u90 90) u91 91) u107 107),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2472,Z5838,Z2472,Z2472⟩,⟨Z3545,(R Z6997 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3803,(R Z7135 u28 28),(R u65 Z28 65)⟩,⟨Z884,(R Z4967 u100 100),(R Z7739 u28 28),Z884⟩,⟨Z1876,(R Z5457 u91 91),Z1876,Z1876⟩,⟨Z2681,Z6747,Z2681,Z2681⟩⟩,⟨⟨Z267,(R Z4150 u84 84),Z7243,Z267⟩,⟨(R Z1102 u30 30),(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2053 u56 56),(R Z5623 u107 107),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3021 57),Z6826,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4339 u91 91) u109 109),(R (R Z7401 u28 28) u80 80),(R u65 Z418 65)⟩,⟨(R Z1363 u28 28),Z5229,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2254,(R (R Z5740 u56 56) u120 120),Z2254,Z2254⟩,⟨Z3372,(R Z6902 u80 80),Z3372,Z3372⟩⟩,⟨⟨(R Z651 u109 109),(R Z4596 u107 107),(R Z7525 u28 28),(R Z651 u109 109)⟩,⟨(R u65 Z1703 65),(R (R Z5353 u90 90) u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2509 57),Z5962,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3591,Z7037,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3858,Z7161,(R u1 Z44 1)⟩,⟨Z938,Z5007,(R Z7760 u28 28),Z938⟩,⟨Z1937,(R (R Z5479 u91 91) u107 107),Z1937,Z1937⟩,⟨(R u62 Z2777 62),Z6763,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z298,Z4199,Z7270,Z298⟩,⟨(R u7 Z1132 7),(R Z5138 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2097 57),(R Z5657 u100 100),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3107,(R Z6845 u28 28),Z3107,Z3107⟩⟩,⟨⟨Z460,(R Z4388 u107 107),(R Z7440 u80 80),Z460⟩,⟨Z1485,(R Z5264 u117 117),Z1485,Z1485⟩,⟨Z2308,(R (R Z5771 u56 56) u120 120),Z2308,Z2308⟩,⟨Z3437,(R Z6932 u80 80),Z3437,Z3437⟩⟩,⟨⟨Z705,(R (R Z4684 u56 56) u120 120),Z7572,Z705⟩,⟨Z1746,(R (R Z5374 u90 90) u109 109),Z1746,Z1746⟩,⟨Z2585,Z6202,Z2585,Z2585⟩,⟨Z3642,Z7056,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3881,(R (R Z7192 u28 28) u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨Z983,(R (R Z5044 u56 56) u120 120),Z7813,Z983⟩,⟨(R Z1972 u110 110),(R (R Z5504 u91 91) u117 117),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2935 57),(R Z6786 u80 80),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4243 u56 56) u120 120),(R Z7293 u80 80),(R u71 Z330 71)⟩,⟨(R u71 Z1171 71),(R Z5172 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2161,(R (R (R Z5683 u100 100) u109 109) u117 117),Z2161,Z2161⟩,⟨(R u126 Z3201 126),Z6865,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z519,(R Z4485 u100 100),(R Z7466 u80 80),Z519⟩,⟨(R u127 Z1583 127),(R (R (R Z5289 u56 56) u109 109) u120 120),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u62 Z2368 62),(R Z5800 u107 107),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3495,Z6965,Z3495,Z3495⟩⟩,⟨⟨(R u71 Z751 71),(R Z4910 u84 84),Z7613,(R u71 Z751 71)⟩,⟨Z1790,(R (R (R (R Z5394 u56 56) u90 90) u109 109) u120 120),Z1790,Z1790⟩,⟨Z2619,Z6675,Z2619,Z2619⟩,⟨Z3696,(R Z7073 u80 80),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3759,Z7105,(R u1 Z15 1)⟩,⟨(R u65 Z851 65),(R Z4946 u90 90),Z7699,(R u65 Z851 65)⟩,⟨Z1832,(R (R (R Z5440 u56 56) u91 91) u120 120),Z1832,Z1832⟩,⟨Z2662,Z6735,Z2662,Z2662⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4100,Z7220,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1073 u117 117),(R (R Z5081 u84 84) u90 90),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u71 Z2018 71),(R Z5591 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2962 121),Z6811,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4318 u91 91),Z7347,(R u71 Z370 71)⟩,⟨(R u57 Z1242 57),(R Z5206 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2242,(R Z5723 u107 107),Z2242,Z2242⟩,⟨Z3318,Z6890,Z3318,Z3318⟩⟩,⟨⟨Z605,(R (R Z4542 u56 56) u120 120),Z7499,Z605⟩,⟨(R u1 Z1663 1),(R (R Z5322 u90 90) u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2479 u64 64),(R Z5848 u117 117),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3550,Z7011,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3818,Z7146,(R u65 Z32 65)⟩,⟨Z909,Z4986,(R Z7745 u28 28),Z909⟩,⟨Z1898,(R (R (R Z5461 u56 56) u91 91) u120 120),Z1898,Z1898⟩,⟨Z2694,Z6751,Z2694,Z2694⟩⟩,⟨⟨Z271,(R Z4162 u84 84),(R Z7251 u28 28),Z271⟩,⟨Z1109,(R (R Z5111 u84 84) u117 117),Z1109,Z1109⟩,⟨Z2071,(R Z5630 u109 109),Z2071,Z2071⟩,⟨(R u57 Z3034 57),Z6832,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4344 u91 91),(R Z7409 u80 80),(R u65 Z427 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5243 u117 117),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u12 Z2258 12),(R Z5748 u117 117),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3378,Z6913,Z3378,Z3378⟩⟩,⟨⟨Z657,(R Z4626 u109 109),(R Z7530 u28 28),Z657⟩,⟨Z1717,(R (R Z5357 u90 90) u100 100),Z1717,Z1717⟩,⟨(R u121 Z2535 121),Z6002,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3596,Z7042,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3862,Z7167,(R u65 Z64 65)⟩,⟨(R (R Z964 u84 84) u91 91),Z5015,(R Z7766 u28 28),(R (R Z964 u84 84) u91 91)⟩,⟨Z1948,(R (R (R (R Z5485 u56 56) u91 91) u109 109) u120 120),Z1948,Z1948⟩,⟨(R u62 Z2790 62),Z6771,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4211,Z7275,(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),(R (R Z5144 u84 84) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2119 121),(R (R Z5663 u100 100) u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3117,Z6850,Z3117,Z3117⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4412 u56 56) u120 120),(R (R Z7446 u28 28) u80 80),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5271,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2319,(R (R Z5780 u56 56) u120 120),Z2319,Z2319⟩,⟨Z3446,(R Z6937 u80 80),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4700 u56 56) u120 120),Z7584,(R u7 Z714 7)⟩,⟨Z1758,(R (R Z5378 u90 90) u117 117),Z1758,Z1758⟩,⟨Z2590,Z6215,Z2590,Z2590⟩,⟨Z3649,Z7060,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3942 u109 109),(R Z7196 u80 80),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z994 u28 28),(R (R Z5058 u84 84) u91 91),Z7827,(R Z994 u28 28)⟩,⟨Z1977,(R (R Z5524 u100 100) u109 109),Z1977,Z1977⟩,⟨(R u57 Z2940 57),(R Z6790 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z334,(R (R Z4254 u90 90) u91 91),(R Z7298 u80 80),Z334⟩,⟨Z1182,(R (R Z5179 u84 84) u117 117),Z1182,Z1182⟩,⟨Z2171,(R (R Z5689 u100 100) u117 117),Z2171,Z2171⟩,⟨(R u127 Z3243 127),Z6870,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z4491 u100 100),(R Z7471 u80 80),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R u127 Z1595 127),(R Z5294 u117 117),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2406,(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),Z2406,Z2406⟩,⟨Z3505,Z6975,Z3505,Z3505⟩⟩,⟨⟨Z774,(R (R Z4917 u84 84) u117 117),Z7625,Z774⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R (R Z5400 u56 56) u90 90) u120 120),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2632,Z6717,Z2632,Z2632⟩,⟨Z3712,(R Z7077 u80 80),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3775,Z7123,(R u65 Z19 65)⟩,⟨Z859,(R Z4952 u91 91),Z7710,Z859⟩,⟨Z1836,(R (R Z5447 u91 91) u100 100),Z1836,Z1836⟩,⟨Z2666,Z6739,Z2666,Z2666⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4122 u84 84),Z7225,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1077,(R (R Z5088 u84 84) u91 91),Z1077,Z1077⟩,⟨(R u71 Z2023 71),(R Z5600 u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6815,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4324 u91 91) u100 100),(R Z7359 u28 28),(R u1 Z392 1)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5213 u91 91) u107 107),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u12 Z2246 12),(R (R (R Z5729 u56 56) u109 109) u120 120),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3325,Z6894,Z3325,Z3325⟩⟩,⟨⟨Z623,(R Z4560 u109 109),Z7510,Z623⟩,⟨(R u1 Z1678 1),(R (R Z5328 u90 90) u100 100),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2488,(R Z5858 u117 117),Z2488,Z2488⟩,⟨Z3566,Z7017,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3825,Z7150,(R u1 Z36 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4993 u100 100) u107 107),(R Z7750 u28 28),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R (R Z5470 u56 56) u91 91) u120 120),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z6755,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z289,(R (R (R Z4179 u56 56) u84 84) u120 120),(R Z7255 u28 28),Z289⟩,⟨Z1118,(R (R (R Z5124 u56 56) u84 84) u120 120),Z1118,Z1118⟩,⟨(R (R Z2081 u100 100) u120 120),(R (R Z5640 u56 56) u120 120),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3071,Z6836,Z3071,Z3071⟩⟩,⟨⟨Z436,(R (R (R Z4359 u56 56) u91 91) u120 120),(R Z7418 u80 80),Z436⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5251 u100 100),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u12 Z2262 12),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3385,Z6920,Z3385,Z3385⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4636 u109 109) u117 117),Z7544,(R Z677 u30 30)⟩,⟨Z1725,(R (R Z5361 u90 90) u100 100),Z1725,Z1725⟩,⟨(R u121 Z2548 121),Z6018,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3613,Z7046,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R Z7178 u28 28),(R u65 Z68 65)⟩,⟨(R Z969 u91 91),Z5019,Z7801,(R Z969 u91 91)⟩,⟨Z1956,(R (R Z5490 u91 91) u117 117),Z1956,Z1956⟩,⟨(R u126 Z2818 126),Z6775,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4219 u107 107),Z7280,(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),(R (R Z5153 u84 84) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2143,(R (R (R Z5669 u56 56) u100 100) u120 120),Z2143,Z2143⟩,⟨Z3123,Z6856,Z3123,Z3123⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4459 u56 56) u120 120),(R (R Z7450 u28 28) u80 80),(R (R Z492 u76 76) u90 90)⟩,⟨Z1554,(R (R Z5277 u107 107) u109 109),Z1554,Z1554⟩,⟨(R u62 Z2354 62),(R (R Z5789 u107 107) u109 109),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3456,(R Z6941 u80 80),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4721 u56 56) u120 120),(R Z7591 u28 28),(R u7 Z722 7)⟩,⟨(R Z1762 u100 100),(R (R Z5383 u90 90) u107 107),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2602,(R Z6551 u28 28),Z2602,Z2602⟩,⟨Z3663,Z7064,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4060 u90 90),(R Z7200 u80 80),(R u12 Z156 12)⟩,⟨Z1028,(R Z5066 u84 84),Z7843,Z1028⟩,⟨(R u7 Z1987 7),(R (R Z5539 u56 56) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2944 57),Z6795,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4268 u90 90) u100 100),(R Z7302 u80 80),(R u7 Z338 7)⟩,⟨(R Z1206 u56 56),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2186,(R Z5696 u100 100),Z2186,Z2186⟩,⟨(R u127 Z3257 127),Z6874,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u12 Z551 12),(R (R (R Z4502 u56 56) u100 100) u120 120),(R Z7476 u80 80),(R u12 Z551 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5300 u56 56) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2427 u63 63),(R (R Z5819 u109 109) u117 117),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3517,(R Z6982 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z811,Z4926,Z7637,Z811⟩,⟨Z1820,(R Z5406 u90 90),Z1820,Z1820⟩,⟨Z2645,(R Z6721 u28 28),Z2645,Z2645⟩,⟨Z3719,(R Z7085 u28 28),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3782,(R Z7130 u28 28),(R u65 Z23 65)⟩,⟨Z875,(R (R Z4958 u91 91) u109 109),Z7716,Z875⟩,⟨Z1844,(R (R Z5452 u91 91) u100 100),Z1844,Z1844⟩,⟨Z2674,Z6743,Z2674,Z2674⟩⟩,⟨⟨Z261,(R (R Z4142 u84 84) u100 100),(R Z7238 u28 28),Z261⟩,⟨Z1088,(R (R Z5095 u84 84) u91 91),Z1088,Z1088⟩,⟨Z2041,(R (R Z5614 u56 56) u120 120),Z2041,Z2041⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6821,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4332 u91 91),Z7375,(R u1 Z402 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5218 u91 91) u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2250,(R Z5734 u117 117),Z2250,Z2250⟩,⟨Z3339,Z6898,Z3339,Z3339⟩⟩,⟨⟨Z646,(R (R Z4579 u56 56) u120 120),Z7518,Z646⟩,⟨(R u65 Z1695 65),(R (R (R Z5337 u56 56) u90 90) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2503 u80 80) u110 110),(R (R (R Z5869 u56 56) u117 117) u120 120),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3572,Z7027,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3837,Z7155,(R u1 Z40 1)⟩,⟨Z921,(R Z5000 u100 100),(R Z7754 u28 28),Z921⟩,⟨Z1928,(R (R Z5475 u91 91) u107 107),Z1928,Z1928⟩,⟨Z2740,Z6759,Z2740,Z2740⟩⟩,⟨⟨Z294,(R Z4192 u90 90),Z7266,Z294⟩,⟨(R Z1126 u94 94),(R (R Z5132 u84 84) u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2089 57),(R Z5653 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6841 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u12 Z452 12),Z4379,(R Z7436 u80 80),(R u12 Z452 12)⟩,⟨(R Z1469 u30 30),Z5258,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R Z5764 u109 109) u117 117),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3415,Z6925,Z3415,Z3415⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R Z4643 u109 109),Z7557,(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1734,(R (R Z5369 u90 90) u117 117),Z1734,Z1734⟩,⟨Z2576,Z6103,Z2576,Z2576⟩,⟨Z3617,Z7050,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z87,Z3876,(R Z7188 u80 80),Z87⟩,⟨Z976,(R (R (R Z5033 u56 56) u109 109) u120 120),Z7808,Z976⟩,⟨Z1963,(R (R Z5495 u91 91) u117 117),Z1963,Z1963⟩,⟨(R Z2851 u63 63),(R Z6780 u80 80),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z326 71),Z4226,Z7285,(R u71 Z326 71)⟩,⟨(R u71 Z1163 71),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2154,(R (R (R Z5676 u100 100) u107 107) u117 117),Z2154,Z2154⟩,⟨(R u62 Z3181 62),Z6860,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u12 Z499 12),(R (R Z4478 u100 100) u107 107),(R Z7461 u80 80),(R u12 Z499 12)⟩,⟨(R Z1578 u63 63),(R (R (R Z5282 u56 56) u107 107) u120 120),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u62 Z2362 62),(R Z5796 u107 107),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3471,Z6952,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z745 71),(R Z4904 u84 84),(R Z7596 u28 28),(R u71 Z745 71)⟩,⟨Z1771,(R (R Z5388 u90 90) u107 107),Z1771,Z1771⟩,⟨Z2610,Z6602,Z2610,Z2610⟩,⟨Z3689,(R Z7069 u80 80),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4078,(R Z7205 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨Z1044,(R Z5071 u84 84),Z1044,Z1044⟩,⟨(R u7 Z1995 7),(R Z5552 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2948 57),Z6800,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4276 u90 90),(R Z7322 u28 28),(R u7 Z342 7)⟩,⟨(R Z1229 u84 84),(R (R Z5196 u90 90) u100 100),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2196,(R (R (R Z5705 u56 56) u100 100) u120 120),Z2196,Z2196⟩,⟨(R u127 (R Z3261 u125 125) 127),Z6879,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R u12 Z559 12),(R Z4506 u100 100),(R Z7483 u80 80),(R u12 Z559 12)⟩,⟨Z1639,(R (R Z5310 u56 56) u120 120),Z1639,Z1639⟩,⟨Z2454,(R (R (R Z5825 u56 56) u109 109) u120 120),Z2454,Z2454⟩,⟨Z3524,(R Z6993 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z823 1),Z4931,(R Z7648 u28 28),(R u1 Z823 1)⟩,⟨Z1824,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1824,Z1824⟩,⟨Z2651,Z6726,Z2651,Z2651⟩,⟨Z3737,Z7091,Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3754,Z7101,(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R Z4942 u90 90),(R Z7691 u28 28),(R u65 Z845 65)⟩,⟨Z1829,(R Z5424 u91 91),Z1829,Z1829⟩,⟨Z2659,Z6732,Z2659,Z2659⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z4091 u109 109),Z7216,(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1060,(R (R Z5078 u84 84) u90 90),Z1060,Z1060⟩,⟨(R u71 Z2012 71),(R Z5582 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2956 121),Z6807,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4303 u56 56) u90 90) u120 120),Z7337,(R u71 Z364 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5201 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2210,(R (R Z5714 u56 56) u120 120),Z2210,Z2210⟩,⟨(R u126 Z3302 126),Z6887,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z4519 u107 107),Z7495,(R (R u12 Z571 12) u28 28)⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R (R Z5319 u90 90) u91 91) u109 109),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R Z2475 u64 64),(R (R Z5840 u56 56) u120 120),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3546,(R Z6999 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3805,Z7139,(R u65 Z29 65)⟩,⟨Z885,Z4968,(R Z7741 u28 28),Z885⟩,⟨Z1879,(R Z5458 u91 91),Z1879,Z1879⟩,⟨Z2682,Z6748,Z2682,Z2682⟩⟩,⟨⟨Z268,(R Z4151 u84 84),Z7244,Z268⟩,⟨Z1103,(R (R Z5100 u84 84) u91 91),Z1103,Z1103⟩,⟨(R Z2054 u56 56),(R Z5625 u109 109),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z3022 57),Z6827,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4340 u91 91) u109 109),(R Z7403 u80 80),(R u65 Z421 65)⟩,⟨(R Z1364 u28 28),Z5230,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u12 Z2255 12),Z5741,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3373,Z6904,Z3373,Z3373⟩⟩,⟨⟨Z652,(R (R (R Z4610 u56 56) u107 107) u120 120),(R Z7526 u28 28),Z652⟩,⟨(R u65 Z1704 65),(R (R (R Z5354 u90 90) u100 100) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2512 57),Z5978,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3593,(R Z7038 u80 80),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3859,Z7163,(R u1 Z45 1)⟩,⟨Z940,(R Z5008 u117 117),(R Z7761 u28 28),Z940⟩,⟨Z1939,(R (R Z5481 u91 91) u109 109),Z1939,Z1939⟩,⟨(R u62 Z2780 62),(R Z6764 u80 80),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4206 u100 100),Z7272,(R u7 Z304 7)⟩,⟨(R u7 Z1135 7),(R (R Z5140 u84 84) u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2100 57),(R (R Z5659 u100 100) u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3114,(R Z6846 u28 28),Z3114,Z3114⟩⟩,⟨⟨Z465,(R Z4391 u109 109),(R Z7442 u80 80),Z465⟩,⟨Z1487,(R (R Z5265 u56 56) u120 120),Z1487,Z1487⟩,⟨Z2310,Z5772,Z2310,Z2310⟩,⟨Z3441,(R Z6934 u80 80),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z707 7),Z4686,(R Z7578 u28 28),(R u7 Z707 7)⟩,⟨Z1755,(R Z5375 u90 90),Z1755,Z1755⟩,⟨Z2586,Z6209,Z2586,Z2586⟩,⟨Z3644,Z7057,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3903 u84 84),(R Z7193 u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨Z986,(R (R Z5048 u56 56) u120 120),Z7815,Z986⟩,⟨(R Z1974 u110 110),(R (R (R Z5506 u56 56) u91 91) u120 120),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2936 57),(R Z6787 u80 80),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4244 u56 56) u120 120),(R Z7294 u80 80),(R u71 Z331 71)⟩,⟨(R u71 Z1172 71),(R Z5173 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2162,(R (R (R (R Z5684 u56 56) u100 100) u109 109) u120 120),Z2162,Z2162⟩,⟨(R u126 Z3204 126),Z6866,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4486 u100 100),(R Z7468 u80 80),(R (R Z540 u76 76) u91 91)⟩,⟨(R u127 Z1588 127),(R Z5290 u109 109),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2401,(R (R Z5803 u107 107) u117 117),Z2401,Z2401⟩,⟨Z3498,Z6969,Z3498,Z3498⟩⟩,⟨⟨(R Z754 u80 80),(R Z4911 u84 84),Z7614,(R Z754 u80 80)⟩,⟨Z1791,(R (R Z5395 u90 90) u109 109),Z1791,Z1791⟩,⟨Z2620,Z6683,Z2620,Z2620⟩,⟨Z3707,(R Z7074 u80 80),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3760,Z7112,(R u1 Z16 1)⟩,⟨(R u65 Z853 65),(R Z4947 u90 90),Z7705,(R u65 Z853 65)⟩,⟨Z1833,(R (R Z5443 u91 91) u100 100),Z1833,Z1833⟩,⟨Z2663,Z6736,Z2663,Z2663⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4108 u117 117),Z7221,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1074 u117 117),(R (R Z5082 u84 84) u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2019 71),(R (R (R Z5595 u56 56) u100 100) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2963 121),Z6812,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4321 u91 91) u100 100),(R Z7354 u28 28),(R Z386 u80 80)⟩,⟨(R u57 Z1248 57),(R (R Z5210 u91 91) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2243,(R Z5725 u109 109),Z2243,Z2243⟩,⟨Z3319,(R Z6891 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z609,(R (R Z4543 u56 56) u120 120),(R Z7502 u28 28),Z609⟩,⟨(R u1 Z1672 1),(R (R (R Z5323 u90 90) u91 91) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2480 u64 64),(R (R Z5850 u56 56) u120 120),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3551,Z7012,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3821,Z7147,(R u65 Z33 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4988 u56 56) u120 120),(R Z7746 u28 28),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1919 u109 109),(R Z5462 u91 91),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R Z2713 u100 100) u120 120),Z6752,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨Z284,(R Z4163 u84 84),(R Z7252 u28 28),Z284⟩,⟨Z1112,(R (R (R Z5112 u56 56) u84 84) u120 120),Z1112,Z1112⟩,⟨(R (R Z2077 u100 100) u120 120),Z5633,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6833,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4346 u91 91),(R Z7412 u80 80),(R u65 Z428 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R Z5244 u56 56) u120 120),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2259,(R (R Z5750 u56 56) u120 120),Z2259,Z2259⟩,⟨Z3380,Z6915,Z3380,Z3380⟩⟩,⟨⟨Z663,(R Z4627 u109 109),Z7533,Z663⟩,⟨Z1720,(R (R Z5358 u90 90) u100 100),Z1720,Z1720⟩,⟨(R u121 Z2541 121),Z6006,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3608,(R Z7043 u28 28),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3863,Z7168,(R u65 Z65 65)⟩,⟨(R Z966 u84 84),Z5016,(R Z7768 u28 28),(R Z966 u84 84)⟩,⟨Z1951,(R (R Z5486 u91 91) u109 109),Z1951,Z1951⟩,⟨(R u62 Z2792 62),Z6772,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z318 71),Z4215,Z7276,(R u71 Z318 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z5665 u100 100),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3118,Z6851,Z3118,Z3118⟩⟩,⟨⟨(R Z488 u76 76),(R Z4422 u100 100),(R (R Z7447 u28 28) u80 80),(R Z488 u76 76)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5273 u117 117),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2320,(R (R (R Z5783 u56 56) u117 117) u120 120),Z2320,Z2320⟩,⟨Z3447,(R Z6938 u80 80),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4711 u56 56) u117 117) u120 120),Z7586,(R u7 Z716 7)⟩,⟨(R Z1759 u100 100),(R (R (R Z5379 u56 56) u90 90) u120 120),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2593,(R Z6326 u80 80),Z2593,Z2593⟩,⟨Z3651,Z7061,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4052 u84 84),(R Z7197 u80 80),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z996 u28 28),(R Z5059 u84 84),Z7828,(R Z996 u28 28)⟩,⟨(R u7 Z1981 7),(R Z5525 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2941 57),(R Z6791 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4256 u90 90) u91 91),(R Z7299 u80 80),(R u7 Z335 7)⟩,⟨Z1193,(R (R (R Z5180 u56 56) u84 84) u120 120),Z1193,Z1193⟩,⟨Z2177,(R (R (R Z5690 u56 56) u100 100) u120 120),Z2177,Z2177⟩,⟨(R u127 Z3244 127),Z6871,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4494 u100 100),(R Z7472 u80 80),(R u12 Z547 12)⟩,⟨(R Z1600 u91 91),(R (R Z5295 u56 56) u120 120),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2412,(R (R Z5812 u107 107) u117 117),Z2412,Z2412⟩,⟨Z3506,Z6976,Z3506,Z3506⟩⟩,⟨⟨(R u12 Z775 12),(R (R (R Z4918 u56 56) u84 84) u120 120),Z7627,(R u12 Z775 12)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5401 u90 90),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2633,Z6718,Z2633,Z2633⟩,⟨Z3713,(R Z7078 u80 80),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3776,Z7124,(R u65 Z20 65)⟩,⟨Z864,(R Z4955 u91 91),Z7713,Z864⟩,⟨Z1837,(R (R Z5449 u91 91) u100 100),Z1837,Z1837⟩,⟨Z2668,Z6740,Z2668,Z2668⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4128 u84 84) u90 90),(R Z7228 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1079,(R (R Z5091 u84 84) u91 91),Z1079,Z1079⟩,⟨Z2024,Z5601,Z2024,Z2024⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6816,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4326 u91 91),(R Z7360 u28 28),(R u1 Z396 1)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5214 u91 91) u109 109),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2247,(R Z5730 u109 109),Z2247,Z2247⟩,⟨Z3326,Z6895,Z3326,Z3326⟩⟩,⟨⟨Z625,Z4567,(R Z7512 u28 28),Z625⟩,⟨(R u65 Z1689 65),(R Z5334 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2497,(R (R Z5860 u56 56) u120 120),Z2497,Z2497⟩,⟨Z3568,Z7020,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,Z7152,(R u1 Z37 1)⟩,⟨(R Z915 u90 90),(R (R Z4994 u100 100) u109 109),(R Z7751 u28 28),(R Z915 u90 90)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5471 u91 91),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z6756,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z290,(R (R (R Z4180 u56 56) u84 84) u120 120),Z7259,Z290⟩,⟨Z1121,(R (R Z5127 u84 84) u100 100),Z1121,Z1121⟩,⟨(R (R Z2082 u100 100) u120 120),(R (R (R Z5647 u56 56) u117 117) u120 120),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3079,Z6837,Z3079,Z3079⟩⟩,⟨⟨Z440,(R (R (R Z4360 u56 56) u91 91) u120 120),(R Z7419 u80 80),Z440⟩,⟨Z1447,(R (R Z5254 u100 100) u117 117),Z1447,Z1447⟩,⟨Z2280,(R Z5759 u107 107),Z2280,Z2280⟩,⟨Z3386,(R Z6922 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R Z678 u30 30),(R (R (R Z4639 u56 56) u109 109) u120 120),Z7547,(R Z678 u30 30)⟩,⟨Z1726,(R Z5363 u90 90),Z1726,Z1726⟩,⟨(R Z2556 u117 117),Z6030,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3614,Z7047,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3873,Z7182,(R u65 Z69 65)⟩,⟨Z971,(R (R (R Z5026 u56 56) u107 107) u120 120),Z7803,Z971⟩,⟨Z1957,(R (R (R Z5491 u56 56) u91 91) u120 120),Z1957,Z1957⟩,⟨(R (R Z2821 u117 117) u120 120),Z6776,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4220 u107 107),Z7281,(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2147,(R Z5670 u100 100),Z2147,Z2147⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6857,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z493,(R Z4471 u100 100),(R (R Z7451 u28 28) u80 80),Z493⟩,⟨Z1559,(R Z5278 u107 107),Z1559,Z1559⟩,⟨(R u62 Z2356 62),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3458,(R Z6942 u80 80),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4722 u56 56) u120 120),(R Z7592 u28 28),(R u7 Z723 7)⟩,⟨(R Z1764 u100 100),(R (R Z5384 u90 90) u107 107),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2605,(R Z6555 u28 28),Z2605,Z2605⟩,⟨Z3665,Z7065,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4064 u91 91),(R Z7201 u80 80),(R u12 Z158 12)⟩,⟨Z1032,(R Z5068 u84 84),Z7844,Z1032⟩,⟨(R u7 Z1990 7),(R Z5543 u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2945 57),(R Z6796 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4271 u90 90),(R Z7303 u80 80),(R u7 Z339 7)⟩,⟨(R Z1207 u56 56),(R (R (R Z5190 u56 56) u84 84) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2187 u110 110),(R (R (R Z5699 u56 56) u100 100) u120 120),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u127 (R Z3258 u125 125) 127),Z6875,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨(R u12 Z553 12),(R (R (R Z4503 u56 56) u100 100) u120 120),(R Z7478 u80 80),(R u12 Z553 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5301,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2435 127),(R (R (R Z5820 u56 56) u109 109) u120 120),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3519,Z6985,Z3519,Z3519⟩⟩,⟨⟨(R u1 Z814 1),Z4927,Z7641,(R u1 Z814 1)⟩,⟨Z1821,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1821,Z1821⟩,⟨Z2646,Z6723,Z2646,Z2646⟩,⟨Z3722,Z7088,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3783,(R Z7131 u28 28),(R u65 Z25 65)⟩,⟨Z877,(R Z4959 u91 91),Z7723,Z877⟩,⟨Z1871,(R Z5454 u91 91),Z1871,Z1871⟩,⟨Z2675,Z6744,Z2675,Z2675⟩⟩,⟨⟨Z262,(R (R Z4143 u84 84) u100 100),Z7240,Z262⟩,⟨(R Z1097 u30 30),(R (R Z5096 u84 84) u91 91),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2045,(R Z5618 u107 107),Z2045,Z2045⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6822,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4334 u91 91) u107 107),Z7390,(R u1 Z404 1)⟩,⟨Z1355,(R (R (R Z5219 u56 56) u91 91) u120 120),Z1355,Z1355⟩,⟨(R u12 Z2251 12),(R (R Z5735 u56 56) u120 120),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3351,Z6899,Z3351,Z3351⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z4591 u107 107) u109 109),Z7520,(R Z647 u109 109)⟩,⟨(R u65 Z1698 65),(R Z5338 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2504 u80 80) u110 110),Z5957,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3574,Z7029,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3840,Z7156,(R u1 Z41 1)⟩,⟨Z924,Z5002,(R Z7755 u28 28),Z924⟩,⟨Z1931,(R (R Z5476 u91 91) u107 107),Z1931,Z1931⟩,⟨Z2741,Z6760,Z2741,Z2741⟩⟩,⟨⟨Z295,(R Z4194 u91 91),Z7267,Z295⟩,⟨(R Z1127 u94 94),(R (R (R Z5134 u84 84) u100 100) u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2091 57),(R (R Z5654 u100 100) u107 107),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6842 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u12 Z453 12),Z4383,(R Z7437 u80 80),(R u12 Z453 12)⟩,⟨(R Z1470 u30 30),(R Z5260 u109 109),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z5765 u56 56) u109 109) u120 120),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3425,Z6926,Z3425,Z3425⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R (R Z4662 u56 56) u120 120),Z7559,(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1735,(R (R (R Z5370 u56 56) u90 90) u120 120),Z1735,Z1735⟩,⟨Z2581,Z6107,Z2581,Z2581⟩,⟨Z3619,Z7051,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z88,Z3877,(R Z7189 u80 80),Z88⟩,⟨Z977,Z5036,Z7809,Z977⟩,⟨Z1966,(R (R (R Z5496 u56 56) u91 91) u120 120),Z1966,Z1966⟩,⟨(R u127 Z2868 127),(R Z6782 u80 80),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z327 71),Z4227,Z7287,(R u71 Z327 71)⟩,⟨(R u71 Z1165 71),(R (R Z5165 u84 84) u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2157,(R (R (R (R Z5677 u56 56) u100 100) u107 107) u120 120),Z2157,Z2157⟩,⟨(R u62 Z3182 62),Z6861,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u12 Z500 12),(R (R Z4480 u100 100) u107 107),(R Z7463 u80 80),(R u12 Z500 12)⟩,⟨(R Z1579 u63 63),(R Z5283 u107 107),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u62 Z2364 62),(R Z5797 u107 107),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3472,Z6953,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4905 u84 84) u90 90),Z7599,(R u71 Z746 71)⟩,⟨Z1773,(R (R Z5390 u90 90) u109 109),Z1773,Z1773⟩,⟨Z2611,Z6614,Z2611,Z2611⟩,⟨Z3690,(R Z7070 u80 80),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4079,Z7207,(R (R Z189 u76 76) u100 100)⟩,⟨Z1046,(R (R (R Z5073 u84 84) u90 90) u91 91),Z1046,Z1046⟩,⟨(R u7 Z1996 7),(R (R Z5562 u109 109) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2949 121),Z6801,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4278 u90 90) u107 107),Z7326,(R u7 Z343 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5197 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2198,(R Z5709 u109 109),Z2198,Z2198⟩,⟨(R u127 (R Z3263 u125 125) 127),Z6881,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u12 Z561 12),(R Z4507 u100 100),(R Z7484 u80 80),(R u12 Z561 12)⟩,⟨Z1650,(R (R (R Z5315 u90 90) u91 91) u100 100),Z1650,Z1650⟩,⟨Z2459,(R (R (R (R Z5832 u56 56) u109 109) u117 117) u120 120),Z2459,Z2459⟩,⟨Z3527,(R Z6994 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4934 u56 56) u120 120),(R Z7650 u28 28),(R u1 Z825 1)⟩,⟨Z1825,(R (R Z5419 u91 91) u100 100),Z1825,Z1825⟩,⟨Z2652,Z6727,Z2652,Z2652⟩,⟨Z3738,Z7093,Z3738,Z3738⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33073 ok33073)
