import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s38682 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3482023) (lf 8191237165519779430438) (lf 90117)) (node (lf 1335331) (lf 981894675969933336) (lf 1335331) (lf 1335331)) (node (lf 56629748359235) (lf 8412634134196832010298) (lf 56629748359235) (lf 56629748359235)) (node (lf 61029808365639) (lf 1103503967784779846) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 112710479126669) (lf 85771235803164) (lf 7305793463174249873470) (lf 112710479126669)) (node (lf 103365905563812) (lf 8412553052910864777244) (lf 103365905563812) (lf 103365905563812)) (node (lf 114912724082829) (lf 1035933475868033088) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007219) (lf 7969669061156398088212) (lf 2007219) (lf 2007219))) (node (node (lf 46731190542357) (lf 105562445086784) (lf 46731190542357) (lf 46731190542357)) (node (lf 100617327796375) (lf 102260353220660) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232641372183) (lf 1026940568519524436) (lf 52232641372183) (lf 52232641372183)) (node (lf 3449251) (lf 6125057705276382412822) (lf 3449251) (lf 3449251))) (node (node (lf 2214830107) (lf 1035953265466703883) (lf 2214830107) (lf 2214830107)) (node (lf 864796144299327646) (lf 9150422830154240180278) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 52232909938767) (lf 1103473178237517846) (lf 52232909938767) (lf 52232909938767)) (node (lf 3359035) (lf 8191102054232423186464) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1204359) (lf 3383707) (lf 999900284157935664) (lf 1204359)) (node (lf 3557072931) (lf 126450682986520) (lf 3557072931) (lf 3557072931)) (node (lf 44535120453701) (lf 9150566947541339553850) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805726941351) (lf 6493920523659648335884) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1302673) (lf 105562176487476) (lf 1044957172494745668) (lf 1302673)) (node (lf 11879702699) (lf 8043681221830785957916) (lf 11879702699) (lf 11879702699)) (node (lf 6375989319) (lf 981894675970048072) (lf 6375989319) (lf 6375989319)) (node (lf 8523800663) (lf 7969732111551181389844) (lf 8523800663) (lf 8523800663))) (node (node (lf 47830836387863) (lf 1008916276754251848) (lf 47830836387863) (lf 47830836387863)) (node (lf 16644571321) (lf 105561572507700) (lf 16644571321) (lf 16644571321)) (node (lf 53332287332377) (lf 119855223881814) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162383) (lf 7305703369191469744150) (lf 3162383) (lf 3162383))) (node (node (lf 720662262378037388) (lf 1035913683047514136) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 141300197744817) (lf 8486403093894271664182) (lf 141300197744817) (lf 141300197744817)) (node (lf 6510338129) (lf 1103478676735262756) (lf 6510338129) (lf 6510338129)) (node (lf 3227973) (lf 8191327234213792120864) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483134469) (lf 102263909990424) (lf 8781623053369664536624) (lf 2483134469)) (node (lf 127005875298467) (lf 125352782102552) (lf 127005875298467) (lf 127005875298467)) (node (lf 119311039013061) (lf 900825487046672448) (lf 119311039013061) (lf 119311039013061)) (node (lf 136355080077512) (lf 6272586616372495335436) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 3288473613) (lf 9060728884) (lf 3288473613) (lf 3288473613)) (node (lf 401425) (lf 1035913683047972892) (lf 401425) (lf 401425)) (node (lf 6510223433) (lf 9150620998433449492552) (lf 6510223433) (lf 6510223433)) (node (lf 141303956299961) (lf 855785094202769428) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 48929945346069) (lf 9328836692) (lf 48929945346069) (lf 48929945346069)) (node (lf 846779546229620890) (lf 5772050484) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 16644776136) (lf 1026940570264436826) (lf 16644776136) (lf 16644776136)) (node (lf 3490073) (lf 1044942875756363798) (lf 3490073) (lf 3490073))) (node (node (lf 10805829787) (lf 837769590141796376) (lf 10805829787) (lf 10805829787)) (node (lf 5033730115) (lf 100064014549046) (lf 5033730115) (lf 5033730115)) (node (lf 141302345441441) (lf 1103496269055787046) (lf 141302345441441) (lf 141302345441441)) (node (lf 3342673) (lf 972878685588357156) (lf 3342673) (lf 3342673)))) (node (node (node (lf 598041) (lf 85770967089180) (lf 936857586492899398) (lf 598041)) (node (lf 12550791339) (lf 85770363109404) (lf 12550791339) (lf 12550791339)) (node (lf 13893214411) (lf 1026926274868330560) (lf 13893214411) (lf 13893214411)) (node (lf 13503584176538181550126) (lf 127555697999884) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1812111379) (lf 918836583665713163) (lf 1812111379) (lf 1812111379)) (node (lf 1387137825643986964) (lf 9150620974244193681436) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1728595) (lf 8412724216084984234060) (lf 1728595) (lf 1728595)) (node (lf 17181868220) (lf 7969885233938512265236) (lf 17181868220) (lf 17181868220))) (node (node (lf 102815008792731) (lf 126452897726550) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638576148527) (lf 1026943867054456884) (lf 34638576148527) (lf 34638576148527)) (node (lf 999919527894007962) (lf 1103500665357533196) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3457321) (lf 891813891624452122) (lf 3457321) (lf 3457321))) (node (node (lf 87045020344130017658339344) (lf 1026922976333217816) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 55531042086981) (lf 8043645209526441345082) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859779) (lf 134703329247300) (lf 1859779) (lf 1859779)) (node (lf 3391845) (lf 7305703377987562766374) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 286731) (lf 3252619) (lf 7969930279830390702118) (lf 286731)) (node (lf 3422871587) (lf 1117002666804314136) (lf 3422871587) (lf 3422871587)) (node (lf 12027736546106405347394) (lf 102260353433658) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 128108608643271) (lf 1103512764549021776) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 13758472325) (lf 1008892084880637963) (lf 1044943977952362558) (lf 13758472325)) (node (lf 103365905514636) (lf 7527136358968959959068) (lf 103365905514636) (lf 103365905514636)) (node (lf 936861435992506508) (lf 8265060189303468556360) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1859795) (lf 1044919785877618708) (lf 1859795) (lf 1859795))) (node (node (lf 83417800140907063963435012) (lf 1008911878707740736) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7010591510958326464662) (lf 1035930175722176564) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348821) (lf 1026943867054456916) (lf 53332287348821) (lf 53332287348821)) (node (lf 3383707) (lf 7969732112650693017622) (lf 3383707) (lf 3383707))) (node (node (lf 2214830101) (lf 136348502573176) (lf 2214830101) (lf 2214830101)) (node (lf 1581121) (lf 864791189650931766) (lf 1581121) (lf 1581121)) (node (lf 105785658228184424664186958) (lf 1103490770423824406) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3162431) (lf 7305703374689027883040) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1335435) (lf 3539327) (lf 1044939578966261808) (lf 1335435)) (node (lf 15369281699) (lf 123151745466392) (lf 15369281699) (lf 15369281699)) (node (lf 5436416071) (lf 9150611983537613340730) (lf 5436416071) (lf 5436416071)) (node (lf 9076870068535266394278) (lf 7305577262904345001996) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1433739) (lf 112155286732811) (lf 1044949476047454278) (lf 1433739)) (node (lf 11745452199) (lf 9150485866255372320796) (lf 11745452199) (lf 11745452199)) (node (lf 14027448519) (lf 1117002666804428872) (lf 14027448519) (lf 14027448519)) (node (lf 7986667575) (lf 828753600833699860) (lf 7986667575) (lf 7986667575))) (node (node (lf 10256632915856673923090) (lf 1117002667811340360) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 1414164371814629402) (lf 981894675969933364) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 66526963769417) (lf 123153758814294) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293455) (lf 1044931880639922198) (lf 3293455) (lf 3293455))) (node (node (lf 846764701413179532) (lf 102258474123288) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115557105825) (lf 8043699250522946633782) (lf 106115557105825) (lf 106115557105825)) (node (lf 6510288977) (lf 1103490771363348516) (lf 6510288977) (lf 6510288977)) (node (lf 3227975) (lf 7305658340891777351716) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074117765) (lf 109960491499544) (lf 936853188446388286) (lf 11074117765)) (node (lf 1035927981061849222) (lf 819740897712701468) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 972891882211819716) (lf 8265060184905422045248) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 15973761226) (lf 7969687071156861091852) (lf 15973761226) (lf 15973761226))) (node (node (lf 663569) (lf 864791188308672523) (lf 663569) (lf 663569)) (node (lf 1466419) (lf 1116978477548617756) (lf 1466419) (lf 1466419)) (node (lf 123709085573325) (lf 1008918473160163404) (lf 123709085573325) (lf 123709085573325)) (node (lf 141303956185305) (lf 936849887495585812) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 2214797333) (lf 123151745449995) (lf 2214797333) (lf 2214797333)) (node (lf 12685107357) (lf 126450682986548) (lf 12685107357) (lf 12685107357)) (node (lf 6376087579) (lf 1026943868799320160) (lf 6376087579) (lf 6376087579)) (node (lf 3277083) (lf 8191291199919214952470) (lf 3277083) (lf 3277083))) (node (node (lf 10671579287) (lf 100061195714584) (lf 10671579287) (lf 10671579287)) (node (lf 13624713411) (lf 8412724203990356328502) (lf 13624713411) (lf 13624713411)) (node (lf 1153045214564909216) (lf 1103512761730449446) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3490135) (lf 7305793448880598712356) (lf 3490135) (lf 3490135)))) (node (node (node (lf 221195) (lf 819740903416971292) (lf 1071965575314260038) (lf 221195)) (node (lf 1532075) (lf 819740899725983772) (lf 1532075) (lf 1532075)) (node (lf 14698537163) (lf 8265123235300205346880) (lf 14698537163) (lf 14698537163)) (node (lf 7449747505) (lf 1044946173620207628) (lf 7449747505) (lf 7449747505))) (node (node (lf 10134659219) (lf 102263910203450) (lf 10134659219) (lf 10134659219)) (node (lf 11437260579116744491030) (lf 864791188308672564) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 5839151123) (lf 8486529206778466173004) (lf 5839151123) (lf 5839151123)) (node (lf 1720444884563509310) (lf 1044946174157078548) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 120409073885339) (lf 8456421387) (lf 120409073885339) (lf 120409073885339)) (node (lf 96111964126363120197550110) (lf 125352782102580) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 745501) (lf 1103472078591655956) (lf 745501) (lf 745501)) (node (lf 3260715) (lf 7674737332057157451802) (lf 3260715) (lf 3260715))) (node (node (lf 106113677910173) (lf 900825483422728216) (lf 106113677910173) (lf 106113677910173)) (node (lf 125907571876035) (lf 9150449853951027707962) (lf 125907571876035) (lf 125907571876035)) (node (lf 195719848542244) (lf 134705074077790) (lf 195719848542244) (lf 195719848542244)) (node (lf 3359079) (lf 855785095410728998) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 548899) (lf 3449251) (lf 972878685991010346) (lf 548899)) (node (lf 12013838499) (lf 1026932871938015256) (lf 12013838499) (lf 12013838499)) (node (lf 127007083520195) (lf 1035930175722389562) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407277777063) (lf 134705745477726) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 385041) (lf 1116978477548142603) (lf 1071984267414585406) (lf 385041)) (node (lf 4228259887) (lf 8265006121918684200988) (lf 4228259887) (lf 4228259887)) (node (lf 1695823) (lf 918844283602698312) (lf 1695823) (lf 1695823)) (node (lf 2040053) (lf 7010483405318030360596) (lf 2040053) (lf 2040053))) (node (node (lf 85771907383428) (lf 1116998269764829248) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076653869361651826838) (lf 918839882200645684) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348809) (lf 1035953265466703956) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260681) (lf 7231871356900223533078) (lf 3260681) (lf 3260681))) (node (node (lf 88521223397517) (lf 837755296490422296) (lf 88521223397517) (lf 88521223397517)) (node (lf 175926222913568) (lf 8486367065097252634678) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025195679) (lf 1103472079396962336) (lf 123710025195679) (lf 123710025195679)) (node (lf 3350935) (lf 882806692772347936) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597603) (lf 126452897726475) (lf 8191237171017337569328) (lf 1597603)) (node (lf 3691307043) (lf 8456421400) (lf 3691307043) (lf 3691307043)) (node (lf 5973286981) (lf 1116994970625966138) (lf 5973286981) (lf 5973286981)) (node (lf 9076870067985174806694) (lf 8191020978444014092300) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695879) (lf 9060401204) (lf 1071984267951456326) (lf 1695879)) (node (lf 16040452263) (lf 8265060165114212745244) (lf 16040452263) (lf 16040452263)) (node (lf 14966972619) (lf 9150566955237920948296) (lf 14966972619) (lf 14966972619)) (node (lf 136356019617974) (lf 8191102047635353419796) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 100615985488019) (lf 112155823800331) (lf 100615985488019) (lf 100615985488019)) (node (lf 105016045559963) (lf 1117002666804314164) (lf 105016045559963) (lf 105016045559963)) (node (lf 103971162662587912732344344) (lf 1117019159478976598) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3227925) (lf 891813891356016662) (lf 3227925) (lf 3227925))) (node (node (lf 4228128799) (lf 5637570584) (lf 4228128799) (lf 4228128799)) (node (lf 141300197630113) (lf 100061330178102) (lf 141300197630113) (lf 141300197630113)) (node (lf 123710025179345) (lf 1103512761596231716) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162443) (lf 7231916400593078714404) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221798021) (lf 9328820248) (lf 1071961177267748926) (lf 13221798021)) (node (lf 319525) (lf 918820090991247388) (lf 319525) (lf 319525)) (node (lf 1044953874766045380) (lf 918839885556187200) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 130857051963562) (lf 828753600296828940) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 10805715085) (lf 100064618528822) (lf 10805715085) (lf 10805715085)) (node (lf 12550856883) (lf 9150566931048665137180) (lf 12550856883) (lf 12550856883)) (node (lf 123709085556881) (lf 112158642438220) (lf 123709085556881) (lf 123709085556881)) (node (lf 9445854497302812360920) (lf 1071957876316946452) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10330573015638421454868) (lf 126450682986507) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1564735) (lf 126450683002932) (lf 1564735) (lf 1564735)) (node (lf 122610245066955) (lf 9150621013826612281444) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244321) (lf 8781623039076013375510) (lf 3244321) (lf 3244321))) (node (node (lf 14966579351) (lf 1035927976698888216) (lf 14966579351) (lf 14966579351)) (node (lf 14161600707) (lf 1026920779055136822) (lf 14161600707) (lf 14161600707)) (node (lf 6913040483) (lf 1103489672657010736) (lf 6913040483) (lf 6913040483)) (node (lf 3162463) (lf 1044943976207532068) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1269899) (lf 900805696441352220) (lf 127557308973136) (lf 1269899)) (node (lf 11879669901) (lf 819740902544556060) (lf 11879669901) (lf 11879669901)) (node (lf 44535388921925) (lf 981890280339488832) (lf 44535388921925) (lf 44535388921925)) (node (lf 24696717360) (lf 6051207677487115059220) (lf 24696717360) (lf 24696717360))) (node (node (lf 10403111059) (lf 1026922976333217803) (lf 10403111059) (lf 10403111059)) (node (lf 101717107957927) (lf 100061329932340) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973385237) (lf 1117004866230616140) (lf 5973385237) (lf 5973385237)) (node (lf 17248821441) (lf 1044953870738587668) (lf 17248821441) (lf 17248821441))) (node (node (lf 6862900449933387776138) (lf 1117012563684425818) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691405487) (lf 7084387493895012302902) (lf 106115691405487) (lf 106115691405487)) (node (lf 696397) (lf 1103486372243030036) (lf 696397) (lf 696397)) (node (lf 3424565) (lf 7969732118148251156512) (lf 3424565) (lf 3424565))) (node (node (lf 123705863938193) (lf 1008911876090232856) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907571875973) (lf 8043681238323460374586) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108474425541) (lf 134705745215550) (lf 128108474425541) (lf 128108474425541)) (node (lf 3162479) (lf 936849888703545382) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 891813893100847152) (lf 1204357)) (node (lf 15235080355) (lf 5772050456) (lf 15235080355) (lf 15235080355)) (node (lf 1035937878814244998) (lf 1035930175722405946) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407143526599) (lf 5903624713299868942348) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 647215) (lf 100064618266676) (lf 1044946177378304068) (lf 647215)) (node (lf 7449468971) (lf 864776898818342940) (lf 7449468971) (lf 7449468971)) (node (lf 7449747535) (lf 1026930672914825288) (lf 7449747535) (lf 7449747535)) (node (lf 8121147495) (lf 6493992585651732906004) (lf 8121147495) (lf 8121147495))) (node (node (lf 10470203524) (lf 109960223162440) (lf 10470203524) (lf 10470203524)) (node (lf 136352328261814) (lf 1008911876090232884) (lf 136352328261814) (lf 136352328261814)) (node (lf 48934106505241) (lf 126452293746772) (lf 48934106505241) (lf 48934106505241)) (node (lf 3244301) (lf 1044926383081701398) (lf 3244301) (lf 3244301))) (node (node (lf 88521223348365) (lf 85767544340504) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691389105) (lf 900819986669961270) (lf 106115691389105) (lf 106115691389105)) (node (lf 1008928926708908190) (lf 1103490771094913056) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3473729) (lf 999900283084193824) (lf 3473729) (lf 3473729)))) (node (node (node (lf 172037) (lf 3489857547) (lf 8781541988576371720240) (lf 172037)) (node (lf 6912663591) (lf 1026943867054456856) (lf 6912663591) (lf 6912663591)) (node (lf 128106595147973) (lf 8265042170506912530496) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835899593) (lf 6493929530858903093260) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7600842271574581133446) (lf 125351036878859) (lf 1044957173300052048) (lf 7600842271574581133446)) (node (lf 4362477615) (lf 918820094346887196) (lf 4362477615) (lf 4362477615)) (node (lf 16040845519) (lf 9150593976835685220424) (lf 16040845519) (lf 16040845519)) (node (lf 206716307161176) (lf 7305703368091958116372) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 100066162565254) (lf 1035940071326973963) (lf 100066162565254) (lf 100066162565254)) (node (lf 102816351084699) (lf 1008918473160097844) (lf 102816351084699) (lf 102816351084699)) (node (lf 136904298930377) (lf 8486511200076538052698) (lf 136904298930377) (lf 136904298930377)) (node (lf 3227927) (lf 127555698081814) (lf 3227927) (lf 3227927))) (node (node (lf 6375596059) (lf 125351036878872) (lf 6375596059) (lf 6375596059)) (node (lf 9445602264933327044768) (lf 1035927976699134006) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 123710025113761) (lf 1103486373450989606) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178833) (lf 855785095276511268) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1630343) (lf 125353386082328) (lf 972885284000301124) (lf 1630343)) (node (lf 1400875) (lf 1008892084880834588) (lf 1400875) (lf 1400875)) (node (lf 12175202411205714526218) (lf 1026926274868314176) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 7449927727) (lf 855785093665898508) (lf 7449927727) (lf 7449927727))) (node (node (lf 14027071633) (lf 1035927976698888203) (lf 14027071633) (lf 14027071633)) (node (lf 12550824083) (lf 9150593952646429409308) (lf 12550824083) (lf 12550824083)) (node (lf 941365585509941392) (lf 8265123241897275113548) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 9445854496202495295672) (lf 7674728321559367811092) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 85232590831888008332066826) (lf 8456405003) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956091) (lf 1026940568519524404) (lf 69823350956091) (lf 69823350956091)) (node (lf 122060489244874) (lf 1103463281961631756) (lf 122060489244874) (lf 122060489244874)) (node (lf 3211559) (lf 7305631313796454940698) (lf 3211559) (lf 3211559))) (node (node (lf 53328528777241) (lf 918836583665713176) (lf 53328528777241) (lf 53328528777241)) (node (lf 1613893) (lf 7379562422871689527354) (lf 1613893) (lf 1613893)) (node (lf 15369789603) (lf 1103500667773452336) (lf 15369789603) (lf 15369789603)) (node (lf 3318163) (lf 1044953871812329508) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9887580933094851559428) (lf 85767544340491) (lf 1071975470918910040) (lf 9887580933094851559428)) (node (lf 12685025445) (lf 837755298235498524) (lf 12685025445) (lf 12685025445)) (node (lf 44535388872717) (lf 8486529200181396406336) (lf 44535388872717) (lf 44535388872717)) (node (lf 1666396739890462770) (lf 828744804740546580) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14161240211) (lf 102263037575179) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669479) (lf 864793387331960884) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232775721031) (lf 126450683002964) (lf 52232775721031) (lf 52232775721031)) (node (lf 3219847) (lf 828750302432985110) (lf 3219847) (lf 3219847))) (node (node (lf 8043618172539877081226) (lf 1035951068658057312) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911309487) (lf 837769592020877366) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332690034775) (lf 1103503964429336596) (lf 53332690034775) (lf 53332690034775)) (node (lf 3359031) (lf 7231871362397781671968) (lf 3359031) (lf 3359031))) (node (node (lf 1008911880453079196) (lf 105561572507672) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8412634141899923931268) (lf 900822188511789114) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1099005867797004452) (lf 134705745264708) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3375473) (lf 1071957877524906022) (lf 3375473) (lf 3375473)))))) (node (node (node (node (node (lf 155653) (lf 3539313) (lf 7674737338654227218470) (lf 155653)) (node (lf 2617548835) (lf 1008916274136809496) (lf 2617548835) (lf 2617548835)) (node (lf 56630687899719) (lf 8486421110491804434490) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029808136231) (lf 134705745281094) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 13758505101) (lf 981870486713761803) (lf 8191237178713918963774) (lf 13758505101)) (node (lf 96768433094796) (lf 9150422815860589019164) (lf 96768433094796) (lf 96768433094796)) (node (lf 112713566560397) (lf 1116998269160849472) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023651) (lf 8191029990041315360788) (lf 2023651) (lf 2023651))) (node (node (lf 46732801155093) (lf 105562176667712) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015642742935) (lf 981886979388424244) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215151174) (lf 1035947767908483156) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3482023) (lf 6493992586751244533782) (lf 3482023) (lf 3482023))) (node (node (lf 15944730714125) (lf 125352782102539) (lf 15944730714125) (lf 15944730714125)) (node (lf 864796144299262110) (lf 837769594705231926) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 69825364451415) (lf 1103478675795738646) (lf 69825364451415) (lf 69825364451415)) (node (lf 3391803) (lf 1044926383752790048) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335431) (lf 3408255) (lf 127555698294832) (lf 1335431)) (node (lf 55528894275619) (lf 136347495596056) (lf 55528894275619) (lf 55528894275619)) (node (lf 48933166964805) (lf 8412724206189379584058) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407143297191) (lf 828743704692031500) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433745) (lf 105557411659787) (lf 1071984267817238596) (lf 1433745)) (node (lf 11879702695) (lf 8265042150715703230492) (lf 11879702695) (lf 11879702695)) (node (lf 7449731143) (lf 1008916274136924232) (lf 7449731143) (lf 7449731143)) (node (lf 8523800631) (lf 8191093040436098662420) (lf 8523800631) (lf 8523800631))) (node (node (lf 47832447000599) (lf 1026930675532202056) (lf 47832447000599) (lf 47832447000599)) (node (lf 1531963) (lf 918844280247222324) (lf 1531963) (lf 1531963)) (node (lf 66526426865737) (lf 1026943867054456918) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211535) (lf 7674638250666331865110) (lf 3211535) (lf 3211535))) (node (node (lf 846764701413228692) (lf 1116978477548142616) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 141300197744801) (lf 9150485880549023481910) (lf 141300197744801) (lf 141300197744801)) (node (lf 53332690018385) (lf 134702523777060) (lf 53332690018385) (lf 53332690018385)) (node (lf 3342661) (lf 1044957170078826528) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630618117) (lf 105562176487448) (lf 1071984266475061296) (lf 4630618117)) (node (lf 127005875364007) (lf 1117019159478976536) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107132035269) (lf 918839882737614912) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040878251) (lf 828747003226963980) (lf 16040878251) (lf 16040878251))) (node (node (lf 5435957261) (lf 8456142859) (lf 5435957261) (lf 5435957261)) (node (lf 12953460911) (lf 1116978477548601372) (lf 12953460911) (lf 12953460911)) (node (lf 5436416017) (lf 1117002667207360584) (lf 5436416017) (lf 5436416017)) (node (lf 136905775456473) (lf 882806691967041556) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 2214797335) (lf 119855827861588) (lf 2214797335) (lf 2214797335)) (node (lf 855786745484361882) (lf 119852807913524) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 136354476007624) (lf 9150621008329054142554) (lf 136354476007624) (lf 136354476007624)) (node (lf 3162395) (lf 7674737329858134196246) (lf 3162395) (lf 3162395))) (node (node (lf 10805829783) (lf 864791188308672536) (lf 10805829783) (lf 10805829783)) (node (lf 5033746499) (lf 8265123229802647207990) (lf 5033746499) (lf 5033746499)) (node (lf 141302345375905) (lf 1103500667102363686) (lf 141302345375905) (lf 141302345375905)) (node (lf 3391829) (lf 127555698196516) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1188989885655154692) (lf 85765396856843) (lf 972886383511928902) (lf 1188989885655154692)) (node (lf 1433771) (lf 6863008536317934354460) (lf 1433771) (lf 1433771)) (node (lf 120410282221763) (lf 1035933474257289280) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040911055) (lf 7453340366678639755276) (lf 16040911055) (lf 16040911055))) (node (node (lf 3422724115) (lf 918836587893719098) (lf 3422724115) (lf 3422724115)) (node (lf 169328347742228) (lf 1035913684658733084) (lf 169328347742228) (lf 169328347742228)) (node (lf 5839167571) (lf 8486511192379956658252) (lf 5839167571) (lf 5839167571)) (node (lf 69826438225983) (lf 8191246162823429537812) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 120407194837147) (lf 126450683002891) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638576148511) (lf 1117015860944044084) (lf 34638576148511) (lf 34638576148511)) (node (lf 794715) (lf 1103512759985618956) (lf 794715) (lf 794715)) (node (lf 3162411) (lf 972878684917268506) (lf 3162411) (lf 3162411))) (node (node (lf 87046200935750735069642768) (lf 1035930175722176536) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 97926090784102505085681668) (lf 8265006138411358617658) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859747) (lf 134703463465030) (lf 1859747) (lf 1859747)) (node (lf 3424613) (lf 7969786164642314584102) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548875) (lf 3375481) (lf 1044949473899970598) (lf 548875)) (node (lf 6644097059) (lf 109959619084312) (lf 6644097059) (lf 6644097059)) (node (lf 12027736550504854519879) (lf 981886979388637242) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 128108608643239) (lf 1103503968992739416) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 13758603405) (lf 1026906483658555403) (lf 1044949475510583358) (lf 13758603405)) (node (lf 1433647) (lf 864776895999770652) (lf 1433647) (lf 1433647)) (node (lf 114362968260748) (lf 8412634141893413404744) (lf 114362968260748) (lf 114362968260748)) (node (lf 1859763) (lf 6051252713483388846100) (lf 1859763) (lf 1859763))) (node (node (lf 83418980732527781374738436) (lf 1026926277217255488) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653869361651925158) (lf 1116994970222805044) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106603593) (lf 1035951066443415636) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178761) (lf 1044925283570057238) (lf 3178761) (lf 3178761))) (node (node (lf 2214830093) (lf 136347898544139) (lf 2214830093) (lf 2214830093)) (node (lf 35738356162593) (lf 864791189785149494) (lf 35738356162593) (lf 35738356162593)) (node (lf 105784551419033653416149022) (lf 1103496267982045206) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211583) (lf 7969786161343779700768) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1597579) (lf 9059893259) (lf 7305793455477668479024) (lf 1597579)) (node (lf 15369281669) (lf 125351037157400) (lf 15369281669) (lf 15369281669)) (node (lf 5973286983) (lf 1026922978078392378) (lf 5973286983) (lf 5973286983)) (node (lf 8781695141208057757862) (lf 7453151215494289850380) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1695883) (lf 9060384820) (lf 8191327255104513048646) (lf 1695883)) (node (lf 12819226795) (lf 900805695837372444) (lf 12819226795) (lf 12819226795)) (node (lf 14966989007) (lf 109959619199048) (lf 14966989007) (lf 14966989007)) (node (lf 16712130791) (lf 7305658332095684329492) (lf 16712130791) (lf 16712130791))) (node (node (lf 10256777031044749778962) (lf 1117002668079775816) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 1414164371814563866) (lf 1008916274136809524) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332287234073) (lf 1035953265466703958) (lf 53332287234073) (lf 53332287234073)) (node (lf 3326223) (lf 8781442895090918227990) (lf 3326223) (lf 3326223))) (node (node (lf 1302559) (lf 105557411659800) (lf 1302559) (lf 1302559)) (node (lf 106115288670369) (lf 8265060179407863906358) (lf 106115288670369) (lf 106115288670369)) (node (lf 6510288929) (lf 1103496268921569316) (lf 6510288929) (lf 6510288929)) (node (lf 3260743) (lf 7969741127546529169444) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221601413) (lf 112159246352408) (lf 972881985465417790) (lf 13221601413)) (node (lf 1035927981531652230) (lf 837755296490618908) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1044949476249747652) (lf 8412634137495366893632) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15973761194) (lf 828750301761896460) (lf 15973761194) (lf 15973761194))) (node (node (lf 3288604689) (lf 900819990092513334) (lf 3288604689) (lf 3288604689)) (node (lf 3691421747) (lf 8265123215508996046876) (lf 3691421747) (lf 3691421747)) (node (lf 123709085573321) (lf 1026932871938080844) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303956185273) (lf 972878684514615316) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 48930482233365) (lf 125353386082388) (lf 48930482233365) (lf 48930482233365)) (node (lf 1581245) (lf 136347495596084) (lf 1581245) (lf 1581245)) (node (lf 6107521051) (lf 9150621011627589025888) (lf 6107521051) (lf 6107521051)) (node (lf 3326235) (lf 1044949472826228758) (lf 3326235) (lf 3326235))) (node (node (lf 12819095707) (lf 100061329932312) (lf 12819095707) (lf 12819095707)) (node (lf 14161584323) (lf 9150593966940080570422) (lf 14161584323) (lf 14161584323)) (node (lf 1153045214564843680) (lf 1103478677137915946) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3178841) (lf 7969876235535350530084) (lf 3178841) (lf 3178841)))) (node (node (node (lf 352267) (lf 837755296490422283) (lf 127556906319946) (lf 352267)) (node (lf 12550791339) (lf 8043600157037493141532) (lf 12550791339) (lf 12550791339)) (node (lf 14698504387) (lf 8412697187890150195264) (lf 14698504387) (lf 14698504387)) (node (lf 24696963152) (lf 7969930265536739541004) (lf 24696963152) (lf 24696963152))) (node (node (lf 10403094675) (lf 102263641784378) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578662) (lf 900819985864507444) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14698569923) (lf 9150611993433217990732) (lf 14698569923) (lf 14698569923)) (node (lf 1720444884026638398) (lf 7969930269934786052116) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 120407194820755) (lf 1026940568519524363) (lf 120407194820755) (lf 120407194820755)) (node (lf 96114251527134608588390430) (lf 1117019159478976564) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 794709) (lf 1103473178103300116) (lf 794709) (lf 794709)) (node (lf 3309867) (lf 1044949473094664218) (lf 3309867) (lf 3309867))) (node (node (lf 123705863954589) (lf 918839882200645656) (lf 123705863954589) (lf 123705863954589)) (node (lf 125907840311491) (lf 7527172404258653405242) (lf 125907840311491) (lf 125907840311491)) (node (lf 1603336999258325028) (lf 16443572408) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408231) (lf 882806693175001126) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 9518817198302440800260) (lf 3473785) (lf 127555698245674) (lf 9518817198302440800260)) (node (lf 15235063971) (lf 1035940071326973976) (lf 15235063971) (lf 15235063971)) (node (lf 127007486189767) (lf 1116994970223018042) (lf 127007486189767) (lf 127007486189767)) (node (lf 135805324288199) (lf 134706148212846) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 647185) (lf 1116978478823964700) (lf 7674737355146901635140) (lf 647185)) (node (lf 7449485359) (lf 8412580074508629049372) (lf 7449485359) (lf 7449485359)) (node (lf 5436465227) (lf 109956934828104) (lf 5436465227) (lf 5436465227)) (node (lf 2007269) (lf 7969714097152671875092) (lf 2007269) (lf 2007269))) (node (node (lf 10470203538) (lf 1116998268757737483) (lf 10470203538) (lf 10470203538)) (node (lf 9076653868811560468630) (lf 105558753935412) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769431) (lf 1117018059967332436) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326217) (lf 7674593214670058078230) (lf 3326217) (lf 3326217))) (node (node (lf 86322065875085) (lf 864776894657298456) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691421881) (lf 9150449851752004452406) (lf 106115691421881) (lf 106115691421881)) (node (lf 123160269373646) (lf 1103473178908606496) (lf 123160269373646) (lf 123160269373646)) (node (lf 3375425) (lf 891813892027105312) (lf 3375425) (lf 3375425)))) (node (node (node (lf 7158066364012550996100) (lf 85770966892568) (lf 7674737344151785357360) (lf 7158066364012550996100)) (node (lf 6912532515) (lf 1008926169741606936) (lf 6912532515) (lf 6912532515)) (node (lf 5973352521) (lf 900825484228100160) (lf 5973352521) (lf 5973352521)) (node (lf 136904835916005) (lf 1044916486805815308) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1433759) (lf 5771788299) (lf 1044949476315889738) (lf 1433759)) (node (lf 16040583343) (lf 8412634117704157593628) (lf 16040583343) (lf 16040583343)) (node (lf 16040714443) (lf 981894678385999944) (lf 16040714443) (lf 16040714443)) (node (lf 2039929) (lf 1044926382947483668) (lf 2039929) (lf 2039929))) (node (node (lf 819742003734659206) (lf 981896874993221643) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015911276715) (lf 109959619084340) (lf 105015911276715) (lf 105015911276715)) (node (lf 103972048106303450790821912) (lf 126452293746774) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3326229) (lf 936849887629803542) (lf 3326229) (lf 3326229))) (node (node (lf 6375612447) (lf 5771788312) (lf 6375612447) (lf 6375612447)) (node (lf 7121298999747529801888) (lf 981884780365381686) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 141302345490649) (lf 1103475378334548006) (lf 141302345490649) (lf 141302345490649)) (node (lf 3195211) (lf 7305703376888051138596) (lf 3195211) (lf 3195211)))) (node (node (node (lf 882795696851353733) (lf 9060401176) (lf 891820490707484740) (lf 882795696851353733)) (node (lf 401447) (lf 85767544537116) (lf 401447) (lf 401447)) (node (lf 1663051) (lf 105558888316992) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 828755799320117260) (lf 1957999) (lf 1957999))) (node (node (lf 11879456909) (lf 1008906381149601846) (lf 11879456909) (lf 11879456909)) (node (lf 12282388643) (lf 981870489130188828) (lf 12282388643) (lf 12282388643)) (node (lf 123709085524113) (lf 1008918473160179788) (lf 123709085524113) (lf 123709085524113)) (node (lf 9445854497302812360888) (lf 7969849205141493235732) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1269787) (lf 136348502523988) (lf 1269787) (lf 1269787)) (node (lf 35738356244535) (lf 136347495612468) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245066907) (lf 1035953267077333092) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277089) (lf 1044957169407737878) (lf 3277089) (lf 3277089))) (node (node (lf 14966841503) (lf 100064014286872) (lf 14966841503) (lf 14966841503)) (node (lf 15235342531) (lf 9150620988537844842550) (lf 15235342531) (lf 15235342531)) (node (lf 15504023779) (lf 1103490772168654896) (lf 15504023779) (lf 15504023779)) (node (lf 3211615) (lf 7969930278730879074340) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1400971) (lf 918820094950866972) (lf 1071971072872398928) (lf 1400971)) (node (lf 12684976293) (lf 7084387479601361141788) (lf 12684976293) (lf 12684976293)) (node (lf 44535388921869) (lf 8412724209487914467392) (lf 44535388921869) (lf 44535388921869)) (node (lf 974947) (lf 6124994653782087483412) (lf 974947) (lf 974947))) (node (node (lf 12013723795) (lf 1035930175722176523) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091751) (lf 981884780365135924) (lf 105015777091751) (lf 105015777091751)) (node (lf 48933972254741) (lf 119852807929940) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303889002688) (lf 1044957169273520148) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 8043492070650799079562) (lf 119855828156506) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691405471) (lf 7379535399074901999670) (lf 106115691405471) (lf 106115691405471)) (node (lf 696349) (lf 1103489670777962516) (lf 696349) (lf 696349)) (node (lf 3473717) (lf 1044925284241145888) (lf 3473717) (lf 3473717))) (node (node (lf 123708011454621) (lf 1026926274868150296) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907840311429) (lf 8412616119798322495546) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108474425509) (lf 1103490773510832196) (lf 128108474425509) (lf 128108474425509)) (node (lf 3260783) (lf 972878685722574886) (lf 3260783) (lf 3260783))))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 909828291610361904) (lf 1335429)) (node (lf 12013887651) (lf 119852807913496) (lf 12013887651) (lf 12013887651)) (node (lf 1035941177416278150) (lf 102263037804602) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 131407143526567) (lf 6051198665889813790732) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 9961593105864873607178) (lf 100059182432267) (lf 7969930296323065118788) (lf 9961593105864873607178)) (node (lf 4228243495) (lf 7527172387765978988572) (lf 4228243495) (lf 4228243495)) (node (lf 5302214727) (lf 1035937872303784008) (lf 5302214727) (lf 5302214727)) (node (lf 8121147479) (lf 828752501322055700) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237015) (lf 109960223178824) (lf 1237015) (lf 1237015)) (node (lf 136352328261814) (lf 1026926274868150324) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426882073) (lf 136347898544212) (lf 66526426882073) (lf 66526426882073)) (node (lf 3260685) (lf 828759098526138390) (lf 3260685) (lf 3260685))) (node (node (lf 103914654638229) (lf 85767678558232) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115691389089) (lf 900819986804178998) (lf 106115691389089) (lf 106115691389089)) (node (lf 123160269275294) (lf 1103500666699710496) (lf 123160269275294) (lf 123160269275294)) (node (lf 3522881) (lf 127555698163744) (lf 3522881) (lf 3522881)))) (node (node (node (lf 303109) (lf 9328558104) (lf 7969930285327948841008) (lf 303109)) (node (lf 10847144912193109418018) (lf 1117015860944044056) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 119311039013063) (lf 8412616123096857378880) (lf 119311039013063) (lf 119311039013063)) (node (lf 136355080093924) (lf 828744804203675660) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1187857) (lf 126450682724363) (lf 8781650092559614853200) (lf 1187857)) (node (lf 401455) (lf 981870486714220572) (lf 401455) (lf 401455)) (node (lf 1712209) (lf 8486529204579442917448) (lf 1712209) (lf 1712209)) (node (lf 25233924184) (lf 7674638249566820237332) (lf 25233924184) (lf 25233924184))) (node (node (lf 819742003734659206) (lf 1117004866834595916) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 855787295844221098) (lf 1035940071326974004) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 136354476007624) (lf 9150593986731289870426) (lf 136354476007624) (lf 136354476007624)) (node (lf 3277079) (lf 7305766419586253045782) (lf 3277079) (lf 3277079))) (node (node (lf 4228112407) (lf 126450682724376) (lf 4228112407) (lf 4228112407)) (node (lf 9445602263833815416992) (lf 1116992771199762486) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 141302345490593) (lf 1103489671985922086) (lf 141302345490593) (lf 141302345490593)) (node (lf 3211601) (lf 882806693040783396) (lf 3211601) (lf 3211601)))) (node (node (node (lf 204805) (lf 126452897726488) (lf 999906881764573252) (lf 204805)) (node (lf 10994520702000933650442) (lf 1026906483658752028) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12175256455500821782538) (lf 1035933474257272896) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 8523735119) (lf 882806691430170636) (lf 8523735119) (lf 8523735119))) (node (node (lf 14027202705) (lf 100064618856502) (lf 14027202705) (lf 14027202705)) (node (lf 837769598262853778) (lf 1008892086894460956) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1008921229322190992) (lf 8412697194487219961932) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2105589) (lf 7969876226739257507860) (lf 2105589) (lf 2105589))) (node (node (lf 85232590957989897477251082) (lf 119855827861590) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738356211759) (lf 1035947767908483124) (lf 35738356211759) (lf 35738356211759)) (node (lf 122060489244826) (lf 1103473177566429196) (lf 122060489244826) (lf 122060489244826)) (node (lf 3227943) (lf 828753601236353050) (lf 3227943) (lf 3227943))) (node (node (lf 53328528777233) (lf 102260219002904) (lf 53328528777233) (lf 53328528777233)) (node (lf 46734412161093) (lf 7527136375461634375738) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892579) (lf 1103503966308384816) (lf 1892579) (lf 1892579)) (node (lf 3342687) (lf 1044957170347261988) (lf 3342687) (lf 3342687)))) (node (node (node (lf 81000833945388945089052676) (lf 85771235786780) (lf 127558248497246) (lf 81000833945388945089052676)) (node (lf 11879620749) (lf 837755298369716252) (lf 11879620749) (lf 11879620749)) (node (lf 5436448781) (lf 9150611986836148224064) (lf 5436448781) (lf 5436448781)) (node (lf 2023669) (lf 7231799298206673846292) (lf 2023669) (lf 2023669))) (node (node (lf 7748434236364146507923) (lf 900825487650652224) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669463) (lf 900822184887795764) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232775720983) (lf 136347495612500) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227907) (lf 7969714098252183502870) (lf 3227907) (lf 3227907))) (node (node (lf 1286173) (lf 1035951066443415563) (lf 1286173) (lf 1286173)) (node (lf 105015911309471) (lf 8043618185729653817398) (lf 105015911309471) (lf 105015911309471)) (node (lf 69825498701915) (lf 134705744871444) (lf 69825498701915) (lf 69825498701915)) (node (lf 3408183) (lf 7305658338692754096160) (lf 3408183) (lf 3408183))) (node (node (lf 8265006124671624773776) (lf 918844280247222296) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1026930679425286276) (lf 918836584202731578) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1099004218327990436) (lf 1103512763743715396) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3408241) (lf 7305793449980110340134) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 548869) (lf 3359091) (lf 7969885243834116915238) (lf 548869)) (node (lf 2885984291) (lf 1026930672914726936) (lf 2885984291) (lf 2885984291)) (node (lf 56630687883331) (lf 9150503897146556252218) (lf 56630687883331) (lf 56630687883331)) (node (lf 13208400242012121219110) (lf 1103512763877933126) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 10537246853) (lf 981870490002604060) (lf 1044942878440718398) (lf 10537246853)) (node (lf 103365905563788) (lf 837755301054070812) (lf 103365905563788) (lf 103365905563788)) (node (lf 114912724033677) (lf 918844280784126024) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023635) (lf 1044917586854330388) (lf 2023635) (lf 2023635))) (node (node (lf 46732801187861) (lf 105558888153099) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505322663) (lf 1008908577555300404) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038939215151126) (lf 1117012562409111636) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3514795) (lf 828752501456273430) (lf 3514795) (lf 3514795))) (node (node (lf 1946378261) (lf 1117019159478976523) (lf 1946378261) (lf 1946378261)) (node (lf 864796144030826654) (lf 7379562420672666271798) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 69825364418639) (lf 134702523662358) (lf 69825364418639) (lf 69825364418639)) (node (lf 3440955) (lf 828759099197227040) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597575) (lf 3441023) (lf 1071957878195994672) (lf 1597575)) (node (lf 6778429477) (lf 8456405016) (lf 6778429477) (lf 6778429477)) (node (lf 4899528773) (lf 9150593969139103825978) (lf 4899528773) (lf 4899528773)) (node (lf 135805189808295) (lf 7010429357724455305228) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695889) (lf 105562444922932) (lf 7969930297422576746566) (lf 1695889)) (node (lf 12819243183) (lf 8412616103305648078876) (lf 12819243183) (lf 12819243183)) (node (lf 7449862223) (lf 1026930672914841672) (lf 7449862223) (lf 7449862223)) (node (lf 7986798679) (lf 1044925283435839508) (lf 7986798679) (lf 7986798679))) (node (node (lf 47830836371475) (lf 1035937874518523976) (lf 47830836371475) (lf 47830836371475)) (node (lf 34638576050203) (lf 109956800512052) (lf 34638576050203) (lf 34638576050203)) (node (lf 48933972287513) (lf 1035951066443415638) (lf 48933972287513) (lf 48933972287513)) (node (lf 3244303) (lf 7969786155846221561878) (lf 3244303) (lf 3244303))) (node (node (lf 846764701413228684) (lf 85770362912792) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115557171377) (lf 900819989488533558) (lf 106115557171377) (lf 106115557171377)) (node (lf 53332690018337) (lf 1103486373316771876) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162439) (lf 828753601907441700) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630683653) (lf 105557411430411) (lf 882809992917844030) (lf 4630683653)) (node (lf 819750800901554310) (lf 126452293746712) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 128107668906181) (lf 918839882871832640) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040681643) (lf 7305604284502109274124) (lf 16040681643) (lf 16040681643))) (node (node (lf 270353) (lf 9329164340) (lf 270353) (lf 270353)) (node (lf 12953460881) (lf 85770363371548) (lf 12953460881) (lf 12953460881)) (node (lf 101553310987325458780586000) (lf 112155958083660) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 136905775456441) (lf 891813891221798932) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 48930482233367) (lf 119852807913483) (lf 48930482233367) (lf 48930482233367)) (node (lf 12953559227) (lf 123151745450036) (lf 12953559227) (lf 12953559227)) (node (lf 136354476007624) (lf 1117012562812010586) (lf 136354476007624) (lf 136354476007624)) (node (lf 3195163) (lf 8781541974282720559126) (lf 3195163) (lf 3195163))) (node (node (lf 12819112095) (lf 900819985864507416) (lf 12819112095) (lf 12819112095)) (node (lf 6644359235) (lf 8412697182392592056374) (lf 6644359235) (lf 6644359235)) (node (lf 1153045214564909264) (lf 1103503965637296166) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3490133) (lf 1071957877390688292) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1138699) (lf 85771235524636) (lf 999907981276201030) (lf 1138699)) (node (lf 12550758563) (lf 7084369465202851627036) (lf 12550758563) (lf 12550758563)) (node (lf 13758980291) (lf 1116998268757917760) (lf 13758980291) (lf 13758980291)) (node (lf 16040911023) (lf 7305793435686459179020) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570207763) (lf 102263641767994) (lf 5570207763) (lf 5570207763)) (node (lf 1499191) (lf 1116978477951549468) (lf 1499191) (lf 1499191)) (node (lf 5704933443) (lf 9150593979034708475980) (lf 5704933443) (lf 5704933443)) (node (lf 1720444884563640414) (lf 1044943975133790228) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 102814874558611) (lf 136348502523990) (lf 102814874558611) (lf 102814874558611)) (node (lf 69823216705591) (lf 123153758814260) (lf 69823216705591) (lf 69823216705591)) (node (lf 745557) (lf 1103464382010146836) (lf 745557) (lf 745557)) (node (lf 3195179) (lf 127555698114586) (lf 3195179) (lf 3195179))) (node (node (lf 87046201075363972919820304) (lf 1116994970222805016) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 97926681079912863791333380) (lf 8412580091001303466042) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 134704134553680) (lf 1876069) (lf 1876069)) (node (lf 3457381) (lf 1044931881713664038) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 286739) (lf 3408249) (lf 8191327237512327004198) (lf 286739)) (node (lf 11208532131) (lf 112155823800344) (lf 11208532131) (lf 11208532131)) (node (lf 12027736550504854511682) (lf 1008908577555513402) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 135805726957799) (lf 134705745428568) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 7526974222789667537028) (lf 1035913683047514123) (lf 8191327250706466537534) (lf 7526974222789667537028)) (node (lf 3288719403) (lf 864776896133988380) (lf 3288719403) (lf 3288719403)) (node (lf 112713499443340) (lf 8486421118188385828936) (lf 112713499443340) (lf 112713499443340)) (node (lf 1728691) (lf 6125039689778361270292) (lf 1728691) (lf 1728691))) (node (node (lf 83418980840614172431630340) (lf 1035933476472012864) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076653869361651925142) (lf 102263037575220) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426882133) (lf 1117015860944044116) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211529) (lf 6494001593950499291158) (lf 3211529) (lf 3211529))) (node (node (lf 1946329101) (lf 85765396856856) (lf 1946329101) (lf 1946329101)) (node (lf 175926223028272) (lf 8043645207327418089526) (lf 175926223028272) (lf 175926223028272)) (node (lf 105785658228184424664121374) (lf 1103500666028621846) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277119) (lf 1044931881311010848) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1335443) (lf 100064618266635) (lf 7674728336952530599984) (lf 1335443)) (node (lf 125355399856260) (lf 126450683002904) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933703852101) (lf 9150620990736868098106) (lf 48933703852101) (lf 48933703852101)) (node (lf 9076843046387410583718) (lf 7674512144379207122956) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1302663) (lf 5637570571) (lf 1044953874094030918) (lf 1302663)) (node (lf 16040452267) (lf 918820091528314908) (lf 16040452267) (lf 16040452267)) (node (lf 16040730831) (lf 8412697192288196706376) (lf 16040730831) (lf 16040730831)) (node (lf 16712130743) (lf 7674593213570546450452) (lf 16712130743) (lf 16712130743))) (node (node (lf 10256777044239291973655) (lf 109960223506504) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 1414162721943142426) (lf 1026930672914726964) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66526963769369) (lf 1117018059967332438) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178773) (lf 855785094336987158) (lf 3178773) (lf 3178773))) (node (node (lf 2214846491) (lf 109955995041816) (lf 2214846491) (lf 2214846491)) (node (lf 141300197695665) (lf 8412634131997808754742) (lf 141300197695665) (lf 141300197695665)) (node (lf 6510223393) (lf 1103500666968145956) (lf 6510223393) (lf 6510223393)) (node (lf 3293511) (lf 1044926384021225508) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074183301) (lf 9060384792) (lf 999903583229689918) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 864776894657495068) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1044953874296258756) (lf 8486421113790339317824) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15973564586) (lf 7305631306099873546252) (lf 15973564586) (lf 15973564586))) (node (node (lf 5436088337) (lf 100064618512438) (lf 5436088337) (lf 5436088337)) (node (lf 3959857203) (lf 8412697168098940895260) (lf 3959857203) (lf 3959857203)) (node (lf 123709085556937) (lf 1035940071327039564) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303956054201) (lf 999900282278887444) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 5972893717) (lf 125351037141003) (lf 5972893717) (lf 5972893717)) (node (lf 12953559197) (lf 8456405044) (lf 12953559197) (lf 12953559197)) (node (lf 52232909840411) (lf 1035951068054077536) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178785) (lf 8191327228716233981974) (lf 3178785) (lf 3178785))) (node (node (lf 14966579355) (lf 1008906378532012056) (lf 14966579355) (lf 14966579355)) (node (lf 15235326147) (lf 1008906380545622070) (lf 15235326147) (lf 15235326147)) (node (lf 1153045214162190496) (lf 134702523875376) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3277145) (lf 1044942876695887908) (lf 3277145) (lf 3277145)))) (node (node (node (lf 614411) (lf 837755301926486044) (lf 972891881070067792) (lf 614411)) (node (lf 12550758563) (lf 8264961085922410414108) (lf 12550758563) (lf 12550758563)) (node (lf 8043708269824413548682) (lf 8486484164185122619456) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 24696963120) (lf 5682272796012252938260) (lf 24696963120) (lf 24696963120))) (node (node (lf 12013707411) (lf 981886979388424203) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578646) (lf 918834384642424884) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14698569875) (lf 1026932873683042380) (lf 14698569875) (lf 14698569875)) (node (lf 17249018081) (lf 1044949472692011028) (lf 17249018081) (lf 17249018081))) (node (node (lf 120409073901723) (lf 1035947767908483083) (lf 120409073901723) (lf 120409073901723)) (node (lf 96114251522628260181950494) (lf 126452293746740) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 794701) (lf 1103478675661520916) (lf 794701) (lf 794701)) (node (lf 3375413) (lf 6125057710773940551712) (lf 3375413) (lf 3375413))) (node (node (lf 123708011454623) (lf 105558753935384) (lf 123708011454623) (lf 123708011454623)) (node (lf 125907840344261) (lf 900822185693216826) (lf 125907840344261) (lf 125907840344261)) (node (lf 1603336999258325028) (lf 134706147819630) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3424615) (lf 891813892429758502) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1106053) (lf 3506553) (lf 855785096081817648) (lf 1106053)) (node (lf 11476983971) (lf 1117004865827602456) (lf 11476983971) (lf 11476983971)) (node (lf 927851487757353094) (lf 102263037788218) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 135805324288167) (lf 5534689831825006821388) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 385055) (lf 85770967695388) (lf 7969885260326791331908) (lf 385055)) (node (lf 3154468903) (lf 8486367050803601473564) (lf 3154468903) (lf 3154468903)) (node (lf 5436465223) (lf 981894675970031688) (lf 5436465223) (lf 5436465223)) (node (lf 2023543) (lf 1044923084412551188) (lf 2023543) (lf 2023543))) (node (node (lf 10000416900) (lf 105562176995392) (lf 10000416900) (lf 10000416900)) (node (lf 136902151184567) (lf 105558888153140) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332287348761) (lf 125352782102612) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178765) (lf 7969741119849947774998) (lf 3178765) (lf 3178765))) (node (node (lf 103914386186389) (lf 900805692213133336) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691421873) (lf 864791192469504054) (lf 106115691421873) (lf 106115691421873)) (node (lf 1008928926708908190) (lf 1103478676466827296) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3408193) (lf 936849888300892192) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1089541) (lf 85771235328024) (lf 7969885249331675054128) (lf 1089541)) (node (lf 3691372583) (lf 1117012562409111576) (lf 3691372583) (lf 3691372583)) (node (lf 114912455614661) (lf 900825484362317888) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108608659657) (lf 8781316788803793485836) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1695903) (lf 119852807651339) (lf 8191327260602071187536) (lf 1695903)) (node (lf 8781505959783715651750) (lf 8486421093999130017820) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14966972615) (lf 8412724213885960978504) (lf 14966972615) (lf 14966972615)) (node (lf 206716307161176) (lf 828755799856988180) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 86871553228934) (lf 1008918473160097803) (lf 86871553228934) (lf 86871553228934)) (node (lf 105015911276699) (lf 112155823800372) (lf 105015911276699) (lf 105015911276699)) (node (lf 103972048137830297584074776) (lf 136347898544214) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3162391) (lf 972878684648833046) (lf 3162391) (lf 3162391))) (node (node (lf 2080595991) (lf 119852807651352) (lf 2080595991) (lf 2080595991)) (node (lf 9445602264933595545760) (lf 1008906378532257846) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 123710025179297) (lf 1103478676869480486) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244363) (lf 7969786163542802956324) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1237127) (lf 119855827861528) (lf 909834889216999492) (lf 1237127)) (node (lf 401445) (lf 85767678754844) (lf 401445) (lf 401445)) (node (lf 50033081294923) (lf 981890277923520576) (lf 50033081294923) (lf 50033081294923)) (node (lf 8523735143) (lf 828759097855049740) (lf 8523735143) (lf 8523735143))) (node (node (lf 14026940557) (lf 1026920777309929483) (lf 14026940557) (lf 14026940557)) (node (lf 12282388627) (lf 8412724189696705167388) (lf 12282388627) (lf 12282388627)) (node (lf 1008921229322191048) (lf 1035940071327055948) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 9445854497302812229816) (lf 1044939577087213588) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 50031738724379) (lf 136347495596043) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244527) (lf 8456421428) (lf 35738356244527) (lf 35738356244527)) (node (lf 122610245001371) (lf 1117018060370149476) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326241) (lf 1071984264730230806) (lf 3326241) (lf 3326241))) (node (node (lf 1318945) (lf 864793387331960856) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 1035927978309894198) (lf 14161633475) (lf 14161633475)) (node (lf 1876195) (lf 1103492971191943216) (lf 1876195) (lf 1876195)) (node (lf 3244383) (lf 1044949473765752868) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1663115) (lf 918820090991050763) (lf 999917876880851032) (lf 1663115)) (node (lf 11476967565) (lf 7379535384781250838556) (lf 11476967565) (lf 11476967565)) (node (lf 42336231399437) (lf 9150593972437638709312) (lf 42336231399437) (lf 42336231399437)) (node (lf 974899) (lf 6272568606372032331796) (lf 974899) (lf 974899))) (node (node (lf 14161207443) (lf 1116994970222805003) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091735) (lf 1026920777309929524) (lf 105015777091735) (lf 105015777091735)) (node (lf 5704818709) (lf 123151745466452) (lf 5704818709) (lf 5704818709)) (node (lf 3162371) (lf 6125039690877872898070) (lf 3162371) (lf 3162371))) (node (node (lf 8043618172539944263818) (lf 1026943869403299936) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115691372719) (lf 7527109351664846848054) (lf 106115691372719) (lf 106115691372719)) (node (lf 630813) (lf 1103490770289606676) (lf 630813) (lf 630813)) (node (lf 3506485) (lf 6494001599448057430048) (lf 3506485) (lf 3506485))) (node (node (lf 864779649745649808) (lf 1035933474257109016) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1026932878649893058) (lf 8486403096093294919738) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 128108474179749) (lf 1103496271069052996) (lf 128108474179749) (lf 128108474179749)) (node (lf 3285391) (lf 999900283486847014) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 936849889374634032) (lf 1597573)) (node (lf 8338730055520019054755) (lf 123151745450008) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035941177349128326) (lf 8265123232001670463546) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 127008828350631) (lf 6124985642184786214924) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1187979) (lf 102258474123275) (lf 1044949475913236548) (lf 1187979)) (node (lf 7449468967) (lf 900805693018800156) (lf 7449468967) (lf 7449468967)) (node (lf 6375989323) (lf 1117002666804412488) (lf 6375989323) (lf 6375989323)) (node (lf 8121147447) (lf 7305649324896429572116) (lf 8121147447) (lf 8121147447))) (node (node (lf 47830433718291) (lf 109956934729739) (lf 47830433718291) (lf 47830433718291)) (node (lf 16644513974) (lf 1035933474257109044) (lf 16644513974) (lf 16644513974)) (node (lf 53332287332425) (lf 1026940568519524438) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293453) (lf 7010555464011580047382) (lf 3293453) (lf 3293453))) (node (node (lf 103914654638221) (lf 981870486713761816) (lf 103914654638221) (lf 103914654638221)) (node (lf 141300197744825) (lf 8043681236124437119030) (lf 141300197744825) (lf 141300197744825)) (node (lf 122610177917086) (lf 134705744969760) (lf 122610177917086) (lf 122610177917086)) (node (lf 3547567) (lf 1044942876427452448) (lf 3547567) (lf 3547567)))) (node (node (node (lf 565253) (lf 100064618266648) (lf 8191327243009885143088) (lf 565253)) (node (lf 100617059360931) (lf 123153758814232) (lf 100617059360931) (lf 100617059360931)) (node (lf 128107132035271) (lf 8486403099391829803072) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108541542600) (lf 7305586270103599759372) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 139277) (lf 136348502523956) (lf 1044957173836922968) (lf 139277)) (node (lf 4362477615) (lf 1008892084881096732) (lf 4362477615) (lf 4362477615)) (node (lf 5436448841) (lf 9150611991234194735176) (lf 5436448841) (lf 5436448841)) (node (lf 141303956300009) (lf 7969786154746709934100) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 18143619768341) (lf 1117004865827602443) (lf 18143619768341) (lf 18143619768341)) (node (lf 855787295844221082) (lf 1117004865827602484) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15034163400) (lf 1008926171754922074) (lf 15034163400) (lf 15034163400)) (node (lf 3293463) (lf 7674728322658879438870) (lf 3293463) (lf 3293463))) (node (node (lf 6375596055) (lf 136347495333912) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 100064014532662) (lf 1597507) (lf 1597507)) (node (lf 141302345441489) (lf 1103490771497566246) (lf 141302345441489) (lf 141302345441489)) (node (lf 3244369) (lf 891813892295540772) (lf 3244369) (lf 3244369)))) (node (node (node (lf 204817) (lf 136348502523928) (lf 1071964475802632260) (lf 204817)) (node (lf 1342097980609806346) (lf 1035913683047710748) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 12175256455500754599946) (lf 1116998268757901376) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8523735087) (lf 891813890684928012) (lf 8523735087) (lf 8523735087))) (node (node (lf 1204243) (lf 864793387331960843) (lf 1204243) (lf 1204243)) (node (lf 169328347856932) (lf 9150611967044938924060) (lf 169328347856932) (lf 169328347856932)) (node (lf 1008921229322158224) (lf 9150566957436944203852) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2105533) (lf 8191237155624174780436) (lf 2105533) (lf 2105533))) (node (node (lf 85232590957989897410068490) (lf 123154362794070) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356211743) (lf 1117012562409111604) (lf 35738356211743) (lf 35738356211743)) (node (lf 122060489179290) (lf 1103478675124649996) (lf 122060489179290) (lf 122060489179290)) (node (lf 3260711) (lf 828759098794573850) (lf 3260711) (lf 3260711))) (node (node (lf 53330676293661) (lf 102260353220632) (lf 53330676293661) (lf 53330676293661)) (node (lf 55530505183301) (lf 864793388674187322) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007363) (lf 134705745100848) (lf 15504007363) (lf 15504007363)) (node (lf 3514795) (lf 828755801064947750) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9887797105876965343236) (lf 85770967367708) (lf 1071978769453793374) (lf 9887797105876965343236)) (node (lf 12685025421) (lf 8043618171436002656284) (lf 12685025421) (lf 12685025421)) (node (lf 5167947789) (lf 1026926276613275712) (lf 5167947789) (lf 5167947789)) (node (lf 2007267) (lf 7305586274501646270484) (lf 2007267) (lf 2007267))) (node (node (lf 1220629) (lf 105562176651328) (lf 1220629) (lf 1220629)) (node (lf 105015642841255) (lf 918836583665713204) (lf 105015642841255) (lf 105015642841255)) (node (lf 48934106488855) (lf 8456421460) (lf 48934106488855) (lf 48934106488855)) (node (lf 3318163) (lf 8191075027137100775446) (lf 3318163) (lf 3318163))) (node (node (lf 18143888236565) (lf 1117015861950873696) (lf 18143888236565) (lf 18143888236565)) (node (lf 7084410014100092207262) (lf 8412553067204515938358) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 69825498701911) (lf 1103469879702585366) (lf 69825498701911) (lf 69825498701911)) (node (lf 3424567) (lf 7674593220167616217120) (lf 3424567) (lf 3424567))) (node (node (lf 1008911880453079184) (lf 109956800512024) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1026932878448541828) (lf 8043699252721969889338) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1099005867796758692) (lf 1103496271203270726) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3441009) (lf 7674728331454972461094) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 155659) (lf 3506547) (lf 1044943976341749798) (lf 155659)) (node (lf 2886000675) (lf 1035937872303685656) (lf 2886000675) (lf 2886000675)) (node (lf 12027664488512367419458) (lf 918836587021303866) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 131407277777123) (lf 134705745363024) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 112710479093893) (lf 1008892087498440732) (lf 7674737351848366751806) (lf 112710479093893)) (node (lf 103365502861452) (lf 7379562406379015110684) (lf 103365502861452) (lf 103365502861452)) (node (lf 114362968260804) (lf 918844280918343752) (lf 114362968260804) (lf 114362968260804)) (node (lf 2023603) (lf 828747003763834900) (lf 2023603) (lf 2023603))) (node (node (lf 46732801122309) (lf 105562445103168) (lf 46732801122309) (lf 46732801122309)) (node (lf 135802505322647) (lf 1026922976333217844) (lf 135802505322647) (lf 135802505322647)) (node (lf 1777753) (lf 119855223881812) (lf 1777753) (lf 1777753)) (node (lf 3547567) (lf 7674584207470803320854) (lf 3547567) (lf 3547567))) (node (node (lf 18143888187405) (lf 126452293746699) (lf 18143888187405) (lf 18143888187405)) (node (lf 860289795624386718) (lf 7527136373262611120182) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 69825364418591) (lf 1103489670912180246) (lf 69825364418591) (lf 69825364418591)) (node (lf 3522875) (lf 7231916398394055458848) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1204363) (lf 3473791) (lf 7305766433879904206896) (lf 1204363)) (node (lf 55528894275589) (lf 119852807929880) (lf 55528894275589) (lf 55528894275589)) (node (lf 48933703852103) (lf 8486529196882861523002) (lf 48933703852103) (lf 48933703852103)) (node (lf 9076870068535266394310) (lf 7231790286609372577804) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1302667) (lf 109960223064116) (lf 8191291226307494019142) (lf 1302667)) (node (lf 16040468655) (lf 8486403079600620503068) (lf 16040468655) (lf 16040468655)) (node (lf 14027448523) (lf 1035937872303800392) (lf 14027448523) (lf 14027448523)) (node (lf 7986798647) (lf 6494001592850987663380) (lf 7986798647) (lf 7986798647))) (node (node (lf 47832447049751) (lf 1035937872303685643) (lf 47832447049751) (lf 47832447049751)) (node (lf 1414164371814629418) (lf 109956934729780) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66526426865689) (lf 1117015860944044118) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260687) (lf 8191147084731138834454) (lf 3260687) (lf 3260687))) (node (node (lf 846763051944411276) (lf 100059182432280) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115557171361) (lf 918834385179476022) (lf 106115557171361) (lf 106115557171361)) (node (lf 53332689952801) (lf 1103489671851704356) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211591) (lf 7231871364596804927524) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000375941) (lf 109960223064088) (lf 891817192172601406) (lf 10000375941)) (node (lf 1035923583015338118) (lf 136347898544152) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107668971721) (lf 8043699256020504772672) (lf 128107668971721) (lf 128107668971721)) (node (lf 15235375275) (lf 7453178237092054122508) (lf 15235375275) (lf 15235375275))) (node (node (lf 401425) (lf 864791193073483830) (lf 401425) (lf 401425)) (node (lf 105564995960976) (lf 1035913683047989276) (lf 105564995960976) (lf 105564995960976)) (node (lf 114912858317001) (lf 981896874993287244) (lf 114912858317001) (lf 114912858317001)) (node (lf 136905775325369) (lf 909828289731313684) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5972893719) (lf 123154362794068) (lf 5972893719) (lf 5972893719)) (node (lf 1548475) (lf 125351037141044) (lf 1548475) (lf 1548475)) (node (lf 1794139) (lf 9150612004428334268512) (lf 1794139) (lf 1794139)) (node (lf 3244315) (lf 7969930271034297679894) (lf 3244315) (lf 3244315))) (node (node (lf 14966595743) (lf 918834384642424856) (lf 14966595743) (lf 14966595743)) (node (lf 13356277955) (lf 981884782781349942) (lf 13356277955) (lf 13356277955)) (node (lf 1013431976446263456) (lf 134705745018918) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3359063) (lf 7305766427282834440228) (lf 3359063) (lf 3359063)))) (node (node (node (lf 106507) (lf 819740903148535836) (lf 127556637884486) (lf 106507)) (node (lf 1400995) (lf 7379517370382741323804) (lf 1400995) (lf 1400995)) (node (lf 14698520779) (lf 105561572687936) (lf 14698520779) (lf 14698520779)) (node (lf 131407076245678) (lf 7674737324360576057356) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1812127763) (lf 102260219002891) (lf 1812127763) (lf 1812127763)) (node (lf 34638307581975) (lf 837769590141796404) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107619411) (lf 1008918475173527628) (lf 6107619411) (lf 6107619411)) (node (lf 1720444884563640382) (lf 7674755343157132083220) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 120407060603027) (lf 9060728918) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823216672815) (lf 1035953265466703924) (lf 69823216672815) (lf 69823216672815)) (node (lf 745549) (lf 1103469879568367636) (lf 745549) (lf 745549)) (node (lf 3244331) (lf 1044942876024799258) (lf 3244331) (lf 3244331))) (node (node (lf 87046201075363972919787536) (lf 102263037575192) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 112713432342723) (lf 8486367067296275890234) (lf 112713432342723) (lf 112713432342723)) (node (lf 195719848542276) (lf 134704671424600) (lf 195719848542276) (lf 195719848542276)) (node (lf 3539301) (lf 8781442903887011250214) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 548883) (lf 3424633) (lf 1044953871946547238) (lf 548883)) (node (lf 11476967587) (lf 1008918473160097816) (lf 11476967587) (lf 11476967587)) (node (lf 113812943986883) (lf 1026922976333430842) (lf 113812943986883) (lf 113812943986883)) (node (lf 131407277777095) (lf 1103512765085892696) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 253969) (lf 1116978478555529244) (lf 1044953873557159998) (lf 253969)) (node (lf 3288719399) (lf 8043645193033766928412) (lf 3288719399) (lf 3288719399)) (node (lf 114362968211596) (lf 9150503904843137646664) (lf 114362968211596) (lf 114362968211596)) (node (lf 1108019663920054450) (lf 828750302298767380) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 85771907383428) (lf 1035933474257109003) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076626847213796245654) (lf 900825483422728244) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106603545) (lf 123153758814292) (lf 48934106603545) (lf 48934106603545)) (node (lf 3227913) (lf 828753600967917590) (lf 3227913) (lf 3227913))) (node (node (lf 88521223397525) (lf 819740897712504856) (lf 88521223397525) (lf 88521223397525)) (node (lf 175926223028256) (lf 8412580088802280210486) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025195727) (lf 134705744887830) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309887) (lf 855785095008075808) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597587) (lf 123154362793995) (lf 7969876242132420296752) (lf 1597587)) (node (lf 1368103) (lf 136347495612440) (lf 1368103) (lf 1368103)) (node (lf 5436416069) (lf 1035930177333149754) (lf 5436416069) (lf 5436416069)) (node (lf 9076870068535266164902) (lf 7969660049559096819724) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1433735) (lf 9328820276) (lf 8781623065464292442182) (lf 1433735)) (node (lf 12819226791) (lf 8043699236229295472668) (lf 12819226791) (lf 12819226791)) (node (lf 13893198023) (lf 8486484168583169130568) (lf 13893198023) (lf 13893198023)) (node (lf 16577781943) (lf 7969741118750436147220) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256777044239291965458) (lf 112159246417996) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 11584834533905444192282) (lf 1035937872303685684) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 66526426767385) (lf 125352782102614) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195157) (lf 882806692101259286) (lf 3195157) (lf 3195157))) (node (node (lf 2214846487) (lf 112155286732824) (lf 2214846487) (lf 2214846487)) (node (lf 141300197695649) (lf 918834387998048310) (lf 141300197695649) (lf 141300197695649)) (node (lf 53332287299617) (lf 134705745002532) (lf 53332287299617) (lf 53332287299617)) (node (lf 3342663) (lf 828759099465662500) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221666949) (lf 5637341195) (lf 127556101013566) (lf 13221666949)) (node (lf 3288653861) (lf 900805692213329948) (lf 3288653861) (lf 3288653861)) (node (lf 1044953874766045382) (lf 9150503900445091135552) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 15168258218) (lf 1044925282898968588) (lf 15168258218) (lf 15168258218))) (node (node (lf 5436219409) (lf 100064886947894) (lf 5436219409) (lf 5436219409)) (node (lf 3959873587) (lf 8486484144393913319452) (lf 3959873587) (lf 3959873587)) (node (lf 114912724066449) (lf 1117004865827668044) (lf 114912724066449) (lf 114912724066449)) (node (lf 136904835801273) (lf 127555698065428) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 5972959257) (lf 126452897726548) (lf 5972959257) (lf 5972959257)) (node (lf 1548445) (lf 123151745466420) (lf 1548445) (lf 1548445)) (node (lf 12765570287405265141786) (lf 1117015861346893920) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211553) (lf 1044953870872805398) (lf 3211553) (lf 3211553))) (node (node (lf 12819095703) (lf 1026920777309929496) (lf 12819095703) (lf 12819095703)) (node (lf 13624729795) (lf 8486529194683838267446) (lf 13624729795) (lf 13624729795)) (node (lf 1859683) (lf 1103486374122078256) (lf 1859683) (lf 1859683)) (node (lf 3391835) (lf 7674737337554715590692) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1155211) (lf 864776894657298443) (lf 999913478834339920) (lf 1155211)) (node (lf 11879669925) (lf 8412535038512355262492) (lf 11879669925) (lf 11879669925)) (node (lf 1679437) (lf 9150566950839874437184) (lf 1679437) (lf 1679437)) (node (lf 202317522141232) (lf 5903633724897170210836) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 14161191059) (lf 1008908580172857402) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503480342) (lf 100061195714612) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 119860928987282) (lf 9150621000632472748108) (lf 119860928987282) (lf 119860928987282)) (node (lf 17249018049) (lf 8191327227616722354196) (lf 17249018049) (lf 17249018049))) (node (node (lf 120409073868947) (lf 1117012562409111563) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691405495) (lf 136347898544180) (lf 106115691405495) (lf 106115691405495)) (node (lf 794653) (lf 134702523645972) (lf 794653) (lf 794653)) (node (lf 3391797) (lf 6493992592248802672672) (lf 3391797) (lf 3391797))) (node (node (lf 106113677893777) (lf 105558888153112) (lf 106113677893777) (lf 106113677893777)) (node (lf 112713432342661) (lf 900822185827434554) (lf 112713432342661) (lf 112713432342661)) (node (lf 195719848296484) (lf 1103496270666399806) (lf 195719848296484) (lf 195719848296484)) (node (lf 3457383) (lf 909828290939273254) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1138821) (lf 3539321) (lf 882806693846089776) (lf 1138821)) (node (lf 12013854883) (lf 112158642372632) (lf 12013854883) (lf 12013854883)) (node (lf 8486430125394151096454) (lf 1008908577555529786) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608413863) (lf 5682263784414951669772) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 647199) (lf 85770362912779) (lf 1044943978355015748) (lf 647199)) (node (lf 4228243499) (lf 9150449837458353291292) (lf 4228243499) (lf 4228243499)) (node (lf 6376005711) (lf 1008916274136907848) (lf 6376005711) (lf 6376005711)) (node (lf 8523817079) (lf 6125057704176870785044) (lf 8523817079) (lf 8523817079))) (node (node (lf 85771907383428) (lf 105561572507659) (lf 85771907383428) (lf 85771907383428)) (node (lf 12886417590) (lf 981890277923356724) (lf 12886417590) (lf 12886417590)) (node (lf 66526426882121) (lf 1117019159478976596) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195149) (lf 8191102048734865047574) (lf 3195149) (lf 3195149))) (node (node (lf 103914386186381) (lf 918820090991050776) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691421857) (lf 7527172402059630149686) (lf 106115691421857) (lf 106115691421857)) (node (lf 123160269373598) (lf 134702523744288) (lf 123160269373598) (lf 123160269373598)) (node (lf 3440961) (lf 972878685319921696) (lf 3440961) (lf 3440961)))) (node (node (node (lf 106501) (lf 9060122648) (lf 1044943977012838448) (lf 106501)) (node (lf 6912598055) (lf 119855223881752) (lf 6912598055) (lf 6912598055)) (node (lf 119310502125765) (lf 8043681241621995257920) (lf 119310502125765) (lf 119310502125765)) (node (lf 136904835915977) (lf 6124994649384040972300) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1695919) (lf 123154362794036) (lf 1044953874765119568) (lf 1695919)) (node (lf 1450033) (lf 9150503880653881835548) (lf 1450033) (lf 1450033)) (node (lf 16040714439) (lf 8486511190180933402696) (lf 16040714439) (lf 16040714439)) (node (lf 25233924214) (lf 828759098391920660) (lf 25233924214) (lf 25233924214))) (node (node (lf 100065692762246) (lf 1026932871938015243) (lf 100065692762246) (lf 100065692762246)) (node (lf 105015911211163) (lf 981896874993221684) (lf 105015911211163) (lf 105015911211163)) (node (lf 103972048137830297449857048) (lf 8412724223781565628506) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3211543) (lf 999900282413105174) (lf 3211543) (lf 3211543))) (node (node (lf 4228112411) (lf 123151745187864) (lf 4228112411) (lf 4228112411)) (node (lf 9445602264933595480224) (lf 1026920777310175286) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 141302345490641) (lf 134702523793446) (lf 141302345490641) (lf 141302345490641)) (node (lf 3342667) (lf 1044931881579446308) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1368199) (lf 123154362794008) (lf 936856486981271620) (lf 1368199)) (node (lf 162730942447652) (lf 981870486713958428) (lf 162730942447652) (lf 162730942447652)) (node (lf 99739700883462732043010058) (lf 1008911876090396736) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449927759) (lf 7231916387398939181068) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879587985) (lf 1035927978913873974) (lf 11879587985) (lf 11879587985)) (node (lf 12550824099) (lf 8486511165991677591580) (lf 12550824099) (lf 12550824099)) (node (lf 8265082710607389065360) (lf 112158642454604) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 9187586568371679461560) (lf 7305793440084505690132) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 85231410240267290920763402) (lf 9060728916) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356244511) (lf 1008926169741606964) (lf 35738356244511) (lf 35738356244511)) (node (lf 120410684874907) (lf 1117019159881777254) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162407) (lf 828750302701420570) (lf 3162407) (lf 3162407))) (node (node (lf 35736342732825) (lf 900822184887795736) (lf 35736342732825) (lf 35736342732825)) (node (lf 15235375299) (lf 1116992771602710582) (lf 15235375299) (lf 15235375299)) (node (lf 15369789635) (lf 1103496269726875696) (lf 15369789635) (lf 15369789635)) (node (lf 3277151) (lf 8191327236412815376420) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1155085) (lf 85770967351324) (lf 127557845844056) (lf 1155085)) (node (lf 12684976269) (lf 7527109337371195686940) (lf 12684976269) (lf 12684976269)) (node (lf 5436448837) (lf 1008911878103760960) (lf 5436448837) (lf 5436448837)) (node (lf 811059) (lf 6493929535256949604372) (lf 811059) (lf 811059))) (node (node (lf 12013756563) (lf 102263642112058) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 100064014286900) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544182333624451366932) (lf 125351037157460) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3195139) (lf 6493974572352735019030) (lf 3195139) (lf 3195139))) (node (node (lf 8043618171440365453450) (lf 1026943867054456843) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115691372703) (lf 837769591886659638) (lf 106115691372703) (lf 106115691372703)) (node (lf 1826911) (lf 1103500665894404116) (lf 1826911) (lf 1826911)) (node (lf 3522869) (lf 828753601639006240) (lf 3522869) (lf 3522869))) (node (node (lf 1008894837821505680) (lf 1116998268757737496) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 918844288368394372) (lf 9150485882748046737466) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1099005867797004484) (lf 1103500669115629636) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3309935) (lf 127555698212902) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1138823) (lf 3359103) (lf 972878686393663536) (lf 1138823)) (node (lf 1351717) (lf 125351037141016) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 8412697184591615311930) (lf 1646665) (lf 1646665)) (node (lf 135805726941383) (lf 6272559594774731063308) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1187975) (lf 102263909990452) (lf 1044953873959813188) (lf 1187975)) (node (lf 7449600047) (lf 900805693153017884) (lf 7449600047) (lf 7449600047)) (node (lf 7449731147) (lf 109959619182664) (lf 7449731147) (lf 7449731147)) (node (lf 8523800679) (lf 7674584206371291693076) (lf 8523800679) (lf 8523800679))) (node (node (lf 30238650343447) (lf 109960491614280) (lf 30238650343447) (lf 30238650343447)) (node (lf 136352328261814) (lf 1116998268757737524) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526963769429) (lf 1117012562409111638) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326221) (lf 7231916392896497319958) (lf 3326221) (lf 3326221))) (node (node (lf 103914386137229) (lf 1026906483658555416) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691323553) (lf 8412616117599299239990) (lf 106115691323553) (lf 106115691323553)) (node (lf 1843297) (lf 1103473179177041956) (lf 1843297) (lf 1843297)) (node (lf 3195205) (lf 7969930276531855818784) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1409392645) (lf 102263641554968) (lf 1044953872617635888) (lf 1409392645)) (node (lf 127005338427555) (lf 1035953265466703896) (lf 127005338427555) (lf 127005338427555)) (node (lf 128107668906183) (lf 9150485886046581620800) (lf 128107668906183) (lf 128107668906183)) (node (lf 136355080093896) (lf 1044917586317459468) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 2214731789) (lf 136348770959412) (lf 1071984269159415896) (lf 2214731789)) (node (lf 532529) (lf 1026906483659014172) (lf 532529) (lf 532529)) (node (lf 6510223437) (lf 1026930674659786824) (lf 6510223437) (lf 6510223437)) (node (lf 141303956299993) (lf 1044931880505704468) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1677910037) (lf 9060401236) (lf 1677910037) (lf 1677910037)) (node (lf 855787295844155546) (lf 112158642372660) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 16644833497) (lf 9150612001129799385178) (lf 16644833497) (lf 16644833497)) (node (lf 3326231) (lf 7969876227838769135638) (lf 3326231) (lf 3326231))) (node (node (lf 6375858207) (lf 8456142872) (lf 6375858207) (lf 6375858207)) (node (lf 4765294659) (lf 1026920777310191670) (lf 4765294659) (lf 4765294659)) (node (lf 123709622460577) (lf 1103492970520854566) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260753) (lf 936849888569327652) (lf 3260753) (lf 3260753)))) (node (node (node (lf 598033) (lf 9060728856) (lf 909835988728627270) (lf 598033)) (node (lf 1342104577880973322) (lf 1116978477548339228) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 120410416455883) (lf 105561572671552) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826438291535) (lf 972878683977744396) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1543675923) (lf 900822189115768890) (lf 1543675923) (lf 1543675923)) (node (lf 169328347856916) (lf 1026906485403975708) (lf 169328347856916) (lf 169328347856916)) (node (lf 1008921229187940496) (lf 981896877409255500) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2007229) (lf 7674737328758622568468) (lf 2007229) (lf 2007229))) (node (node (lf 87421711769747) (lf 125353386082390) (lf 87421711769747) (lf 87421711769747)) (node (lf 69823350956087) (lf 119855223881780) (lf 69823350956087) (lf 69823350956087)) (node (lf 120410617757850) (lf 134702523580428) (lf 120410617757850) (lf 120410617757850)) (node (lf 3309863) (lf 882806692369694746) (lf 3309863) (lf 3309863))) (node (node (lf 53330676293657) (lf 981886979388424216) (lf 53330676293657) (lf 53330676293657)) (node (lf 55531042054213) (lf 864793388808405050) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007331) (lf 1103512762401538096) (lf 15504007331) (lf 15504007331)) (node (lf 3375461) (lf 828759099599880230) (lf 3375461) (lf 3375461)))) (node (node (node (lf 10537279629) (lf 85767678558219) (lf 130857454469230) (lf 10537279629)) (node (lf 12684927117) (lf 8264979100320919928860) (lf 12684927117) (lf 12684927117)) (node (lf 114912724082885) (lf 9150620994035402981440) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007251) (lf 7674521155976508391444) (lf 2007251) (lf 2007251))) (node (node (lf 29139004497941) (lf 105558753935371) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015642841239) (lf 102260219002932) (lf 105015642841239) (lf 105015642841239)) (node (lf 47834326425623) (lf 1008926169741606996) (lf 47834326425623) (lf 47834326425623)) (node (lf 3350935) (lf 1044923084546768918) (lf 3350935) (lf 3350935))) (node (node (lf 18143888236557) (lf 123154363039840) (lf 18143888236557) (lf 18143888236557)) (node (lf 864796144299327662) (lf 8486340043499488362550) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 53332690001951) (lf 1103472078725873686) (lf 53332690001951) (lf 53332690001951)) (node (lf 3522871) (lf 7969741125347505913888) (lf 3522871) (lf 3522871))) (node (node (lf 1008911880453062800) (lf 109956934729752) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1026932878649892996) (lf 8265060181606887161914) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1892455) (lf 1103500669249847366) (lf 1892455) (lf 1892455)) (node (lf 3457393) (lf 7969876236634862157862) (lf 3457393) (lf 3457393)))))))
set_option maxRecDepth 524288 in
private def p38682 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xff292ac20d04591c9e05080a50b39026e393809aa4a7036c25480b8a4a3036c927c4ab017149368c5807c94e7298c1af8a72a4970a9c163524987160782923c06b233949163d2870a8dff01b437f9222a487200c3ce879b072149063a287a6a47f015c21e8617083548f623784d8a39f473c16e523ba3b2079a91cc3c308b948de0278110a46b036c91947b390361eca919c073054202e28bec09b22fa04aa918c0d3245f015c15180b8a45b10bc2625229836e01a4914522b89721672914c0e705ce4672913c03700f9489605282c6a447124c1e192218852102290fc5bf09b91cae395809aa43b050c095521b8e1e1ef28edc14323b51c86390809a8f1b1e3404d52198876137290bc04d021d48561c482c6a4271b8c1b5478d8e4e1fd43c6521181660b1a907c7390e8d1c8e009809b0e461bda3b5c7d90ed54836074920a826f015409b520b80aa074409a5209820203fc57f51ff80aa03a48ff47a190121e82903c22d240b083c1425203876e0c82900c05523ff070c09a47af8f221eba8fec0e9022943fe0cc90fea3f746dc8a491aaa317462c04d5171864a026c8b88156a1df026c87784c4a3f30eac19050efa1de1c828fbd1c1072147d61cc8312a3e70bcc1db51f1841a45da8f7c0bd00f2018c8f6c70f0e3147ae073812884b70c9412d51e98af235228acc05722b1479e1528382a3ab02cc8ea51e580d6096a40ec2570ec2204a3b7c81d0edd478e06b83ab238547861ac838ca3bf1e6c35d879d102d47764118783903a1e0a8edc0c5035e078409491d98e721d428ebc7f50ed1475605082c6a3a70b348a551d1859a0b7c8e7c7770f3a205c8db51cd8d9e0c828e5c0d7058d47263e087910e3d105602c84a9078e10528e3c04d02291c763b587d90e39471606b91c385460b1a8d7c2cd06b246ba8e0c80f0f2d46fe1ac875ca37b167c2c951bb854609123b0c8010ec1457604d915d00c546e602a80e9026d45661519158a36f1a5c35b47cf903a1f3a8dac43d09b146ce15f838c901f204440747298e52026a3e1c81d0f8546c616682dea35f0ca489ec38d0f0344f43c051ad8d4215f437451ab859a0b728d4c1cb070d469e16783650651207e410881f22991cbe397881b0e191c261668708a34b12b405c519b897216628b0c055039e45823aec2cd2335197e393875d0136197c11d476584ba026c39187648ec720643b151a3840e180c11d475b90121d6a8d0c7510e1f2024387413980aa04e28cfc14303c1467604d917d025d466e16e9135065146664108780a32f03642df81fca32b0b748c9d1490d6d1dbe3b782dc8e2f206c38b5191a1961f7a3afc6790ebe1f7a8c7c81b0ec946360f983baa3171c8440c87148dff1ebc04d86ff0e551c96392809aa313026c20487250f5320243d4518787864616280840ca30701d48c0c4a7017145fe8be809aa2f745ec04d473990121ce28bec73910121c928bdc727222e04a239ac8190e6945e604d915da2ba1c2a8bbc2af00ae0bcc12251758fea1d228b9c1b502511d5e40c87568e8b206c3a247a590321e928b8c7450e47206c39146f982b21d1437c916f8e46026a8b6c39f070545ae3a681e282eb01c40ba516981d204ca39dc73b0fea1d728b3c73510321c2a8b2c74f22c7206c397475f9042201237ec6fd0ebd458617a8132a2bf1d7c04d86fd0e5105e603880f102f1457640c8720a2b7015c1579159841a09123ffc66d0e071c0c3ff51578d2e4514373515580b20f1c20c50cd80e205e21c0c69721990dfe1c080b306fd1dfe05a83828e0f1c1c3bf470986521e04384880b0d6d44d689a8780a2a7085c10c868ea2a344ec8a2d145103d453e040848ea29b1a5c3745131a2621e028a5c2df229320348a3c81d0edd1c0640787010f2e0e328a2c70910161ae28a1c2b70719450635686910dde0c5436a513fa21e00ca89ec7090f2544ee35186e8a2730e3c17687930ef320843bc47718ee20e3c3808796a26f207c89ac8210ed944ce09182ec8e830b2c11c82ea8e0b1c143a051319042202a3e3c8210f8d44be4088770a25b19f486b512b88ce121a26fc6e50cd6207c41087f889ab135405284dea2531a8c1af82eaa24f006401783f6a1d70f3c87546d98dda1b62892c10f005a08b2891c3470681448605080a50b291e2640c8788a23f0d2c370511d814a02d40fb511b80b2105288cc7ab222f1fd439d5115882e444e30486130d1d444605580b10065443e10882130d1d443602c84af082943ce21390f2a2171b3c2a25109897202e2883c0ef09dd3a0e7778e8309fa3b8a882c1c70b29440e35586d6a20300bc08b47d190321f4287fc0e9022107fe04f80ad03f507e60ff80a103f143f629c86d8a1f71a4436c50f98b7243de25584dca1eb035c1d582c6a1e7125400284f90b46101c878c4c50f4a43be40c87b8a1db0a9c33350eb80ea12bc23650e98b861b82873c5b70dc143960e381f503ee438e37886e0a1bf01d41e490de8b2f12a402c8435078e105a2c9c597016a164a870c1c70b7212ac2cc50df88fe129c23650dd8cfe436e1a786e0a1b319fc86bc34d0dc1435635b85e921a720343f0c81d0fc1434633f86e089a7132c26980b8a19f1a5c3188653219b1adc373880b2197208440f50c98d36146c35c50c781f205ca862c69d0d71430e1678353064d430610a82a90499) (ReplayFast.packedGroup 6 0x4e062ea864891b30d444c3834902d20cf434082d10dc22364378835f121d22ee034806b11754dfe0f983b4a6fb119c2ac537b82d2156a9bcc5d900654dde4c393758d2e1ae29b9c2ab07054dc634986e09c83175404586dd04d2193c1438e4108ca08ac114816500654dbe2ec85d700654db69ad897aa6d70d1c37053698d361ae49b3d1c1071d4d960f881eb01714d8e49c93618ae225429afc2690c954d76233896ca6b715ac4a85359869223ca9abc269067522ee45d9355859a0cb2197c2cf06ca0cba8d4c2ab066e46a29a9c06d093e1c829a8c06f01a202e29a7c3c7086e446a969c1e125a601e29a6c04b01190db6192836ca6970134116524f838e036492753498a02202488c812ea68f00fc05f934510021cd438a5345830e01e29a1c29107160da29a0c69304594cfe2ed8648a67b0a441c5872907720da299dc0c108ea010c03e5339818211d402190fca66f00f42128409266b49140315333a66240d4218902aa6631094215902ea65f07240788170a65b01e496981e2a65706ec1738128a65317d41fe5261852a081c93053278186010c23c807ca64b05c40ba80f90ab14c8e05b84d8a643011c08a531f83860e7c0fe531d873e07140fe52758bc649d298dc5470b29187e255859a8c33186430f868ea42348440fa43d387a60f44347517180d60a5c8b853198b7e135298bc2a507324c3298ac3cd07ed4c46988931387620ea43705311833a43a416380b70116136a987c4a9082d4c3606d82c6a5df035c977530b8872105a984c17f03c14c1e24b8720a60b01540e780b8a60717d43205301874a1b8297fc037085e11e403192fda3da01ea97dc1d102754be62ea85f6a5cb0e0c1c2834925c9496602a9258a5ef02cc0fa52f5873e0a948e552f3838a07d2978c2990e494bbe1cf82c6a5db0c9414b87430ec64ba400691e4a5d716fc88552e9864a06dc0ab52e784fa461a972c2d106814b8e1cc92e1854a0b1a96fc37301714b7615281d324a144260e99108a5b7199c96cc5db0c9d4b5e1df8406a5ab078c03d92d38e2e1d3a968c3cd07f54b3e25c9298a59b12d420e510985664422965c4b508354b262ea864ea58f486c26252c5839e489a961d1a103c54b061e392bf896a446a929c70f0e621ce49298062a57b00dc05e9260a57715b40f152b9859a0c9a95bc47900f54ad6018822ca56712a488d52b185ba451c3ca838ca55f16bc0f152ad8872446a955c60f08394aa62fa9284a54f1cec11d518781a2461a952c5f525471b3c32052a18abe167294fc27f0dc10e761ce86e0a53b0f1c88d475d8d9e1502084c75d02114a6e280812ea2d71c848b552998566199a94bc5b109b94a56279810aa41f04ac9078158a5270c8c1be52918bfe1072947c3c7082d4a361728316a5170efc2045289a1d207f2943c2b307054a161e3843907f54a0e3dc84c48f9317d41fd46798f9219e2940c1cf027149fe3b5825ca4c301e438e825ca4a7042c285812aa49b1e6c1c743cd879a0f2c347523983721c82916c2b3070948a606c84d6a44f03a409a5221887e106a90ec14322e547be367863ea30f43a426e4311808e47f2184c3090d0e0c42892c06d0df1445600e9100a1fb019c92647098d3a1c2232fc29d0cbd208602c91148dff126c37f425b80d6096a40dc0c924592066036923890230a6c9144809893a461a403c06723dd20160269124900306bc93047f780b2494a3fac1af24391fc624a92208fdf019c91347ed8d2243f20abc06902ad01f6033807c84bb01ac12e415980d205620aec06902b901e6033807888b301b422c415b80d2056a22bc06d08ad116e036845a80f7019c03d445d80da117212fc06b04bd1f8e40887ec8efb20443be47dd90221f8a009c80900251cc640487308e43206439046f590321bd23d8c8190fe11e7640c87b08f371e743cd47878f3a1e1a3bbc79d0eed1f263ee87c88f8b1f743e247e990021fba3f2c8010fc91bee41086fa8fb720843f447918f221f6a3e0c7910f811e8e3c887a28fb31f643fb47d78fea1f5a3e6c7f50f991d4e3fa87528def206c37b479f90361e7a33cc8070cf11bee402867880271bec00946f78dee004a37ac6f5002549f619281b7052e0da28b9c0e722e549de0d69276a47f12a491f51bb80ae46ea36cc6910db1440e3489102a1f3036487c446d80ea11b22fcc6930bf1091602b8244849b015c126424980ae0922123c057048d092e02b824a8da31a44368441780b2105a09dc05502750236037808c826b015409a45f78d2617da2fec6930bf917ee34985fa8da71a4436946d78d221b5a36ac6910da9431e03890c682e701c40b9417180e205c20bbc07102ed106602c84188837016420d510d879e4432860c057218149ee2b581e2a4f3053c0f1516980aa45a293bc06901c205f40ab52758bc200ca939c48509b149c637986e0a4df070c09c413380aa070c099526d8de2447a8f5c1b705ce47aa872c1c721ca0d2c0fa478d8b7e07e22c0c5830b021e341b6526b808e043a934c199008e0462933c1c70b6a07da932c5b503f1107602c841ca3af071c2ce478f8b6a071c2cd4749a3ae1d221dcc7d90f1d0ece1dc86dd07651ede3c887b68e8720643a1526380ce03040208078a4c3037c09e8128a4bf034c163525d80e20734928525b80ae070c17b8132a4b3070c05c52578062)) (q (ReplayFast.packedGroup 6 0x166ca4083870ac615bc42a937b1065520642b80ad013e41341b2883f068a0cf41da81f702d2158c42a547f907a217c05880af015a210c1c2835f0b364132a3ec0af015a015c02a83090d5a0c3c9f982d1070551ee32a86e48dd7217c36386cd0dd551e61c49466a8ef0d7c89d9475871a51ce3cd88288dd71a4441b86eb10860c5441e82cb0d4651cc89d8823104a451c3be82dd04a20baaa39c365281e20fa375c05700aa0e2418b86eb06a20d6418982d1107d1bae02c8057057e0e343c990cb0dd21bac34f86530c5e216a4c0c34f130151c60b481a2a8df451c16f546d9242211c0ef88faa8d751541fd500b8246246a7eac01500463f54116945500ae018446589250472402aa34c23910b5519e057809f058d50561a283b690c32184a0a5465921215ac47e4fd580ae402c1288fd4a8c7016402a8f3102863e4aa30c85b108e100c429545f80ae3f7c12a8fa49f5f094c1288faea8bb232c11c8924a8b72574a2cc56b127d515e490856b1231515602c805728a7174c316545180b209447de544f80b251361299018a8970054011822ca89341bca23c0b1013e13729ecc6df27b1511638887ab0852101c0028062a88719143238626a68706c49a15139836a06dc89c54418d121a3410e543f81ee03b40d1543d868e0cf2a1dc1c9026950e61df8423080d50de249847108ae0f8ca1ac7a10f6950ce8888416a86312dc20b4f8d8c2e4f1a7c1cf8d04a63e0aa17c483285b0f24236542b852603043925429a2a60912a13c3490dc150962a6815ca84706d4073812ea84306f439443d787ae1a3aa0fc09f013a0f240278032a83b1554875541b852a08eaa0cc04f07f923ce0c988f2a82f0d3c0d281a901d643324c3c345130d296e52d9417133e040c55f541781fe041450f4a5b9372296c0808b46a82b20cc4268105106d2186a098861020621daa09c10101fe22aaa08c057048e00a405c540f868a1b82a06c3dd0bcd4526a0687e50bd219cc33b86b722920b82a06c77310260b84a05c6750d6d50260e29394a80f1fec338540588ce12329f7c5d327dd22362fc85f700a22232a01c5d504c6192aa00c46109154ffe1a7808b05090fc61f483f100654ff61af838ea5b301d403992d8a7f70adc33653f99fd610947f653f7843e17a23eec7dd0ff94fd611c8ff6a7e71bbc36953f19e363f7c1739014a7df18d42fb53ed897a19aa9f5c07500e215729f4c2950e414f9e26685cca7cb432c37353dd80ea01cc964806f0056005c9ee53e38ca61b9a9f0ce8f1d0e05fc71153dfa28e46c29eec48d091613341fd519585be464e3bb88170d7139d60378073050939b62f489418fca1dca442c2cb05bd20ee1a6806f00e220ea440c2cb232921ee1b2838090a3464c8d5483b83e60692270c4e1069a20d60378027002e01c408a81a689c320d427088690ae6233a41ac83510f620ec082885090f7040407f88ae906b20d4432810310f5138603a8071128215cc2b2886d106a219444282cf05be157c2ae876d09c222042bb87c70d52048c28785049283009c00b810f27ba01cc038885111d222bc16782df0eda1de44a086a902460bb473a83251cd944ce3549132a7bb029c013813aa7b7181c34753d9a6820a1a9ebc0a9013a0b1a9eac017005208b29e9c4dd091547b601b806323da1fba9e8c105113d4f3e1548215048d4f368b38128a7970a8c9e353c980d60a3439453c7841a091a9e2c34f01194f0e06d84daa6170f1c98553c18c06102a9dfc0e722f94ef6036849d0e414eee14d81bf0e494ee60e5833702e14ede34f86e6a76b035c9d9c1c501714ec606b93af838e02e29d6d059085e41b29d5c5bf0a794ea625b841aa74f12a426c481f903e202a9d2c5ef21a61ada9d1c05125a14e8623984711c4d4e7e336939d8e06204a99ad335080d4e6e71781471c290bbe06c80d11c590ba6174867505dd4e6601b847300f54e5e2a6845682af06d40738156a52b011494a539580e60aac05c539389e614c2397c43109e61cbc031539181be039c70b472f8e5e042a9c7c05126ef17d4116536d80a200ca9b1c20523c917762ee93618d5e1a3a9aec2c50696020c142535b851a081412e5359839203c409d45ed895e17b28bfc1af22fe04b28a8c1cb066e0aac1be512ba25e1e5a4c3c36f05a20cea4c2c36522a1260604581a892db25b41dd497b8caa19b24b6d2dd0b99258e2e885e892a319547fc49398c0a1f7e3ed87de921f1bbc37048f381d605c2089c1190032044a418c90f106226141a7869111e61b82493c2ab070923ce376936c8bdb0f3c20b43ff8cee17b21fac3f5003a0ffa46cc04b090622361e483f6906320c4406937690634db49b1883112a1153e2c1854e906320c44c0856512da119c44683d907be249a446c8311302261c34b80690aca25b44b1850d0d6a202c86587830fc201ac2f385730b9e19dc4468649065a194c47988d90dcd20c69bb880d0f064d6c4bd9361106224e245dc3d9225520c634988310dc222ec487c88d0ae6254245dc8bb26b120c64c3806900d61bc4487883111e639061ac832a906320c4032806900ce01ac7208269111a4b242b4935ca71b022c0b481a6a7171a5c2ea84670ab2192432985770dc94e26165835f05d9249e4939387899a44aa9bbd37712a214344b147858f0a44bc8d8538584d2448a9c1c0830915) (q (ReplayFast.packedGroup 6 0x52c6320863f0ba617eaa57c7b30eb152b62e885e69fa709447e954ab8bea4d2a317d14705c518ae31786830c5552a6056809f03f952563e482511d3d522e01280150d260fec6b95471a0ee10ac833546da0c2517e21290568f93009400a87c8a8bb3ebca2f544b804200540ca81169eb317d4a254e4d80ce00dc03d87190e2a1ce43908235025139167228f5903063932722c18702fa3912a2bc6970dc951262338648a7e70b9c14d917ea77f022c24751d386b2453285ec349070541ee1e18456a0df06d49df500b8ede20324afc2252355253e8e986ba8dd702b404f81fd02410476375895f023a253c367900b015e027c02c805708523fb4163944ea017257c08e894f201641bca2b86cf015e027c02b863710860b1ca3482bf1fbd41be805895f129e1b0c367805700aa0c3c16494570c7218dc41b8859293e216a805c95f129e1b3c08e80ad013e008400a81fd1e5304540904f098ee246c24a7cf09129e04fc0a180ad023a027c0fe8021002a045474a4f09815a047404f894f03fa015477f8055004200540a481151d093b5e1a49470823b04744a7c8570ad62132416c059085210bc76b412180aa42ea08ec12100aa257c08e86cf0d86015c18782c9016202b429e859b0c7218dc4168021002a04544a388b702063b32416c82d129715ac455482d8ad6252ca4f894e82430474090895f0a7a18dc7eb856b28f91c8e214842f20a504864af811d0d9e015c02a8021002a3c3c09f81151d5104764af86eb00ae01544b08f090d8e048408e8f18824325844af86eb1e121b1c0108015022a0154129811d1e523a141d581491dfd04760108015022a0164090811d027e3b92090c057027e3aca08ec021002a0454011811d28aa08b409f82511d49047624a94890246048408e882d11ae08dc11984050192016c3914f09a90641ea4b0c6ad062a4fca4afc6eb0976016402a895f20de25848a08f09089e211c46594831236048c7a64f0992c24504837895f0dd6015c02a90bd108e232c784945d20163c5285ec9612282257c31c86371e1251a4a484f0992c2257c02b8015004651241168f09292e52547d54f0984a2094c78483ab1f693e8675782511d412586056809f03fa41bc4af86eb097601644b0844f28da520c7d04961815e027c00a8023217a211c4218639058e08b4a4882bf12c142f6056809f03fa02bc00a8023292e09441298f09045a18e4a3682c71f1541be4af86eb2906016421490aaa07b015c02a8147029e3bd24afc95f22821bac25d805920de1aac81e844f0d8a522ca249468a0df450437786d1207a41bca45495f8dd612ec056809f00b2015c00a802303fa40f4a55844f12be089431c822d29523db485e85af10ad52ae41b88b70a2a22c24afc4bb00b2113c31c8975129614244af54a9844a027c05782c700aa094c78181470b52215a958c2cb2561529e8a394a58f2a528e15f8390a8bb18cca2e84c128f94cde1df9336a943016402b8fe19f5209547f0549f844a526aa2ec6330c725172a4ec2bf118d526e4b1949992820b727b8c35106253c2602a8f0902863dc285ec015004608b4a4b90a7217a145445b822512e9525e02b80551e2a050c7bf54958756524e12a8fe2a92320dc02b8015004608b442c82251f55523e02b8055028e053473950a780ae0154853548b80b2015c02a8015004640f431c822d217a522c41b8859044a3c0427e8fa8a9170054011822d00ae015428a88d3116e25d409182251e0142f600a8023045a015c02a88531162257c11290a7828e3c02837c6372916522281ed03d20de2574295891aa0df145428c8920a07b215c423851110a53f5e4a7823911991baea4186ea9e93094c792496184a23ed2375c6eb00ae00540118961201a094485e8fd7045a18e48534efda61a40f24b0c0551dfa3d244b0906ea91b1e7c1f1506f80aa015c78b80af04a64c34793496180ae015477e8f170dd6258483786ef062a522c35586d10c6e429aa45d4690a2a51f6469823912f151a6a34883c9dfb25840a388570a1221324b0c6eb20de522c02c80571dfa0c5442988d100c208e448d89610d5618dca3e4efd92ba240ca468853015a027c02a81df03fa3bf2a46c6eb12062574056809f03fa214c0ef81471f41522e02a8057201a3c5ca43c14710a541be375948320dd429e02a80590162027c26e90b51e92429c21584fd123541be02a805900ae41d483790651e6e3fd427e94870d561ab4a44c96104722342a43d07500b2419402a8f3709fa02bc36a86ef12064c3415f9020a90702c4056859aa89302c405680552892051c2cd8f36a89302c4056859b20e91bae05880ad0b361baa85dd0bb0286052473c50bb9d1e04fc77c4fd584761cec0974fa38042005408a46eba1761bac056809f28921b3c3638fa303fa0c54a238fd49f471baca2486cf1f46520aa24d0bb28913e660a18f98a90b07f41a681f69f47050c7d1548380aa3d4a85dc0ad0162166c85d80551ea602b4058859b0dd642ec09f8021002a045477950bb8d9e111c83746eb816202bc05686eb290617fca4284470cce166c42f86552175521637580ad0162166c3679448a0fb4194301907ca9071bac36780b1015a027c42d863709ba166c837548192fe51fe2b58956a8fb176c31646eb816202bc056885710be1baca3e883d28fe1bbc9f986850d0e) (ReplayFast.packedGroup 6 0x10bc8524e3d8756519a6ccc19d0dc1221e02c88871f2638f47c480591b32532a71ec88700b2015c1298f7a910f3b54443805900ae38f4a6390029c7b107c02c8057085e3ba471e82531ff61f248034e3d80b240ac3e49036910f221c105805901fa015c7228e3d1fda06a413d94509c7b39942608edf041605240628ead035e38f41cc81e30ea21ce494688009c7b107c1058edf1cca10bc71e8ead01be51e47334e3d80b2015c71e4ead80b201546c494ca9ccf01648ed82e704a2420484487c91f8d399676f8ed50416016402b805520c2400c7a180df28ce0e241cc8eb123b5391676f820b029220ca71ecdbd2995221e76a820b00b2107c36e86df110e172c7e78e3d02fa399c2178e651c8a09fc7b094cb1dd1399e02c8e6725aa3da271ec20b029238f2732c059004a005484392d50aaa3ab47324fcf841605240c38e3d869e20ca443ced50416052401c888700ee061c71e932d0982015c02c90031f9e094c13c9032910f3b54841820b01fa0164a4a81a11c8a399c2608886a92b1b7c36e929f04fa3ba27e7c05900ae400c1288fcea10702b4010834f21054cb60d78fb3818a4cb271ec20b00b201547a18e3d09823eca96ac0ad0042065c8414fb3830e0d3c4434eed8e72037c400823100253ba6a4a80591dd13b561058ed5029203f420f80b1013e20cc4c084d89dd35284772c2511f653b7e1058ed582f62182759c1871d653ae603582070ded3ace05f807a9d5b122c1fb4eab8e621d1a753c18725a939f62de86e0905b4c04986420b80b2015c416820b1f463aaa105c82d1cfa01641058ea70b7a3ab47628de30dc20d3c8184ead815e01647d18eb31aea4c047564eb3a61a3ab61298eb89d4f3a8c105c20b085e20b402c8fa31dbd3a562df9446841720b41058e7d083e0164829875d212d3a262e985f69ce7204c35d482d80c220b420f8e7d041610942148e731cf714044294e738a0e02c404f8055004200547978d871e7a39ec7a086cf10ba137435d85bd101a451c08788372362509c41f4e5d8b7e3e42105c41f004a00541fb8021002a045410543318f360e32105c46f105a3b942508e5d083e3e8473e8577015a015ca648ead1ce606f42808ea71dda3acc23f84850b7e16f47748e331d2a1b8403680bd0286082c9f98e891daa0cc44c093249d4f39f47538e5ca99b387475dc2531c413a9e20f8fa10d9e532c20f86410bea39fe73f805704a6095474b4e7f80ae3a9c1288e989ce7107c7d080af00aa39fc2de86e11ce60e9473b4e7380aa015c1298e729d5b532472e841f1f42511c7568ebb2997519c980c3ad26013ab602b82531d5953262148ee59cba39f47d180591dca522e367841f0a81512e32a835f276d421e0568021219a0d240b9420b828603141054e5d883e3e8473e882d0162027c02c8055004a005484383f708de11fc242948b1d8a3cc482f8e5d037a127426e8059017a015c7f680551e6216fc2de94631f261b84a25820b1ec1522e4169087083e39f42bb80b1013e0154a4594cb1e721404a6484dca997522c843841f1cfa20b42bb805700aa1f24a2394c90a023c3c1288f04a993009400a83f708fe3e842de86e12896157449f856512b5522e843841f1cfa20b4058809f00aa39e428084dd0b7e04844295087a10e3e8c7645087885201647d18ec4a07f10ac21890529d3f1a6c35c420b81ce082a73ece7d207e01648438e9f291610cca63c2532065522e02c8e9f04a640d2843c057085610a48048253207540fe20f882d1cfa3a8ca6484250856531c8438253207d421e41694c9083e39f475184250856531c84382531d79421e20f85770162027c84384d929164cc61299330a98f15dc058809f00ae3abc7ff900f210e531aa64c82d1cfa3a8c2bb841f0162027c02c8057299240147558431210e3feca639006a99320b473e8ea30aee107c058809f00b2094c75c9333210e40dca63d48b09b1530e8a586b6a9573fcc129901ea917008ca559487890a0a22843c6dd210e17221d3c6f10dc20e9c2e44ee1a4da137273ecfa32986107c0578e7d084a522ca23926d261939f6416805900aa39f4a438ee0a98b13ec42954c380b2530c77084331dbd530e21584291dd5521e27d9486a9835304215842920d95306831843320c142b684b8431215952fe6ff84311be552ee21594baa97b14044ae54bb885242daa5ccdf7015e4164980930ca96f25042f74e4d883e39326fbcfa11bed525615b825329414a5e37880af085210ac77e85b728ce40ea77ecefd2169464e40f91b6a10f008400a819b021d420e1a38170874b0e949865031804200540874fa1804a005434983fa9de705a4168833c905b3e8c4164ee3a32646c276ecf9508523e4a76dd083262e40c276cc225116d3ac617390869d3f016402b90050866400a74ed0a9086642b2416ce9f00b23ac476f8ee5105a015c755841f0f92094474e4eb180b23a7c77180551cfa3a8c2d88ee1028e214c285884c9d47107ca234e9f883e02c404f842908563a7c7788eed252e3bca74fc41f1d46511c21284291db23ac47ac8e9e9d63015c1288eac9d47107c212842b0852015c7518eb11d5a525476c4eb18b623b6c02b87c91f413a8e02b8eb11dba1f241288ea29c9b02c404f84d8841705fc72642098416082437d54b58f561ea488b8725000e04aaa59c5d30bf1)))) (q (q (ReplayFast.packedGroup 6 0x38e295bc513143107ee0e081faa53f083c11651dda3ba1b9a94bc65510f54a3634b869d15ed49e628f850916a526163518984a4e701449945171836e45c2086c04502193da605f8f68a3470324a225187878250da8b3c067285545160629278a27706f49a4436d852e0db237fc0c90dfd42b606b931ea14b010403e509583725092849c4a32781422606192b6a10f036c9d35083854a4ed2840c03f2689153e273854ea0d70d249c6503b81864bfa12dc29704b5402624f845ca00b126c40c50038532468a403c037100d3d0610b8f409cf7124c73d4599839a1662800c1cd1dd13ace01f8eb29ff70a9c87a4fe181e250ea7e9c35f22753f3e0e9922c9f8f03549e247ef817a1fba3f6c6ed0fd938de3058e369f4305a42ae4f9d82d23e4e2ad868d06813e2e034806b26a93e1e25c82ad01713dfe25a934e9ef707cc2e54f79841a09127acc2d106153d4e11285e89e970a8c125410d89e604327a4c02d003208b27a0c2f104913cfe10682489e7b1a2c3164f278baa17e2791c671273a1aea78fc68d061d3c5e8b380629e27081ca0d4aaf8aca15cc2b88aae9e231a9434d86a11aad3c1e50d856913313bfe06d80d70b8d3bd635785d30c4d3b965968c99020a2a9274ed4bb1d393b7e2f78ead8fba19b2753c0c3093243f274ac6971ef539ee1e0847108ad397e1c38385068a0d0272ec60f286139362fa864104e61b243704e4981f2155c8664e3f9fc2094c7724599896215542cc4e3d84d20a0271cc6550dce20943be87e305d619dc30249398ba2258c32a89389c6f1a0c33e868922a637de1518246910f143c28a851b1a191f260fb926d03e9150e2a189470a2624fa2a1c51f0a1a25721d3c8570a12214a105c0550416015c1d3888708563c5420f84291e8e109479f8edf1e91082e1d38e5d110e082c20f80b1013e137420f84251c6e10a402a80570a863c4c7a58f5929963c1c1278f2284170e9c72e8887041637dc3e44e3780aa3e846c34df78b6216fc20f805700aa37dc71b81b31ea63c5c75682531e4d38de02a80571c6d37de2df8055083e015c6fb8e379dea3bfc75682531ded37de212841f00ae01546fb8e371e223d0475682531e3d38de02a80571cbe38fc71b8ead04a638e26fbc149018a00e42cf8ea708de39323e4c41f110e0e9c2a1805500ae10a47a58f130f920944783454380aa10942148f3c874f3974443842508523dfc1d3841f1bee015c7fe8253299640b21d3c3a7083e3a54105813f110e0e9c20f8543041604fc44384251efe0e9c06f8e5d083e02bc02b859f0b7a16c47bc80c51cf640041298e491c7939ee105813f1cf6221a7bcc0571ef23e7475682531f0d3e160c8808c8a873e142a14f7f874e3974a45820b027e3dfa7c2ce7b02393dfe1d38e5d110e107c01280151efe1b1ca3594609eff107c2a083a69ef745143724f69807e3a9a7a1c18903c53bf638086ba9ddb16c498d4ee98aaa05ca76ec1af019645f276dce7d09b93b5605f92d29d5b02c4057809f0d9e4c3426e86411caf1a4c9364e3d835e037c71e87390ea2078c0f3818707124c3472b4e498b3e06bc06280af013e397c71e87390ea2079c1288389058e374494f8fb09c7b39949958eda9bef3e846fa43a79d5a221c214842b074e015c804820b027e397473d8df70b9a392471e903a9c93015c12990089bef221c1299296874f3ab4105813f110e39ec1d385b7084a10ac20f80571dba221c756820b027e3ba473d83a7083e10ac2128df7015e015c72f90e71daa39247bf930d04a63e2a724c13f1c923bb441f834910c13bb6056802106460d3c0b84e4981fa0684419818702fa392276ac34d10c10e9e20f8887085610946fb8e5d074e3b52774cead083e221c21584251bee082c09f8e5d0b720e9c42985011da93b767ff94b926613b564438429085602bc02b900d04a63bf2756c41f0162027c26e8887085210ac212909b00ae4024a5d841f0f923f4a733c2e711a1397e058809f24e5397675680c5018e02f44438429084a107c72e901d202e39547338f849cbb3ab406280bd110e1094215841f0162027c76a84d909ba397c2428e5d20b1397e72585bf1cbd3b5602c888708523ab40628edd1bca02bc04f9313058d3ab6443842900b2015c756946d1fe241c41288f591f7d3ab64438425083e02c4057809f00ae3ab46f08feb04a63b5480b4ead883e3ab476f8f5928b93b7e7d080b1015e027c76acee126193ab620f80b1013e3ab48358eb188fe1362756c8870416015c7fb8253204609447e180551e72037c02c94710072107c036849b07863ab439b8e951f3620040d78eed046a1c92756c0571fee3ae413790129ccb06f4280812a910f107c058809f00b2221c7328ead1d621c8c76a4eb180b2399475890669dab487c8304eb180b2399402b8fed002a008c12893771f793ab6105805500b23994798813f110e107ca609063288e16e4a6290649ccf3e84058809f002a461c24293c49ccb39944438e3d1cce3d647744ea3837a04a2733ce3d00b2015c8038253206d39964438059083e399c8568e951cc9399e02c88871cce522c7224e679d4616e420f80591d5a3a541d38e669d5b107c97594be9ccf38f402c80571cce4ccc756825320093ab602c80570862094c7fd4e678b7e52a2732d097085e42a2722ce45086610c48494e45a12a) (q (ReplayFast.packedGroup 6 0x33ca292d5c52b8614942878ca8ab9f319428789f6ab9b2ccc28b8b54ab970d7c1c055c98a4614bc50c55c79866145c62955c599f6288c28c8c9cab8728242858a2ea96f52dc16e55c1967e159c5af55bf82d2157aadec0a301420e12273c6a109cd2ea62b28571175156ee1528384ab731abc31455b786be0e32adad39f26e952661f09498ab6751cc37355b18f661eeaad7c6ab0dda14e4ad6c6370da156ae376853927cd337666e85650ace333a66ecd050ae23372a4cc3df191d134626884c901713dc6a4c85e889cf1f1c86584e70b061414374811b1ee156a60b4833c903f1a5c40f4e739ce617a2ad3cd470ad6344aad2d1c90989568e3ce87149ce71f947394bc38aca2f0aad0c5270a1a28a2acfc5651a6d4f969f287f8ab3b026c3eb858aaa37546c68754d78596535aacdc153034544de89b9506ab3315ec2be8a26ab2f15ac2b18d00ab2b561c3385243a48619c2ac9d58707191f763ee8670ab2344ac16f44cf84721812263c4c7099d563e11282cb293556361e9841cab17068c99081a4ab130ac4a1445118a22324c28a89fc8a5714ac651850f1405561e3818798ab0b0afc791558381ea04daac0d1630f4d2d5e5ab856b0ac62d0a295c50b0a4a28a2288c5110a5628625abcb450aca2d5aabfc04b034d55f61f885f6aaf7158c2b58d06aaf30bcc19d5557aaae157a493c341124e0cf2abbc69f194d55d615f866caae700b401884ee99cf343c2b88ce6aae32cf42b88b4aaadb15acab6556f814a166aab6c56d16692ce65a2857116713396ab68ce4a71b4e34a2b556d8ad615b46674ce59a1a15c4672556b90261fa43024cff85620912669c50d19a5336666c8cfeaad3006c01883f699ff33fc2b68563198d4d8634985d326c1559e642856d192d559635186e69c731a8c71c556185961a741754cb98ad632e2634c56b0aca31a29e9c06f00ea027405593d2aa23082c423401f80e2007caa94cb98aca34ea294d54f0675147665c851d0a52288c4438cfa99735584a888cb8aac7158c682556199ea343428b8c96aabf446c315514f81b2453a65cccb90a16349aaaec6970d3a1a645ea555b946a15945115559826a0c22aabc4b10b352d3eaab89b70a362d3aaabc52d0a2626caaaac56d0ac62cdaaa9c33d067e01ccaa7555180e201cc19f45298a5a144c29489feaa9f0b5c16c8032aa9b068c0d380d103f9552e24680d509b94596085916503c5552631986d6aa8f51d43735545a73e46daaa1c6550cd5550631686292a7f12dc88d553d8d26509aa9dd4d106be51d267fccff0ace3322a9cc697236e1dbe86a880d0cee1dbaa4cc675293125064a089629a3b15ec68e477181fe075c3b855378b0615ec69355359672159c5ab553384a63fc2690c6970d363482a98c6990d3634caa97c68b067554b607e88849cdb39b4171552b85a20de419d5529aa522ce42ba8a58aa5315b42b78a50aa4f341c2b38cd0aa4b1a4416886ad0d1d548e5d9856317692af6a9185630ad22af2a91ccff0ade2aea380c7010d6d4ac61af92b0aa170adca855521844a4ac2565c5731595336e2b2857119b5547e2b28571166d2b2e2b2856b1595337e2b2857119bd547602883fa9a47160c6914cd98aca15c42b58cd8aa3715942b58d3c9a5314346945519820226faa8bc67b0cfa189aa8ace290a0238c2536c56b14d91f6e3ed880aa6f3174434c90d48bfb17f42fc83f326f1450e1a89142aa27250417155118a1a148c651550f8aae1a3aa86c10313290ffe17182dd09ea0ffaa78d4f12189402e165900b0d71542e0ea8390aa131a6435b550785960b727cec3491f390f5e1ea83d6aa0b0d144875503868a0b441b7833c9563082c4654aad9562540c556856d1579540e2b7857519912ac62b8856b0ae62ac2a80c049011953fe5618575199d53f66218575151553ee15b82808ee30d7c3b854f9843e0b72a7bc22512c553d605b8384a49b493441454f3a2460cec0e58172a9e30b2c80554ef81120a12a76c6ab0c6153ae31786b8a9d302d41c24d1d8afa3472a73c34b121d5396105892c9253082c49454e3841623ea9e0c35f278152c6a5885fca9c30aaca6fc1cb070553760a99354a9b700bc00e8114a9b3158c62b44cf899e02e2a6bc10305bd535634886ed0dc147de8fb86b8a9a70c846d154d18d460d7c37354cf81fa054c0d35135a26a4ae2898c359236e44c495c54c9a8f64e369c68824a98f44dc37354c587da4fbaa5fc1c901e205caa5dc0d909b952e680586ba8ee31dc444254a1901a1adaa36c6330ba651b2a4ac10505c53a263198e88a8f71a7ca3d548b92c619b4a3cc24f0c0951c61bd830ca8db1aac313546b961e0d7c5755461820a040c4d252d58a424b528efd1df072118be317880ca8a304140818992a88f01441165445a2560e42a1dc01d045945261129148a86f0b14144490f8d22243aa18c0b303f950ae9aa91352355207e40f86b898530d6461454258c6218a431b911aa8370fb42fd53c580a2123a8a5c50d059604148a590c4a7834d9c86253b587e608ac2fd53a79d823b443718ecca71b203c8db52d38d460d7c96953498caa4eda999c1c101714cc632a8e94914f082c453532d85420b1a994cec91d1e169c7664871841621c298fc20b12314c6e21e92ff8c6218ea28ec51d0a3e142465452d58a3a14244ff52d38472) (ReplayFast.packedGroup 6 0x5796158824697272fa41b28b92abc73fcc1288fc0abc315ac2b68cd0abbf3fd4129902092e725fc4b9857912cd33ce47288ef0a1223aa4abc9570a12259a4f7c9ef19e55776a9e9022abb715dc9c655d7982a46ac5a655c58116122aae0c68d061547761ac91dd065556661ac835f16f1561e2918beea5ab0d641934a3386a6279a514d5991466160c5144511a5aa1442a3bca370af228c295ecfaf1fbd49c616d83cca26f013c08a500b97ba0d945c44b8186be0d645c04f939812160c6054c518d5a3142077c0ed01de1a3a7b1c3170da531c605280b503f931be31986ab0c59314616a830a925b07141c148dfa3560d6489a488d91de15f4475466fa26e53422d9c5d50cde17e411485f700a2193c1e485b3096601d41a7869311be570437086f3111a175434986ab0cca5154347803301da50fc07b81a70ab6071c9a8488d8b661754327866f0bee17e4028822911be0f24ae084b300ea199c05780b30066059c44648fb857e51da46fc3c9096601d41a7846d285e4ffc15382c7013e035c019898101d60692337d00b0b660d3c34985f50cde3a24938466f8baa193c2598667045608a42d985d50c9e12cc03a80af01660a9c337846b0066059c276888d8b36156a337d3ff19b116de1ac93488b67175432784b300ea00941a786930dc2402c114822b257a3e4c33785f7079211b42d986af0cca515463845b38bee0f24259846d2b8201d433380af0066059c2ad85b30b6e1074227888c8cdf175432784b30d26402c01292bd1f2608ac114821f0ca617d4ae2866727de19ba3ffc055015a0e0c184466f869e535403a866f11be24a43ff846b18e11ffe23683d50bba0b243ff8f63057e313c61f8c83097a1a8463748df80ea3144ac3846b18e2082c49688fb2b6a237a638c34f26ca00cc63881672bab01fc0d2558788da0f542ee82c90fff0b743ff8772a82f4d9405c807f282d31461a78075056e0a1403f8c5108d631c48e7c20b057e23ea638d5db0171314623683d50bba0b2415f91cf18a2159c638466f869e5354aea8b0b1dfe2c7c59e8b6f16620d6425e838d2b0e19baaeac8a700ea0d3caeb939f056e0a1403f80b92baa11acaedc1630b2200ccaecc4ed0ab5575e35d91b72b99575615f8b212baa4e32ae2c5d50c9e12cc349834f0dc2402c2fa8025257a3e4c115822929aa02bc059866505620acc31f95c52bad575658b8583162931beaea8c6eabaf11b401795d2abab160c26f55d386425562a98c6b7236e54c2ae8c6991a65571603a846b0066059c276855b0b6616dc20e8448ab6b0d641c052bd81164ffc23382a7058e02840f89416a0170d3c143828100fe492a7c9c02506fe1a4c1a786e129aa175432784b302f608a411583191f2617dc1e4846d2b82402cada8665048a3fdc809904f2046081c14d827b257a3982ae0c4b300ea1a142768033015e515433355b5869e175432784b3004a535434986e1045208ac7c985f7079211b418c900b0cca0914a9ec2531fed4046574836515f13e4e25980750baa3e4c23590110d0a13b4019805700b202bc10586670c6a24a449688cb11be0d94867501188d612cc03a85d50d26402c332860d0d1e0b6ca1f802126c9402e25980750cce02bc01981670ab616ec358943f0d1d3e4e25985d50d2611b401783d505b61a3c30686b08ed308e45734025869e1754134864b2a7a00940b48f93067e0acc0e992e4804b00943b48cd8804b1da4012834f29aa33727b1c2bf18c93bfe15f8b1e8ed354f42ea82690c9e01d4325834f01164ed49ff8465050e0a9c11482c7013e035c019816503490096a9e85d504d2192c32784b300ea114c329834f0d2611b401283c907aa17ec10f95d52ba257141648769056e09ec15382c726ca06a40d280fd02a63bfc28386bb101a451c3e782e11ec657042a79157162a0d7c5784f63ab6a3d8a77fceff0aee4e34a93476984d21754325953d0d26193c259846d07aa0f242fb95d5069e5744ae282c90bf61acc18c821f005e009403a8453050a01fc3b48269069e402c80855c5869e448c19d81612459402e283865320160cfc1a883810aca5712805c5070d7620343e7815302c2159405c86652aba57142a78b4120162ec2ae2d4b916994046283865304d20d3c80880b902c2448c19f82c906a20e047b150118a0e1aec406914705660cec16495d30ae20b745a14f63a9722d7a3b4c59f0ca61da47b1833f02c206440c980b905161994aae86b71016432c2b29011027642ec4f795c529a22722808c323203e4044aeb825f0ec61d327b1c2b322124a649b285c70c6a13623b4c59f144e0c8c0bd901f20220a3412f876922ea1d4caeb922d035605840ad8f62abaf05ec19f904b03223e5c1c580cb03620792aeac269069e0b442ee92990675574ea5c8b36aba31acca9e86930de64daaa9ec5d504d2192c32780750d2649b4ae995d10d2649b413485d50c9e192c25995c32a7a1a1c03a834f01164ed49ff8465050e553c87694550c6a17d426e848ea5bf0dc496f55d3ab860d3c0b48f93067e520c88455d18d2649b466c55cf82c20cfaa9ec075069e448c19d816102d20dc405c802508da54f41d093feab870d3c03f82c50509549e66f952699e7573c62e49efab861434ae1852713dd289e679850d0a4e289aae2ca250a3633f2ae1cc530a3627b2679ca1b0a36))) (q (ReplayFast.packedGroup 6 0x15f446d8685112a4dec47b87fe9fcf1a147f3888d11d53f9e342896706b223ae43e937b11d53e6634a8f898d72205c7c0c79b2945230642188c1046d250e02c80551e5a140482348c1918222c247bc67b0d0a4dec47b855b2356054c10f9355069e0964a65828089d3037c274850491a3240c1af88d090870764421809f015a07f435980b100aa166c4a1831b1e433e6479b49439e4202b40ec86b300ae008440f83512ba5210e79081d91086207c1af894310793c860ec809f015a07f411b86950162015c48a859b10be077c7c08f1d84a647da777d0510c06411a746c16906920cf24a1c6af2662216a0ecc1d9128608da4b9c20b123507664b9854303b1239602b8055201a0b9c7a648778f0622320ecc0b1015a166c0ec823712e651fc43b86af0d66016402b80550042005408a853f201a3d348558eef027e3c2c42d48778d0a15ac466881f06ca23949bd856f10ed250e2b585631285252e0828884911b0b3419441d9929608dc4b986951e42259c0ec888d059a25f42968f1d23290766790895b0aee252c4b986950d0a4dec43e8237015a027c02b8021002a25f408781f70a5a03fc0ec94eb04a23a327a2c57d28fd3c8611b857d29013c76081893e9297252c11b4f0b8c063a5276cc11d118315f44604e85818a0784739d1a100c531be2b5895292e725cc4c4c95312ff15ac11b4975846e25e405880ad0b362594b1d89530042005442e81150a7e040c7774973823a520c377895b0cf61a144ba855a92b708dc4b9857d0af6256a4bec85f0afa214a4bcc9890afa25924bac0ad0042503c370834d02e12576468857d11b524e69ce86b69243016402b8fed0a023fd2477c05700aa234e3458683061d22de32a8f44905f0154742462b859e0d4c1754237916e18ac1058921046e24e431a8975044a20bc4be953912fd08de417897d0c5608dc32986870d5e234c4bf887b070223bc1a88947868e4d5a49cc82f12fa22dc315805900ae18b4a2a85cf12ea08942a18e72905f082c49088b70c56016402a801500460474417863712ea08b41128f0b297a3f42417c5d300b2015c637462b846e02c40578666846f08dc417897d023a25fc10589210c5625e432a805900aa24e44ba86391eaa52f4858493992fe082c490862b12f21a7c32a885726920d444a3947d1db224e24a3c05700aa0c5418448578ba2208c41288270fc21f8c381948a8c57016402b86370c5520be11b882f12f225fc34c86b71016432c406914726920d444ae88b710ae46c4081894692bb23bc1a28909a6be09a4a97482f80b2015c4bf85db0c621abc469882f06ca2422417c97f00ae016434b91b710161de42ed86310d5e20348a3882f12134d7c477482f91a60b3c1758251235622da11bc0af013e242416382bf046e25fc02b80590c56082c490863712fa46dc40590cb12ba176c46986af0c6108de48482bf013e02bc163882f12f23c747908f8912fa18fc34c86b710261c0c2a182369f130afc02c8055023a25fc32a9039297a3caa790c97912120afc04f80af058e015c7f3865512fd08de10582bf1e3a016402a8237204e40d47909039088e52a4222865720663e2481580c9035e050c01e915ca04f180c3364f1d80b2015c82190370c063f924aec2e5121202bc056805900aa25744bf838506be3f4c81385011e3958ee2a189530a1225f2b1cc6232bc924e634f893886db06dc1b65637827a58da7bdc08b09192b2e3788f7a957b2b2c55e4e3d868e38f2852c0c12149421e21e9086a10302fc8404e4d88863932929c14124a544e60d69138a67b06c499e531181aa4c42b1bc1af2a6d4cd6217803d00c5468e0a191a30852445c3fa800f00064cd2a22d445236158d616282c3017158ce02793148223013c8938110ac63449c89b5595857e56541c6562f820a46c2b16c6530cd558ae02783f6ac534d9c35b5627854e4ec2ac8d5912be95896765813f1e6950de03f9436ac4701bc03a848cac4301c403a855eac3f12742a6907aaaab1a1434380fa803f0d240388073014e02a4972801eaa6b5554a9a560d9d26157a623d60d188e15c462a561d86b22beab0dc68b0d060c32b0cc7450e191886310868eac2f0d340f981a893830d644e05567aace15ac2b88c88ac2b1abc31656138bb208a42fc5431814650c2b08c1c12199583e0d481a5190703ac8e34bd797ae320aae8c2511fd13c4678895d0a98f0d64a6391aa999314b466442fb85f61a3aae3d5c70a1a148c61a551faa3e2d0c2b38b34ac1b15942b38c42ac070b34b01560b82a60caab04d609183a159c5ff56098ac615b45fe560780e201cc1a055e18dba06a2673d5e119cd3a4e03a8e92ac0b074c19e560386b20ca2b00c56b0ada310aaffc35315ed57660b395d8abfb166c2ae55fb85420a9c32555f980a217da844c043211157de0e590cc9d270f240194d3b9a763a4c0a18e80aa6f037c0954d3b827e052477d43d587aa11b22d9c5d50b65347ea9b8d1f0afa34ea9c4c2af048d41be3519388986314048374bd798620d4c5eb55f586b20e3aaf9d04b20ea1b8c83c55f182c6156aaf7c6852a812e4e35795e70d1d2e065c08b92aaf70d645b952bd8072018a7d7d2bd1f5e3e92a8dd57b2a3557b618795eb81ea1a3aaf3c2d32bcd1ffe02b80af0ffd57a62ac90cca57b095495e45b38b66192aaf3c2d50065) (q (ReplayFast.packedGroup 6 0x57f605580a700ea01c4afe568f852e45eab46c02b08395a2e343868b0c4d5a2696d864cac4704fc7605591859a56429e9d3d307da588ab03c2d12c0d5a1e039807105a2448a79ec6871e795a160bf81e2ad0701cc038967ead0301cc0388347067d59fe1a2833ea48320249209094acfb0b1c141567b844a18bc8db5679806200bc16d4a7facf229fc2b58a78acf315bc2b98c0cacef00bc27590378abe40dc2ac54f58de6166c35694f4aceb315c2b78a8aace70d1c13882a50682072c05c4ad9958615ac56c56718ade15ac55f566facde15a42b28a78acdf29f42b98c0a84cb0d1cb3782650a5159be019816f2aa559b622f858f0ab159ae161963509a2117c24556698baa00bc13482d926be4b2489184b302de11b2b33c07300ea4b22b32c269068e38f414380d3011956ce1ac95b32be9598e9e78e370c9559861ac85152be94a163498dd1250a374ab2cd6591c0d597e159864aacbb12cc94c565b934e2724082898eacb310a470151058aaa4412b2bc0c9018e375ab2ac2251a25594e25884b90c91220634e8880aca30afc3ee52b580a24ad41fd564b89e2592ab27c67705b9592eb258b410d2633dc348876f19f5593634986910c81592e3498cf7044a2d023e5c7a50f9559263498d09044a2d12b23c1692a05491692288d0a157120406a90aaac8b07cc2e4498784d2261a3afc75f0bcd590e2cf84daac83120c1fe563f890a4d32b1ec435087a37e2b1dc0c92669589e561810314bd58662938a2a9487290c0818b6aa8ef26cc4cd81051431380627e84fb1c0128a65149477147958162ed864aaba708948fd44cf8d4e133aae0cff71e720b9c82754fb86a6430c1c6825929f55636185830f039e57b409a553984ca448aa87c2250edd435610f90d4a97b12e4b1347dd8fba17ba7d0c4671f413f9625c84b1267d3ede0e696049f5b3eb412982511f6d3eb67d682551fc952a62d381e4a917031c146809aa90708349a5516581be06bc8b2543587821164a1a83e4a9030d941678326a8ff543c1a04f578d3a1ada721d47f1eae390aa3fc1871c8551f66988a430a1e345aa3ac6852b8151966408be706ca2e42a2dc1b1019a1caaa2cc4a9083544f6861835322795156a3993fca873171406c85c8a7a34f444744e439c9605f47214f5783063d5a49cc9390ce14e7601d8062a6af094c78a5331829e050c79a52af8496091c17c9152a54f00dc03c4fd188563f4294dc0e7025549c60738158a4770d340d2519189621554a16518183960cdc992516d835e050c742515d8a8e05ca855c4a709b1423e21a8414a0eb0f0c24d8408a08700dc0314329859e0ca281bc1cd02e140d60e88138a06700c40179270a06306bc818923b025140c609e8e22a0573fb41739046a04f1e8c38f500d869e53527f3c6ed0b993e6606692ae9ee3174c31985f89e9b085415482449e8b12bc1e7841c9e834d2415f94749e170a9c91290ec9df712943304ed988ce157a769c2b104951dbe3b786731ee11dbe3b786b69d2312c423647d38b1605643a287d29d07161404d4e8186ee0eca73bc7e9104d399e235855899e74d248c8896298df014474949898dda14e4368497d8c06419a4bcc1c100e203648c04975838a45b24b3c6172615257601c80e102fa03144adc1592c32018a4abcf41083a563401882f90491250e0de84fb2a6d23de250943891d7125427e943891cb01cc15480b891a3126c1e18406918310d4960489581c206b40ac48778b4a06cc8a2484381e24002397c0390e5d0e5e1d183970dc120060de929a8d8f03542538481011a007423646958292050c73b45438baa192a28ac8770f2913fe7f982e72095082608a8d3a83b31a6c771411d83b20474359853e83ff031440080391e2d077e2ed935e823b08dca2c8237023a3b6445e411d92ea08dc7a2811c83bb0b9418e41d9816202b42cd81d9046e01547d181dd03be07fc104885d074f25f408e42098a2a58920ffc96510a61b5437786ea83bf01540ef88530a5a58920efc0550a2658944be907483bb3e8c05880ad0b3608dc02c805700aa52040ee869703be4dd440590cb28b615f48d690ab201a3d3474188e5053613fc78580df037604fc0948209254d077e2a181dd846e52040ee81df0afa142408e895283bf077411b893f0a420e9a0eed4811f4601540ee88b112ca24fc42981031d0234ec056809f00ae214c0fe810307360c547698e671d5d077611b857d023a31ba0ecc1df023a256c342948303fe156c0a9937b046e1ab44ae81dd0b4a0764359869512ae33cc8d387830f2a57d20ffc1df015e02b40ec86ad070a04740ee82370b4a07fc818897d12ae218428a88d11d21077e0ee854303ba58ec4b241dd83be04740ee898883bf07640ee8695046e02bc05681df12ca1ab41c2895d12ce0d7c363904b0d8a423a363c1d9046e02b404f8021002a1b1c08a81fd024225f20efc1df03ba25e411b41df83b2077434a86ad046e15f446d80ad013e01540fe897d03be048c77c86c71df51a5611b8911023a24542be890283bb0764a32884312b61a5411b88c10d7220343c188430aee0764342855b02a63e640ee889511ee23ac1a9888c91ef076442188c10d0a15dc2ad81531f3208dc0ef81dd112a0b9435980af015a0c6c419937b06fa20fc1a98942912b08dc2bb86950d7220343c191471fce) (ReplayFast.packedGroup 6 0x488471a8e232e020bdc7bc563981665b1c17283012442050c0308e351c325c040e081c7041a4f1c9c88e312c7217fc71488010a02128439f87af08155b1e0598245041a0c0491097011c69255e2518e34860306ac0598301278e4f3c1258e1b2e02387c17282552dca38d403582991c423854711972105e64c344ab8e2d1c325bfc06481c1272245ea180ce33035602cc2ff86110c2e185471a8e2909465b1c70a81cf0392070c7128e171c320a7c03480c5266e45bc713918f060209147a6820104b6387a180c0ad014e356412096e5060204c49b68e1aad8f38cc3088e350c2e38a425197272d8e38c40e981c72e295c9e05080b3048a083470d82551c420b1cb90ce2304aa38841d583992e2b255c70c56c79c52140471a85ff03560b94096873f0f5e5c8c206805f0016003c8bd829f05325b1c7125119a23204b2b80ce1b04aa38ccb908e20a4434884b66ce2f2736053c0e18e18a4434884b808e18a44302cc0a18e151c464884b8a8e1ca44302d4b938e330286385471186cf2e5238a406281ab039e389414f81c91c2e01a439287a92442150420f84452d9a1022b94c43f0a8148862ff8603244238a2b80ce332e02388ab93c4a52e4e38c40e8939aae2b0bdcb8a57278946126424f8e291c5a38acb92c43b22195c8e280840aae0302d405080b321ea38843348e2d2d4f111c90f49579c66031471281ab016635644ab82e51ef209147a6824b1c46386c10c82171c3e185c30a861104aa1a3c7148e351c42128cb74870f273a10a4716930d074a0eb486849579c66031471280b51ab25a9c70d82551c42388cb908e352e0238a430b8956ae4302840598611058e4f3c1a58286ae0306ac14f84a32e02140471881cd1c2e4e44034917aae0352d48bf806b0016387c20685ff279d5a9e71980c5016608347c693c71c5217fc3088e3509464cdc9c78e269cbf0b941224125842a387c035820d1c363854b5382af0a0238c40e982010bfe5c0472f8e2b024a5c7e71680db2e3b09547104e5f8482085410b82af03a61c9c2aa8e5eae03386c70a85011c6208040148023017212ac2588e2d1c5604961e1803b24461bfc3d381250ded5a9e10a8e1f041a386c018802900460a6471a9701221238c42808e290c465a9ab80c2991c6a0a3471097032e015c6e0e7813aad8f5b1c70f571985220a7c7108e3501b612b491757178852032424a82a31fc2385c03497130bfe18442048e350f525c541818e25053e06dc3925715848a00b409b571385464f2c12596e51c355c4606b9258ae1f124c9e4c3c108b119862ff970d1c5a0aa470f806b054638841588e3505164f2439087d90e9a19840a2c0b701661b8c718859b0b3e16e42d88e191c5e0e2c0a281e6ae1b0a8c71082b12d9d3f560dd82e700121c948ce875b001a08ea004c00700123f52b85c28b05460a9470e8e25040e0b9ca11c23b0e76508ab84c38b0e421d3439483b905ca0bdc9a1927d1c2a0c8c70b814322f6467c06e96ecae0f06bc0d897059c2a0c0c71257038c2238caaf5c0f32bd55c0606d8e2d2dfe094470e80a32e0638a4b808246ae07035c70c8143035e01ac06d8e2d017610a48d18501273a38c4385870f0e425ba414c8e25259e38d2b80c031014a1072b7fc493092a5bf67158f451c513f3e1cc8fceadf7050cb6a56f99c5a5bde21e8e32a543074c32292a0adeb388c8f88e1aade717fc33356f1885210ac71685b11c5d5bbe19196ed82f605c2b75c1b105221c82b74c06b052e1c9291ac28f052a388491a8e1eadcf12b42d8859aadcb094471182f71c394db61e6936cadc7388c17b8e14adc303c409a5215a42a079ab6fc6671c695b7670a96db9fc2385ab5dc1bd03725aec70a56d98cd23882b6bc3991c455b5609d8e14ada7472cb68c3ab1c455b3e3348e34ad9b0efc71356cb8cd238b2b64c2f71c455b1e7a696c585e6388ab61c0f127715b061a481a8ad7f4f3c70f56bd84aa386ab5dd3591c2d5ae60d581388f0b1e1444653db8c1a4f6ab5bc4391cb951961a7807f0351426e212842921354f86293852d1a11390e72193e0985330a463d4c2fa8ca30bc1a98bd4ad6b2f4463e835318553be677c8b8f06ca2f9277cc35f06b22df25bfd46506be0d645bf4a33938228cc4fc49c19382274a5ebcf97028e3be25c0cb8117ad5ace8628bd09cdf051c0a6814f1cdd467e062919ead630d1c4e156afaa322892773d6af1dce11d471656af88f211c471556ad896e5ab292ac69324a95ab6b1c862300621072b47c06b2d1d5aae29f8de6ad53384c70186031b8d5a8e27e964aacab01441fe51ed817a47b2a69c69129a5495e025869324ad59263dd96418f66116292bc3c92c813806349801b24ad37fe34883211add3626b258d478d22351c6c485090a262d2a6c4cd470d225a8cb244d478d261a446c496490a1a08946a34d898d261a4428485132ca935d66c48dff1aea3804b2556a7896e1072b52c50d19495a8e2868b62ad434f3c9e58286ad3f1a4418c8deaad3b45f4a5a9123801e101a7e1cfc304a23fda4e1d12303960cea4d0c9a11582040c52e49c19382270aa8cd4612a322982b4dc21f1c795a662ed94ecad2f03dc0b8557b86be55eab4acbbd182a0d4c62f4c1b98362f041a98c66aaef1a84abb5693803600c41fd51fd809e47f2b48c5730aea3332a2ad4551fa5))))) (q (q (q (ReplayFast.packedGroup 6 0x5a82818ce1d051e38840968027051625d414d8e25004202e414a8e1f058a4dca4bac0211c3a48d471682951c3e0a3c710829b1c4a0a7471a8091051603740968d59097238c4b94838712ea0e0c17282d51c320e241cc86430b4e57b418390311c295ca614e8e35096638ac25b8e29078612e471882951c3e0a6c712809901ba0c8c19b8e170a9a42543a587b708b948d614e8e35025a12b491a5727837e5ae417a8e24adbb06f40dc96dcad9b01642d18507092e03240968d590e4a1c8438787b9266a206cb66939b08de01d41e784af21d6151c20e97270272182400c84ed17255c9e2d180c9025a567427d81351c295c5e24c84bb1c563b9cb6683c12c915c56018841d1e8a106424884b51c5638c4719843f087238bc71393a10b460f04b24881aae2710f49595423853a14043019422ae031264251849f1c5a38a471580750fed5afe71082b11c6618449e396bcad5b18449e353cb837603240a193cb2dca1c2c38787a50e6a04a4003800f2db638d4b568e29092a1fc4b7485ff2d7d5b960648d59266a389c1e68063083e10a47148e330c2e10629e5c1bb019200040028003007604a470d873f0e724f2c3d785ff0fe238a43118e352db7126414f8724ada7387c035870b0e425b4671281bb1c2a06dcb6d5663825a04d275cc6030811181e03a86071c6a3ae470c8e291c4e107c25d844b2da217fc30196631c395b461df849501924cdc20481430f5e388c70a9717206a3f8470e82f51c2e0a74712806928b53ae625d812d01ae11242da96d103f9181e7148e2709760a9c22586072da63862303c4950192356475c85ff266e050c70a8055241640d400c802f01ea181c5c94eb9807a0efc24a80c90c8a4b3c70f8e2500d606c414b872522de1c3c99a81431c2a5c4c9058e1d01ba3ae217dc2d501ea0beab6fc60f1e895b3606484bb1c563b9c24984c4a34b0a9c8d251e3877e128c21185ff08121ebc389803d2d4238648f18e1d258e3aea8f1c03d077e128c21185ff08121ebc38987a90a0e478c71080c704aa018c70d939b23e20bdc7128f4d2d725ba470f51e3884600f4b5091e31c315a86062932b829e018a963c0db025a356470e82511c46386c1d5928984f24a22910c13905aa03d4b7293611e92386a8f7c29904b90e962ff83a51c3a3c5e15182c706965a821d2c5ff0c0638d425c90ec86031bf4789412d860204b471683a51c5202d4219842f2e0238ba180c12d1c5a03241d28e290602387478b8499092e124c71a8e311c5607440e981cd038e0f3c70a8e251c2e38641738143243a445c71987112d6e3fee99a8e269e2f3fec70c812d1c5a03241808e1d23de01a400080071c2e07240e58e151c4a050c78b932aa3df38cc7fd8e19025a38b406483a51c520c0470e80b5244238d4307930b1c4e47bc14d82951c4a387c0e997150c8a38c499a8ee70b4e4b1a956c7c1098947be05a83a51c52488471a860f2616389c0968e2d019206ac392870f266a388cb66843f23dd48860968e2d01920e9471483011c3a06ac05a9221053a1c9438793351c4e4a961e392ac9ff704b471680c9060238740d581c30382071470a8e1727223894034829b05ce45ec1298e23244238847fd8e34a3d710fc71943a5825a38b41808e1d035602d40598495074a38540e781c903a2070c7128e171c62386414d8069019a1c943d4842923d64a9427c8e2f2dbe38d4b798409077e38cc2228e26adbf04b47168429060238741d28e150386386406684950392385c03481ab039e389414d87250e1e1ea4910860300c6001420452a5860238741d28e15039e389414d81ab0392385c034812d1c5a070c70c80cd0852125439287a92dbe4a9430197271c694a962048251077e386c7118e33254a389ab93c0b501665bca8f5c3011c3a0e9470a81cf1c4a0a6c0d581c91c2e01a40968e2d038638640668429092a1c943d480b5016647aab90c42125ad5b7e0968e2d074a38540e18e1903a238c42d38e2f0b8e109c27c8ca2a3d7102c84985ff2dbd0e960968e2d092a0c0470e81ab074a386406691eb0a0238c40e981cd1c4a385c9c8829b05ce01a40a1917aa3d704b471683a51c32204624a80cd23450e960968e2d092a0c0470e81c1038e071470b8e311c4a0324280881083cb12840f28e28825b0c0470e812d1c4a388c98b8eba83cb129424e8e352e4e38aa096ce33060238740d580b5014202cc14d812d1c2a07240e881c31c2e38c470c8069018a07948f58e212e425ca43a683a4ae5306ac9de87211c5612942508e351c5210f4b93c3cf1cb95c861c4930ca3d70c0432fc2531c390e960f3859f0b4a13742238e2e83cb04b470a81c31c3203140e48e1700d2074471883011c3a0a6c71981ab016a02846ac96cd088e388c26e86cf0b3e5ca471484a101361d4c1d28e21071606040f243a5888e02d405084dd01660e9473e412d9c6602d4050812d2d9a050c223921f1c3104b61808e1d05ce06ac05a80a10166356432f91eb025a385c0e682531c62388427d85011c460e947178e2908763b6a32fc3011c3a0b9c14d81ab016a02cc39e911707721bf412882531c363884711930d21ea09bc1c48e191c3e0dac062806b040e3c4c32f85ff21da38d2b8ac1c5039e38640a18e14ae034d3c71356ff88765162b63d6c51c4958e630b824686030c04b1c8e150166) (ReplayFast.packedGroup 6 0x3f3c712503582ba38d402e8e15036a01a40498e290c42124425984b9095a1cac7158e311c5a1ebc1e185010852101a6fbce21028a197a0aec1451c3a017470a8df702ba3884063903505ce3bb64108e2482bb37dc05b80931c52051470e860300ba38540da80dd025a0a841528e1f1c4a081cb85832505ce508c27e9003206a38c4717875901921d147168eed02b937de0498e29028a3874301805d1c2a03740108027025a37dc84a80bb0192031c0ed80b91c5a388417384ab094e38947118e311c560e649499240a12b051470e8ebb00ba38540a28e1d206a388c1738e251bee04b44ba5035812638a4251805d1c2a06d431080690e561ebc39486fd028a387430180dd0c0e45ea6fbc0931c52128c0a28e1d0c06017470a81b500d2188406e82e503b61ca4395917b0dfa1ebc303c23b0022018420441db812638a402e8e1501ba0084013812d0176032405c8e2d0956129c718913b1c550516016814503b6031c6fb8e2083b70514303802d212a0aa415782a31c3e389471081db206942560a292349ff712ac2d885948c0f024c7148021004e04b425184a1092a38d47188e2d05624944b5f4145805a051415796c50489051602e81532aaa00b40a280c9018e38b471091bb05464c3416a830d0756031470c41458bfe3894719860b0c223fec0498e291c6a128c02e81532aaa38540da80690c4203740108027005a04b4394872b0e4246741dc87af0e9a140427e8e311c5e051484a8e2124a246ec71682d5061a1b3c91185411c561114303509580ba385471986111c6a182c7fd80931c52128c0da862100d203748ce84fd1c5e14047188fe5025a19a42cd85b11c5940d60498e2900ba385403481b501ba18848ce84fd1c5e14047188729077245bc3a292e9064a49f40bd933d0712499470c4145836a0aa4151970d1c3e3884716814506d93fee1728f4d0c95189607b80f90c39024e02e8e150126189470e8e2305ce3894172812d1042094c710897587320e12410c2a51d75189631286171c651d7602e8e150042009c096875c8c4b00bc312841c8ebb4b7406d8e25245e0b9c70e462580ba385431080dd005e124425a84af095238c47158e2d037a01b4064862522fa208420c4625895238b4064805d1c2a124425a8e31037a18842578e2b00da1c843858093005e048c27d84191c5e10dc7fd409380ba385431080dd005e024c24884b5095e12a47188e2b1c5a06f403680c9233a13ec717862523d61062312c093096a38c402e8e15092206f42548e2d0192037431084af1c5601b48ce84fb1c5e104c711875d1c65024e017911b00ba40d488b8711012638743128e212dee38b441080c7266a389c4b38e328c4b00b40968625054625d2049d035222e1c4412990951c42024c312509580ba38cc21f843d08724e6c7fd8e2ca06b017470a9035012e06d470b80f701f25be43128e21005e356420e86192d9d40d602e8e1501ba04a4410d1eb2735189602e8e150c4200bc41082a3054a0a8470e8e251c3e06ec03586250e4a032471696f722351cee39d8f129043017470a862101ba00bc0108027025a356405c80bb01ae38640a181af025245ec88b806900021c4470b806301ee03e420f88211c6525d6b808e350c46091a3ebc2a3005a397a312c75b25223c4a0edc2e5049101760ed805d1c6a0d0e1588e1d054e3aea02ec62503b603c470b806901ea03cc3108d590fae3884151897500ba38cc1a191131c510d0e251916f0192031471692c71c3101764ba81db0fae38841518e1d01e2385c1528e250542387c19280f3068618940348621244245bc81a8e290c0601744f1503583b602dc017841c92eb03c470b81db0fae38841528e250542387c19282a31c3a081c310918f23c91f5e1298e1d1c460bdc9d0462583b602dc0788e170042009c0d681b71c32389484182af29990bd6191909483b7009c010812d0fae02e40ed8e250c4a38741298e211c460bd41cc95bc90334c5c71147d7814a076c71286251c3a094c71096d7058d076e0788e1700d218840db81db04061f5c24884b7097212cc3958e291c6238ac3db854d10311f5e0ed80f501e635643eb93db1c651fce2a3859c8faf199c0ed42038042009c09680bb019202e42568e2c83b703c470b81b70c4a387431080dd0042009c0968e35040602ec06480b91c5a12a42558e291c62180c37181db0fe63bea0edc0c91c5a12ac71884a71c56153404991750fae05642c6817b0b3e076c88e8e18840738d44ba80f11c2e01a431081b70c4a3874910872b0f6e1ca43ec802f040638c481a86031c5238cc7a284192e2638ac21c8e2d0a9a39ec71350358dc6188477d4203a44200bc9668e29206a189470e860301e2385c0348621036e1ca437e82e51e2608ec70f820304a65b1e70d826f1c414886251849f2df925d609692208c4b5b244ba461d8c3a189434753a1825a04e291ac02d048d25d601682448c4325d4145802d048a25d43108e35053e5b1a310c975051600b4b8182468c37186c310503184a2386a4bace1d052a387c14d8e2520620cdc4ba829d1c6a04b491a8e31254213b42ce52359c3a0a5470f829d1c6a1914715829b1c4a40c419b8e1706460a3c710802712ea00848418e19246a38b404c80dd005e153484a87470e961c3c3db845d08b600141e193a11c524d3ca9f8e2f083e)) (q (ReplayFast.packedGroup 6 0x164004812d04de48cc029840f2e2a44421d2c9671c3a0b0c3fb8e2d092a0e9420b8e1f04de40c220bce31019201ac14a82072dae38940df876486d7259c70e82c30bfe38cc31e836b1c52180c71a82511c3609bc87684b325910dae2ff89671c3a1fdc716812d0bda105c25a836b096e38d21b5ce311c56124c03680c907120a74b6b8e250dc606fc39483b904720daa20bc059082e02e23fbc5ff1c6604b402d8e350c0638a425487f7087a105e015841692cf17fc78b482da2a6091a410c39f1c3120061378e1a8faf0a4c392475d8eba05c239dc49508424a2a37bce35096638ac25c8e3100da0324248820d042a386c70f828d0dee1ca43b5935a8def5aec0de81bf2e09188671997152c71079609684b503ca0a8c330941083cb12d4710841d00625794b6740939c46079471082a3052e01ac37b9707018a0b9402b812d05ee188470a8e2d012645fcb47939100e249743fb95148127036c151812d09225c0491780931c69079614b806b0dee5c1c06282e500ae002409682551c4638cc70d82f72e12083470a84910e76200403181e51c4e01443eb48018922015c0048035007a389c3ebce9312ce38ac24d8e288e770e2c385873b0f121d76191934283cb107c21281e51c5238c430b92ca8e770024096870b0e221e243a9927d233e5bb470b46f782865b8a330cf4b01ae386406d8e2d0c8f388c310c2e505ee0bcc17c82f11c2a4f2c712460789460a4c06386071c3e01ac32f8e2f085647c479f8e2505ee38549cd84fd03765a72303d3cf0cbd10162ea85fa8463387c0d896e880b708c402d4145836205121a1c2b10c225042180c0d9095a5a9a119c3c72d6d08c66ac82a7105a388a0edc0092cc505760d993bc828b0e2c0f3412f81b6469202ec12f00ba38847118d59299504be049812d00b60a9c9284093801200a400b802b00ea38ac719849b1c52183c21e943280bb015c32f405b9c42094cb5f8e1c801304b40138021005e024c71481451c2e002424884a30942126c24a8e351c6238ac716855508da16641a184d08013051470b805d1c2a188406e8021004e04b40048e3100b604bc1188e3502ba12e405c81db1c5a0bbc92e8e191c42050c76e41db846238d43238e1d001238c4010802703b63864a5e8eba83b704bc0048e3103b6016c0498e2900ba468c70a4231801238c409781db00b6051470b80931c52017470a80210fae388492e8e2d0462468c70c4231825e002471887d71c42016c02e8e150c8e38740ed8621012638a43018c30825f016c3238e1d012638a402e8e150c4204bc1188e350c063f54776412f816e016c3238e1d001238c40498e2900ba385406e808f0192031c7168e210eba0a9c150812f1c6a387c39e8603060108c602d86471c3a017470a862101ba0acc1568e251c3e06ec173924680b7191c70e80091c62024c714805d1c2a04b427e8e2f00b6032406381db1c5a388405b85b10eba0a9c15085951c6a387c3018f13295e198202dc0931c52017470a84fd1c5e191c70e80091c620084013805b035e06ec70c8e250b6a08c41298e2127620e7c6384231816e1e3a02dc6471c3a016c71288211002191c70e82331c460b9402d8e25028a385c310812d22de463c11882531c420e648a8837d1c3e0c8c8f24233801238c439d89751c6a057425c96f30c0d016e0498e2900ba38543238e1d0c42037417389751c6a05748b7917b0c0e10143238e1d01ba08cc02d86f68c0f017470a862101ba45ec392875b0f52191c70e80930c0e38a24bac73b0c8e38740048e31028a385c0498e290c42008430188010e4a1ea43ad825304763884008925d081210a47164801801238c40a28e170042009c096806d1c5612c42aa872701711cee39d8e210faf191c32f473b8c8e38740498e290c420a9c1508e351c3e180c035915f1e25191e0048e310c8e0aa470f806b0c420a8c71080c700ba38541578e2503761cac3db8661016e04b42ce4661828a385c0498e290a8e15548028e2a8c8f051470b80f9005e00640108027005a356412282471726182c719430589721e3a101c4b12209076e0108027025a02ec06480b9095638b2004c02d0012387410182af1cbe002470e8203055e017470a81bd012638a428081451c2e03e407b862101ba00b46ac88010e7e1ebc0ed919d00d601b40058e1f1c5610342ff824d0c8e0c1434741db805a076a101c0091c3a00b471282030cc2031c71082a303b7076c2ff82468cc338940498e2901ba017470a8203037a1404310919d02ba38d437189688407002470e87d71c42031c172805d1c2a06f401682490cc20912004c05d1c2a002417389751c4900261298e21012638a41018e350c061cec02e8e15037a140431080dd03b600248ce497584a638840498e29040638d4301873b025a0b944ba8e228e77024c714805d1c2a037415082a51c3e3894173873b100130c67ea8e251c460e648e5420384a6388402e8e15037a024c7148501028a385c31080dd025a0a9c101815d233a30c417282e71c3238941cf80d706fa05940fa4c3184a63884153820300ba38540de80931c52140431080dd028645f20aec06b00da387c3228e2a828b37dc0ae8e35028a387402e8e15036a01a40498e290c4203740108027025a0a9c10190350172035c06d8e191c5a050c24a8e23186245ec71882e505ce) (q (ReplayFast.packedGroup 6 0x12647188e350c46079202ec495094612847168e3500ba38c2003c20d00a6028c1238e331f1a18444ab8e288007001c0018e1d00135b140ed8e1500a602ec05182450496456c70d82551c4238cc06d80d70c2e38b470c8e29024a468a001c1db1c2a014c05d80a504a609447108e331c36036c06b8e2d1c32050c0d783a50e421c9438587a9266a00247138005000645ec11c87f1254a38a2004c0530176029499a80631c4e10cc2148e2f269e38a2003c1db1c2a014c05d80a51c4a06ec0048e2101b6035c7168e190286001c70e82e704a238cc11d8e1a800f002471080071c4a085e8ac8e1b0076014c33081db1c2a035c70c814301b638b40dd80bb23763d3471982171c3e1854b74870f2dc90026003825504a6002470d820d1c39002602980a304a6091470e40079c4a014c04f800906d6387417c806b00da387c7158215000e389c6378e1b2e3e00240358e1f042a01b47158053013e31bc70d840f2e39080e2da8202800f0be4003800105ca076c70a81bb00a602ec1778e2101b6035c7168e19085e050c9e6806285df0be40348e1700d6387c00382e503b638540dd8053001204b41a182ef1c32050c1c5812923b61cf40bd83b90eb90d0e7198343279d0be617281db1c2a06ec02980bb01461c84392874d0f521ce420b840f05f2388471382551c66386c7c693c71c5217fc39d441783b638540dd8053017600240968e2d05de036c70c8e21243a0e2c99e8e172dde467a17cc053013e02740048d59081e388471182f105f25af4106936c881f014c06b841686d70b940ed8e151c4a06ec02980bb014a0dac12882531c3638cc71080db1c5a08ee1d287210e4a45ec385875b0006003499a80630476389c21485ff261638a21d2c06b04de387a1b5c1db1c2a014c0a18e1901ae3aea154c41f2219024e253896680b716c487b405380a6197c029805b056238d4b65805b056238d4029809304aa386c7198e23087a111c2218e291c5e389c8f18606846316e410140939c66024c91f8e28812708c402980931e7e5af2049c23100b60ac471a82a91c3e0abc71280530126386412a8e1b1c464bac303423f8b7e1512118c05b056238d41548e1f00d60abc712828b016e014c11f836b1c56259c71383bf04610dae71a8e1f00d60f0c118c5ff0946031c004812d04aa386c9c78e27084a10243d481350e4a06ec70a405b80ae014c063812d046238b48c18e2b00da0dac714849b07860954719805b1c36388c71a93c723e23de417b82930bfe389470a81bb0e4a1ea42048809083e10ac7188e2f2de2442a1b5c2311c5a015c09684a9017200ac7198617087a4c3a118ce3300a608c41a1c6112d9d08c602982b7025a5b6412386f72821014e7108e3304620d0c71680531c3a0a8c30b862080a70d0c7168e2104620164096840f00a612642498e351c560a9c03a80b880a71d64207836b1c3e0a540358e23068638b40648e2104620164029812d0e4a1d6c78982e5074a38d4153924b017213841cc9682874b0dac70f8295068638b40648759040e0e923acce231c424b8cb68440f86d6387c10382951c460d0c71680c91c4208c424884b5096e38c471a83a52e4e06f470a43a580d61ca43b591ee86d70944b6343439c4204b4719823109520dac70e834300b248cc70f8207087a137402d8e3500a60e943ac918f23dd0e961288f131c360b9413c8e2329aa0c621b5c2a30c2e50421a1ce33046212a421e8d591dc108c61d28e5f1c660d0c2078e2906d638ac4b38e27084a38a4719840f06860dac71589671c4e0efc02d8e350946014c20487a9103220841638e251c320a84062823092cf110c7584821868604b46ac82512512386a1b5ce290686016c71a84a3081e014c1e1836b018a386441084090f4e463c16382a11c3e081c8f74821883e10ac26e85bf1c5d0dae036834300b638d414e8e290946206416382a12da2387c394820724fd0d0e2078e2900a604b471689671c560d0c70f8073246648bc70e8c3100aa38541b586ff053620821b5c1af03760daa1a1ce2900a638b44b38e2b24461eb437e8df70686387414a8f1312ea1bfc17296b91c290d0e12c8967081e38cc0968e37068619426fbc9671c5638a47168df71cbf470c70e4df780a6488c3d3918f040e492c8f78e3492cf38a471684950192103c004812d00ea48bc70e89671862387c163924b054a38d471296d12dd21d6c80182e505ce5b52618c12d28ce48ca4b3c40f025a01d49178e1d1c52014c4b38e35054e02e402a8e1512ea191470f4975892a032471183991c4a5b4417396e90eb63c4a4b3c495085203240298009025a0a741288e1b1c460eac1cc8e191c4a06c41378e1f2da65ba43d4875b0812400c00282e52df6018a410d6d71c491fde7a69159050d105e3238e18881f02dc16383a59ab24c04711436b90423892029c9671c3a17fc7198053249638d43018e2906d617b41d28e2d210e165c24643a59c66014c9258e3512ce38743018e290bfe0dac2f68e2b074a455471343a58976127c01e842f1dce50d42f2863c86d7107c7198053249638d421e843f0872389c71785ff1e8a38b409697170b3e16bc0fe8e1880a7259c70e85ff1c6604b416187f71c5a0dac1d28e2900b2014c70f806b052a103c71884b52d1a02e2207c4391c4e10fc717841f2dba5b32029ce330872) (ReplayFast.packedGroup 6 0x38c2a07c35915c94fee233933ea7cb389c318451582a614529f1c2670bc608729efcf2707da18fa195c25906554f3658b8a4d02aa2be29e5c1cd02e94ef6afd930c84ff09dc13f85fb11b2193a9d9c2bf2a414ebe34e94c2a7430fb497c46758cea51ba9cdd57b17f14e5e31a94b2a7230d648e052eb81864baa28ac515071d4e3e1f68404a68717142e6857726854dfe259846ca6870754a2a533d84860c4a99ac06f050547061c791c1236d4cc6562852315554ade1a3834b23ce4ada98dd5192d5e2b1407f8b4ca62f4f7c3ca52a9a5520b8a983c665267d4bdeb09957c855f1f5c1578f1ea5532c34542810518294a6e02892a894e729cc93ed29b15320d94532452d8a5a286c08289b4a413482493e89a8a5d711cc24990fca5d350e40fa85c8a5cb4b94b13810101fe2d2a972ca23134604144de52e3abfe2c32963caf9234e2ba295bd37305054aae1a98328a54b2b142b78d0ea5370d641a98a7094b315ac52c529395220d6453f4a91acea15cc2b58a90a523075cac8528b8d160b54abe4cc98a4e3322944d5e5062549fe1ac8f40a4fb49f453c8103132149f608280ff13b50a5e14d82971fb94306860824d0562150a8dfc21f237d49960be95f4a4a734542b98ade9df33be4b5a525181e65c6a923c69d0d2e2f02920cd1f1a89426e0d6909a874306fc1d0495d835a257270dc03d1c3548fe0e996e6a46b1284b91523188c659da914c06b291548861a694369e231a24788507b893641ea90ec4712e1d484e3789644a41f1254b9051f18386465a821c06f2461250e05e9042828305044a148f789f223da44ac17d1129239602b88e4803f00ac00f45258d6614920bcc1c902f147ae06a963ea3c74c6c32051db81be494a8e1c2d52bd946b635594249e2313acaf7401f802e007a292c6971e21146628c8524882b443420a848aa34b03449a64f8581a23e1289fc04d227d426e05f96849c3f06d494d42358a0208d411c8e1e846b08d4a5a4eb1894e3ac21d0c29f24250e561ca83a10dc13c7e3428f1e9c8b3914215909aa0c31c8c83051a3855e092a8d0c2bd0cb219b28cfc2b7097619c28cec197091546162f2863aa2ff0ce4a77954ea2bf4f3c19d515b848208728acc65510ae51ea8a9c6a106b24784a3986e892db1bc41a6896d0eb545469cf86b6a27703f4acd510b8caa0e0285ec6970d6e42f440b51058caa14aa87bc1d5057e490a85ec79b2b6d133e2e884ce92c318cc4b05095a87213642e24c978d1a0b4416981712c1928760d981b1103d27fe67e852714610ab63278649055a199a295d3e50cd5146628c85172b91146628c851b0a4e324a28cc9fd0a1a27fa288c5110a56325c50e851919e91d960358764a06b16fc9145031809e0fea811c0d703f94016b3c83d29cef19549a48e770c09400ea8989629cdb08947364fd59eee050c7874fcf9fba0c947f44f8d857e408a7bac6710e061dca7b7c7e1228e3db6b2785e89e2f173c33993e30c953b9e1b58edd8d123b6272fc359235938de7738e370566074c72f8edd069a06a407591c7286d3bb622384d49dcf3b741a68fa303513b7615981d31cbe12e41c181690b393aee0d781e29cbf069491d90bc9c6f074c15984b922124e54038923b25c9052e0a58f989c6b052c94a495d82922572719c0ff02062a2a718c2cd296d38be2ea836b080a09d4a024e2d8c223b4a715cebd04a63aba0bbc17102ee07342ac4e29809e536c1fd4e2787a6446a712c0a325ed388e59183e1164926864d08e23020204144dd4e23944203fc5a44e218de2503a70fc4a12309387625085a509f2101c3e5853098830d4c1b28c409c3710c443b91a12d413866070872e9c2f12749cb4e15834a011c0d14df7809a01240d34d59868e09a4b34802529e5349e07581729a1b0f4c20c4b8bab322e2a67dc64f050e12cca174cb99a3e353a618c5912be12f5e2f1836a97572eac12a82511ee92eae7b782531ed92b661348347050d2a8616894709477075c07f944494670d3c0d14a2f899a4efa4e0d5930cd925d63819574910f15cc550452d8a5a2aec07f8b428a5b04040818a568a43221c29085270a5a33d24b3c07509624eba290c8870a42349a4abc4cd091d1486443852119f520861a283b49013202451d8a230a1228ba40cd625028e053473c48099012568450e48098a3e4ada400ca0d141e147c50a47d78d0a1a34186475dabca192a3adc6f1069a4dfa3acc6ad0e933f84186473da6622f5a37bc6530a8519861af865fa36e205c198c2bf0661191ea4091a704ba1d240ac462181ce483a303d6050502194c9fd44e1863a41da20bcbab0ae22ed2207c1d30b350e96134864e86d7119c327434395b215cc2b78d0c85f3027c8a780d918de122a177ccb92ac63432122c497037e1c8211dc2b32765085e08990ba83cb032c3eb41db938228cc1af836513a904b61a683b6824b0334983409980963a4a02ec6670966193a029c27100050026230933e800f51949dc40038006001c70e828f052a094471088011c3d001e0038e1900060264029809d025a002471282912e3238847168647042d002600180990011001e02980d71c42000c1488e25051e387412a96f48007000c02e8e2900a602940038e1d024a12642498e351c560f3c9558e32824b014c71680db1d75001e02980071c365c7c02e8e29092e)))) (q (q (ReplayFast.packedGroup 6 0xd6c7bb8ff1018a12548b541d98b3e107c42e81d910a5226602b805506a20b9c184883c83b3015434d850d1e6a07640d780c510ab39cc0f141d980ae47dc15b94aa80a71bac3ff87ed0042005402981d910a604542868eca83b31fb4375885c80a7141c02b8021002a21742b9856b0aca15c411b8853022a20cc42a884b03b23aa4266883f00a616d476b46eb8ffe1fb445080ad00b2015401080151156045440c90bb0dd6465c2da8899117a2594081890d9cf23b142808ecc9133015400a8021022a206485d85b500ae243444c81031d5215c4029489980aa005401081152176075402b8898921b015400a8021022a206485d81d50a0e015c34e90c5101a451ca6b88b102463c7478748ab9142015c02a8021002a24344558115103242ec28381d5127e432440b879b071e0d4418488cd29e2048c1288f0e91332264458830921920d449b3490d8fda254a27fc4ff1e6923be293851b127d1ffe3ff8fa3104d1ffe02a805711de0c241a881d511421fb4494820b12361ffc9b448ef83aa1fb4494820b1142232c3ff88a7218a205c3cd94f10722087c15b945c91b7150482c48d78a822062413c055217654423ffc7ff0a46145c49f47ff9236143448c47ed80ae01543f68f1f11de54943ff47ed91ae1fb445088db04162434a688975104d243602c80570ca61954b4c8924918f016402b8055118d236e3f694e491af1fb455848b78a7204723f6c0af013e0b1c45080ad00ae01541c288db0fda18dc05780b10cce027c16388b711ae1954a4e9024916f228405780ad070a027c163835f116d236e46d82bf27e1240e795903909fa410245bc2bf20291fb63f680af015a0e1445b48c7a0563cea45bc20b1206232a450d4e3116e02bc04f8057002a008c45089110fda18e4163822d1f5d1fb63f6811c91433d4448688b7015e027c02b8055058e54247d7880d1016087c8a390cb1142231c184835126922452450d50711413d467a888b7015e027c02b82c72bb93d46057809f002a008c31a82c7045a22dca2e490b8ba255aa481c05700aa570245bc8b7122923f6a24868926f922de08e88b70642538c05880af00b20154ad78539121a199c34f8655120642bc7a88501121642fa45bd4e3016202bc02c8055120623f448895af1eaa243433384f909f622da47ec9030a1a23f27aac90329c602c405795af121a199c32a86a100b2015448590b109fa3d52485c63922b2242aa1ac1ef2ba909b6346927d04da0d02a19c04f2afd50961349385067e1a2c16881d3245a4d7a316c68b0d0e1a3431695892d15508e8869380a823176410685f8a6a711cc3f7533380e24cca923c571191d44660de8501223248d2723c06700da391a8c4c55109620f527cfc34706753bae34d92469cd7124c23984c5239201f21b6c3bf06d920267358eeb268e3e7a3c5c52110110db62519188836f06dc1b683250f161d140ad532989f23cc298ec68f24fb13b42758032a473406427e8f1aa1e718e49d050ad8b9a071c2e250938baa3e1e98382ac9da3485c91b85fa9d8f0e94259935e9d7301241164eb5856e5a6a743c5e304ce192a14dc34704d20a12147c0731f0d014e1478ecd1d920a6c02946f980d248e214dc29b087e3b3a14dc2531d6e032424b841f1d96168c26287bd0f721c3c14d80d701920164767843924fa3b0c768963b053a4d4c40c87211d8e070c03584af24663ad214dc1ab037a06e473c96e11d0d014e764841f1d8a3ae402982531d6d014e0648497083e035c87984c50b3e0a6c84987a900a64eec98e8ec080a701ac03380531d690a6e2cf80d70a0215fc2bc8e792402070c85680dd01e207dc7608e8702f60a6c03486f8a1e71ef43dd87b90f521ecc84985011cf2480401380f11d0e01a40dc872105160a74b888ed10966587c7635093883e4b5c76184451d9d3ae606484971d9613e42d190f3098a1ef412987a90e1e3adc84988d100c63b447638819054e01d42599710851f3ae41478eb7052a3ad413782511d354a0e27d8e1e9d733b249948ecd092e107c74780cd098a1ee43de870f0f5206cc94187211d8e000400594111da23ae47628ecf083e10fcb508ecaa82301ac3228eb4a507124c066815d250549f6a08927d1d6d504630784b721d949f693e82531d51503e0e583352d2d49f615882551d9e5ab474d4ee181b612b4770924a950b028405a84dc94e729cc93e8a849a47348c6a4524d8af615e46554ac9868a0cea55bc5750ae22a7254bc575141925f683f897d1fed2a0ea7f85730ae22ada52fcb550a1a2d3245dc469117525061bf954f124d194605584690aba157c88486890ca122ee2c7855c912701ac1468724911f036c26e475f84d2150a37dd24d269114ae112894112bd09de1a78ac928460d3c1a1834f158609dc13fc56515a109de1a788bb15522b2456184e314be0d1c54182cd06962a5c13f8add07be503c3af834f28222adc2e7846706d6512413b865309162b9425d852a84ff0d3c45d9411156e223c44986fb0b9e4ed41a78347246209fc233836b0916099c131803309a213b40b58ed88df70d3c5648ac306962a5c2718a5f068e2a0c16686fb0f260afc8f08ae491770d3c56183430aca2b441a78ac9068e2a0ca088ab7099a2b0c2718a5f25ca268c28791b10eea1f1445d84f6a8471a845725411869e15c45614e31844a) (q (ReplayFast.packedGroup 6 0x443431846f78ae61bda41fc1d701fe3c2241ec573153d20de992855c906700540458981277e3dec4bc81a6905f15cc554482b871a096415b93fe904f2fb42b88bea90430d34487481584b2192a3ffc565110d1fb604582868f871594656471d97da15945f84705a14242642a68f668def15c454d46c5868e509234ac2692a5e0e92272c3a7066e3b621d3c46706d619342ed92ce84174df47d086890415096e655850d193d08de25c859a8417119c1b591810ab9082664e94991979047600a927d1cce00ca058c01524e902be593850d164902b615f89c0813f096437b4059ac2206a202bc2f31e990106020820500f21c7412d405581ae4cb2029c2412b71008e06d922e804357ac09a4015823a008c056805300ae015404f8315002a20dc42995112b5e51a4010805909fa3c0411288590c723c6202cc053015a027c18a8015023a5444ad79469015e015ca488639201d008601180ad00b2015c7d4822510b218e48034015816202bc04f820b00a602b418a811d0042005408a8209291e0e9c28782370c6e24621d3c11d015a246cad79488841300540298021022a02bc08e802300aa34ec10481f310c239fa058c0af00a602b404f8315023a1bbc01080150da21aac08a8237016222c4a448103074d02c6057802300ae008400a850f022a08247d640af813e082c02980ad062a008400a88b70d9e211c48c88a712e6232c08a8103024620ba04fc09f015e1fb408e40af815a014c37786d50d5602bc05886672282015c42f885b28d2254204fc20b015a22dc04f88468047014c05686ef00450826029805510320eac69d41dda0c63fcc3019078823f1bc41a6918c815b02b408f8928824311c423c8e68823f047c056812082a3040c7714121a63e149c02985410ae621c409081f30239048602a8021002a082208fc0ad2a21041e11c8e38815b04740568053020e1bc402c805700aa008c93686810cf619f43498fa306260d441cd839917563eb431d811f10ba433c42f411f80ae015434a814304a63602011c0530696005401193410dc1041e05680530de2447c02b80550d0219ec18740ad815a041c433805303e60c7441e8fa30241041e0ee810710b22174a878836820f047c0298151002a00840bd810f00aa504c27281071ce20eac0a18e8a89cb0054029802102f6043c02b926d04a235aa0eece5700a5047e08f8151804600549a0926d00a5047e0bd80ad023e15cc466411fa8ba015c029805500420054184839f06de043c85d885d107e20dc42f886123a1041e02b8e9704a63a62056c1dd00ae015436287ff020e02b44b281231e1e094c1288f1b1e0a3ce413d8447088a255c71d8f331e5e11e449d4107804200542da8f28815b141c862841f00a6015c02a80ad02463c3c79c825304a2111c2228f1b1e0a2b2c7998f2f04f6255c71d8479020d02b640a8705101a1f0c2cf805900aa24fc41084e5023e02b479882e7104d047e08f8f3703660542272c05300aa03f408090bb03e621f2056c59f00a60154010801509ca3b340568f20904f014ca3188c7073e513a410c05900ae01547878fed1fea047c09f84e5894213923ffc7ff109a014c41081f30ae620ca410c84d00a61bc42e584cd0ae2212a3ffc6c510ba141c02986f10aee16d442f9193130a0d44410883e8d8b1ffc3f68f571016432c34e805900ae015442986c51e6a3fcc83182e70a021ba442f47ff90ba1fb6029801500aa206401080ad0e791b1647788530a1a213204fd31f0416246c029809f00b201540108015022a229c08e88271032040c0f99267121908de7eb893f046e23321d3c057291e3aba11bc05300ae0154010801502463c54a47903d015b07cc087405380a608dc8e680ac820f24bc2b98872815b02b4083825328ce0e9a083c6c5020e02bc02b94971f56472ca4946c5820e02bc3f680ad23960e9c1298255214d02b601180ad002a08b411b86c500a51fb60568237020e014c011882b0ffe1fb2415d467020e015c0a78baa8fff4d2c362c639064102b608e9467020e014c01080ad0d8a04fc8e783a71d7a485c80683208d8b015c02a93571e4902b645082bf020e051c0a7805300aa3bdc0568320874f041c02b83a7028e3ed41288fe2874f015c02a8f0304a23c3211bc057015e027c163810700a6228402a82bf064202b47c18fa30d2902b6056809f03fa40340fa41079056544411b83a71312014ca88882b10a62284367863728ce216c15f810710bd0e9e0299511105656bc42d86ad0d8a1ffa11bc3a7046d22f61a48ef29133125420344e58aca162c3ea87a925ae101c27284f690ab151c0ac482b8642014a3ffc0af015a0e142ff80b10cce228442f883d0caa0d7c84847ed80aa39ba3e3c6b306411bae1a782808a0b0b2c9d7435b869e022c14441d9811e018a083c0b1015e016402a86550cce240a029c6eb109a014c375883680a71bac3ff87ed1142014c4bf8107020a107c02b80550b3e0764283885d10a61a6c74f84e3102e1e6c1ad85770f8e14144908f0e8a0b018c38887531056016402a8505012e12840f18f3111320e3a3e3c0c5018e47da282c0630e221c3c3a993bb071e140e0d981e286b7141c74f88170f36202c3e3869b0b3e140c282835b071e0e340d780cb10a922ae387806286b720ac2cf805700aa0d440dd88990612248441e85b50b62) (ReplayFast.packedGroup 6 0x435a75ac9730ab1338e75a8ce30ae2342a1cec0b708390e4e1c9839c9e074c4c2e54cd38a3e334a3aed3cf0eb93c0612395e528053bde36e915e9de730242898c0c9a1f343c2898cfc8397072c9434ee5aa020a12765cecb02923e5a67bc2a3255d2ade55b961919ed3b8e7718cf90a362882771c5270a1a28b255ac57115693ad62b5856d199928e651c851f143d3abe2ba8cca9d3f1f5c4164d239a4634da74cc5711a113a5e1a681a89d270284ab74e7f8f525ba21bdc37906f602e2710c3c72a7d32de2cd81cd0abd29ee53d858314f932b60a18f3299170a0475c8284983b15942b58c1c936726cc4d8851b168126ce2868527136527fe4ff850d0a36289252cc57314b132160e980b8974b160c8e94ba187ce121a564c5cd0b9216442694ab78a36143450f4a9b8ae6159456649ada35644ac8f0458f8b1e26162348558927f3f84189492784825852484c56d0ad6332a40fc29104890c3e074830e8f9f59c42b98ad48def0d1c484457b964a1594594454f8dee2adc6424327903e1f3c73f857b064e153c4098703130a26b449f8927154e38842b78cb6935b2a6c378926d135a249a49fc26926ba0d140ef92d90ca6198c33292db0cda233423282b7159224fcb3f49ad84d20d140ef86070ca619b41c082b706a20a6cb3f83b700923e124c2c8130e0620343f0865512c63ad4336492784d20d14340867d06763b1c9af83710ccd207e193854f0af6249c40f956704d21fb410f876f1359249e41d834504d23884ae186810cfa0cec76388cc903f4b6440f4923919a14a240fc26903be570c40f457b8f9e0c9c2a78b2d1cfe2e7c165869729863b9449182692b8615ec65d81df103f198c33288cd01720584b3f457b9016432c409870328f6550c2bb84bb1f3a2b2c2bd8cac8f9f261465f454f864e2e842a7871d236e20348a387cf150e2c3c4a58c328f9f46dc40b879b10161de4865835f29a2512c1c686531916220412795608a9f207c5d28ba1064e46dc493880d0f9e3a5c61b8e9306a20d241348695067e114c0a9854f18693a5e8db880b21965344329944b2a1e322a493c169069246dc4938e9306a209a419f4e93a36e202c86583812692194c0ef8c3c924f202c8658169003e0d247e9857726f61a34ad48927038a385400a4c91827a4592645c1df165d207e5d28ba1064e30ec64c835f0ae215946458cad194a143440f85771f412e965d083271cfe20348a38c9f166622142b8856501fa32448358cb297432e84533ca670ae62e625d0cb9f064e2e645d2869717422bac3b791510ae2087c15b835b172d2e86329865503be2e82745d6a51931323eae98b26988311ac3244b9d869e2dce04581a482a3149c0a84985aa1e2cca323c0fd02a628ca2bdc57b196904b637881f302590c9e1938bf71746330c1b286a3193a15246588b9d0f0e26122a4c56519390c9e5b98549064e327c5cc8a9d164a0d94384818523a115265b9817b064e327c64c8b99164a0d948db87090ede474443d9193101a06e42a4822301c219743c18646864f2dcc6478e8b064e31041678e930a1a1a5c27894c3164d3a4e9ba8571101a1e0c8d3948102a60964ae98ee716450c9e5b98c411d160b3c34b83270aca13c4a618b289d17323c5b98c412ba62baa647cb7318822cb48e88103140931065d28b330d3a0b3ca61810314152dce5f68b7315f62fe435182cb2986040c4eb4b9d90521b9c9a485710ca633049fd8c8e930b469ca40815304b215c47738c8e9097212c64c471d993e15cc555432997da15cc53a4327973a1c7419383651882327a193c69d0d6a20343c18329064e327c64a854913090c9e167869d0d6a20343c1832704b2310443d86530aca4a5cb028cae9883159465947c38f8632624a8c1f31076254490947ff8ffe310454e4e7f8d6e46dc34e8ba4973b2e642b28b9c988315cc2b48c9497b3198c33280b8970b39fc5c28e7f18822f6273fd39b06a655ec5d24847908e4cfa644d4bf062530e615b8e3c94770afc51d4bf1950e15bc61c4aa394ea15a45f84a9b953615d42b78c8895372a8c2b68a9a9ce7028c9914e71814a02d40fa4e6d8306201a734c1611221399e2e88e6c9c773c6c12a8f0480b301640d34c97863a047a637d19f277d2fae7308037017a49825d5c0fd17272604a85835a96572cac2b68b2295630adc1ad47ed869e1fb24e0d6791c4d26b65989379165d25fe344868d27c909b642c950c802b0054136428f802a0a3a4bcc015266525d600a931c92e7005493e496d802a44fa328c0150ca1250600a894092cf005497b4965802a4a2a4a9c015192d254600a896c927f00548bf493b802a259a497c0152305026600a8098925300549b64925802a31ba097c015025d08ee00a823a92430054b39491b802a59aa132c01504c9246600a8b92922b00549b74529802a14a2488c0152c69243600a897892070054a5e48ef802a3a4a466c01525bd134600a84d091970054af348c7802a505a263c015098d22de00a954e91630054aa945fd802a17f21f8c01507e1229e00a9408914300549194887802a4ec243ec015272921ce00a908290e300549a84867802a4d92430c015249d217e00a910890bb005496e485b802a497205cc0150171134e00a84d2806700540194859820a04044d6485387c227ea426c0b126bd212e2b98aa4908f))) (q (ReplayFast.packedGroup 6 0x42d443885cc889f14fc22748478bb6211a930c63524c14c7e26985cca5d34f7c20252a5863e4a2a78fc24924fa504256acf1f15a942d6268848aa15b537c49681a484134c7c10450958c9619342f0846c8983130485a4f4fa12a1c9c7a790aca12b425405a92e898833ed403980b1188200ca928c5d10c093bce25c82ac95b72b6c9524385a4a215cc1c24c17a5564dec861451f9de6143428f8c169a7315d45fd4be397c615ac5ee4c0d8ae23032685cd390aca342a9bdc25902a63b9a9b7c3eb00654db632a8ab4a6d3194c47e49c3986202e21c2c56515a50cee19d89c307094d9e53985732649214e4fe885314094d9622185cca15b42b40fa85cc9837178c60d5357a6ae0d941af8bdaa6af2dd41ac8b86a11b0dfc8464c1b8162306c0398fb4a6a34fac4b9855aa66705a4275846b0abd4c8e05b94e8a223028c0528666983702c432180a922212e2e60d8b8b06ca56645ef531fa63e4c8c689427f84fe34142b48ac2a65b00bc96f4b819702148c992d6952017402c1ac835f16ed4c8e1ed83df19d54c7e1ee83df199d4c762b58998a5ef1bb436a508d83b6164c514908ca3d347a46a052df88d640da783cf070ae615944ce51058d3e4412888c5e11f6a444433352dd88ca193a920d5570ab534d61d8923a9a3f3e6c0a18f389973347c65c92410af234d296dc64125154a9eb118f2ca5431194964528b8a8a4a2a173cf3320920b9c7f84f4f89561362778cf4f1de1427e84f84310866427285bc02f07f5427e84f842f216d42d64fd84bf1405283e2c984c1145242d2260c4c1097a283a945c51d20ed49f67a68e2d0a8544067f981471e1d40fe81f9100932f26544d18997097a3c8a93acfed08523fc2932c05d0c954986886860f27013f8e7da90ed00ba17848884fb58c96193403a80b09f573eac12882531f693eae7f182551f55392e05e80c51c9549763098e26911f12a44474003807200dc0015061818a079a391d0610e46517a880d10120b109fe2b9827ea20310948315031809e440481847db8fb61ada928cac50ad2341a927cc590a1a3182528c8671c292776528857513b948ce91985750ace29f2919cbfd0ad229da90bca610ad22d7a8fbd1f714ae159452951f78ae615a45a151db94c215cc5a651cf951615a462a4a99953215cc62f4a9b953634042b48abe98af0b4491888ca989331241f08c569e57580c93291b097532ea479551cd857e55128cfceeb0d6d4656039806f050d45fe2b9917ea31b4634621856d18ad46362b585711891460e68a850d1a5d342668495972b3d34de1a991b295ab34dc2b48ad4815f02bc2918517168146065f6851718113a2e2b98a5c960b15b45fd4a5194a2159c52b435d9e423a2a176caff0ad62c12093c35d024e0bb28bfc565151d459662c85711895457e4cc850d1335456615f91e0a27f0964a40512b844a541a88fc9930ae627b2884c98121930d6c02a87eca18b26342b989b0a17f111c32050b18b5a528a719d4511c6627b2857c2391639429e1299014a13326c4848c571135d31be57f857115f92166637835a84db21641368a4ea10738944384ad78ae62b5a83cc0cd192141061a59434a07b1a7c8ac4f15817a4a9a59bc0cd166d17f62eb85fc80a7177c0294695868e1a522ebc5d71e29391e0348e4699f70bfc9284235894208d23acccfb0c950c5618a875885f3020417c495385aa254a7b1c6ed1ec540e625c92a0924301bc49047d383721f4a815c03923b538660a68e18a01f032cb75412583660492803c1d329e93f5e771947c966f06cca54472f829a1cba132d68104c914a6aa8852893bb15a459b451b8a36143429389dc8a37276c28d8c0892ff1a144bf4fb790ce068a506c3df07ba28327d4c35f209d3d3e09f8f4e84b7096c28b852319f9352668a856b1a913c7e2b1856f159929ae78f85730aca29aa78fcbb30ad229a25e4cbb70ad62f22757cc0b0ac630325e1d5230ad62f0a684d5971a11314e5db8a6f8ae629ba546cc530ae62a32694c1f32c2e03ac91d4cd3943e15cc4cf4bb58ae2334a5d8c6dd05012b5e2b889968a272ed428f851317612b06560856b0ae62b5a560cd0b0ade2b0255acfa92d222ad2691cd2314a615c45284d238ae615d459a4d1d975a15d45374bbf8d361a745df4d0f9a3a348a66dcd0f0a3e34a2617c16d185e15743468fb6985f05b42af4b7f96fe30ba316c6810c59332e66d8ccb0ace340274ccf1f176d33866078571180131ce639856b18b1248e4918eae976b27342938bb49213242474c8ce09d5f3abc55f4fa9ad222b027d1d3cd258d2b8e57185731a3128e69f08a38967355b459c4f9799da15c468a4417882e15b42b58ba698ef31dc2b58c5e9f073e0c562857115713e0e2b9857519a13d9ea7e85730ae22a22559c9c90ae6263a536ca6d176a15bc53449238ae615c45594345868a248a3e7d6710f9e3422772cee505010c9e35983269eab2c8c2b38b289ea30c743ad4f3b8d2e1b9a79bc573149d3cd62b88b229e631db43bc91289e572ecc2b38ba695b715cc2b58ada94db15cc5364f2992e605ac2af4f258d3a0b2c0818527232904f6442906f027a4f02790c52f0a46287a78fc56517893c7673885c69e330d3c9b84f1587d617da786c0f506193c26024804d03512d162e99453078e550252cca5914a615bc5a24f058de2) (q (ReplayFast.packedGroup 6 0x3c064a391431c793b8e1a882b70e013b4632996049d97176c48c4eb58caa133a74bc25925a92b5e1279128952f032c6484a1195ae2a5c4cc4a0d9422287c1ed8a0490a728344294e81967615d452e44e580321392419c34f10650ece2ef83b29cd3178496e4235837a08d2721c6f11e0513960538f28823b4fac08e420b89ca082a67bc0b7212519460528650992f05ec904496585a62592490c0d31241283e67b83129387089444049239246348a1cace69072a04447cb4395941e543c1ca81111211163e71e8ad9244201bc0428b81119a3b1c34580b102ca4e121caca0f2a1e390c088926d244219fc1ca82c3199620ec2c789c2872b49b43598395192d39ae1d28ec708d9248e088950f1245390e7218e69aa1e283a721c1111245283e28f8a0f16712e0613486952cfe1bdc2598e68941f348c0888e431a4620ec0f98697069604449368a0f0cfa0e5415b91511272194c32a84bb0c962e0459d4e43907607cc34b834b24da19f45078571072a0adc8a889390ca6195425d864b16922e0656582711fca06940e68910872b1acc08f812d06a20bcc8c983950aee484c3204a0fa4da19f48db88130e060d2c3598c970586283c3039264941f07cc1a58271034a46a47a8451f8a3e2d32404d50f1a451ad6484950f16710e566d782511b8d04461ca86b5272e0444404825b2b8e46dc40b879b22b227fe8c0850d2b0d202608886b30d6a0e542e985fb272e449c1909137101227fc1a785b300b215041388e4293ff202435a939702221acc4ff86dd0a823d3c55649ff8d6a174c2fd811110120e54a8f875904b2549c62391312465202635a85d30bf64e5c89391372ad204449cd86b310120d3c2d9937104c61bcc4ff80b502c63eda4ffc34f188206a48e5828890131ad49cb86b30a82174c2fd9127226e0444190839527364b7c02589ff056e57ec16380a101ae05c440449ff8d6604441908e4293df2fec2b98a76872b1ad42e985fb272e0e54357869305a2502498a495391de3ad235ac6b502220d3c35989530de64dc24cec0552bc124fe168893f0679265e0618e6a92a71acc35a811112a6265c2d9825913de146c4ff91311365254e08886b30d6a254c78c93e10b8226724a9c9970d661ad42028f2702224f844a98445133b0c8478095e292a7449c89b8952932f009435a4953a24e0d3c2ea81a90346021446c83f727020ab41e580b5097257a24a0c32120ed22c60828a868a5b14b44ce477f816e1dfa35ac1111ece3e0c9b691cc8d6303bc76844c183860c221d9c2d322b504463598e570f160ecc1a584050baa044479393971f8213043ac827104b24ec43ae8025088a395c29286b52a6a578c1d586b101fa253cb0446b1901a1e0c0d0815326aa5822260c5d52bf60d2cb33937124ca099c13883f102ce34d21d9c34b080a04447939397088a0a049e78faa847b08f49324111880a1754b338f27072a1a4c3599569224e1ac41a5863f02220ecc260875904e24c4c8939137035113061a59313226e562c74b816318810ece910834b080a599c14488d927022f640f48e8082230e5479386b30c7e1abc20286b11cae1754b33941307660b149a681110d664fc4afd82b709aa0b94260911d24b24d9a260c6b309824cbc404cecb132d130626a90bb098220247a343b3880a044472b86b3072a13541a5869305124d348d2804b11b202841d9931527020d4417f89530ca642ec8ab853b141e282a358c3951e4e1acc31f86af0696101472b85450d264c04144804b262a0bc47d543ad888a4d921cac395082e0e545d48f2724fa1acc35886931e0a0c64b338405075a3b8c9f288251702203c9cb955d0d6d191e167832c8a3f15c459f409f813e520227fc2590a850ebe5868b0928962be21d6cf05069205a49999433116200546188940872b1a74358834f26e21adc40590cb1dc650d43598f2724fa0e5437980250d3a0d3c9b886b7101a1e0c1d78cdb0a3e474432391a6872b10143588f2724fa1a741a793710d6e202c8658ee3101a451ca1a86930d661bcc1d783952a5a28ca1cad3f126b23eac1d6839509fd0ebe1d883af1f5d3b8e35886930d6649b418c93e51e4e49f40128b81272e3b8aa1ad43516721acc18c85d51e4e49f420286b127ca141c1a780250b662e049cb84431f5e3c2c02a82710c92171c8c881a497030dfc5c093cca7cb0c642ea8f2724fa1014349834f27ca009431f91272ad20b6c7d785b32bf6015413882c7035258cca0f860d267d50d635886931e0a2ce2a0bc2391a313f0672b8aac8d632ab472b86b095db2bb42ba8a489c873f0412a901e932f390c4cb5367a0da206426046b19e4e1acc202941707d617549da96670d264d9c233944906d6099c01989730abe03dc4ba93db0d614d9e35984051e4e49f418c85d5284a0dfc9b3483788ce51241d282ad097202d441b5425868e09a43ac5417880a504c1bf8f270d660c6493e9367a6ce4f3296fd1272ad20fdc4b992dea8275994a04c04b15b14f967938405088a4f929f8c4450a754f9618c927d2bc54f8613385b2988301fc0428bd918813226644943c97032e045c24ee38d66146c77189ef0b6e27fa909d213088e2b2a9efd3cf2af14f36ae88fb8a77715d453c53b184ce1d629d7c4c7091d245648a89749ceb027405482c71ce94e6e039806f013a02a4b3e539589a2) (ReplayFast.packedGroup 6 0x1d728f4c49308e2206a891c79d1cf53df603593e89cdf1cd43d285010942448c7324d3b807a018cb1d80c51ef928f668791e893e339bc69d49cd947a27341af89f0a75f098c1435225816e489278ed2cb0836516478e5383a04602cc8e5536d9e9a3d2c14150b7803242da9b3c3d708d931c663894baa5ef1ab497b5365894a128c8324a31941629142018a30861f445408788cb061d4d2e2568666a39b1a148e653359fda12847fa5333a63619544d0531d8c661b4a4a8c50712a21e2a3ebc28700aa0a222fed613006608ac2fe45d98bb208a42fd42af855e1f5a983c6550d3e15dc26f53018ae2345a923d247193939de34f8e769e1b3c3434752df8d5a1bb436952dd8ae6344a96dd5430b4251ea963c5d524c940de23390368e93194c2ea94488ddf08343ae43b585a21d2419e436f8dde0dbc1da52a595be4a945b452ab87d60fcc46552a5820a34527f1d5fb1fc54a362358bc7023949f61fa8fcca4f3345c0828ae0a4770f64a0242a18fda0d6c1ec82a1261a4efa3eec4bb0fb9484e2b7931c9d3f194c9fd48d38c16234a260c6ad0d223a7c184436f8982484a18ac2d106de0c54a81521398a255626a7cd4f0ad6346a8e8cfe124814736344868d2b19467e1ef8b34a29311947bd4b6396c615ac5a54c7598ba15ac63a513985a2251a896cb6324f22d2a88ed37d28920dac76c8e93039a0a3a634d37d08ce2f1a263cc69098d43765ec864aa1ab099c08e43ef81120fbc4ab50c387be0f7462147d787061f5a7dbd6212cda02e27d1c07326692e862328ba09dab1b74aa64d29a28e1e0c531431b823e081c35985e506360d3c0458e751e023b5426686412d3e43a44c081a51e1203ac05893bd1a513b56780834f1cea4efcae28f9b08c211947a480b101160d3ca8e960f03d6219cafd8ed49f37021c9e24f6d869e583a7a8d01504aa3ee2779c2670fd93b765ec80088103122c324864f01020a3a5e3cef30c91144e23280328637047c10386b30bca3c0410f8bc706362d3c44085128637022c18d8f5108ce501476e95c49ea33c047a4808b069e583c8e381a700b20584811829a9e03022c1a790c90fda0d6c4c081a504c6099c98680eb058e122ca0f848e9dbb11042219076978f1904952483582ca3ed2263d4d918a908de1a48b710d1208da08ed5d902390e1e318843f0c51047e103811f178e0e1c35985e5069a20d40f4831d25b63b541618911098e1184ae24ed581164ffc1ad826704c608b41f793ae9ac329cc4b64bc7840e047c4c080fd070e1acc2f28bc722922d3a5c0cb81053534a69ff835b041e4d2a664c445088e4efa60bc8071ac12f1e4c0808b247603ac1a6838902f6583c89b811526b20c7496d87ed24423dec9df80351e9a098c49781ab178e111caf14bc79f36347c76a8e6096e3119cadf423788ce51247d08c2f046d2b9e233944915ce2f641564ae788ce058c2ae491b81d2562a1c3c207023e1acc1c3483b83e6022c91d81cd1076246c2aa93ff025a0aac85a438781161bc489681f3247634a486e883b23022b9c0e68387219a246c0964ae7a6fa57dc7a8438783a60e1c155965e823f0e5410f811f15ce1dbc5a74ae78d7620348a38395043e2b9c3f08f6c95cf2ce408fc207072a1acc08f4a73806250ea538d5c31199047e0f9834d063a583c13d811e90031acc664880094c746c489d888c9243087c1a885eb9e2e17a21d7ca4b0ae62bfa111c3d90bd5081e4048fb7040e088c1d78fb71012220410f8869868e09a471e8ad91cd201bc04488b70a524c8c49043af8d3a1adc40590cb075e21a4105921690d31a7435b88170f36202c86582690ae62c4cadb835f056e3c5c86a8e3c875f293453094d12896194c0ef8a5c8447081c40491cd04460ebc1058569178d0ebe4048fb7040e473411183af236e203440b91470f3621a43b78189043e30e41c8486985be0b8c40ac2c90c57087c78043af841615a45c642239f6e20245328a7110d209a48db876f1cd2205c10f879b24f9081e10389c3040e088c406919e8447467c8a383af102e1e6c111862b1e8e58bc5de462b8ae62dda111c783228e0ebc7db8a7314c629c41c7838d23260e0495c91ab01960af40d9865b04461d921d7cfb7172a2dc453291d1020a2e22103cfb710124a3435b880d1016205c3c190cb0ef21e6c5738815075e305c86192ab06a618ac1679139071e0e34103829501961d940c08a610cb6534260bcb030ad2292a1d7c467182e2c34ae5911d075d20565908af9258e3e8c40a81531db92b9e7db928d0d6e202c865880915d22bdc573835923a60e042bb865311fa484a384c1550e1149f656c8f01011222da919c08907f53e8e7d18b20a42729242b48af2a413176c105914308ce48c4983933f06d6099c01984e517b2131c9c151cd949215cc5774fb7aa1e3eda8c0d3dd24da1a0433e8fe49f6f3edc8ed515b82a609641965157a28e44aa877c0cf21dd450e04483ef28094476329933ea127194c0ef420b88ce0e9434a868904153f9613489471d8e4d744664fb79f6e46dc406914714da44ac52c4fc18cfa3e0a7dbc80924da19f4378834b21a23e0c8db880d228e29ac89591f69f0751249be86532bb520568db880d0f0621eca40865310290cee13481df0cca0cea7a7c21f0edd3d1e4068817228e1e0c3cd8f2a9e5309647684f0385a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a4c2ea80ef03de0d3c370882b04de46143e293bf25f231c435e94c519921bbc3c594aa8f8b1a4c28885d50eea03bc0f786bf10564614137802d07da17d43e286ad0d564304aee47c5a30a4a2a3bac7750baa4ed4b3392af1de600ca3bac3eb2291144635f87c5069e1afc34986e103de144437946bfacce1a4c1a781ef011643a42d9940104c6219a288c34f0116069cb3386930dc200942ea81ef201a43cc3ba80f101f2059c07b868f0d821ab435f88190a224232415c1ef21911f160f7802f003a0fac8a781fd01660454419477583de4abc86444619302320c5b941ef8d26022c1a785d52cce1f142fc87752c1e4c4c0f781e927fe098c05c846128024d2c9c047c58baa4ed4b33834f0f8a26045b980eb10561fb4202826726dd20aeb3385f522924aba3e2c693262607bc0f4835b27fe17d41318f7b125e4efa3bad4c52cce1754045834f0d26175c2fc960f262607bc0f493ff1d223b74472955e8a2b009461a44e3abf63b92040c0811fc904b63628f9c81031dd49808cef09c604b40408c2c89ef087c3cd8baa86e30dc407e91b10eda451c8cc879510564ae21b8c08b069e26040d381d50a2904b66ab8b6b025a31fc27b82b70f8a237c12c930119de4ffc1b847c586e213dc10f82b706b61f1227bc12d18fe0d641c687950f064ae4446815304b21f1477384e286e304b463f835916d62b8493c91b12b221db48cc818111190b861ac808b05c21e548a387832362533c44642e1abea47840ea82b716e60d6c0a991be825b3f941b88bd3058604b46a582e1185a09841a584f7067d2f4e1b882e1185a290e4a382690d16499227bc1691e550dc61708c2d06e209a4932867d09ee3c143ba44f7869644d457042e19a2e0b84349834b21c613da170c2e109c74b6c6a142e19a2e2dac6ab84e317a61a8c1b28cc114860b82660c8290dce1ba42b886530aee23f467742e19aa2138c5e982cf0eee089417047c59a2e15c46774775a5aa352a271cb6b1a2e138c37884f689c7345c27184f78ad6352a271d2a1130e30b48d887750f8a345c7f2834d25b6350c6988fd709c615c427b8cef07b24dc46a883df270e330296dc5651a2d4b562b58d16a543290c68b51358ade438c6a54fe595c215cc68b4f2b8ac6350a77bc47f07e93b86062916a9d234b645ec4e3f8bea0fd2655c61105624f1a654d46b1665329e2aa8e90994b0f0423a8e172b4601ea642c4ab1909242e34c890b2a11328e03592f09943151c2c94c93825e12e42e541a984e206a2647c6ab2a91321e3298380987344d48d84c358baa4ed43498347041609a49af83a5254214a445b965d270a3f94b58833b218e3b2a5cdc6d52a923bda2bec57d0dd52c9e355931c923b17540128269080a50941b594128dd71bac593483d843e0e52375c6eb186a20f4410883d195632a448e8ca7236e202c86588130e0619541c083512aee1bac61a915125b60adc0968ca28dd71bac6554a9f8d264daa375c91d194e195448e8ca70dd60d447a046eb8dd619bc54f8b9a97df0b449ef893e8dd71bac5f7891d2aee087c6438c392a8d321e1af8b9b06a22a7e375913917dd1bae48e9577059a0d6464394c70dce087c41188290f061e6c79592d523c22a7c12c82b70dd5321e48e8655194d252e1a89138923f29cc735491d923a30d4a73891e923b24746558ca512962fbc5938961844a397a4a5c94b173624746558ca527ca194c59394d122ae208a4a5d13906a24f9432980ac923f323c48ec91f0c6632a448e87fd101e258248ed3e50ca6252c48f863319522c9c643875d0c221abc17285d30bfe2474336866b056e0afc15d82c11956433c9c681bf092e1ca439283b90f520da420591ab043e38fa643c777102e25868db8caa923f2c9c4a586af0ba61a4c48f8cab0bf2584c2fb821f0456258464392ab192625d46504961929611bc9f48ca912c230d47708e5f17dd3b8635786931dc14fa64a586af0d2647ec5f78ee185a24c524a5cb9b27d218cc6548f57101a451c4a5821f2a0e2c9a4a5cb9b27d218cc6548f57101a451c34993e502222c9c649894b153e0d6c3f6808b1dc2191424553e99736174c9f285f90bee584c10f8b27110232a43558cff16894f969f48ca927d6077c5f78b2727ca087c8fd8caaa7cb4fa465485db022251249f24ca18aca32829f5cc8f27d32c9c9f08cab194a08940ef8bef1cbe539c61a4847ac0a3d3442352b1857e4ac241ec83d19254f96650856519254f86a11946ca5c356f49704c8f995632a465283270c820b948db88130e06323c3298655194e176c3578627221a4cfa647c91d07024e34335866d037e125c0678291057e1ca41dc8c8f06d13cae3cd87770f0e3caa9e2cb3323562fe29ded61d161d4abe115822900653a8e06f8ea2a30b0c5c35683208007000c0314a0f8d061a2c507961a8c5b1a3c88780f71249186e15892af0c361844178862ca14701b424d8724a14311e4687c4211a1d17ce2f98f489a1f1c643d087a9077e1cec1f285ff230928f651e8d0f1a5d3e8685090850dc6428a74bc081046d397e15f89ac985f19dc74b8f1696e320a472f40818692119c5b88fa1185e19fc34490e701012f2e5e5856b17754ec61a686f126e127064e0911aa75347a4ad88e7a9f8f01247e390e6a1e311e4878873a8ebb183c9d440c18182224a11ed3cf047a) (ReplayFast.packedGroup 6 0x5be1a0841705de09bc0b782ed03de13dc684441782de09bc176808b03de0d342338167280a5714afe83f7095a16ac370841706d616a426345ab8cfe19f488e45a984ce511a263c4671f0e5714045835b244234d442d8ae6882f1a2c34185e30c8624a43f643f7811650140b3846728923a1c32686890d1619f434182631db21afc4948288868305bc410826e85db09bca738ce507ee20348a382ed11be2ce441e91aa85db33640b79647023e105c4848111043e220459c426f82de0bb466c812d05da237c13782ed07ee0d0440643f799ca1adc35d869b10022ed42b68cf486a7069c12c94dc8683451c6728b392356087c08886b4825b05a4134812c85db09bc1768c7505de0fdc1a942ed85da09bc1a9816f01160d04263821f0ede2d3c35d90d30b55131e1a9856b098e543c58944c782de0d6c15b85a8868305bc2638b570ede17ac2d442ed84de0d4c176831b02de31d45e586c105de08dc0b742ed84de0d4c1768c75068230943e78b628683353c63a816f069e0b845b142ed84de0d04176816f06a6131c58c876f043e0d6c15b8c770de6551486d86530cfa51221a0c35305a209a41a044f7aa1e2d5a1a0c16f069e1fb41a0821f02d21dbc5ab42ed84de0d4c27b950f05d916ae91d85ee89ef05bc1958cdb09ee2d92195c34f236e4e441ac880d102e07543c1879b16e60cac1c6435382de144463995a70b560d4c3ee8c230eda2d82195c2b702a60cac9ff47dd82de1444684834f02d222f45b98d4906a207548e0476d82de144451c84f7859a1aec4a794b909ee205a1a9c5ab02de14446398d09179208dc611835316c116ae0b7851118e634242b585ab179208dc6078353168d16ae2b5816f0a22569c6398d090b560d6c15b86bd0d763bf440b83510f3622f45c98c0f01fa253c5a346bd9472569a2d5c16f0a2231cc1a786bd0ed916a62d585ad0b52477a2d5cf230b56490a3b6c22d057e3c247cd81d50976490a35ec16f0a221af4684432da3621db48cc82cd069e1fb41ad8259056e0cb4a22815303aa2dca3e7cce505de05bc1a7816920d622f45b980fd06a207541c78795228e089417146c18d822d8c1a9c35306e11b06609856b18490f2e41181d51a51059e0b384ed1db109be137816f079657f4288834f1e0229cc7a486c1006637dc7cd8f0902c603640fe46c182de0f2c78086bd841e2f5a2ecc22525610fde0b782bf01163c042339405043e57141ec87dc854317a42f3821f05410f2e0b78ce710562424472841707963a2467182391c7200943e743cb91ca105c41589090bb205bc78c8ce72bfa1a44477888d07e20fdc00e83cb079a0f244a986bd0d561b04803855f26b20924ae0488d911a05ba477cce711ca105c0b788ef111b57642bb888c91df239441589090bb205bc78c95fd07e223bc1fbc90f07ed23be343868d0d220f24adf903291cb20ac48485d902de3c64afe802511be2394346868b05aa243c019891511de2ce248ac5d902de3a2494648efabfa1764019816f1e3223bc1f883c70abe559c26a8153122a087ca158259259124562fc86cb0d925302487c34f010a08ac4ce48e58d221ab42ec8f19069e23940b3890f122a02144cec405050e0a24027899c8bb31764b0986392ad1243e114822b12292396356834f0d2223941148df70baa25d2472c6910d5a239420293150c723c9a472c34f28661012415c82b19ce05bc1a78b39044a463472f88df02d20b44134834091bf237c6068bfe91bf15ac582482b99ce105c4158b38911b23ec8c6482b844a44ac95887730fca17bcb008c488f9f0d941af8be2867b0d3c1448281010a4352137c4c72a3609bc19e835106be44e45e145eb843e2ac219ed51b02de33642888d0901162b64134829b043e0adc1c687950f261f8486585ea84df1a440b7834f19b21b84a8d808b098e0cf41ac87cf0ad6158c15f91b31e821e6468187030cda194c780826f2c091f3e263833d02de3364a8d83590d220d3c370808b1e020afc7a0826f1a163b443e7426f869e098c856826f202a1b2c81447cf898e05bc66c951b067a0d642888d09069e022c14393ff043e33cc68585db2bf60adc0b78cd90a22342498693bf07b23b7a19ecc1d1d5d05be0b7865315b62ab455e865527f62b020b7c16f15b62af45368aad067a1d2635183650dce208c3c1948126f6469a1a1ce2f0baa0dac133938b07e625ca0b7c16f1056237c3e7416f82de0d0c44687490f9d2236357816f06862ab455e869327a653142e98adb111a0adc9da8c5712ea176411482412c264fc428e8faa91bf2ab455e85d5106d22365568abd1d3e5512415c16f06861d26a878a58867b082c53f416f957a2ab41058adb29ce2a440b787cf14fe258452c416f957a1d245568adb121e2a449e9882b0bae22345608f4106a24a4c168833d02de17f2446c6ad0d223a24a6285d307e64aac347897528223c42415c6910e921b8456d890f15221ab431986c90d962b047a0835125260b445cd8f588e9329643a482bf10551d261a38a7f10561d243cd91e115b51d2644682250f9e2ab455e88030e9219b2446c34714fe20ac4d68ada90570d2c54847c58d561502136c26d13fa2a7407f8b2481f739c4712897924b203ea3bac57319351bbe2b98c9c8a230d3c288898116e603ac3ba46bfab8a216c2ac451183de16cc28887750d7e)) (q (ReplayFast.packedGroup 6 0x3fdc7fc86451fba0a3444980050f521f72002c0d11eee034c7ef85ab0176002c00283bf22de5a847f5918f1fe6012c22280da8fbb03047f880d31fbe19a47fc87f10e5717fc88846bf81a23ddc0608ff1092e16ac05d87b9135a034c47740959fea1cac35f8fef012a394406987dd1fbd02567fa80950e5523be7ef8293051a18664778ff8812b1afc7f780950b5602ec3ee8fdf01ae3ddc30c8ea90292061c96189428c331afc7f7809501823fc424b85ab017602946db8f7714b21c2c38887130fa21d4c3e084c508de11e48758feb0a8e163432e8f45269e3fe430c8ff30aae21dc0bf8f5a94b316ac0508a6d12851afe0608ff1092e16ac050890f0f7a1eec38787b30e2e29647ef80d301ae39447bb84731d661afc4a14a6da44e3f5252cc293056e57747fc80c11fe208cc90e8fea921f16ac0608ff10176131423984711ca23fac0698fdf0526243a395c0c11fe23fd43958e5101a603447ef8a590cd21f747fc8ff71fde08cc8f48fea94b33ddc0608ff1092e16ac05d87b9135b267437c894f1fa926763de87b90e1e049400080628fbb03047f886691ff25b7c7fb472b81823fc47fa84970b5602ec05280670fba3c3c0de87210e561ee43c884c508de11e42398feb1fde43ac2a3858b09f624269a78ff28fbb03047f88ff5092e02ec05280a3013a1f747bb97111fbe24244cbc6f9129f3f847ad490f9ff208cc7fb49098b5603047f880bb0f721314334953d08f23fe41198fea907b00dc0608ff10b56265a3eec06701823fc47fa8497024a16ac0608ff10176029438587b9098a11e47f5934f1fe600dc99545ab81823fc4052841f0b563fcc21684271fd64a747f646c19d52190e48a8fee8b5716ac0528643269e3faa321c0c1085e3fc22f5c6691fbd16ae06092748b5316a48b740db879219141fc8fdd0bea4d6c7d240d58bea4ad2060c0bb1b6e036c06a80d91fbe39447bb8067006e16ac7fc87dd018209540318fa5083e20f4446953d295617ac7f693f90c8617d472687171fba3bdc1468fef093645ba2f5c5ab1ff2036c7ef80d51ca21f74060953d006e02ec031841f0eb903062d58ff901b23ddc06a8e5101b63f7c05d870b0e1a1c3c3ce87170d82107c41e89091fea03048478feb1fee183c72e85ed077a3fbc23a849d08b1030620f803700ce4fe499a900f01823fdc7f48fdd0bd63e94852926308de05ec0bf912727723d6a484c88d1fe600dc2d88ff71dda11bc03e48e5883e1d747fb488d886210ac7f58ff704663fb241ec1b3111a3fd47f98431085623947f546c18e1a1c5c38587630b563fe406a8e51006e03647bb80bb1b6e20f404a81b3036206b40d78ff51fd23d6c7878e37265e5b0c42183231fba01f47f7936308ea3e943608fea91cb23047f6483d8e1a1c5c06c8f7701aa394441e88dfa1023aa241ec83d1fe61c3438b870b0f4a16ac7fc80d51ca203647bb80db1fbe02ec05088df11ca3fb4484890f08863fac47b8ff51e2a24560bd817f1eb603ac774490f8e1a1c5c387844d21be19147ee88931e2a4cd40bf85551eb5242606a8e510fba47b441e8ff30e221d4c06c8f7708de13542cf818b228923be3228fdc91cb443406d843d2bb9237e7f788e511be3fb2472c83d1fe61c2c3d285ab1ff20354728806701b23ddc06d8fdf0936234483a900f09f217fc7f492cf1fe9237e7f7870d0e2e16ac7fc80d51ca2036c7ef953d04664cec7f5483d8fba16ac7fc80d91eee035472880db0176223446f8ea9107a10ec3ae95dc91bf1c443a9870d0e2e061c95d8eb2911b06cc0d88ff5247e3fa241ecfed0e221d4c3ee85ab1ff203647bb80d51ca2036c7ef80bb014220f424d93351fde16c491f85991fd23d6c1c59308907b1c2c033900f1fd248fc7fa8e6f244e3c3a3eec0d90edb3ddc05088008b570354728803701b23ddc05d85ab107a3fd43ee93f90eda018c42dcfd502924834754476d8fba3fb4251883d1fea036c7ef829301aa394403380d91eee02ec385876d0e4206b47ad47dd8fba3fcc41e8ff50b563fac06d8fdf01aa394405280a10876446c7fd910d077a151c7f7849f08ea115c3db871f267520f606c8f770366035472884a501b63f7c14987dd1fe616ac7f591670e1e3fdc22380a110564fe488693391fdd20ae7bb8821928620067ea86b582921ad23eec5ab1fd6036c7ef829301aa394401b806701b23ddc05d84312d421c2c3ee8ff5094a06cc39047dd8176035472880d91eee16ac7f5803708625a8438687170eda3d6c0bf80788edb1c3438b870b0b563fac06d8fdf05260354728803700ce03647bb80bb0eda1c840d78f0f00fa11d47f7884302f63c523e7c3371fb91db605080a3013a128c24f8fed1fde50742aa84d1224116ae06d8fdf05260354728803700ce03647bb80bb1b6e423c7f684a30b563fcc21596a10e16403c3908fe9036606b40d78ff51eb63c3c7d786c181e2028404e813919f60c1c494910f0aa655ca2d5d08f1fda128c06d8fdf052603547288067017611042d5916f0e2e190c7d746bf9faa1ad69138ea88c8700dca9e85eb80fa11bc71f45ab81b23ddc2d4c1ad035e13de7ad84c79fc23c3a20bcf771faa05248b48ea88683504467f42ef8e9a031c2d782ed857e079a156cd7b0dc109be233944918d22f1c156867f0aba12b48ce86e083df1a9c1af86552a8d) (q (ReplayFast.packedGroup 6 0x29428084fb12123fb204ac4792b4a422200ac0051fea06cc0608ff10b4e07540038e51000202ec050801503c63f540798134802b00147fa81b301823fc42d38067092e16ac05d874d0eaa1f443e0858d098a1b8c2398ff91fde191414b8720800f03047f880051fea125c00080bb01a603447ef8f77000e33ec7f4838b05222cdc4cb874c800f03047f880051fea03447bb85a701a63f7c2d580bb014a3c3c7ea8ebb0ea21d343878e6f1a7600547f686691fd64c2c3078ff8800b00042d580c11fe202ec0a28f77031600147f5828d1a7600f4385870d0e221d0c38b8753012a3d6c10d90891d0a078c728859f01a644847ef8547071605647f480e7000d086e1778e51028a3ddc04a8f5b02fa3aa400080ed043649aa04ac0051fd616ac0608145051a34ec385879d043600047f880a101ee05cc800809485df00147f585ab018205141468d3b0e161e7410d8f7700023fc4050817f060a3d6c7f780f702e6151c73d421b82f600147f580c11fe20a3481d807f1ca1062e0d881af1fd2001e67d8f0e800b05147bb80c11fe20294050828d05de3c3c0d780071fe616bc0c58fed078e446c21c80150e161c4438987530f82451410d8fef000a0c160c3876a843703047f880bb00da124c4878720831713f4408409992ba3d6a003c1451eee0bbc78781af051a00040608ff101763dfc7f684950316034c0258fdf0aa61c3c4498fdd0436001c03680691fde3d6c07b8098800f00040a28f771efe3fb40c580d31fbe0bbc78781af01823fc424a80bb051a012c2a9870f11263f7434680a1060a3fa40f28ff9066640e407b88f3000d154e0008faf002a08449bb4305828a3ddc7bf8fed0316034c7ef80c11fe212541778f0f035e0a341c5900f0e9a41842cf8e9285df0004079920a851b1db40a2c0010d161a1c05280a11b6e0514010878f220105160a28feb013a029405188871fbe02844388e5100021a1c34685ab01823fc46db89430e161d8c321846f08e63fbc1e48ca71eb6201c0c18ea901da013c019896d04363e949ad8fdc828b029405180a110e239442d580c11fe211e48f680a1014602940608ff1013a221c7ef80010d161a1c6db8021220219a41828ff8812b151c73d8fee802b16ac4a180059ca2034caee40018afe39440608ff101a63f7c35f80c11fe21fc47f684950afe39441468feb009602547f980d11eee034c7ef80050b5636dc0a296a1000254f417780151fd10bbe0a781b1201e0bba0a2c0c11fe215fc728828d1fd6012c04a8ff301a23ddc0a785af01a63f7c00280bb1b6e1c443a98ff7002a05147f44015814a028404e8727081e4a642e693db0dba1bc4943855300291fc61468feb014a0f1c88d87dd88723fda146c0951fe615fc72880d11eee053c0608ff10b5e034c7ef80050b560f641468d3b0e261f0433491e91ff23fbc1e7910d259a183c22846438b5647b22bfc57f0b56190c8f646c189263fba321c0951fe644040a686431d5115fe237800501823fc42398fef08f23fac1e4809d014a028c2bf8f77110e3f7ca9e92731f5d190e05092268aff00dc04a8ff3000a16ac0608ff10b5e5a840a7870d0e221c4c38b87530f82426c7ad86c11fd6190c23784730afd190e2d580c11fe202ec0508eb300f6131475484930c851b0604a8ff3006e16acb5087130f821c3438b80c11fe216bc00280a108f242248f48eb30d811dae48a8ea888f7349c7ad409588f602547f68005014a062c3c78f76897f483c39d83e50cd21a9492887df12c5062e72880c11fe212542d580bb03aa1ad409287510f7a062c7f584bf098a426c23784730e573d6c2bfd1911fdd12fe06085ad1fe1062e0c5903a88f7025400280d301a204941468feb1f5e3fdc22280831c7d0a360688f7701a63f7c0608ff11fda12542d580bb007a4cdc03185ff0e161c3c3ce86691ff24b3c7f481b12dd248743958fdc824b216c7bb4095800a02946db8ff7087e4974965400581823fc40528db71fea00142d18ff3012a3fb47fb843f0eba106c4bf9112812b03047f88ff5097e028405180a501823fc42d38f7710e2394401b80d71fbe168c7f984970b5602ec3f787190f5254f47d782bb21fa15fc907840b1fd617fc2fa84450c7900167fa80951fda0014728847b1eee049441e8fee824b04940608ff1092e16ac05d828d098a1eec38b87ee851b035c7ef806701823fc424b80bb014211bc23c86451fd63f7414687dd231e1dac8b7942103723c3cb708f5a8fbb0f249ad8fa524e654f23ead1ff1e1d1cae3228fee88f703047f884970b5602ec35a87bd08f6131235ac1d50b5602843954619a26e3faa092c0c11fe2125c2d580bb024a3fbc1e184732c921312092cff90c323f7c06b86b502491cae38788208d6b18647ef80d71eee06cc0608ff1092e16ac05d80a50cb219748788feb0d6a1ef43ea84c50b1a11bc2a3942c8d6b16ac05087a90e1e48d44a186b51e1d04967bb806701823fc42d580a1024a1c2c4154619818219a47f84005812a3fb47fa80c11fe2034c7ef80050c321afe3348ff88c333fd47f780d11eee06cc0698fdf01823fc430c8fdd051a1cac37f461981a6036e13a8fae800b03447bb81b301a63f7c0608ff1092e02ec002870f112619a430c400b8c8a3fe2002c0d11eee06cc0698fdf01823fc424b85ab01761afc262866908de) (ReplayFast.packedGroup 6 0x5ec06884dd09aa124425484a708de3fb47f7807b07861c540bfc79d08b105168478fec81a3001c7f880a7888e3fda027c0071fe203442408fef009e00147bb80a703223d6c0cc8ea901c205ec6db813f029a3c3c7f991f102fe056c1cb93131fea3fa47ef849d0a9a0a44063912481a3013c0038ff109aa00147bb80a703323aa40a68ff3000e3fc422380d104f63f0a068c0071fe200147bb80a703323aa40a68ff3088e5772027c0051eee013c053c0071fe200147bb8001014e07dc2df8ff3220205340688ea8814f00147bb81c3014e3c3a003c001028a00147bb8007033607d2003c005000e3dda0cdcdb7000200147bb8145033607b43e4419b800a3ddc000814503ee001e0e18f0f000e029e09f80a6828b001c0028f77000236dc0cc819d1d5204fc0a68f0f1fe6070c0a281fd033604e41b7853e833706741d186e082b7070c0ad417f800a3ddc0e181b91fea056e90580f523a2164a06dc0c91b6e0e5c9898fe922e2036a0a2c007000a3ddc027c1991d5205347f9819d1b6e013a092c4b3023319647fc40d1808e43fa053d2691d51015621f8ff68083444c7fb40079ca200147bb804103823d6c0928f0f027e3aa407381c51fd2034405380070186044c0bd81e922e201547ee4041824a440406881251e1e00147bb80011b6e04fc754804103ea408c0cd804f8b821b82020c0051eee01047f580d1024a3c3c09f8ea925ea013c0a2875b0231051606880051eee0ec46db800121ae07da092c0411fd600147bb8db723fe3aa40a681251fe63fdc2a081c3026a00bc00c81390d86470c2f883fa824b00147bb91ff1d5201047f5814d1fe603b62228ff681a300147bb80d100f9034e9ea8d6081a33ebc06880411fd63f7c0698fef079254f402884450bea0fe494f93fe81a703440bd8e5100823fac7ef80c327321c6433495dd0f523fe422285f5046618f47f685ff244503460208feb1fbe12ec3348ff91fee08cc93a80d1088a034c787813f1d5240c42fa8fae81a711148fe826d1d5103467f99101029a3aa4074923680fb3fcc880814d23fe3aa2020c42f1ca211e41ec84bb000a3ddc02080d101524bd403e91ca81a300147bb800708f24c9c38f87c11036167c9c180051eee0ea41d88db70dc101f67f4807100e601d4b418f5b1fba122419288e28083394403e87a11ca2010403ec4790e321fba020cfdf08f2010c0028f770f5254f47d7825500823aa403e8fed23fe440421f86690eba3fe203ec3bf097d01060028f771b6e053409f8ff31e1e01047f6843f0436480401780f522261062020c3bf07ca17947a49200802b480478740078932125c7fc89031fe9001600281d5029e3fcc09281491d523f5400380150226073c0bd80b51eb63fd407480c5226e3fac01e813728ea0c2caf886ad29b64c8429f85411ca2255c652846d1fdd00560ea8800800f07547f08fd4800b07540a78ff3024a3fd40a48ea91faa03a4062868d0d0e1a2c0038e51006e01f417282ff1fd244dc7f580c100823fb499a894f006e3fd40d980c502fe32947f78fe9006e3fd400a80d11fba0a5c00240d180ce19147fc8079053e462a020c0e91b6e04d47f080a71eb605fc6528fef079e3d14886896d070e3e9432280411fb9030607491371fd600dc20f93f9085e44347f892b31fc23fbc88a8f5b02f6329203ec1d502923aa48dc8fd4802b186401b92d70f4e1c5c03c400783aa052475483111fa9001619280690b020c94034815b036e45d47414001813a0284000868700fa3ddc00a8e51000e05ec0028149082e3aa4023830e800b005472880d31fbe00147fa807d1eee03047f880bb01a2036e06d8fdc81a306cc2d3849724521d4c1764007802a001c7284015800a3fd403e8f7701823fc42d384970b5602ec06884c50f761c5c00a803700f500560768ea900fa3ddc00a80a102f605fc23d40d181823fc423c80d11fd503b60608ff1000a3fd403e8f770b4e125c2d580bb007e061c04a8feb01a2569403d40d1802a03047f880a508de11cca168fee80fb034438c80a1014602944388e51006e00540608ff101764c9c9a9807d1fd63fbc237942c81a3034475480a1014602944388e51000216ac3878943027e086c78740d18142028c05288711ca200dc06b80010d0e1a342d580c11fe202746db80ed01a20514108896d077a577411685e50bea3fac23c9327204e0f920a2c0d71f5d034606b804d1f5d005600280010d1a151c2ad801502f603047f880051fea125c00080a101ee503c0b88fe906720b440df8fdd028a394406980d11fbe3ddc91485a707161d4c20b9060828b000400a817b281e3fa407b80a102e20ce47ee80051fea06fc0608ff1092e02ec0a28fdf01ae3ddc35a96e8828b000400a817b01ee02840b88339281e3fa414b80051fea06fc15b80c11fe200147fa849700021a2c343868d017636dc01b92eb21fa3ebc7f784790c5a3faa00ac0c11fe200147fa80010176001c7288067002a3ddc06b8fdf006e051410d8f0f05de49c47ad828d00f23fa440f871485df00dc8ba871b00f10a3600085ab281e063c403813f1d51086e0799200828b00147fa8001037206f40df8f5b1e1e3fa417f9358802b001c72880c11fe200147fa8497000216ac05d81d50b4e06cc00a8fe919f63c3c04a8feb028a162c3c887551faa078a0a2c0051fea)))) (q (q (ReplayFast.packedGroup 6 0x1d443a7870f0e8a018c0ac813327f10c1606280371d523d6c0d6817d094e001400081e30b3e135c20f856312b9052e01b8ea902fa052c7f942ab806e3aa4237848103cb3acc728408f800224bc25380371d521d1c93b808f1fbe22841528fce811f00dc75480e1035a1d1c0ac8547000224bc1538ff9000a032c04781e31fd20aac1828ff303ca3fb41e7843b0c96176c98741e5835a01a425181e4860b167c25385a50b2a3fd2153c005054e0acc7ef808f1fd1052e01b8ea9035a052c7f880c510ee38647fa8feb1182437c7f685470856257211dc1ad006e3aa40708f0f018a40ac70c87471fd60564099c54721bd023e065924880f3129c2cf8075006e3aa4000803f060a3ddc2df81c112f20a2c187808f037e06f47f48f0f055608ec43980f11fbe0c4403c817b02e20dec09943119fba3fcc38c87150f521d8c47b8feb079211fc2a1935b2caa3e92187cff300ce02f427c84a10e4a56743d4854711ee437c7f5430580ce128401b8ea9000a00040d980bf030e45ac0f1828b0ea224bc39c81c91e1e1404a9b42bb806e3aa401f859f000a06e40c1828d1fe616fc182428d806e3aa407084a1000a13e43e9854721be3fac47b95812529073e28084c6821b04347f883c70fba54fc7fc911b096a02dc0008db70cd23f7c72182c6834700dc754800503a2071c0e68f0f1eee3d6c0be8eba821b04347f5859f1fe200140cc8fef033f01548864199ac76486c8f44195896a055e2aa859c821b00dc75481571e1e037c7f58ff11fe610b4279859f000a58ec0db870d0e221c4c22891630f9a1f04086853723d23fbc7a286352a1e287a0abc15703863fac7f8859f000a36dcb1d81b70e2611443e091e91fde3d1430986090041055e7f58ff11fe610b401b8ea909e601142e384b503a2055c2e686dd034616742a38555230e3fba0abcf771fd63fcc01b8ea909e600dc75480051fc226640be8f5a808700f4b504037822605bc2cf800502f600dc728819903263ddc7ad81ad00863fac0ab8ff1019a078c0c7c7510e1e58ea0abc0431fd600dc72881991eee064c7ad81ad033e05bc0bd859f000a36dc01e80c503c61d4438780630862063a021c0371ca206647bb81931eb606b40cf817b02de010c8478fed0b3e00146db80c503c61d443a9870f02ae3e949ce842b031d055e2428db704f609d47e38fdf1fba4cd49144043806e39440cc8f7703263d6c0d6806902f605bc2cf80051fe203340f187510e1e010c7f6849522d649d49ce82bb039d010e01b8e5103323ddc0c98f5b035a05bc2cf800502f63fc406681e30ea21c3c0cf8043273a3e94a6a827b2bba10e498140e788de120c36084c480870f1c01b8e510332064c0cf841f16e658aa01bc16f02f6167c03b80431fd6039c7bb80371fe2055c20f9275078e1054b154157817a00144a1828d0e223fd43a98502806f00dc7ad819500863fac0b78db702ae063e73e8ff282af05ec002908f1fda10ac403403781ce3ddc01b80bd00863fac0b7817b0b3e001484d87510e9e1c3c38b894300f6107c237963081cf010c7f5817b02de063c0f581f31eb61f5400281b501ce16e42df8ff51fe64a0c39b874524e2151c2a690df1fdd039e05e80671fe23fdc07380c1092a124c7f68fef08724432073cff1017a001438a870b2732250c7f7841f221a49d2060c1b5000a1cd43a1872122e6055c145836105ca0c8c1be8fe8808702f40b780e71fe60304787804307b205ec2cf8005000240ec7f885bf1eee3aec3a8874f0e1e1c5c4a1807b27f23fdc23784a9236903060738ff302de05ec2cf800501d2482c7fa903b1fe216fc7bb81b303c61d4438780c11285039e0738f0f061e3d6c0b7859f000a10c44a187110ea6426c8ff8f76861f039c78780e902f600040e4818f032a3ddc1878fed08460c4423c84751fe23fbc4978e1b1fea1554866826b2a5645a2188c043000a0bfa187c18f1eee039c787804302f605bc2cf8005061e11bc03d871b0ea6078c0d892c51fd10c3e0c78f77008605ec0b7859f000a0c3c03d87150e361e743a981e3012e06cc7fa941d27923fba187c475064a3fba073c04302f605bc2cf8005061e13f427d8fed1fea039c0c78f771d761d3c38b807b08de11d4a0e8fee81cf12d4021817b02de167c0028f5b036a039c188846f00f61c5438d87430ea6056475d854723ae3dda188cf5b01ce06d4021817b08fa01ec38a874302b2151c875854b1fdd0c3e0b7804302f6001418887ab0e360c3c03d8fed08de11d47f790eb0a8e0c947ad81b50c410c960bd941d031e3fd470d8f76862305ec0b7859f000a445c3a98e1f1d763d6c0c78f76861f0efc21180430b3e001447588f7080e3fc47fa80970b720c167d98f7685ff250c05e92fc85df2d3c89642ed851602e2095c005128657747e1827b1ca1003e3d28735080e003c095428d819a001401b89430e1a1c4438b875300f64e6484d846f0e5507b60d980cd000a1ef43df899d0e1e1d4c4a1939d20c2394415c81cf9f4a09ec7ef41c585963cc444241b7800a58ec38987c123d244347f7419dac7611c41e0948d0e19066e002859314523fd2068c4ab09b501f63e58532809f10ac27e8007a48a250a002c0051eee01f40038ff1014e00147bb8001000e3fc42df804f150a07da027c0051eee001c7f885bf009e394401b80bd0002) (q (ReplayFast.packedGroup 6 0x5400280031fd658ec38587350e1e03240008e651fea16d42cc893b1eb60a2c03481b50e49005601b8ea901ba037c00a4079800601e420f910d27f101e601b80031d5201e47ad81831fd6011400282ff08de0cca03cc067002200dc754800500fa3c3c06f82031fea06f403c890d05160f247f693350a0202f48be4079802201f478782031fea06f401b8ea901be019c0018feb000a00047f880c300f2125c7f684af221a25e420f843f051645e4095407988421254009ce650a021cfc3d792d68007004401b8ea9000a004c728836f1fda01e47f883a30186061c0c18f771eb649d4001870b00fa3c3c73782031fe901f6078920080f300441b784a708820ce2009c01101da2362008c0131fea00447ad808f1ca23fcc229800100f2052c0638ff11fbe129c24083c904f63fb4215807d02f6590c146407d89f200dc754800523d6248c7f584f300fa23da009c0371d5200447ad80e1011e39447f980011b6e004c24084831fe23fac04580c90e5e05f48728f76802700dc75481711fd6011425880111eb60384034808f1ca23fcc002800102ea0074024846d1f4a151c218895d1eee24ec14582631fba081412e87670e1e004cb1d83bf07ca3fc20bac1711fd600dc75480111eb603840478e511fe60014000808d02f64a54396834f02f646242588f5b00ea00dc0008db714661b8449d81c70b76098c7ee92ed1fd2217c920909482e312c4008808f1ca200dc0008db7269a0d3c51986e1038e16ec2cd40fb8b72136a008c075000205c47fa84b10aaa073405c801102f640040ba802d01ee251c130834710be0a94a018c8a802303ec7f88ff3011e39440b88ff509621554a178feb085a00dc75484f3008a07340008075017200140c68f0f01be4a5439687330ec61e943d188eb1fda43ac23783e3002207ec9e581911eee16bc83c41fb85160c8c13591e51fb906360b88ff5039a15542588075000203c40bc92fb06f655620b8c0fb1fe2114c0a5c0c900f103ee0478e5108a600046db80fb1fea052c0bd8079018e03147ef8f77262609f487481fa8297052c2ab8db7011e394407d8ff51fe605c4af881c123d63ddc70d8fea82e300dc6db8001011e394407d8ff50902129c7f984531d52063404691eb2a0201e400c8feb1246031c0b884f315863f7c1a394d5278506366db808f1ca203ec7fa845303223ddc0628078829736dc0478e5101f63fd424084a71fe600dc75480050d8e50bc875846d03223fac7f683bd1eee13cc2118e1c81f712042aa81cd194e1b1c01785e1032e43349af90e72335023e7f980371d5201dc01f80fb1eee02fc0c382bb07463fd40478f5b0aaa437c7f584f302963c3c648859f0b31052e2aa83051085023e07d8f7705763fd401b8ea9030e0e8c7f980e1035a08ec0e8808f0e6238d40a58feb0e9e437c3a28854811f1d4404740fb9fe6001407d8fed0856250c188845305563fd42aa90e1031903ee22982ab1fea071c000893b096201d401b83cf05523d6c2aa8231074605ec863817302ea006407b826b068a03ea154c3cf006e3aa40c182a907150f1687c8ff4831b00dc754818d07450aee22982ab817a01e20dbc43d1fed050625a90eb08de00dc754910d083e16740d181cd038e074c3a7874d0eaa3d6c7bb8fe90e2e1f040be82ab25da3fc47ee8645098a12647fc40799fe63fbc03a80371d5200e4002800100f23fc421985a3092e018c38587110e261e9439a87b10f9a1f040a084c51e1e11bc1fc83c51fd613cc47b85311fda43ac0db8f450a8e11442ff860f05763fe405c828b1df6161c08689490e410fe62d18fef006e3aa400284af1fda13e42788530878b3fcc03c8ff10b4610cc24b8005006e3aa401c80630e261f04262846f0e161cd40a08f0f0e221f3403a8001285a151c15d80b905161be47ad80f1078a0fd4ab4910d124a3fb408884f90a690f167f98ff1086600dc75480050072018c38587d10f4a168c24b87dd1fda13e444c840b0b1616241e281bf1ced0aee01b8ea90386072404c8f7680f33fcc00084a700f2136c002846f090211fc7288feb086247b2049c43109e627f203cc00107f2024c75895dd1f8610d413d8fed1ca201e415d8f5a87f33fcc01b8ea9007200147f5843100c61c2c3d288f707cb3fb41e4c3cf2e263fda1d8c0371d5200e400284a709523fbc7f6842b09f20ea69228062874700147f883a31fe60ea4403842705523fb21d4c3a31fe63fc401b8ea9007e00147f7847308660bfa1d1c3a31fe200dc754803f000a0ea47f7847305fe107c93a83c71fee043494d911b0a763ebca73922487530e8c002836f24ea201a1d1cff1006e3aa401f80051fd6422438c8731074613d408543a3806e3aa406f80e109ed0e2e01b8ea9007e00144a182ff08de329c188c3111eb50dbe21b910c861f16fc1878f76867311fc09990351eed0c46386871706210cce01b8ea91eb6060c05e800500023fac81d8e191fe23fcc25383258b7e136a188c0371d52060c78a4305ad8205e2099c1331fda00dc754800500020314182870b0e221d4c188817b030e394436391eb0aaa4fe47fa8e6f1e1e07249979359125e09a41a3952a8623129c00084db061f00142cf85b103c606cc7fa4305818a00dc7548039094e00140008063083e1362099c0371d5200147ad80e102fa06b401c80c5060a) (ReplayFast.packedGroup 6 0x18fc364942681bb01c4000828b017212b47fc829f05321f3c7f4409b818a000c7f7800b093a06cc0368005000216941d882ed1dc1025e8478fed011a3d6c0ea809700063fbc01f80c5083e0034005849d036601b40028ee122de167c3d9907b08de135204bc0f1039201c401b8001051602e42568ff905260a7c14c8fdf1fd23f7498693b9069a06a2046c0c5006e3aa400680031fde002c24e81b300da00142a6889522ea1d0c04d874d051601e60f0805b87120ae49868fde807f003401f8f5b00e2016c0e480031fde002c24e81b3006e3aa4002800100720314031870b0e221e943ce815d0ea60a2c0f180b909523fb41e188d10af2117202dc00b006e3aa40028f0f00720314031870b1cde051201fc00b00063fbc01b8ea90a9a2572006c0371d5205ec0c391eb1ca1002e0018fef1fea003424d84931fda3fc400588c11fd5002e7fa800b00063fbc006849b1fda124c7f8849f1ff223947f980371d5200e4b5087110ea61c343cf870b0ec6025c248800109e60f041f1846f08ea1154728895d00de3d6c0e6828f017204bc7ee82a71fbe05ec9ad95011f49003601f8ff900163fcc446800d1fd206c40058ff300063fbc03680371d5200e406296a101c61c3414882970e2e3f7c02d82711ca1016e01b88de807f00347f481b100163fcc0018fef00da00dc754829f00f2394401f80bf01c602347f5800b1fe63fd420f842b00b501e60468feb00163fd40008db701ca107c03c8ff1095647ac24280dc81cb00347f4829f0362002c7f980031fde01b401b8ea900720314071d1792d4103761a790e709ad02660bd80e7269902360068fe9053e06c40058ff300063fbc0368043886203148bc8042801b002c7f98ff500063fbc01b8ea90002074c04684ab10fa3f740068feb008a13cc1e08431018a010c385870d0e1e1e743cf83e308ea3944037885f1ff2328c80481ad035e151c7ad8f0f02f203c41bd92fa801b02340058ff3001a10ac0a2400d818a00dc75480391fea02340058ff32d421c3438b800d268a3942006c70d22c61c2c3b1870f018a00dc754803903a60004255887d1fba0d44002806f23d6217c642885d02f63fe41458fdf23de328c12f935b001a06b4084408d80163fcc7fa80371d5200047f8808f1ca201bc42f8ff9007210ccb50870b0cd21d8c7ef827104f63f747d2820523dd01e67f9841f085a109c7f5805ba5823fb2005cff50016023493a8ff500f2000402d408d9fea01e401b8ea9000a00040468039018a018c3868717013212ac2d884d708de12140f24099800a00dc7548ff500720314031870b0e861cd40018fef00163fb424d806d011e394406e8f0f01be06bc0948721013207340e98f5b1fd20d8493b40dd9fea02340478e51009601bc03c86eb00163fb40018fef09360f0c00280371d5200e406280630e161e9420486a50a0e01b40008db703a202640d6818b03623d6c7f480f126b2217c1838ff9079a180401982010dea038c072867909d1026603780031fde126c1e187a5081201b40008721051602e425c8118811f00dc754818707450236000808f095601e404684dc811f000c7f7800b1fda126c1e180791fd602340478099081201b47f880cd0b5217fc14586591ff212e4333409980f2000c7f7800b1fda0f0c24d87a70f521ef4047859f0b623fc406684710989023e3d980031fde00040088ff10956135c2378ca108ad00463d9801080f303b403c80ed011b3fac0018fef000a167c2d881991fe101e60538feb00063fbc0028ff12c761c2c3ce8011994239ea005c0550002002c08684b522360f440018cb70b25002e25a85b12431000e01b8ea9002201e47bb800b1ca2061c1d197250016394403c8f77006e3aa40c383a300063fac0228011000a04cc23793f905fd002e04684811fe201e47bb800b1fea169c24b80cd08de03740f684c48017002c7f680791eee02342408ff1019a00dc754910d011e107c7ad895d0a8e46f40a0408f839a0652005c0371d5201e47bb81251eb605f40d680690132023c04684811fe201d4002800102560a2c05c81d31fd20a7c00582968257125406685ad22d504960478099039a055a04cc08d09023fc40018feb0842125403c8f77019a11bc01b8ea9000a3fd409281b30b4e078c262817d0f7a3d6c3d481cf241d023e04684811fe2000c7f58421092a01e47bb80cd08de00dc75480050962117c7fa81250366169c0f184c502f605f43dc8f5b1cde52fc787408d80f23ddc0018feb006e3aa40028001011e3fc40668099016a124425784b109663fb47fa81251ff206cc2d381e302f605f40468f5b003258ec99b81730e16151c3e886550b190266095808f1fe201e47bb80371d5203740a58fed21d650742a380988297023c7f880791eee16b4002808f1fe2000c7f5963b0e221d4c24a812b00f23ddc0668075006e3aa400081a301720a2c0a581571eb5052e03481ad02fa3b82095c0791eee023c7f880cd006e3aa40028ff50366169c7a1812580063fac002818e81bb000c7f5841f084244347f6408f80f23ddc0089725026501e6008800100f2394404784a709020c92047c0111fe2023c0cf8fec811f00140018feb2c761c2c3d2870f0192004439d808f1e1e01f40e18f5b00d203740dc8ff509621e3a06ec49500ea0004392828b024a02e2047c4950022))) (q (ReplayFast.packedGroup 6 0x4c447ef403fa4ea3fc406480031fde003c7f688d10f5e1c4c0474013801e3fb40018fef006e3aa400280131fe249d401c80c90751004e0068013001649bc7bb401380163ddc00985bf001a36dc01f401380163ddc00681c3000207da007c013001e002c7bb800d038636dc09c803fa39a00dc7f9800b1eee070c0018ea9000a00040fa81391fc2540c8a08f5b0abe4b948af8a2702aa146a009c00f00163ddc00680031fde00dc75480050002480403e80f524ce3d6c7fa85610a9a14b2007c00b1eee00340e180031fde00dc754800502f600e40079201002a01f407a8f5b002616d42df8ff51fe249d40dc854d0192256a007cfed1fe613e47fa800b1eee00340e18db7001e04e47f091cd002749040cd400f82f6002c7bb8db70b7216ec1d18d991ca100367878fed00063fbc01b8ea9000a00e4007800d007e2342006c0371d52003478780df00063fbc7f683c30936001420f927500263fd473296410e6d004e00590f91eed003e009800d1e1e3fb40058f770a0213f47fa8ff3001e107c87c9274801f00dc754803900063fbc7f683c3093600140078ff10192018c0bf870a801f3fb40058f7700063fbc00290e1001e151c242907b1ca21ed43878942802700dc7548f0f01be000c7f78fed0936002c7bb80051fd64fe400980431fea13f40e38ff30b6a011430f8ff0808b000c7f780052c761c2c3ce921c801f002c7bb85b500020342006c0371d523c3c06f80031fde3fb424d800b1eee0014000846f001a3fc40078feb27f2004c7fa84ab01f5010e02292d7007f1eac3d791170e260764a9b400f9e1e00347f8846f1fda003c72880031fde001401f804f1fe500fe00580431eed003e787800d1fe211bc0018fef1fda126c0058f77006e3aa40028db723d606447ad81b5007e3f7c01c80c7001e3fcc021c4412631003e21584fd00c6003c385403fa62247aa006c46f00063fbc0058f7708e611c47288feb009646947c2817b1eb603240da80371d52037c7f6800b1eee000c7f7800d0e6e1ce43a290a302b20a2c2a68ff5038e21c425c8ff905260a640468fde801b12ec01b8ea901be000c7f78fed0936002c7bb806d000a39947fa81c724ea00e403180db01821c2a005c00b001a3fc42d380cd00063fbc24e81b300da00dc7548005007e06248b5403f807e3fac021805b1e1e01e40498e211ff20a4c0488fde8127003493a870f001a3fc4066808f806e3aa400292bc80f300340478e51007e3fac025806f00163fc42d380cd036615dc00180371d5200143a881e303ce05ec0be82bd1eb63f7c138827b01e252fc4a994410ab1016e145800d00163fc42d380cd03660014000805b1fbe02447fc80790e721d4490a4079806e3aa406f803f1fd6010c005800500f10246006808f1ca20a64046c2711fb9016e0068ff10cd2016c7fc40799cca38847f6405b806e3aa406f803f1fd6002c0068ff10b4e03340d98005057a3fdc0f382330ea23fb439c8e648087002c0068ff10b4e000c7f78005008606647f5404380861f747f64043883e00340478e5100163fc42d380cd0366000c7f7800500020f0c01f8feb01da3fcc27c88990f561ea43a987bd01323e6201fc0031fde002c0068ff10b4e00140cc400d801606cc0018fef006e3aa4002800d1fd6011401f804300b6107c21d808d1fd9016e01f800d1fd6002c0018fef006e3aa402d8e51017e11d4759815d0e29016e006805b1fda4fe4048405b80b601e40214091807e00dc754800d1fd6011400581b300063fbc002808d818a22ac8514079800600046db92b307a200bc2548edb0dba065c046405b80b6000c7f7800d1fd60f0400580371d523d6c2a688950e961edc70b83db12b9016e01b8ea9001a3fac022800b00063fbc00280791eb603840be854d00b6042a03cc0c500f20244787859f007e00dc754800d1fd601140018fef001612740d9857700da0014770872502f61c3ca5f80630ab24fe427592b28123010c03c85bd0b3e00fc01b8ea9001a3fac02280031fde002c24e81b300da00146db80df192245f40bd85011fda4acc01783d1011b4dac0bb4079807e000c7f7800d1fd60f0401b8ea9008a002c24e81b300da000426a84dd08de12a406287250f424fe41f140439fe6000c7f7806d001a3fac005849d036600fc0214071895248f202dceab112900fe01f800b00b606dc7f684f9014e3fca02dc00d0006016c9fc8ff70952106c307933e80b700340388091006e3aa47f58045000a018c38887530a7a0c3c0bd826c807f024401b8ea9001a3fac02280031fde001401f8f0f00b601e47f693f9075101e6145800109524acc20d802b260a3fdc7f4860f053e3fe2038cfeb006e3aa400280931fe5016e01b8ea9001a3fac02280031fde002c24e8005083e018c38587110f4a1f3496b8fed08763fcc2d29392807f00dc7549637222e1c4439c875101220a2c01b8ea9001a3fac022800b03660014000806327f2107c25484dd0b3e016c0f3400d801606cc01b8ea9000a003401f8f0f00e258dc39c8751011a0a2c0488078811b002c01f8f0f00e200dc75480df00063fbc24e81b300da0014062917c80e314040a2403f807e107c00680031fde002c24e81b300da00146db80c5011a3d6c03881c91fee026c7f9908f012e3fb42a383c3297e05e406e8ee1214615e43d4840d0bfe) (q (ReplayFast.packedGroup 6 0x78e3b48b0883c30d94083405bacb6016c53481031491076666a857119f1073e782816e839b3a748aa909e837b018402041b79e92471a0dace8b169106b60808040835333f42b88cd68347543ca8f419f8c5e1ada0cec2551f79066e2ea864b258e444427141958c2e3cfa0c8c5d714e5038e07181911ce1063635595ac828b05bc0c78145031e0634ad789e3032a27842e8804113aa279c32a8f53032f0afc7564195831e064e29c86ed0c721b448c290fa831b065c0c989e1031a06520c9c041030e063e4f28193031e27820c9c193032f27642b889da832727940c9880b2196279c42081970686277a0cbc569032b14444c8419393ce46dc4f2418faa1e01020c6c57313b5061e34886ed26d60044a7390db223e0afc0c38e3112be10bc7ba418793b615cc4c840118082004450481870317543c0924187802228240c3821f022227f42b985111329061e0088a09110227140c38797141647ec4eb898713d20afc4a5838c830f44bc407940b05b90046a7389e9030e282c15f835f0d4607bc008838d140e194c3ca85db03be192c3c1913f13ad061e4e28a0b008227a40c5812512c2061c1a389d68317282c424818b043e397c4eb8515008d062e7b8891d140e49fc4eb418793d201044b089d729aa280c2b685630ade27ec50082371329060e112804082ff0d94ab2417d8fae5782086d6670219038e0e080e282f304fc0ff4015869e00520bbce2d068105d679f936c82e713ac996417185ca0c6a0aec5df124d056e01684e48013198c004415985e24f7a0abc5db1835049e354812682ab0d64617404785a2011c6ac412ba36e204c38186550702532408495430ade04aa094c129024a14445334141a9aa05ba094cb970ae22e62092c129197a04940b74129997e1a5c64c8b2d02522fcc0a88a04825305040948b9e8283003465a82e5028230ec1938cbd028b1a449364141828232d40a28b9f197e15f447d4141909605041a48145064e535465e4145828a212c0a0816f02971bb43489426828b05040948cbc82832fcc4258cbf06b204cc32f8cbc826740340b74129997e1a5c35b880b21960b44425812906a20e049a4865303be32ea095c1bf092e0a4487741299d1a1f0a092cc990ae640345524119a3460002087c3e927dd0436023891c8217175c2fe41098caa551207dce03084a37e2061c0c3012903c6972820714b503964178c9c81c7064484140dd9c66293203cc881139501064d8909100f226f44d88041137214442b9898c80f305bc34886ed21b64312021c5d504de20da020c00d137e26dc02089b50d6620e48db88170f3603944d580e301ba010c4d4865b0cba464c8e0838d0366032c03c817b22d5039602089b50de203941a5926d21a23f02072c9af072a26fc10f869701ca4e92076c53902dd039ead7816e81c726f44d5804301c503961f089b081c70e048db86531016077c8659349137503864c3811e81bb26f44d580430701036eafd925e81a3133c3ef94ac81830754a5140bfa3ea0c72053c26d1342100ca3b409b93d6285c4d7866f138d02669e8886c812f57e42fc409385a23222048d1d91d75023eae3825b06b227fa046c27926e101f681282551f8901ee1b9941480f30d64ada91930aee4da4691407197b2077a02dc10101fe2bba02ac6b325d20442027d38f0221011e2ea83a5045208acb34846b0065011602380eb0326043a021c35106be0d644d39139135101062b289b0807f0d3c04583530fd900de34c87db0c09005604282848027094c812401186be551a007c43922a900362cf816e801714fc3c58e0c800f3a6c12a8eb6800b2464a144003a82e2ef2000c001000e000c3ee8fea8007002c7f98001083e00dc7548039000e000c7f7800509e606740db8ff08017000402a80068003002c7bb80111fe2000400983c4800300447f8800f001a3fac0058f77000210c490f8ff2802700447f8800f006e3aa40058f77000a36dc00992bd1286031c72892e71fbd004e37580031fde1274009800d1fd60f04002870b0f3a115c2c18a0a802700447f88007000201c2008c0031fde00347f58005085e58ec0cc870b0e1a167c3ce80111cf649347fa400f801a3fac00380031fde001425484b51fe23fd4217963b03321bac38585792245003600383c7001a446ca9f915500163ddc6db8015001e086c93791cd0081003e00384b51fea423c7f88ff9092217fc7878013001e17aa009c1bd01923fe40018fef00da00dc75480051fba328c14c870f284245bc95e87d90f663bec2c184bd08b5003e00384b51fea3c3c0de80c91ff202d405b800b1eee000c7f7806d006e3aa4002800f0e161c3c39a87432db63a8c7f482e5073e46a41be82f51eb5003e00384b51fea3c3c0de80c9006e3aa401c800b1eee001495e800f1fd20a7c25e82711d4e3942007c0b725dd0036007800d1fe21bac219853d1fe5003e006810d000d00368478007807e004c0bd800b1eee00340e18fed006e3aa40008db70072001c20f842b27f23fcc7fb85bf232e0c04a4283891ff2003c0218e51008a11bc03d815b034e0e5c38a8ff526b23fa43c482e5074101160058f77007e001c7f6842b1fe63fdc2df8eec808716fc2428eec801f02f4728848509a9001e01b8ea9007e004c00780031fde3fb40058f77000a36dc00388d11ca21ebc38992bd018e) (ReplayFast.packedGroup 6 0x157a192c3250a22174c11586930d5e0ce462b833312e90ce6457857310c90cce72b86af0d660904190830a84cb0b44b438265006225d2197c1a9102e1e6c15f91e122722c0a192c51123ed06a635b869b236e2d548db86b70d360c9435d91b704b61adc34c869b1a6653140d44325aa1e34ba115c22b06474ed4088412b8d261ac2032c06502550c56032916a862301941b6424580ca0912187c06528b50c1e03293f2860b01948bd430180ca1ca2102c4b9081d014e0298635040a3c9a029c0530c6a174c34986af0822188c8e19667255e3c9a029c6350ba61abc3148ef500a6090c20885d30c6a18a4a6286932cce4e0404b800512e643aa102c6350ba65854121815d298a107c34986af2cce4be404b810f12ca00141f8897501ea03e407782051e723d947678275027e39b473042ffa2224d2c2568eb11f0d07b679f81ec85eb581404042ed9c460aee1ee919e8573028c05288c685530aa4568403f807e1e045c942a98ae6341211ec2ab1a8a08f46598d070552350431c93a12a4d0aae5af950f1a82341ca9385110ae62b4a11ec061146d086610c823c85530aa46a2950f16bd0aa61c2856b201a34f214bd58b02250a3ea0d811084e3316462f903d18b50696680827118160b3411291ab02de1dcc3bb87e5102e17a433986b71a0a0a3c0d242719a0209c4a878d0484e3340411281a504e22ecc165816f051f56bca4d8d0284e3089418a8c5502de56bc6818a1b12c6400c0a48f810fcd069664a8061143501ee1a6837302c201ec0d282712cfd088e6bb81471ac901b61a581f308c101ae111806b142a01b44fb8a2302de15943788a3521b20aa2146c2690bb601c415c95ce80db556c0368a4684ef03f401f406d844601b40c78e9700d62852111c9a30ae6288a0e5c3cb2b6501b61ac804100d628541b889a323661e548a3962f144501ae2b88a2280d3176c1b5406580da019440682fe80cb019417f806c80cf04346ac40658f060194180806712620bd4473820b00d214544a6406980ce0c0449888170f3622b40368f4f05d9019e40590cb0602205c3cd914700da019c0358565051e0aec10f81cb00d225ac13b828d0ae60b8c13483470636220c07e952b01164ffc4c090f51ca501a610f820b00d2082c2338783228e1f8416e82ab052e19dc1118f7a839715943c181cb071224cc4548f8b0ae623840968874857715943c181cb071201b415d8923126604b44708f8b11510aee2b282bb12d60bb603681cb051a3c0c18d42bb83960e24233820b00d20aac045835b069e57149d7930c80d31e0c0e5806900d60aec44e428f8aca1e0c0368065051e1444176891d051a0aac1a188c2851f179445489331f160a3a176c511045208ac2ea80650a2a0a3417689731c5e4aac9b08c68860315c44ac85710f06072c1c4806900d6390447383010aea04b443c43018ace25120e5c06d03960bfe35b806d0d2e1a6c4b442f59f1622b2155c7831f160aaa14bc8b91f1623c2146c78304ee0a5c7c5828c852f1e0c4738f8b04ed0a362b288ec8397072c146829685db1e0c034806b05da226c323889c852f2034036811f1016432c3c18065051623544c1869d060223c413482ff05ea0d445c08297011625dc2b6893685eb1b9c9a482f4860301a4035832e85ff222c2b9894c85eb194cb02883085db1e0c7c582fe833709a428a819a855715cc435428d8396261c406828d0f063e2c473816f0f063e2c2b288ed00da49b433f867d11f23e0c2b888e0851b01b44568565116a05bc936867f0cfa230c7c1857111510a2e72b816e83970a2c036828d1016432c48b82ab22720d441c0934903950aae146880d0f060bb2146c06d0d6e1a6c482428b91462324036850511fe040c4224277916a1594456406d84ee01b414585690ae62512145c8830aca21e213bc27700da225c13b857312b109de14682ab04ee01b4145428d84ee15bc146428f91c2043449b428d84ee01b4147820b05190a3e036827710d60a3c43f878716e109de03682ab04ee21bc2b988fe84ef09dc03682f5068e082ca6a89350aea222217ac06d05ea0bfe435857311cd0bd617a816f00d201ac7208787105216dc418827700da56bc17f887f0d42477432993e112c2222a17fc359107e15cc42742f580d201ac7208787105216dc418806d1166218c350857523ba3a7c454428f80da0aac034806b10d63904437428b8ade21ba13bc28b00db0aac036812d02660a3c4b741cba12620c2036c13302f609dc155891300ca01b403388f5051e25bc4c5835905ea24f4045846707ee398c0e58e4685eb04cc2b88954851f04cc14742ed91ba3e2c45142bd82ae0e92119c07f010a022c096816102ca09a471e80710466055c7f142bb9c82230a155d4e712aa0aac2b9889085733b1c15342ab82de49b433f89550ae2159449e896f055320ec9be42a784d229c214bd26d0d02251a147c56512a90a362b7856d10e90a2e448857312a909f6329857703aa0adc743826f869e0cf4784811c84c32d2c2878b5284bf3adc09f8f1a815701048d88144815301cc03a80a901565a2212ec233045908ee9028288846f0d7c97142338062178c1338204846300cc45b9538843701d428942058c964dfc327420380a211220ffd1f3077507ee6b786e083ef428499341ef841a3ae20f6cf4d1e960a020f2d0db0225))))) (q (q (q (ReplayFast.packedGroup 6 0xb440d488170f36049408580cf01ca2c92085c2d10352205c3cd81250aca04b42bd8c3701cb18ac3b7409f86b2298a023c0e500da06a44069147008e027c10f8111123a144464f8bf92c5e2aaa04fd66705ba09c49e24047813e039403696670baa06a440590cb101a451c02980550c7e087c2fb91ab008e449c1a185150a222a8a023d6670216011c41340e596660394094828b161d04a61c4806d0352205c3cd93bd2365027e036809f025205fc34e86b7102e1e6c1c4891d170a46ca0bfc389043e3d5c440881719520cc2094c5e50251027e03685e502523d5c04f8b0f1102141410f80fd0222442445880ce813f202c865880d0f0601b404f8881043e0e54a58806d0baa202c865880d0f06599c1a5891d0a221c741a1875904b25204194409f9666039457d809f02fd0396b3380250a2a293c2ba8b2280db2cc492386ef155201b45fb8e9701c901b666186ef155201b41488c3e81cb1524658406d81ca05bc59882a717ee4ec409286411c6208949d886f121b608240368dae854f261c5d182e119860d44495810701020a9c2ed8ec685c31d6c4c3831c85230d3c170419f8ae62a0204cc6b3063200040cf809880eb01cc03a864e851f15044a0427185921454033419f815e22045328b91020a1a640cf42659e920e52127d3d52329076635984e0832346ac954400d83b2003469585110321003600680812a1e2d42006ccf916a228b42b88cd51a6600340a08c18801b0034631835906e220fc563419183222b1a115c35f05961e6c3bb8707071a2b5ca83400da9ce2d440068d2b044a02040068d2b023e06a44069147045500360068e571a4908ae8d58987183106462b98cf8819f06440958c5d019e316c115805318b108ae589812b2a1e3172095c0cf18b6039c09540cf819e195462f412b851e30ca067c0cf18b204ac62e89ed02de093c31c822a849f27b40c886ad131208ae0308c328257317c0c8838106a244e45ee8c5f019e316458991fb043e17fc02a40cf98be17942ff812b019e09c2095c69f0caa215c9db40cf8caa033c095866a819f1954067866d0257093c3fd40cf892e06fc0c8869f0caa0b9414880cf06020ee41b4822b0ee604ac92887eb049f1f84a7b8b128257093c095422b8d3e19542e887e50fd251e44b140378caa174401b8109049e4de20c8c0af18ba06440a0c347028106461158c5b18be2e240f08bdc815f2e2458982cb032208ac62d86b3015d08ae17d8c59032230cc1328c5d17121a7418d8c43097a24e415b90c3274a087c1038c5f0d6e202c865822b0aee0cf462342fb98be099462e8b890d3a1adc40590cb12022c4c4408505043e03f4088891d22120d0c5ee932515161c2462a426584ca05ba147c06113d9099662f86ed0d222e2480682650ca6473c9b58bdd0e923d9a132c6ab0322211a120c6330d563d8a114c6ed02dd06461148c5d032218e462f8b8902de56bc4c48c5b0d0e041c1a88947264908a60c8804f043e2e244408b12832331640c88c5d18be08a462d85db17121a7435b88130e06081c18d8b13069e574c5ee812d04d239ac539860684574e348a6865303be4c92114cb890d3a1adc40987e91d6906460c880e718b5064662c8b892b1e2c4a095d1ab162502bea4f8c590bfe317431f9509101a451c16e821f1e4d02668578ae880a71abc2e980532d0e0b441a3869304d23b1c1d2851528fe4d9a029c0530a22026405781a9101a451c088821f23562fec35982e30206063a04cc0af035220348a38111043e46ac2e986930d5e15c42b382dd11d2302c164868f09d613b49574053815e06a4406914700a6044410f91ab13de023e2b893ba80a7014c0d488170f361acc04c851d1cae571c04791b2813302bc04c812b0322174c10f85fb25560fcc34981a9102e1e6c40590cb02de08ac114926d151646cc1ac8ac4845759bc1a18c14845315a435781a9101a1e0c8a391b1030a03fc9aa8259076625d450d4191843e1a4c0b7926d273504ae0d48053015e0644095828b0ad620348a391b1020615cc40b879b15322aac8d982bf294656141ab8355273e130c24c83148323599c04c821f035204ac40b879b051606448ac917e8323174c2fd83f30d264aac05781a9101a451c8d886af12ea0ecc12c91311c6504ae2e98099043e17ec2b2857307e61a4c357886d14fa4aac0954099815e06a4406914723561abc2e9822b05ba0b24349819104520b8c04c89752cdd06462e9822b015e06a4406914723561a4cb3781a9101a451c8d586af05ba0b8c1648099025725d412093e280a718d42e9810f051e08a4115812b015e06a44069147043e46ac02994c50d261accb3380471d96259c4b9910705f6311c0c7851b1de2395c29f412b80a60e243e340af82de02bc0889667008e0ccca8f40af84ca02bc1a886930d5e06a440b879b025649b42e99261219e46cc590412b84ca02bc31a85d30d5e0bcc18186b30a2204ac46b8040815f09942e986af0d6617e419280af06720644aa082f30a8241da19cc265064a174c34986af25f2025c5a282fd26290c9613283510ba61abca62805305e618a432983810a3d099613283252a3d09962e9822b064a1a4c35781a9102e1e6c1328e570666229444f915911890cce72b81110452174c11586930d5e06a4406878312ea25cc16488cb18de348c23585b322b6) (ReplayFast.packedGroup 6 0x31c36f86db195602fc6f681fb0946053499b40178052005c34885190a82383201cc03d0076369a014d64d002f00e400b8073005201bc9ec40bf809a495203dc6930d220bbc6a38225147234b201cc6930cf61a0436f86db0d2200e406b807b022602ac0c583ab073e04940fd830b061a4b94151922f026a00b41328009048d02ae06b921080f700e403d80ab02f6035c34891d5064207f49258ded017e357c13d94d304a2471400040bf8d220c8420f80c31bce02fc40340c38b3e107c21f8447088a16d49b28de50186378205fc6df0db6051c0a68d8523fe07ea055c691075602aa01cc0bf01e205ec20f82b70cf61a0434880d106420c741c48399025636446d281b1025e066c742822f00720c4c0bc8d68825f36440988244825701ec05f8691083e05ec07880d1064204ac0a1812f02be07241128260825f01ec05f8691083e05ec07880d10642050c095812f0d220724112957083931a4c348817f99d615c4689415f8db61a4428393e70a41050e348841f02f603c40688321072a04ac0a189b3025d050e3498225156e04be66489811b3605e40a18d8c825705ec20f86930d2201ac0208395044a33240458ab7182d034634986911b2e0344062806b0082368c9ce82250e222adc50f8a410ea6287493d40f18dbe09ecb0740d182be04aa05fc113083e0adc3498691017e08bc068804101e2296c112819a81e30104348822f056e1a4c36f86db1ace07ec6ff831d05ee0e240cd8d65044a00ec8b68573143d034608986df0db61a440688d6703f6050c18e82f71ac90346349869101e204fc0a480d11b2d02fe089807b083e1b7c36d8691017e01ac097859f075a05fc6b381fb1ae6031401e806306421c441c483990ea6079c0d88d7082ff0adc33e867b0db64c6c0d488130e0655143388653266612ec1c385cc825f1a44035804102261a4c33d86df0a7e1e2c6f38d7701e2296c98d83210732574c49f8144817f044c34880bf025e14fc3c58d9b029235da05fc67b0d021a4485d80bf064104be03d86db022604bc2e6843f0b961a440e8812b064205fc25c891082ff1a4c33e867b0d224bfa097c07b0d2619f433d86db0d22111c2e489f103a204bc8f141798dbe3f8448d415f9b2e1b7c36d817f029207240fd80e9052d04ae6cb86df0db605fc0a4922703f5002e348800a80f71a4403d91f91bd502ae0f989512d5501ee6f5807b025608a4348841f0cf61a0436f8321063a0e640d48d9d101a451c0bc8d8f0626057c0a1922f015609c45f741798d220c7434982f7026a371c7a482511b5d01ee095841f056e1b7c36d91d5031637ac1cc81a91be23674409870300f6044c156931b02be074470886e30cd9057e348831d05ca05e46c7407b8d220c740d4880d228e367417291d50dbe1b6c03d815f2b1607246c7814302f202aa0afd1d50d2609940af8b9c831702d4059867b0d02072a095c67b0d0204ac05980b523aa062c0e5c3ab073e5c440f4830d024904c66c88691063a1b7c0a481cb1ad207240988296831704ac348806b0dbe1b6c6ce8deb02860c746c781c90262562c08992e5055904ae34882290db6062c05c82c704da08240958e1103c2172c65c42718db61a442099517095a324c227426d875637aa114c2c5045109160e58149244e35a2114c691064237aa095c0b5014a02dc33e812f0255082633e965283c319fc4c241cb8d2605240a18d65036e35fa0bfc17f1b09066e035881d0351049634986df0db61a440898124831719f4afd417f8286365a0a9c65517a104ae4978648824b03c40fd40d185ee35f2023c2632bf60a12021c08b08c60f9c2464011808e539c0218011008e05bc376869102564dac53a40438086054c068817f024a397a0a9c011150e04ae0998046802300440238573025500460bf8043002203fc0eb8125294e0b8a092c047043e08947b88124808703440218c3d02a60d645fa80431936011c0b7814b0ae62a9a0a9c043193605fc0b780470022040c0c58aa702962fd43c28c3902a6096402185650ae232bc7738c8c8317010c3ba412786be0b2c16f91470f2a0e3c2b9812682ff2ccc592817f161e011c0b786910ae63c14527417f857e2c9479b804702de2c9437586a10712052c57d93bd22a6551c2c186531652010c597857127f62c8a094c2bf1ede1e543fd90b10ce100fe07e803e824f0d7c3bd8795104644a48998127071a3f4ca68829d0196161418a410b81520d1c0cd404380860346023816f29aa0d3c38e4043808e539c02180d115d62c3c7a0835122724ef2068c10b024a19540838eb5207a03441b387e30ffa19b433582c10b42125c23b84c5048a1ee2085c1e10086011c57d810b0a224034595410b808e0d1ca6a950525a62fc2021c0470d22042c86d87ff0a9e09b40218e670249010e2ff8042821708a402340e58caa1a7c1ac81cb0b6d01b603f808522720b441bd93851d8e0594058404782de01b4023812501ca543c5998037165e176c936867f164a15ec7c18f3481cb01b40d488170f360394085812916662c3c9de8afb0702464c8e0838d0ca615dc0ea82b71d0e0cac1378f54825301b4023818a813f4e440ea809e821703940368047024a042c5558a4f150e29d401b91312b6a3ca4553410b8ae62c942b98c9f019e06a47a38bec81cb03942a7820b0ffd0396023806d064e)) (q (ReplayFast.packedGroup 6 0x2fe0318a8f162e03fc030807b1a420044027821f29d6149c06740bd8c721ab44c4407b80c200440b782a92b5e14e411e806300f62a3c567869f0caa02f453e83592b6644140ea84bb1fcd02f60a082a881271bb4035407b80c605bc03080112b5e14e411e807b162e2d6c0eb869f0caa1becad9835106be2c0c57983470d5a4bdc0ac809280f7018c0b78061002201ec0c98a9a80f717942b981a480ef38f41a3826915b221a4a95925e80e715cc680406b80164daa031c00b24da05ba02bc2251edd00f607f8103157500ee5c68eb518d900e65578cc70aea2aea01ac2e5040e00d46308a931636452c05740358d3a528433082e5040e2da48a392a5110900a61348347067e21a456c82331245005e7a69604801700d401d8029001600e401e80170dbe1a4c645801b050a29cc7a485ff0d22595c1298dc11b8e00046d9864100ae06dc1908d6b029a052409f8dc31b263604222843f0736482c6dd8dbd1b72371424a873b037e39fa02bc41f1b8e17fc02b8dbb2c761c2c3d2873b1b7a183c3348dc880af1a4c94d92572caa36f46df808b2446045c3d780631ad500f601a80170dbe1a4c01480391916080400d828514e63d2401d85ff00161a446eb8dcb1b6a3734b2b8ddd0c82107c01e8dd1250a111492b96551bb2375404580572446045c3d78d6d00c71c4c95e403d8bfe005c348803d00c6374c39d87ad0dfa0c741728f1280c7107c14a86931e9217fc00b86910c1e10fc6ef8dd90932015c031870b0ec61d5c7be91e51e2606ac1b182e50276373c18c8d83073606bc6ca4057802e1a4c0a681b71ad900d600580170d22015c1078275268200d4028804d00d6375c6ae8dd11ada4c9c23c842f1bba343c00891ed1ba6053421f8dd880d7015c1079341009a014401a869304ea00ec014800b0d22094c6e08d5b1b7635ac6e3932708f210bc3208d0f23da36f40a686690c1e10fc7074057805200e201dc029002e1a4c348863b024900a600b86930d2200a431d93cf1bba02fc00b86930dbe08346454029805200ec00586170c46381c3348e12805300ec00580291bfa380c30886691c0900a601d800b00ae1844b2c8011089600a405f4057807617fc00586930cfa19ec34886270c82107c02b806b00e637ec39d87a70e2e4c9c12a8d6303de36c2039c669007501ae00b96570d2238246fa82930622379418e82f305ee37bc0dd8d8a80af00a402b82551b55015e33482551b6100ee2ff800b002e1b7c6ee8dd70c2e18440648dd31bbe10a403580731aba0a047a68dcd00ae0bdc6e78d83053e06ec18886ff00763742039c0171bba375c03586df00ee0a22035c0170d261a44014925503de374401a81f71ab900ee92b8dd48053014492a400b817a00a4223800b01c100a601480bd099605ba014c00b005204ac6d64029801600a401cc0170072031c6d04039802e09541288db48053002c05e803b00d603ec07084430072107c03d8073042a45dc06180d10e161e946cb80c5029e378c6f0933711ee128c6f480291bd9034600b96a11b2a09546c840c381b2229a03dc0170dbe0a02035c0bd0016005c035843d01a101ae05e806b089a002c6d785ff007601ec2668e0127124a64b54406b8bfe01aa05ec00b002e1a4c348864101a100ee01d8017017a030c22380f0818700ecb268deb002e1b7c36d869124061a4411f40bd8076002c3498691217e36ba01dc0c30bfe002c00b80fb0236107c01d8da11b5e36a46d684430072369c1df80bd0e161e9420484a31b621844063c2531b3d02f600b8da1018e1a4412980631b3e051c6d1831d05ee35fa01dc0fb002e00ec12a8dd28077046c00b803b088603c201dc0c301f6046c0958017089a00ec12a8dd0807700ec20f85ff002e0efc12a8dcf04a237346da86111bbe128c20487af0e265a846ca812f017a49a46b68d892c9616e427c8dda825f0a7c251801706224cdc0dd814d1b0635b4074925a8257005c12a8dd8823703ec349869102361904706411b8016004400b86930dbe10c42158df3290e0fd207dc00b01c21a4c348843d0c8103c612a8ddc81c3005c068c0bf1bb902f600b80c7017a3572061c01700d6377400580bf84aa36ba035c6930d2218ea005c0bf001500a636d82b303a603ea005c0c3002e1a4c36f86db001610f46ee802901e20ab2014c0c3001610f421d8e0d029a58f4279821f0d261a4450f806b0ede0102005c0c3083e00a400b86df0db603442268ddd02360ab40058d8f01c2005c34986df041a0bdc7a68c8a824b03846ee411b802e377434980f1a90603861298dc68017005c6ee80c71c0604fc95e870b1cde38442d8800a81a3030c20f8029002e1a4c33e867b0dbe1b6c348844727aa3d2431d85ff01a2046c18e8321238e0b9407080f103fe0edc318837506ee03ee1028ac9245503c633d868107364cf443040e1823635d40708223223235e2070c13f22325a8c70540d18d2606dc348802901a2359418e80171ada0bdc1298d6a81a31a4434980291e92030c22380170dbe1b6c19080d122c248041db40d18d261a446c68d8709e605345118a1f0082289407095d30289030e008964d01f61a4c2548a73223500a60148de1017f014400b86930dbe29cc9a083fd090a08ea014c0170d261a446e68deb0c8218ec21e84470bfe378c6f3802904a60002014c0171b9a) (q (ReplayFast.packedGroup 6 0x74c6308b15120e033c63391b7101a202c3f091470f0615c48658c45063607640648bde83b346ac8d8821f04ed074e0e98c450a222a320e9c571019d07461128c6717be574c8d58c650ee61f9471880cf02de0f7ca7b80112b5e0032005c00b03c9073e0059004800b002c00241cb8016186a0e4c00b141d06fe00589c0837b002c78641b9801647320dbc00b274506c6005882c81a7002c06941af80163b2a0d5c00b21c5069600583d68337002c68641958016444a0c9c00b0725062e0058f048043002c0104179801625d20bbc00b284d05ae0058e2682bf002c3124159801618720a8c00b1251053e005947e8287002c86d414180164b4209fc00b238504f60058e7c8277002c1e9413380161772098c00b079904be00590e68257002c874412980161b82092c00b0d1d03de64b8a790206292a04dc2f11e7901e61688066805301a4359809b00f203dc0638087005207642a2821f024900a6359802900d2004418e807901ee031c043809b043e17d40928545275a40fc44781952955049600585731e0a22044c740f7802206f40088069043e018407b409b80f2026a08dc1030cea53aa07bc8811391026e008802900d2599c359821f0d76203440991470e06018402091ab031e14543af865327da026a03cc069002214bc28b8041043e01e2034c02902221444014806902220346b33851480d3004401485d5022210141f583231e4e599c034801b01ee148c0b78e57264a0344ae69331177a1c2460a40d181a246da07bc0290baa1aec20281112cce3c9c19183eb00d2006c2b280d1902e006c0b78a6b0ad247dc1c28e5704562a2a034c00b106e01a4a2482670c1a00cc4b9897501ee3b62014c0f90022046c359831b07ea00a429183df024900a600880f9025646dc40590cb101a1e0c3f086970636046c09480d115de233c5d3940d0ede055410f802916ed0346359801101f204ac8db880b0ef220348a3831b07ea046c18f812902de167c103817b06be04bc15d8b35208a4c8cade84d901a104be1af86972a0e2214113906f0e022a5cb14412b81f20c6c08d8129040e096c35d880d102e1e0c3cd812b177a2d34668876f0ace087c00d834f025a53ec60a412ba28e15c45d78a1729ae2cfa094c01101f2046c06783df0a461acc18d83f5024b0c7c46d4117806a314a07cc11b00223c8407c8b690236004479080f915ea046c0088f2101f22c6c08d803500223c8407c8117102e1e6c40590cb2b6e53449e08fd3056e194c0ea85771d0e09bc00d8565168d03e608b880b0ef220348a380f9024a1a5c0958129176e04f4067412b822e205c4e7822b13e504a608b880d228e0544a6b8b7d0ae23a6474b8bac8237004408d80c6824b2f445208f251a29046e005811f1e42045c4069147039e03e652d80f9110a29ba08bd3752d6504362b2801a81f7002c93640f9968e22145db40f1847600ca077c6ad0da503862c8816b26a10366105810c802f05dc00b40d1897a415a065c723002103261a48269227201b44908286818f06f400840c380ae0afca0340bf80da2b6201cc2250251006e01c81330035021e030801080e70d44643403ba36e205c3cd880b219620343c1960322624e448e991e12b6a06e414c80cb094a1d92014ce3d1dc600a200dc01b007601cc0318087171a3d5c4069147003600e428880250222087c061408780360aac15f801b007601cc01c91b7102e1e6c8f08087004a2dea043c2bf217a006a01dc073017e00e40318087069e39d400d80730636348435b823d10261fa415f8b8d1d6a00ec06485db0ca60e0443d835117c2247c0144087803601cc0638d2122a2194c11e81090192006c11e81091a424544329950f010e077c5ad40878036348435b88170f36478418d80868193006c11e806318da077c5f095d3162d031e03980bf978a006c7ab8817178a018c635823d04562d62039c06300e6006c0d488170f3602fc63582bf071a0d4489c8c1f06b208f205fc039003606a440691470a220094088821f017e030e0318b1723562f8205fc2bf003606a440b879b071a0d4401c8511017e0cbc11e40bf8036044410f81a9101a451c8d5808797fa15c4605407380e6087c03180391e020894a8f4073803606a440987030ec220343f08063007201cc0438b1716b61abc2ed82bf2aea19c412b86530bde12ec11786490c620f649df90ea810f1dbc00d4073a6f2006a032d1b7101a1e0c43d8f292901006e66e80390036144469f401b80ca002c3fd823d0072006c1a78f7b10b24efc25d86e10cd6194c0398e8704c620cc026821b01d62e742e1816e80370f6400d8c211c622d7203dc00b0d5e3b2c07780f9034d006e01c801b01162b62039c6530caa0bd200dc03906921fec11e8073003600647cd8f09010e37dc02884bb05f20584246866b125e194c32a826b05e901ce3fd89710072022c134829b1cd20adc45b866d270a194c41a406580ae2d7201fc03f065900e601c8f06807b0f7c0084039807202fc01e80c300c201ec690801100ca2b3455d852729d6087c027406588de030c03d8061047a00442b98073298a019468140bf817e01ec6908a571686075c2938f88818747dc03d80c30352205c3cd880d228e02fc6908abb007a054417182df102a59ba061c07b047a03fcb3d40bf847a01ec0318b17151e03fc05f967b18d5) (ReplayFast.packedGroup 6 0x19b41c891b30cba196c066822680cf176c357806702de06a440b879b002e00dc07d8ce11f2e45648b24067824a3b1c1d2805307a90196139834f1245014e1a383a504d2053a014c5db00ea028c059826321b9005e029802900d2087c00b85db0d66531431a810f1dd60194033828b06321ae440691472bba57ec8ea91cb0272347c0864067812e599c03340658bb618d404b810f298a599c0328067916e019a032c11d14be047c099850d00ca2bc2099c06515dd047e57f850d16010476034821f023a3bac35b880d228e047c286950716f1047ea838b76823b01a4775821f10a101a69cb8068821b1acc0c791ab2131038601b8a9a81b73d1c60740c98352205c3cd880d0f06451c01b8c7d16d246cc0ec8351117a30aa057c28101b60a1a039c133035d00de0578037040e02a408e807301c200dc08f80c904362e1a064c0af00e600dc10380a901c203245d7869d0d6e205c3cd821503ca337a064c0af006e081c054811d236e205c3cd880b219601cc01b8207023e03849ab8f3b2326194c2bb8e8701922dd4afa91e103aa0adc1378ba881931e6c2f28d3702e102be0398037023e03840578ba719a246dcae58655102e194c666879b03be34dc5fd4073806e081c054807303ca06ca039c571045500de03985710152018c0648073035220348a380e102aa087401b82c915fa0b7c08189d8806f02a410e80e10ae629dc08680e1006e300c2ed86af024a0d3c5ed80a90352204c38186b302521bcc11788bb2aea194c743864b12e6098c528422f8bb61abc0928bdb02c6392499f86532ae908760d4880b219620343f080e1227209a41a88f170aca006c0f293f71245055605480c900e603846038573157204760f2810c8193018c03981a9101a451c07080c90ae2257c59f40c980e615c405480730352202c86588130e0620343c1914701c205bc2b2801b01923d9c1a78037189a0554303811d04b2098ca2b8653267e11a44338b11236244ec9aa4155843e46ac588411d8aee0d3c0d488130e0620343c18607067a09641318267056e047433691cb1c2a1b8cb0540c98352205c3cd880b219620343c187e101c2474cafa91e12b6a05542bb81d5056e194c2f48e87043e09bc4914073819203840398bfb19a2574c59a407399a200dc666913900e6077a064c0e1043a08acb4381a91016432c40687e101920794a93422baa1e08740d4816f01f6033c2b3801b102e1e6c40590cb169a2bfc8f095b523a609f4afa42239822456468c421d81c22022050c0a1057108160b99405011208b20b3c48b2466121a021c04304ce059c01940e1aa1e03820e4c4cd174105e68a1817881c303840b7415ba7aa4e6a070c23f00c60c6c2f2815b068e07249ea827301c22f5c11141c980c6056c1a3823f06364e6c0708e8704ce0b4c2f1821d02e6194c1d9822f0036242c2b48a5c81c3038411d801905aa47dc276808308ce3b649be81af04c64cbc1d3823d251219320adc23f00c60c6c0d488130e0617941158223046e02240b9822d02b505ce1338bd682b706a440987030bca093c11582370112119c0b9823b12e6056c0418ed92cda06bc10282631f0e4cbc0e48c8a846f17941278237005a3d249d78082847f018c0d4880d0fc217941a7808b1e02087c15085ef0b9e0f6402393bf10664c3402692068447006c0d4880b219615a490b8223149908f63418836847706a407088130e0600cc04491f7046f119c81b848b0d1212ecb16944881c348c48fb40838032119c4b980e1216a020c7db422b841647da114c5590035089e956830e8447292c5d28a54843717941728207069e0b9408f869d0d6e203440b87e10f36086c4e18223043e258c69b8b1d00ca2c82111c2e50d66047c4e182cf0d3a1adc40b879b10161de4406878306320dfca7d8b2120220bac11793cc84371a74172811f0d6e20340b8805715f105c67ab880f05ca081c0b88223069e086a111c2e50d660e2418c837f0d3a1adc7d4880d161a455c615421b85ca1acc1c483190ffa1a7431d86b7102e086c1118229044e3d34303422984560894615422785ca0e2418c837f161a0d7c9e6422385ca0e241bf8fb9110208da10dc69d0d6e20343f082e50d660e2418c837f104a1ff410f8881160e2c3457e93a50bd20d7c15f867108f23c5c13a8e58842b34dc6034209979e2d9c63c822b1aa508168f393730501068e0d18cca83f7081c01a8b8e8317142c008417f840a07ec6aa818b02fe31ea0c5c18b2b4d081600d85651a25080676b801a83ff059413482bd074a193400a85db1e1507960b48269025a59fc8208651119905fe0bf81e503f74b7456e41e5871204b20bfc389185205fc1c48c29236505fe3c990cb1a5a1a8437486e70aee194c47e817e8367159c00d4061844a07ec7ec806127563dca030c225002207ec7ec806103ca17941fa85e5090a393c29e8e290b3e16c47528f6903663f6a0fdc011044a423c7e841e5844a00441ee846f0bca49f40f2822500220f742f281fb25463eea0fdc5e508de0fd20fbc60b0c2a04920f2c011044a11bc1ee81f70bca0fd40f241f7a8b2423c7e690870c2e3ec41298fa683e707a42b88a1683d314e404341e7a0b641542a68f5e83cb3f242158fca83c33914224801083a7010429c818714b507460b781d318c22c540f086ed00d607420f0ca8d18ca)))) (q (q (ReplayFast.packedGroup 6 0x214a026c04d009e025c01980610ca60794033816f01f601a404a83590d420264aa3406180660d3c026809707ee01ec2b88064809b006c2b28064806705bc050809f009a005cb338e2f08ce33dc1f983eb02e6020c019404d8bca0284026809f02de4f7423380fb041648c4057808907de501424586412a3a018425d8069075e0d64aca40af82e6119c0198973010615640148577207a0202026c0550ae60132056c1cd0021016602c857100a9005e00b817e8103005c04040a1802e09fa04fc0171505026600b8efe812f005c45f4095802e2d4a047c01717d101fe00b8cce80f7005c59e4077802e313a034c017163d019e00b8b0a80cb005c5a5405d802e2eea02cc01719e1015600b8d1a80a7005c6024051802e304a027c01716dd013600b8ae480930cdca7040438ab6006a01bd5d9003500d61688124804b03f42b28200802f00dc0218b4d004a06a440590cb10261c0c00b8b4915fe00d4a6485b72a8615dc06784bb159605ba01bc049008600dc01a85110222087c012801723f630440b793b1009a033a024c043006e00d42888111043e009400b9531101a451caeb404382de06a440590cb006e00d42888025002e4ec40248571008501260d4880d228e00dc01a85110222087c012810d0a4e046a023c2bf172900de0128037006a005ca98880d102e451c3c1879b00c6025c01d804700363e5c0128017006e01246138be5009b0afc0844049806a0d3c00b80372356027c10f8c79299204242bb82b70679011e00b95311016432c012803700f6159c6768ce90b6e312a01dc34f01163c0401d8f49045a0144026820500b100ee2f18e8704ce011c02e4025806a0094134803502f6005c359863b01520794a9888130ec200ec2c7804927fe005412e4049843e09a415b82c304f6095c521839917d6404a01dc6b3002e00dca9888170c7600ec01a834903da0c6410493f502a62e3c83f8f0b1f1900ee01a8349002e261c1689607025a09a405f806d270a54ac14d816524ca3c2c912930d02ae3e6c84a4035802e00ec08580491246087c01a804f2a6220348a391ab011e29da027c0170a4a00ec0858049006a248c10f86b7101a451c8d582e3020a34e2024c16f00760124027966707da38bc28a821f006a005c4ab82752a62150c4068653228e46ac0c882e3271a3e4c0828a7a8093005c359863f0076175401a80171e4e087c0b78e57021620dca98801b101a205c2b291470f36033c8d595d704463e4ca64403b80c600dc01d804924a500ee0d4803700d2067c0d48069101a451c01a8037236258bc9528a93035220348a38035006e2a048d5822100750126024913906a20d1c13481a9102e1e6c01b80170702194c7438c8b056e0e348858c78809300dc08b4035806e01245b4801716ce00d40d488170f36442c1a8913900c6025a024c049069601940d59528809317540d4880b2196005c085805300863a042ba8a61149a16dc525404396762cfc57e85b7162100d60218035167e15d45304043806a277401a801700863a0494b8aec8087010c06c8017006a248c79f86b303c600040318318808700d4491821f002e00dc5b38af51e92010c94b82b7160e0a6c1349501009244447da4035802e1acc01a96671e3e05bc72b80550a2a0c64a98821f0002205c04c81e30f3646cc1ac92e2806b00dc57a80630069019600b85d500a720dc8fb404384722074a844017802e00dc35992d900860d1c0ef82690ca6014c105806523024d7435e8a3d051a3a5492940658bb6019c96c804303be199402983a508ca082c1a38017006e03e403b833b1e921a3434382d7116e249406983ef10662b52029c04303be199403385db068e09a40328f79006e005c96c8a731cd6079403f92d90bb629cc735826903be3b1c1a380950536322c02482110a52014c0c9860d2bb902561a382c5122223340b6833e80cb0e54057404380c601940218017034501d62ed82632bf6199415a40658086019c00b803701f21acc07081430de60d3c045802900124b641f78867039202844c08b9d058e03ac0784043a5b2005c01b806701f2176c032836b2286010c9044065802e019c01b8ef900ca194c1c08037015a31f2032c067002e01d4342837f006e3be4032807f806a3472032c5db0c9211a4235864b00ca098c96c8017006e019c07c841f0d6605ec09486f30b3e219c61884d3017202ec03f946528320c64822904920a2396424c809480eb176c324846900ce192c7a6806504c63a1c00b80371df24b6407c86290c620e1c21e8bbf0d6e205c3cd80750192219c2e38551032a50fc16d40c9a36607ea03ac0650d661bcc0944067802e01d403381a280f700dc2b38c0080cf005c0b7806705a24b6403a82d505a60b2434681a9102e1e6c406914701f6025c16e821f1246050c6188c4100f5025e01b8b6916364564583407b869e0b7416f821f01fa05f203ac16f00ce0b54168868d002e176c07d80751f06032481b407580ce05bc07d82d105aa1a34357801700ea022c1a78f0101a6016203ac01701c101a601b8d15019e2d1c06d8abe80cf01a40b7806701f6005c35980750c820a3a03ac03725b2176c357812503920fbc03a84ef15364b642ed834f011601ea03ac17302f101a600b816f00ce03ec01b846f0b3e06a440b879b10261c0c1ae924f2306107c15f86971272) (q (ReplayFast.packedGroup 6 0x18c63c41538c6600220a7c6370011052631c8008828f1b3c00441338da60022097c6d7001104b636a80088257018c64041238d9a002208fc06317cd047603192e081f729cc20e40e781ce0022055c063015502f60b7811b001203ec0b7804d01262afc08680bd010e266208dd00d001103ee07d810f80c6030c067410d80c60c5a084c093157d041e049899881ff018c0e840fb82de031c00480fb0a7243dc7f340fb8082021c00480630dda14e40c685c5260e2c72076c06301d903be00486ed268503b62b98a4c8103024c529404d810201340b740e9896e199a040c08700c602047ca8149195a3b2407491c7244e3efc8ea825520390206004806301da070c7f091ff026a3b240a6906d0a7207e4a189383203a00240318ec9029a41b429c808101f63b5407740fb801200b431b82472a6503b60048f33028e03b4836408180c603fc7ca808128624e0c07d901c81ff052465691b91d9103eea9982551ef23efa040c00903d2002483692f7029a3b248dc81471e65013600486ed01623b2404086d525ee1aac07d804d203903ee03191d51e163d2c09c95bb20e60b9c4e9865513a102c6004900d0225020600480630a721bb4026901d23aa020406b814303e90136031804d04aa002403180410dda01ac0a181451cbe38ca040c063001203f429e86ed244a02044c081d3021602347b8408180121bb45088f1907ea020204ec0090a7a26040e986330215024e0b7806f81d602745a6800900c601bc049932480df00240318bbd019e02c40378d1904824ecc68a40b180c6033c3be879723650276075809d15de027405880ff0082018c00480cf06be075c091945527fa160c3ca87970fc21df489982e90cee08e45a495af01f6043207fc00900c6033c1af809d01d62d1c120810716910276075809d01fe042403180cf0ee2287a084c06300121bb41209371068e018c067835f057e041ca9d8c110ca613fc89e40ff813a018c2ec80ce813b002403180eb019e02745db824117723d0499280090dda2a7a04ec00900c603ac06786ed12c201ac5bb4043a53a443488d83d1008608a204bc1c70012018c7388e250dda07d43f9809d012e4e52075c06301d62d34067804103ae348c2b480fb80c6033c15f94a30f321c0caba897b0ca603c45a440eb81d603ec0048063019e075c0b786ed1476528c3ca805700d6303a07dc063001205bc37680cf19a628944b080e481d70024031816f017a1bb40678087144a03ac0c481852cc20392075c00900c6033c0b786ed017a021c51280eb2b220392075c00900c605bc37680cf057e28940c091af01cb01ac0a240b182de018c0048cfd0dda033c5a08a1901fe4a440358c088153018c0678b4d00ae529204cc00f2dfe3b0c0648ec8812b16fc0b740298052006a047cfbd01b63eea045c03d1c61022634f86a10019021616682cb17050206027905680ef03647624059a2aa0162034d54b09a9010e886911b006e00bc021406780ce427406d90a8806f1c14064803680cf032406c9096805300a40f340598212419a028d15528b2014482240538002077483e84fb265101460649048809b0afc4fc403f89fa003201dd04b01a602fc8239155208900ce9e68f510c2e0a8c8dd930d2d26032a014c0db00d1007e05f9016802b416406d90628013018c019800900b20054004801f02861bcc026834f005203940408359009a00ec3ca915880770d3c3c18d29257207c40f582591d225812014c0cf001201da00fc0510ae2014a00bc03d0bcd0026054803b009a14440458143059a005c379801f043e526c04080090052219c7b6401f811614441a7803f275e033c2b280972b8a42d42668095003d00ee00a85110076144400b801500ce0144047808901321fecaba8565010902663f0914707fd02262888017002a089403340778ae201da042c65301e1007e04b80eb003e04bc0b3407f83e25192039cc8b041a2ec2036c3f5221a423c1e3816680d341947b0854d20bd017606480d920a501560878ec2809309a47cf82d90dee1a542598347067e01a48ae90ed012e3b92021c1c122b900de7b590b90a9a42ca00fc07b0112026200ac349023603ec00f803702c2020c0b2805500920cd40ff8043002a0de4036829b23963c2405892650d5e01cc0d280a0802b007cadd922d002901564a3811b006e0b4404180fb00fe209437b86530aca015406794d100b901fe897811b009a0b2401b80fb29f2010e00f823315b100de08d80fb003e0d2401b808b173a04ac0d394db091e50cc45b9384806f01fc1a48043034e047401b91c715b1010e08d80fb003e021408e8037008601ec118411d823603ec3624015802a213208dc17700c61bca08bc479264e472440d407f8ace159403f4111a0ba036c834404f809e2832087c0db1d8904367a982ed0bcd03de07b814482174ccc20d90ed20d2021c053410981b241c207cc5410f8a1b4a078c097267d03ae04b801a81c3107c26240118802004206dc42500210366214801081a710ac00840c9885e004202fc05f002102fe2188010815f10cc00840a18a8e13ba04fc5472199006e2ae801a8133157c00d409788ce006a04ac16300350226235801a810705a400d407b89d6006a038c4ed003501be353874080db01bc0364069a5b201c2002c005036101965f783b480c30b540de404f8bca) (ReplayFast.packedGroup 6 0x13200ac0030352021a009c01103460824007931b00b6004c52d8015003a010200ac5d903fd004600a80030352004420d820500a10046001800f0022016c4d080150352007405390470472046200ec00f0226085c95381d704750046001800f0226005476081d704763a3c0d4820508363b1473c8077217601340628041146216c4766850101fe00344e581c5002208d200ac003001e044c0d480131d9e0264001800f0026044c0d48e791d8a015403b804d0b6216fc8f58ecd21763a3c72585010942010451880ff13960c1c0e24013a636016c1af81ff01ba06b4067400f8296000c0bd81a9002600540078179000606a482280db208e413c959819f039d005600185bf0b6205e40d4859f211e02c485d81db1e5a413476090471f1e017c06f850101221fd2009c179000606a40268013002a035400e823f001e00ca00ec003035245540bc80030352021c06c81db208d005600181a9034603e402c4013809a000c0d481a300ba004c07c841b259600c405b85cb03665772009c0030352013402e81790346067c0e781bf08324afc05b86170b9606cc00090a7001f021c0ed40038482000c00780b50271003e007800326b2004c01c8137027200bc07980b304421074a1e86670002429c12d81e8801f4a04001c00f0072004c00182052532047400094ab007e107412d800d04a648e2001c16f0006003c01c81e5002600040d181af023604b40a48687128e005440c88051f5d00560ed90a68007003c01c8013002a000c20e802b005e00740b781af029229cc08a8819279a076c00f8fae807f57747d7814914e5000e00a80130006029405a8227095212d402695f3007e05cc000873d2bbe429c2d18222807f12d4254824e802b004c01c800f002a00ee1a381bd02dd007e1108227003e088405180d702de068c98f401f91423e7c343801e802b00040018015040207a44be8053029215dc81e81ec802b3cb47779047007e412a007c039008a00540269459001e004c001816f0c7a068c2fa8047044208c4035803b039208040c595e2808f00e400a804d28b2003c022863d0bea004c7d74015897602b2009c01304823d3400a80470322086c09681ef1761011e12082491da63a1a00ac221044e410a009c2411e9a05d40c8821b025a1b743fb8072801f02fc00a4003808e003c00981ab009204bc0d781931e960004034823917822f34284800280d335340068bd50a12505a024c16f001e0524023801303560794110820b04623d2c000804904722bdc5e88225200613c4001404996da04ac6a98bd500924eca023c00f20ee004c0d581e5044205bc10582312096011c024c6f703d1011e009800f035605bc1058f4b03ca089c12c81dc801f003c009816f034606bc105812d03223d2c11381e50c7a106c78c81dd15c5003e009803902de068c1058f4b0002003c02681b1054a06f403582790006074c9e6400f82de06bc01c800e8027004c01cc191003f05640964013802604ac01c82bf203e034c00f9018807301140098b6d025605246a982bf00ae030c3ca803909760e446a681d503c5004e0098045835e05ba009c069008e052402280010472004c05980a31f5e096c10f82b302de082c08d8af717a20124042949a80d3011c0a48045002602dc07d8fae808f011400980b7014618f4a558faf015e17d402680bf1ce613742f68f7b04210116009824104920ac47434013802609041254013abba3ebca558013269603a402680af04060524116820f04264992009d4ab1f5e577400082390026096c023801f029210f421c8a73009a405c24c841d096a12bc810901b0b464ea40cc81170a9a053472a8f5d008a3ada00fc245003e12a49474047808e082c334804d087a165c034425b8002004c301944c8357053c0d540ad801e02b20cec19d2031086676982192bc9096620d841d029229ccaf140318492092c018839c80d312a42f6806884af068c2e4400f84ae036400780af20c5095e05780c920b102fe06980bf20a5093e0d185c4848f06440a99452848b02bc0264241841605ba0e9c18b040105660d1816e80c70bc40ac404780c6011a019c0630065037603180dc8013074c004415b80c6056a0f9c1f30011052e0a58008847f00240318240847b018c3bf423b80c64bca11bc06327ad08ce031878c831b063400440e380c6038a0c3c187001108c603195ba845f018c8c2422ba7c20022113c0632449088e03189cc8443018c8ea421d80c60aba10dcc8f0011085603191088423018c78e420da5be0022105d2f7001108265938008840f1304004420580c64c8a100c063171507fe0318e3283fb018c73841fb80c624b20fcc06323cd07d60318e2483db018c77c41e980c62dfa0f3c0631ec600220edc06303b507960318f0a83c73f9c00441df931200220ecc06329bd075e03195bc83a3314400441cdab5600220e4c0632015071e8d68008838753b400441bda9aa00220d9c063239506c6031930c835f1b6400441aba20600220d4c5390011069e3688008834b1b2c00441a38dda00220cfc6c30011064e356800883231aac004418f80c62a520c4c06317b5033e03180ce830b018c544418180c631320bfc063152505f6031838282f3018c1bf417380c607f20b8c06303f105b603189f282d3018c4c9416380c62c6a0b0c0631641055e03189f482ab))) (q (ReplayFast.packedGroup 6 0x6e004801b0292031a00dc02302de17fc0088b6900520d640108b06802f18f400440118012004400b81430101005e011801d00120044002802b2aea1fec3fc880302de1f84865879b294607540f18257097615dc26f801b0ce6063400b402b8012004401581431a4500ae00e86550ca600240088143036a1594078401d80560024063814f004600745a68b6d295a1f9c3f0879b0ff655d48d086710cae46cca5180cd061e1f042b8856b01c100ae06383d9169a0f8459f816f145e476a013c1490011008e00480110252033c1a780ec803b0afc0b0400f8ae20602005c093158900260118009001e05bc0d18027144a00744e98193034e07cc15f85111e4e002c98d808d1d7d009e0118019001e00240208f27043e397c0a280d100f1003e01180cf02de046c007400982de046c01181070ae600ac0118107008205a44d2899f02de484c4cd802d131e049c0048027030d00b6020819303be061a015c023142100a65b38f4102c5009e26680ee804705bc00081df010d007e1a38064803b0b9400c401b81121b92000c22f000100460d28000800b051c0004003800200440028003029e054c0a383f503c2185c00d801f0046094c00e80af2059008e0578ffc803f000400d8003028e053c002815300220fd40f086171ffe007c129902e803f0004001814f0022054c1fa8147000a078430b801da1ea08dc113887300e9006e0018153029e007c008c0010006051c008816f034a001404b85c4802702040878108800b0014008c001000606940a140058002000c08684bb02a6001c02080130ae6267c06181688007001404a816f003a00140c881d503ce077c2da8003221a01b424380110382038c011801b03e6009c000819103be44340f382290d1201ecaa0953f05e6077c7d0801f810e013a00dc001221a00440c880cf003602f401382290d1201ecaa0953f05e6007c1ac8bfb02423e82013c09f005e3d240af911b044e3eb2011c001000a06440ef85b50006443400e806d0022121c0f3850703aa0b441a3813b02d607f40b280830142018c49f83510aca033c1c785670f2633142738cd0800700040028123028600040c881df000600740f3809b036e050402583f5026207d40b3944303660a0a00fd0850192422a00ec16f003a06440ef81eb03e2599c5ec822a803b00042e98005024606440b8823303fa079c0ef85b50086026c0ae82470c4e000c0e596671e4e0544038821f00d6159401c80930102033c72f8a78800b0644002401b8152345200cc10d00010056000810d0ae603aa009c0eb1331003e2b98168800f053c043400582b2069a001c00103c2051c0334001800a000407e800f02de083400181a9000e18f400a801d0046006405a82270026006c00f84c9006e0132011c8d3001d00767f0920101fa000c0d48a33010e00240014019800e000407e816f000600640598221004600740ec81fb146642ec004401d802a001c00080fd001e05bc00181a90612007495a81ef01964eac85d8f6d00110076007816f041a000c0d480070c7a0c243088015000203f403e8e3b003e3d4410a801d00120b0412f4023801e064c550401982de068c0358018803f000c0d483f50196007c9d590bb009d00860d1806a80330054001816f0352003c10680070c7a000407e8193043a049400c82430c220bf400d8021046e008c0d980cb217602741fa401b800606a4007820d0c7a090c9ea92b503de032c9d584d12176013c00d402180fa3d4471d8fa3000203f40b780b9017601fc00ec00101be06ec14f800f05ca4c6c07b865b06b20c14067810101b9006600781c306120acc0be4015800605bc0d4800f041a001c31e81930c2e18243078031006a004c0e38a731f5e08840fc80328027003c0c98031006a02d411e8032800f003c0b780030352068c0c982090baa001c20d819b016a0b440108012800f05bc0d18209001e000410680030352001c2fa8f1926660054113810a802b3ebc10c807c800f05bc0d182090236000c0b7800101fa06a406593ab000e42ec0209333014e07fc08882bf03ca4062003c16f000606a406593ab0b62001400080fd1fc204d401480b321564d2c0d0803e800b00040b781a3000a0824003802d001e064c09f938900c1001e0b780010baa0016007800303520b54106863d1e9242dc00280311f5e07440ca82a50362032a002c00f000606a485b8f49041a18f400c802f004e03f40c982430c16185c00280cb011e03d49d581b1002a42ec015804e800305bc022815b0162000c0d4800f041a18f400e800f1d36083400181a9000e094411382210002185c011807700990116007816f041a000c0d481a304123c64089808701323b1402a8077146217d42f8804d000e0bfc2d891eb027a088495b93a6807f4ccc088403980de2b1201bc0d9033900ce0108308806306e4007402b8306085452d401f802a023a00dc00f05ca3cbc7618e5b268e3e4200ac255202d004e00780b7047a081a008c0370035003e0079583027204dc059802d01e6004400981f70499004e0078139026e0044001800f2b0603cc0cf8125044217cc7d7401182b2003c09c813702660644059802d049a0884aee400f82de000c2cf81a30352003c0898011041203e4009801500822acc00e8e9b044a05b45158a1f024e290200eca7301aa015476192b30192) (q (ReplayFast.packedGroup 4 0x4006801d00060044081850f02de06a40898009015607d475e8e2b04aa4f1c7504009800605bc00081cd15690016013800382de000c0048153002200040438157148a0afc0058a13004214440a289a10009002e00080030012054c04385711441001698b91e0800700740018005010e267a002c0030ae60422001c01702b205bc0048005000e004400185cd0976004c112803d2ca1001e0ac81430012001c067800b007a053c0008573031d002e0ac8011000e089400480cf000238c42f787e70eee002c0a7811f02ee52540c7400b8022001c00582250bde1f9c3bb80170006089417180fd130207fa005c007019e003c01e8011002a08940458003001606242b981850bde1f9c3bb802505c5005600b800f8012033c000814f001d001e0b6800102aa001c004400182b2050c000400b8ae2033a000c01500160004067857302fd005600080cf0ae6009c000808702d100060b7801b0032000400a800b02362b7c2ff8f4106a20d6400f8a808037009c00a808702de056408d89a51e820d64072401582f60052005c01b019e002c32a8011032e53da005c01b0016007608d816e8037004400d8103003a51840ac852b02ee051200ec1590286195434f801100360414081822502d2531c01d80f68037399c008c0110036031c01380e716cd) (ReplayFast.packedGroup 1 0x301ce0014000816f001a002451f8003000a06a400880070016030a006c003000a06a40678d110022043c005c05709761e5406081e28013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38682 : (runProg 6 (evenMask 217) (s38682,get4 s38682 0) p38682).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h4 h20 h28 h30 h46 h52 h56 h64 h68 h76 h84 h86 h90 h106 h107 h117 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u22 := (R u86 Z1076 86)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u118 := (R u126 (R u117 (R u86 Z2807 86) 117) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s38682 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3830,Z7609,(R u1 Z4 1)⟩,⟨Z811,(R Z4841 u76 76),Z811,Z811⟩,⟨Z1768,Z5536,Z1768,Z1768⟩,⟨Z2625,Z6642,Z2625,Z2625⟩⟩,⟨⟨Z288,(R Z4088 u107 107),Z7769,Z288⟩,⟨(R (R u86 Z1124 86) u118 118),Z4973,(R (R u86 Z1124 86) u118 118),(R (R u86 Z1124 86) u118 118)⟩,⟨Z1954,(R Z5646 u127 127),Z1954,Z1954⟩,⟨(R u121 Z2953 121),Z7049,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z453,(R Z4432 u106 106),Z453,Z453⟩,⟨Z1381,(R (R Z5331 u90 90) u107 107),Z1381,Z1381⟩,⟨Z2207,(R Z5762 u106 106),Z2207,Z2207⟩,⟨Z3333,Z7202,Z3333,Z3333⟩⟩,⟨⟨(R u46 Z656 46),Z4675,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R Z1602 u127 127),Z5429,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2412,Z6182,Z2412,Z2412⟩,⟨Z3589,Z7420,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3881,(R Z7694 u28 28),(R u65 Z25 65)⟩,⟨(R u20 Z866 20),(R (R Z4863 u76 76) u106 106),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1819,Z5564,Z1819,Z1819⟩,⟨Z2657,Z6890,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z320 71),(R Z4262 u90 90),(R Z7815 u52 52),(R u71 Z320 71)⟩,⟨(R u71 Z1158 71),Z4994,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1995 7),(R Z5672 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3030 57),Z7091,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z500,Z4486,Z500,Z500⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5351 u90 90) u127 127),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2255,(R (R Z5795 u107 107) u127 127),Z2255,Z2255⟩,⟨Z3382,Z7241,Z3382,Z3382⟩⟩,⟨⟨(R Z700 u110 110),(R Z4746 u76 76),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1641,Z5449,Z1641,Z1641⟩,⟨(R u46 Z2456 46),Z6358,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3635,Z7483,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3996 u76 76),Z7729,(R u1 Z41 1)⟩,⟨Z958,(R (R Z4893 u76 76) u127 127),Z958,Z958⟩,⟨Z1855,(R Z5597 u127 127),Z1855,Z1855⟩,⟨(R (R Z2718 u84 84) u120 120),Z6920,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4310 u90 90) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R Z5016 u106 106),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R u56 Z2047 56),Z5700,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3104,(R Z7128 u28 28),Z3104,Z3104⟩⟩,⟨⟨Z550,(R (R Z4556 u106 106) u107 107),Z550,Z550⟩,⟨(R Z1498 u125 125),(R (R (R Z5373 u90 90) u106 106) u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z5827 u127 127),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3437,(R Z7270 u52 52),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z733 71),(R Z4799 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1666 1),(R (R Z5480 u107 107) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2499,Z6430,Z2499,Z2499⟩,⟨Z3696,(R Z7527 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z161 4) 20),(R Z4058 u90 90),(R Z7749 u28 28),(R u20 (R u4 Z161 4) 20)⟩,⟨(R u86 Z1051 86),(R (R Z4951 u90 90) u127 127),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u117 Z1900 117),(R Z5619 u107 107),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2851 u53 53),(R (R Z6999 u28 28) u52 52),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u1 Z392 1),Z4379,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5049,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2083,Z5732,Z2083,Z2083⟩,⟨(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126),Z7154,(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126)⟩⟩,⟨⟨Z628,(R Z4602 u107 107),Z628,Z628⟩,⟨Z1564,(R Z5397 u90 90),Z1564,Z1564⟩,⟨(R Z2347 u125 125),Z6086,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3512,(R Z7355 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z779,(R Z4820 u76 76),Z779,Z779⟩,⟨Z1729,Z5513,Z1729,Z1729⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6538 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3776,Z7581,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3854,Z7623,(R u1 Z13 1)⟩,⟨(R u1 Z825 1),(R Z4847 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1788 u3 3),(R (R Z5542 u106 106) u107 107),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2642,Z6686,Z2642,Z2642⟩⟩,⟨⟨(R u86 Z292 86),Z4095,(R Z7780 u52 52),(R u86 Z292 86)⟩,⟨(R (R u86 Z1128 86) u118 118),Z4980,(R (R u86 Z1128 86) u118 118),(R (R u86 Z1128 86) u118 118)⟩,⟨(R Z1972 u110 110),Z5656,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2961 121),(R Z7066 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z461,Z4442,Z461,Z461⟩,⟨Z1388,(R Z5335 u90 90),Z1388,Z1388⟩,⟨Z2243,(R Z5768 u106 106),Z2243,Z2243⟩,⟨Z3341,Z7211,Z3341,Z3341⟩⟩,⟨⟨(R u46 Z665 46),(R Z4730 u127 127),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1606,(R Z5433 u106 106),Z1606,Z1606⟩,⟨Z2422,Z6206,Z2422,Z2422⟩,⟨Z3606,Z7437,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3886,(R Z7703 u52 52),(R u65 Z29 65)⟩,⟨(R u86 Z897 86),(R (R Z4869 u76 76) u107 107),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u4 Z1825 4),Z5575,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2661,Z6894,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z325 71),(R Z4271 u90 90),(R Z7825 u52 52),(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),Z5000,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2010 71),(R Z5678 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3034 57),(R Z7097 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z514 u3 3),Z4506,(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5355 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2259,(R (R Z5801 u107 107) u127 127),Z2259,Z2259⟩,⟨Z3388,(R Z7246 u52 52),Z3388,Z3388⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z4785 u76 76) u90 90),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1646,Z5456,Z1646,Z1646⟩,⟨(R u46 Z2465 46),Z6374,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3645,Z7494,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4004 u76 76),(R Z7736 u28 28),(R u65 Z67 65)⟩,⟨(R Z967 u84 84),(R Z4937 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1866 u68 68),Z5601,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6928,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),Z4319,(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨Z1235,(R Z5027 u107 107),Z1235,Z1235⟩,⟨Z2058,(R Z5710 u106 106),Z2058,Z2058⟩,⟨Z3114,(R Z7132 u28 28),Z3114,Z3114⟩⟩,⟨⟨(R u4 Z557 4),(R Z4563 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u126 Z1536 126),(R (R Z5377 u90 90) u106 106),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u46 Z2299 46),(R Z5842 u127 127),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3446,Z7284,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4803 u76 76) u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1692 65),Z5488,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2503 u110 110),Z6446,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3722,Z7539,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4064,(R Z7753 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z4956 u106 106),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u117 Z1911 117),Z5625,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u56 Z2888 56),(R Z7025 u52 52),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4384 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1362 u28 28),(R Z5314 u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u57 Z2099 57),Z5738,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7161 u52 52),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z635,(R (R Z4619 u107 107) u127 127),Z635,Z635⟩,⟨Z1574,(R (R Z5407 u90 90) u127 127),Z1574,Z1574⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6114,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3522,Z7378,Z3522,Z3522⟩⟩,⟨⟨Z787,(R Z4826 u76 76),Z787,Z787⟩,⟨Z1741,Z5519,Z1741,Z1741⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6558 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3784,(R Z7588 u28 28),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3861,(R Z7648 u28 28),(R u1 Z17 1)⟩,⟨(R u65 Z845 65),(R Z4853 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1794,(R Z5546 u106 106),Z1794,Z1794⟩,⟨Z2646,(R Z6702 u52 52),Z2646,Z2646⟩⟩,⟨⟨(R u7 Z305 7),Z4115,(R Z7796 u52 52),(R u7 Z305 7)⟩,⟨(R u7 Z1137 7),Z4984,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1977,(R Z5662 u127 127),Z1977,Z1977⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7073,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4462,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1392,(R Z5341 u90 90),Z1392,Z1392⟩,⟨Z2247,(R Z5774 u106 106),Z2247,Z2247⟩,⟨Z3355,Z7219,Z3355,Z3355⟩⟩,⟨⟨Z680,(R Z4737 u76 76),Z680,Z680⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5438,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2431,Z6294,Z2431,Z2431⟩,⟨Z3613,(R Z7445 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3955,Z7709,(R u65 Z33 65)⟩,⟨(R u20 Z919 20),(R (R (R Z4875 u76 76) u107 107) u127 127),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u4 Z1833 4),(R Z5586 u127 127),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2665,Z6898,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4278 u90 90) u107 107),(R Z7832 u52 52),(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),Z5005,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2018 71),Z5685,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3069 u107 107) u127 127),Z7104,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z531,(R Z4515 u106 106),Z531,Z531⟩,⟨Z1476,(R Z5361 u90 90),Z1476,Z1476⟩,⟨Z2264,(R Z5809 u107 107),Z2264,Z2264⟩,⟨Z3415,(R Z7250 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4789 u76 76) u90 90) u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1652,(R (R Z5464 u106 106) u107 107),Z1652,Z1652⟩,⟨Z2485,Z6398,Z2485,Z2485⟩,⟨Z3661,Z7514,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4012 u76 76) u106 106),(R Z7740 u28 28),(R u65 Z71 65)⟩,⟨(R u20 (R u4 Z973 4) 20),(R Z4941 u90 90),(R u20 (R u4 Z973 4) 20),(R u20 (R u4 Z973 4) 20)⟩,⟨(R Z1870 u68 68),(R Z5607 u127 127),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6961 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4334 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1274 121),Z5034,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2071,(R (R Z5716 u106 106) u127 127),Z2071,Z2071⟩,⟨Z3118,(R Z7136 u28 28),Z3118,Z3118⟩⟩,⟨⟨(R Z569 u28 28),(R Z4571 u106 106),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1553,(R (R Z5385 u90 90) u107 107),Z1553,Z1553⟩,⟨Z2332,Z5855,Z2332,Z2332⟩,⟨Z3471,Z7289,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z749 71),(R Z4808 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1700 65),(R Z5498 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2509 57),Z6502,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3750,(R Z7550 u52 52),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4074,(R (R Z7761 u28 28) u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u86 Z1105 86),(R Z4965 u127 127),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1925,(R Z5631 u127 127),Z1925,Z1925⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),Z7039,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4399,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1369,(R (R Z5318 u90 90) u107 107),Z1369,Z1369⟩,⟨(R u46 Z2149 46),(R Z5752 u127 127),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u126 Z3306 126),(R Z7168 u52 52),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z646,Z4644,Z646,Z646⟩,⟨Z1581,Z5418,Z1581,Z1581⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6134,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3566,Z7407,Z3566,Z3566⟩⟩,⟨⟨Z799,(R Z4831 u76 76),Z799,Z799⟩,⟨Z1754,Z5524,Z1754,Z1754⟩,⟨Z2589,(R Z6594 u52 52),Z2589,Z2589⟩,⟨Z3818,(R Z7592 u28 28),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R Z7690 u28 28),(R u65 Z21 65)⟩,⟨(R u65 Z853 65),(R (R (R Z4859 u76 76) u106 106) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1815 u107 107),(R Z5554 u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2651,Z6886,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z316 7),(R Z4254 u90 90),(R Z7806 u52 52),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),(R Z4990 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1987 7),(R Z5666 u106 106),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3020 57),Z7084,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z4474 u106 106),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5345 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2251,(R (R Z5782 u106 106) u127 127),Z2251,Z2251⟩,⟨Z3375,(R Z7225 u52 52),Z3375,Z3375⟩⟩,⟨⟨Z689,(R (R Z4741 u76 76) u106 106),Z689,Z689⟩,⟨Z1637,(R Z5444 u106 106),Z1637,Z1637⟩,⟨(R Z2451 u127 127),Z6322,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3617,(R Z7450 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z3987 u76 76) u90 90),Z7717,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u20 Z926 20),(R Z4883 u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1847,Z5591,Z1847,Z1847⟩,⟨Z2706,Z6906,Z2706,Z2706⟩⟩,⟨⟨(R u71 Z333 71),(R Z4291 u90 90),(R Z7846 u52 52),(R u71 Z333 71)⟩,⟨(R u20 Z1187 20),(R Z5011 u127 127),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u71 Z2023 71),Z5691,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7121,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4535,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1490,(R Z5366 u90 90),Z1490,Z1490⟩,⟨Z2285,Z5818,Z2285,Z2285⟩,⟨Z3425,(R (R Z7255 u28 28) u52 52),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4793 u76 76) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1657,(R Z5468 u106 106),Z1657,Z1657⟩,⟨Z2489,Z6414,Z2489,Z2489⟩,⟨Z3689,(R Z7522 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4026 u76 76),(R Z7744 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1023,(R Z4945 u90 90),Z1023,Z1023⟩,⟨(R Z1894 u53 53),(R Z5611 u106 106),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u56 Z2832 56),(R Z6992 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u71 Z369 71),Z4351,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1280 121),Z5040,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2079 u120 120),Z5725,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3123,Z7147,Z3123,Z3123⟩⟩,⟨⟨Z621,(R (R Z4587 u106 106) u127 127),Z621,Z621⟩,⟨Z1557,(R Z5391 u90 90),Z1557,Z1557⟩,⟨(R (R Z2342 u110 110) u125 125),Z6030,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3500,Z7300,Z3500,Z3500⟩⟩,⟨⟨Z771,(R Z4815 u76 76),Z771,Z771⟩,⟨Z1712,Z5509,Z1712,Z1712⟩,⟨(R u121 Z2542 121),Z6518,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3756,(R Z7562 u52 52),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z268 u22 22),(R Z4083 u106 106),(R Z7765 u28 28),(R Z268 u22 22)⟩,⟨(R u86 Z1113 86),(R Z4969 u106 106),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1937,Z5638,Z1937,Z1937⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7043 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4419 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1376,(R Z5327 u90 90),Z1376,Z1376⟩,⟨Z2194,(R (R Z5756 u106 106) u107 107),Z2194,Z2194⟩,⟨Z3320,(R Z7192 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z651,Z4654,Z651,Z651⟩,⟨Z1590,(R Z5422 u107 107),Z1590,Z1590⟩,⟨Z2402,Z6158,Z2402,Z2402⟩,⟨Z3572,Z7415,Z3572,Z3572⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4837 u76 76) u127 127),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1761,(R Z5531 u127 127),Z1761,Z1761⟩,⟨(R Z2608 u118 118),(R Z6622 u52 52),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3826,(R Z7596 u28 28),Z3826,Z3826⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3832,Z7613,(R u1 Z5 1)⟩,⟨(R u1 Z814 1),(R Z4842 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1773,Z5537,Z1773,Z1773⟩,⟨Z2632,(R Z6646 u52 52),Z2632,Z2632⟩⟩,⟨⟨(R u86 Z289 86),Z4091,Z7773,(R u86 Z289 86)⟩,⟨(R (R u86 Z1125 86) u118 118),Z4977,(R (R u86 Z1125 86) u118 118),(R (R u86 Z1125 86) u118 118)⟩,⟨Z1957,(R Z5652 u127 127),Z1957,Z1957⟩,⟨(R u121 Z2955 121),Z7050,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z456,(R Z4434 u107 107),Z456,Z456⟩,⟨Z1384,(R Z5332 u90 90),Z1384,Z1384⟩,⟨Z2210,(R Z5763 u106 106),Z2210,Z2210⟩,⟨Z3335,Z7204,Z3335,Z3335⟩⟩,⟨⟨Z657,(R Z4691 u127 127),Z657,Z657⟩,⟨(R Z1603 u127 127),(R Z5430 u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2413,Z6190,Z2413,Z2413⟩,⟨Z3591,(R Z7421 u52 52),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3882,(R (R Z7695 u28 28) u52 52),(R u65 Z26 65)⟩,⟨Z873,(R (R Z4866 u76 76) u106 106),Z873,Z873⟩,⟨Z1820,Z5566,Z1820,Z1820⟩,⟨Z2658,(R Z6891 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z321 71),(R Z4263 u90 90),(R Z7817 u52 52),(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),Z4995,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1996 7),(R Z5673 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3031 57),Z7092,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z503,Z4492,Z503,Z503⟩,⟨Z1447,(R Z5352 u90 90),Z1447,Z1447⟩,⟨Z2256,(R Z5796 u107 107),Z2256,Z2256⟩,⟨Z3384,Z7243,Z3384,Z3384⟩⟩,⟨⟨(R Z701 u110 110),(R Z4749 u76 76),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1642,Z5452,Z1642,Z1642⟩,⟨Z2459,(R Z6362 u28 28),Z2459,Z2459⟩,⟨Z3641,(R Z7486 u52 52),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3998 u76 76),(R Z7732 u52 52),(R u1 Z42 1)⟩,⟨Z961,(R Z4896 u76 76),Z961,Z961⟩,⟨Z1856,(R Z5598 u106 106),Z1856,Z1856⟩,⟨(R u117 Z2758 117),(R Z6922 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4311 u90 90) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u86 Z1210 86),(R Z5019 u106 106),(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨(R u56 Z2049 56),(R Z5707 u127 127),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3105,(R Z7129 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R u4 Z551 4),(R Z4558 u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1499 u125 125),(R (R Z5374 u90 90) u106 106),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2293 u76 76) u107 107),Z5830,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3441,Z7273,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z736 71),(R Z4800 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1672 1),Z5481,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2500,Z6434,Z2500,Z2500⟩,⟨Z3708,(R (R Z7529 u28 28) u52 52),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),(R Z4059 u90 90),(R Z7750 u28 28),(R u4 (R Z163 u3 3) 4)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z4952,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1902,(R Z5620 u107 107),Z1902,Z1902⟩,⟨(R u117 Z2863 117),Z7003,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u1 Z395 1),Z4380,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5050 u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2086 57),Z5733,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3231,Z7155,Z3231,Z3231⟩⟩,⟨⟨Z629,(R Z4603 u107 107),Z629,Z629⟩,⟨Z1565,(R Z5401 u90 90),Z1565,Z1565⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6098,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3517,(R Z7358 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z780,(R Z4821 u76 76),Z780,Z780⟩,⟨Z1734,Z5514,Z1734,Z1734⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6542 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3778,Z7584,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3858,(R Z7625 u52 52),(R u1 Z14 1)⟩,⟨(R u1 Z827 1),(R (R Z4848 u76 76) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1790 u3 3),(R Z5543 u106 106),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2643,Z6690,Z2643,Z2643⟩⟩,⟨⟨(R u86 Z293 86),Z4099,(R Z7789 u52 52),(R u86 Z293 86)⟩,⟨Z1129,(R Z4981 u106 106),Z1129,Z1129⟩,⟨(R (R Z1974 u110 110) u118 118),Z5657,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u121 Z2962 121),Z7068,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z462,Z4446,Z462,Z462⟩,⟨Z1389,(R Z5338 u90 90),Z1389,Z1389⟩,⟨Z2244,(R Z5769 u106 106),Z2244,Z2244⟩,⟨Z3351,(R Z7213 u52 52),Z3351,Z3351⟩⟩,⟨⟨(R u46 Z667 46),(R Z4731 u127 127),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1614,(R Z5434 u107 107),Z1614,Z1614⟩,⟨Z2423,Z6214,Z2423,Z2423⟩,⟨Z3608,Z7440,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3895 u76 76),Z7705,(R u65 Z30 65)⟩,⟨(R u86 Z909 86),(R (R Z4870 u76 76) u107 107),(R u86 Z909 86),(R u86 Z909 86)⟩,⟨(R u4 Z1827 4),(R Z5576 u127 127),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2662,Z6895,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4274 u90 90) u106 106),Z7827,(R u71 Z326 71)⟩,⟨(R u71 Z1169 71),(R Z5001 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2012 71),(R (R Z5679 u107 107) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3046 121),Z7100,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z515 u3 3),Z4508,(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5356 u90 90),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2260,(R Z5802 u107 107),Z2260,Z2260⟩,⟨Z3390,Z7247,Z3390,Z3390⟩⟩,⟨⟨Z705,(R (R Z4786 u76 76) u90 90),Z705,Z705⟩,⟨Z1649,Z5457,Z1649,Z1649⟩,⟨(R u46 Z2467 46),Z6382,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3647,Z7497,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4006 u76 76),(R Z7737 u28 28),(R u65 Z68 65)⟩,⟨(R Z968 u84 84),(R Z4938 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1867 u68 68),Z5602,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z6936 u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z342 7),Z4322,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1239 57),Z5029,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2061,(R Z5711 u106 106),Z2061,Z2061⟩,⟨Z3115,(R Z7133 u28 28),Z3115,Z3115⟩⟩,⟨⟨Z559,(R Z4566 u106 106),Z559,Z559⟩,⟨(R u126 (R u86 Z1541 86) 126),(R (R Z5380 u90 90) u106 106),(R u126 (R u86 Z1541 86) 126),(R u126 (R u86 Z1541 86) 126)⟩,⟨(R u46 Z2304 46),Z5845,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3449,(R Z7285 u52 52),Z3449,Z3449⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4804 u76 76) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1694 65),Z5492,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2504 u110 110),Z6450,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3725,Z7542,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4067,(R (R Z7757 u28 28) u52 52),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1064 117),Z4958,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1914 117),Z5626,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z7027,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4386 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1363 u28 28),(R Z5315 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2126 121),Z5741,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7163,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z638,Z4627,Z638,Z638⟩,⟨Z1578,(R Z5410 u90 90),Z1578,Z1578⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6118,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3524,(R Z7390 u52 52),Z3524,Z3524⟩⟩,⟨⟨Z788,(R Z4827 u76 76),Z788,Z788⟩,⟨Z1744,Z5521,Z1744,Z1744⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R Z6562 u28 28) u52 52),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3786,(R Z7589 u28 28),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3862,(R (R Z7650 u28 28) u52 52),(R (R u1 Z18 1) u3 3)⟩,⟨(R u65 Z847 65),(R Z4854 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1797,(R Z5549 u106 106),Z1797,Z1797⟩,⟨Z2647,(R Z6710 u52 52),Z2647,Z2647⟩⟩,⟨⟨(R u7 Z306 7),Z4116,Z7798,(R u7 Z306 7)⟩,⟨(R u7 Z1139 7),Z4985,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1981 7),(R (R Z5663 u106 106) u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7078,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),Z4463,(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1393,(R (R Z5342 u90 90) u106 106),Z1393,Z1393⟩,⟨Z2248,(R Z5777 u106 106),Z2248,Z2248⟩,⟨Z3359,Z7222,Z3359,Z3359⟩⟩,⟨⟨Z683,(R Z4738 u76 76),Z683,Z683⟩,⟨Z1633,Z5441,Z1633,Z1633⟩,⟨(R (R Z2448 u107 107) u127 127),Z6298,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3614,(R Z7446 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3974 u76 76),Z7713,(R u65 Z34 65)⟩,⟨(R u20 Z921 20),(R Z4876 u76 76),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u4 Z1836 4),(R Z5588 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2694,(R Z6899 u52 52),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4279 u90 90) u107 107),(R Z7835 u52 52),(R u71 Z330 71)⟩,⟨(R u71 Z1175 71),Z5006,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2019 71),(R Z5686 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3071,(R Z7105 u52 52),Z3071,Z3071⟩⟩,⟨⟨(R Z540 u76 76),Z4523,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1484,(R (R Z5362 u90 90) u127 127),Z1484,Z1484⟩,⟨Z2266,(R (R Z5810 u107 107) u127 127),Z2266,Z2266⟩,⟨Z3420,(R Z7252 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4790 u76 76) u90 90) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1653,(R Z5465 u106 106),Z1653,Z1653⟩,⟨Z2486,Z6402,Z2486,Z2486⟩,⟨Z3663,Z7515,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4014 u76 76) u107 107),(R Z7741 u28 28),(R Z87 u68 68)⟩,⟨(R u20 (R u4 Z976 4) 20),(R (R Z4942 u90 90) u106 106),(R u20 (R u4 Z976 4) 20),(R u20 (R u4 Z976 4) 20)⟩,⟨Z1871,(R (R Z5608 u106 106) u107 107),Z1871,Z1871⟩,⟨Z2825,(R Z6972 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z363 71),Z4342,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1276 121),(R Z5035 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2074,(R Z5718 u107 107),Z2074,Z2074⟩,⟨Z3119,Z7141,Z3119,Z3119⟩⟩,⟨⟨Z599,(R Z4582 u106 106),Z599,Z599⟩,⟨Z1554,(R (R Z5388 u90 90) u107 107),Z1554,Z1554⟩,⟨Z2334,(R Z5856 u127 127),Z2334,Z2334⟩,⟨Z3472,(R Z7290 u52 52),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4812 u76 76) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1701 65),Z5501,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2535 121),Z6506,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3752,Z7557,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4078,(R Z7762 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u86 Z1107 86),Z4966,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z1928,Z5632,Z1928,Z1928⟩,⟨(R u57 Z2939 57),Z7040,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4403,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1372,(R Z5319 u90 90),Z1372,Z1372⟩,⟨Z2151,(R (R Z5753 u106 106) u107 107),Z2151,Z2151⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7170 u52 52),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z647,(R Z4646 u127 127),Z647,Z647⟩,⟨Z1582,Z5419,Z1582,Z1582⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6138,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3568,(R Z7409 u52 52),Z3568,Z3568⟩⟩,⟨⟨Z800,(R Z4832 u76 76),Z800,Z800⟩,⟨Z1757,Z5526,Z1757,Z1757⟩,⟨Z2590,Z6602,Z2590,Z2590⟩,⟨Z3822,(R Z7593 u28 28),Z3822,Z3822⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R Z7691 u28 28),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),(R (R Z4860 u76 76) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1816 u107 107),(R (R Z5558 u107 107) u127 127),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2652,Z6887,Z2652,Z2652⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z4255 u90 90),Z7808,(R u7 (R Z317 u3 3) 7)⟩,⟨(R u7 Z1146 7),Z4991,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1990 7),(R Z5667 u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3021 57),(R Z7085 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z493,(R Z4478 u107 107),Z493,Z493⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5346 u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2252,(R (R Z5788 u106 106) u127 127),Z2252,Z2252⟩,⟨Z3376,(R Z7238 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z690,(R (R Z4742 u76 76) u107 107),Z690,Z690⟩,⟨Z1638,(R Z5445 u107 107),Z1638,Z1638⟩,⟨(R (R Z2452 u107 107) u127 127),Z6334,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3619,(R (R Z7451 u28 28) u52 52),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z3988 u76 76) u90 90),Z7723,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z943 u3 3),(R Z4887 u76 76),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1849,Z5592,Z1849,Z1849⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6907 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z334,(R Z4295 u90 90),Z7847,Z334⟩,⟨(R u56 (R u20 Z1189 20) 56),(R Z5013 u106 106),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2030,Z5693,Z2030,Z2030⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7123,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z545 u107 107),Z4546,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1495 u125 125),(R Z5368 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2289 u106 106) u107 107),Z5821,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3427,Z7258,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4794 u76 76) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1658,(R Z5471 u106 106),Z1658,Z1658⟩,⟨Z2490,Z6418,Z2490,Z2490⟩,⟨Z3690,(R Z7523 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z155 4) 20),(R Z4030 u76 76),(R Z7745 u28 28),(R u20 (R u4 Z155 4) 20)⟩,⟨(R Z1044 u22 22),(R Z4946 u90 90),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z1895 u53 53),(R Z5612 u106 106),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u56 Z2833 56),(R Z6993 u28 28),(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4366 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1282 u90 90),(R Z5041 u127 127),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2080 u120 120),Z5726,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3200 126),Z7148,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z623,(R Z4590 u107 107),Z623,Z623⟩,⟨Z1558,(R Z5392 u90 90),Z1558,Z1558⟩,⟨(R (R Z2344 u110 110) u125 125),Z6050,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3501,(R Z7322 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z773,(R (R Z4816 u76 76) u106 106),Z773,Z773⟩,⟨Z1723,Z5510,Z1723,Z1723⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6522,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3757,(R Z7564 u52 52),Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z269,(R Z4084 u106 106),(R (R Z7766 u28 28) u52 52),Z269⟩,⟨(R u86 Z1114 86),(R Z4970 u107 107),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u46 Z1939 46),Z5641,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u121 Z2949 121),Z7045,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z436,Z4422,Z436,Z436⟩,⟨Z1377,(R Z5328 u90 90),Z1377,Z1377⟩,⟨Z2196,(R (R Z5759 u106 106) u107 107),Z2196,Z2196⟩,⟨Z3321,Z7198,Z3321,Z3321⟩⟩,⟨⟨Z652,Z4655,Z652,Z652⟩,⟨Z1591,Z5423,Z1591,Z1591⟩,⟨Z2404,(R Z6162 u52 52),Z2404,Z2404⟩,⟨Z3574,Z7416,Z3574,Z3574⟩⟩,⟨⟨Z808,(R Z4838 u76 76),Z808,Z808⟩,⟨(R Z1762 u106 106),(R Z5532 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2611 u118 118),Z6626,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3827,Z7605,Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3833,Z7614,(R u1 Z7 1)⟩,⟨(R u1 Z817 1),(R Z4843 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1779,Z5540,Z1779,Z1779⟩,⟨(R Z2635 u52 52),Z6650,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u86 Z290 86),Z4092,(R Z7774 u52 52),(R u86 Z290 86)⟩,⟨(R (R u86 Z1126 86) u118 118),(R Z4978 u127 127),(R (R u86 Z1126 86) u118 118),(R (R u86 Z1126 86) u118 118)⟩,⟨Z1963,(R Z5653 u106 106),Z1963,Z1963⟩,⟨(R u121 Z2956 121),(R Z7051 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z459,(R Z4435 u107 107),Z459,Z459⟩,⟨Z1385,(R Z5333 u90 90),Z1385,Z1385⟩,⟨Z2212,(R Z5766 u106 106),Z2212,Z2212⟩,⟨Z3337,(R Z7205 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u46 Z659 46),Z4703,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R Z1604 u127 127),Z5431,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2418,(R Z6194 u28 28),Z2418,Z2418⟩,⟨Z3593,(R Z7434 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3883,(R Z7696 u28 28),(R u65 Z27 65)⟩,⟨(R u20 Z879 20),(R (R (R Z4867 u76 76) u106 106) u127 127),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u4 Z1822 4),Z5570,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2659,Z6892,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z322 71),(R Z4264 u90 90),Z7823,(R u71 Z322 71)⟩,⟨(R u71 Z1163 71),Z4996,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1997 7),(R Z5674 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3032 57),(R Z7093 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z506,Z4494,Z506,Z506⟩,⟨Z1461,(R (R Z5353 u90 90) u106 106),Z1461,Z1461⟩,⟨Z2257,(R Z5797 u107 107),Z2257,Z2257⟩,⟨Z3385,Z7244,Z3385,Z3385⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z4750 u76 76) u127 127),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1643,(R Z5453 u127 127),Z1643,Z1643⟩,⟨Z2461,Z6366,Z2461,Z2461⟩,⟨Z3642,(R Z7491 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3999 u76 76),(R Z7733 u28 28),(R u1 Z44 1)⟩,⟨(R Z964 u84 84),(R (R Z4897 u76 76) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1858,(R Z5599 u107 107),Z1858,Z1858⟩,⟨(R u117 Z2761 117),Z6925,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R (R Z4312 u90 90) u127 127),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u86 Z1222 86),(R (R Z5020 u106 106) u127 127),(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨Z2052,(R (R Z5708 u106 106) u107 107),Z2052,Z2052⟩,⟨Z3106,(R Z7130 u28 28),Z3106,Z3106⟩⟩,⟨⟨Z553,(R Z4559 u106 106),Z553,Z553⟩,⟨(R u126 Z1530 126),(R (R Z5375 u90 90) u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z5837 u127 127),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3443,Z7277,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z739 71),(R Z4801 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1675 1),Z5482,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2501 u110 110),Z6438,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3713,(R Z7530 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z194,(R Z4060 u90 90),(R Z7751 u28 28),Z194⟩,⟨(R u86 Z1054 86),Z4953,(R u86 Z1054 86),(R u86 Z1054 86)⟩,⟨(R u117 Z1903 117),(R Z5623 u107 107),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2864 117),Z7009,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4382 u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1341,(R Z5056 u127 127),Z1341,Z1341⟩,⟨(R u57 Z2091 57),Z5736,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7156 u52 52),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z631,(R Z4614 u107 107),Z631,Z631⟩,⟨Z1566,(R (R Z5402 u90 90) u127 127),Z1566,Z1566⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6102,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3519,(R (R Z7360 u28 28) u52 52),Z3519,Z3519⟩⟩,⟨⟨Z782,(R Z4824 u76 76),Z782,Z782⟩,⟨Z1735,Z5515,Z1735,Z1735⟩,⟨Z2560,(R Z6550 u28 28),Z2560,Z2560⟩,⟨Z3780,(R Z7586 u52 52),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3859,Z7627,(R u1 Z15 1)⟩,⟨(R u65 Z840 65),(R (R Z4849 u76 76) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1791 u3 3),(R Z5544 u106 106),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2644,(R Z6694 u52 52),Z2644,Z2644⟩⟩,⟨⟨Z295,Z4103,Z7791,Z295⟩,⟨(R u7 Z1132 7),(R Z4982 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5658,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u121 Z2963 121),Z7069,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z464,Z4450,Z464,Z464⟩,⟨Z1390,(R (R Z5339 u90 90) u127 127),Z1390,Z1390⟩,⟨Z2245,(R Z5772 u106 106),Z2245,Z2245⟩,⟨Z3352,Z7216,Z3352,Z3352⟩⟩,⟨⟨(R u46 Z670 46),(R (R Z4735 u76 76) u90 90),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5435,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2425,Z6218,Z2425,Z2425⟩,⟨Z3610,(R Z7442 u52 52),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3915,Z7707,(R u65 Z31 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4871 u76 76) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1829,Z5579,Z1829,Z1829⟩,⟨Z2663,Z6896,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4275 u90 90) u106 106),(R Z7828 u52 52),(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),(R Z5002 u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2013 71),Z5681,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3048 121),Z7102,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z518 u3 3),(R Z4510 u127 127),(R Z518 u3 3),(R Z518 u3 3)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5357 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2261,(R Z5805 u107 107),Z2261,Z2261⟩,⟨Z3412,(R Z7248 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4787 u76 76) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1650,Z5458,Z1650,Z1650⟩,⟨(R u46 Z2469 46),Z6386,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3649,(R Z7499 u52 52),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4010 u76 76) u106 106),(R Z7738 u28 28),(R u65 Z69 65)⟩,⟨Z969,(R Z4939 u90 90),Z969,Z969⟩,⟨(R Z1868 u68 68),Z5603,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6939,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4330 u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1242 57),Z5030,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2067,(R Z5712 u106 106),Z2067,Z2067⟩,⟨Z3116,(R Z7134 u28 28),Z3116,Z3116⟩⟩,⟨⟨(R u4 Z561 4),(R Z4567 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u126 Z1542 126),(R (R (R Z5381 u90 90) u106 106) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2310,(R Z5846 u127 127),Z2310,Z2310⟩,⟨Z3469,Z7287,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z746 71),(R Z4806 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1695 65),(R Z5493 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2506 u110 110),(R Z6494 u28 28),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3729,(R Z7544 u52 52),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4068,(R Z7759 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u117 Z1067 117),Z4959,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1919,Z5627,Z1919,Z1919⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z7037,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4391,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1364 u28 28),(R Z5316 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2128 121),(R Z5742 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3302 126),(R Z7165 u52 52),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z641,Z4631,Z641,Z641⟩,⟨Z1579,(R (R Z5411 u90 90) u127 127),Z1579,Z1579⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6126,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3563,Z7398,Z3563,Z3563⟩⟩,⟨⟨Z794,(R (R Z4828 u76 76) u106 106),Z794,Z794⟩,⟨Z1750,(R Z5522 u106 106),Z1750,Z1750⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6566 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3787,(R Z7590 u28 28),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3863,(R Z7688 u28 28),(R u65 Z19 65)⟩,⟨(R u65 Z849 65),(R Z4857 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1813 u107 107),(R (R Z5550 u106 106) u127 127),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2648,Z6884,Z2648,Z2648⟩⟩,⟨⟨(R u7 Z314 7),(R Z4118 u127 127),Z7799,(R u7 Z314 7)⟩,⟨(R u7 Z1141 7),Z4986,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1984 7),(R Z5664 u106 106),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3018,(R Z7080 u52 52),Z3018,Z3018⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z4466 u127 127),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1427,(R (R Z5343 u90 90) u107 107),Z1427,Z1427⟩,⟨Z2249,(R (R Z5778 u106 106) u127 127),Z2249,Z2249⟩,⟨Z3372,Z7223,Z3372,Z3372⟩⟩,⟨⟨Z684,(R Z4739 u76 76),Z684,Z684⟩,⟨Z1634,(R Z5442 u127 127),Z1634,Z1634⟩,⟨(R Z2449 u107 107),Z6306,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3615,(R Z7448 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z35,(R Z3976 u76 76),Z7714,Z35⟩,⟨(R u20 Z922 20),(R Z4881 u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1845,(R Z5589 u107 107),Z1845,Z1845⟩,⟨Z2695,Z6900,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z331 71),(R Z4283 u90 90),Z7843,(R u71 Z331 71)⟩,⟨Z1177,Z5007,Z1177,Z1177⟩,⟨(R u71 Z2021 71),Z5687,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7108 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4527,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1485,(R (R Z5363 u90 90) u106 106),Z1485,Z1485⟩,⟨Z2267,(R (R Z5816 u107 107) u127 127),Z2267,Z2267⟩,⟨Z3422,(R Z7253 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4791 u76 76) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1655,(R Z5466 u106 106),Z1655,Z1655⟩,⟨Z2487,Z6406,Z2487,Z2487⟩,⟨Z3665,Z7518,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4018 u76 76),(R Z7742 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 (R u4 Z982 4) 20),(R (R Z4943 u90 90) u107 107),(R u20 (R u4 Z982 4) 20),(R u20 (R u4 Z982 4) 20)⟩,⟨Z1873,(R Z5609 u106 106),Z1873,Z1873⟩,⟨(R u56 Z2830 56),(R Z6982 u28 28),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u71 Z364 71),Z4347,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1277 121),Z5036,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2077 u120 120),(R Z5720 u107 107),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3120,(R Z7143 u52 52),Z3120,Z3120⟩⟩,⟨⟨Z609,(R Z4583 u106 106),Z609,Z609⟩,⟨Z1555,(R (R (R Z5389 u90 90) u107 107) u127 127),Z1555,Z1555⟩,⟨Z2336,(R Z5862 u127 127),Z2336,Z2336⟩,⟨Z3475,(R Z7292 u52 52),Z3475,Z3475⟩⟩,⟨⟨Z758,(R Z4813 u76 76),Z758,Z758⟩,⟨(R u65 Z1703 65),(R Z5502 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6510,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3753,(R Z7559 u52 52),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4079,(R Z7763 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u86 Z1108 86),Z4967,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1931,Z5636,Z1931,Z1931⟩,⟨(R u57 Z2941 57),Z7041,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4415,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1373,(R Z5321 u90 90),Z1373,Z1373⟩,⟨(R u46 Z2154 46),(R (R Z5754 u106 106) u107 107),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3317,Z7189,Z3317,Z3317⟩⟩,⟨⟨Z649,Z4650,Z649,Z649⟩,⟨Z1584,Z5420,Z1584,Z1584⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6142,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3569,Z7412,Z3569,Z3569⟩⟩,⟨⟨(R Z805 u76 76),(R Z4833 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1759 u106 106),Z5527,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2602,Z6610,Z2602,Z2602⟩,⟨Z3823,(R Z7594 u28 28),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R Z7692 u28 28),(R u65 Z23 65)⟩,⟨Z859,(R (R Z4861 u76 76) u106 106),Z859,Z859⟩,⟨(R Z1817 u107 107),Z5559,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2655,Z6888,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z318 71),(R Z4259 u90 90),(R Z7810 u52 52),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),(R Z4992 u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1992 7),(R Z5670 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3022 57),Z7088,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z497,(R Z4479 u107 107),Z497,Z497⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5347 u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2253,(R Z5790 u107 107),Z2253,Z2253⟩,⟨Z3378,Z7239,Z3378,Z3378⟩⟩,⟨⟨Z692,(R Z4743 u76 76),Z692,Z692⟩,⟨Z1639,Z5446,Z1639,Z1639⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6342 u52 52),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3620,(R Z7466 u52 52),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z3990 u76 76),Z7727,(R u4 (R u1 Z39 1) 4)⟩,⟨Z954,(R (R Z4888 u76 76) u127 127),Z954,Z954⟩,⟨Z1850,Z5593,Z1850,Z1850⟩,⟨(R (R Z2715 u84 84) u120 120),Z6910,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z4306 u90 90),(R Z7849 u52 52),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u56 Z1191 56),(R Z5014 u106 106),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u56 Z2042 56),Z5696,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3102,Z7124,Z3102,Z3102⟩⟩,⟨⟨Z547,Z4547,Z547,Z547⟩,⟨(R Z1496 u125 125),(R Z5371 u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R Z5822 u127 127),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3428,Z7267,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4797 u76 76) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1659,(R (R Z5472 u106 106) u127 127),Z1659,Z1659⟩,⟨Z2497,Z6422,Z2497,Z2497⟩,⟨Z3691,(R Z7524 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z158 4) 20),(R Z4042 u76 76),(R Z7747 u28 28),(R u20 (R u4 Z158 4) 20)⟩,⟨(R (R Z1046 u22 22) u53 53),(R Z4947 u90 90),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R Z1897 u53 53),(R Z5615 u106 106),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u56 Z2834 56),(R Z6994 u28 28),(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨Z387,Z4371,Z387,Z387⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5045,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2081 u120 120),Z5730,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3203 126),Z7149,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z625,(R Z4594 u107 107),Z625,Z625⟩,⟨Z1559,(R Z5395 u90 90),Z1559,Z1559⟩,⟨(R (R Z2345 u110 110) u125 125),Z6058,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3503,(R Z7343 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z774,(R (R Z4817 u76 76) u107 107),Z774,Z774⟩,⟨Z1724,(R Z5511 u106 106),Z1724,Z1724⟩,⟨(R u121 Z2547 121),(R Z6526 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3763,(R Z7568 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z270 u22 22),(R Z4086 u107 107),(R Z7767 u28 28),(R Z270 u22 22)⟩,⟨(R u86 Z1116 86),Z4971,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u46 Z1942 46),(R Z5642 u127 127),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u121 Z2951 121),Z7046,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z440,(R Z4430 u106 106),Z440,Z440⟩,⟨Z1378,(R Z5329 u90 90),Z1378,Z1378⟩,⟨Z2198,(R (R (R Z5760 u106 106) u107 107) u127 127),Z2198,Z2198⟩,⟨Z3326,Z7199,Z3326,Z3326⟩⟩,⟨⟨Z653,Z4666,Z653,Z653⟩,⟨Z1600,Z5425,Z1600,Z1600⟩,⟨Z2407,Z6174,Z2407,Z2407⟩,⟨Z3575,Z7418,Z3575,Z3575⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4839 u76 76) u106 106),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1763 u106 106),Z5534,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2612 u118 118),Z6634,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3828,Z7607,Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3840,(R Z7616 u52 52),(R u1 Z12 1)⟩,⟨(R u1 Z823 1),(R Z4844 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1787 u3 3),(R Z5541 u127 127),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2640,(R Z6682 u52 52),Z2640,Z2640⟩⟩,⟨⟨Z291,Z4094,Z7777,Z291⟩,⟨(R (R u86 Z1127 86) u118 118),Z4979,(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5654 u107 107),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u121 Z2957 121),(R Z7058 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z460,(R Z4436 u107 107),Z460,Z460⟩,⟨Z1386,(R Z5334 u90 90),Z1386,Z1386⟩,⟨Z2242,(R (R Z5767 u106 106) u127 127),Z2242,Z2242⟩,⟨Z3339,Z7210,Z3339,Z3339⟩⟩,⟨⟨Z663,(R Z4707 u127 127),Z663,Z663⟩,⟨(R Z1605 u127 127),Z5432,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2420,Z6202,Z2420,Z2420⟩,⟨Z3596,Z7436,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3884,Z7698,(R u65 Z28 65)⟩,⟨Z884,(R (R Z4868 u76 76) u107 107),Z884,Z884⟩,⟨Z1823,Z5572,Z1823,Z1823⟩,⟨Z2660,Z6893,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z324 71),(R Z4266 u90 90),Z7824,(R u71 Z324 71)⟩,⟨(R u71 Z1165 71),Z4997,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2007 71),(R Z5675 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3033 57),Z7096,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z512,Z4495,Z512,Z512⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5354 u90 90) u107 107),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2258,(R Z5800 u107 107),Z2258,Z2258⟩,⟨Z3386,Z7245,Z3386,Z3386⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4784 u76 76) u90 90),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1644,(R Z5454 u106 106),Z1644,Z1644⟩,⟨Z2463,Z6370,Z2463,Z2463⟩,⟨Z3644,Z7493,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4002 u76 76),(R Z7734 u28 28),(R u65 Z66 65)⟩,⟨(R Z966 u84 84),(R (R Z4903 u76 76) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1861,Z5600,Z1861,Z1861⟩,⟨(R u117 Z2764 117),Z6926,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),Z4318,(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5024 u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2057,(R Z5709 u106 106),Z2057,Z2057⟩,⟨Z3107,(R Z7131 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u4 Z555 4),(R Z4562 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u126 (R u86 Z1535 86) 126),(R (R Z5376 u90 90) u106 106),(R u126 (R u86 Z1535 86) 126),(R u126 (R u86 Z1535 86) 126)⟩,⟨Z2295,Z5841,Z2295,Z2295⟩,⟨Z3445,Z7283,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z740 71),(R Z4802 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1689 65),(R Z5487 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2502 u110 110),(R Z6442 u52 52),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3716,Z7532,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4062,(R (R Z7752 u28 28) u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z4954,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u117 Z1905 117),(R (R Z5624 u107 107) u127 127),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7017,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4383 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1358,(R Z5313 u90 90),Z1358,Z1358⟩,⟨(R u57 Z2095 57),(R Z5737 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7158,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z632,(R (R Z4618 u107 107) u127 127),Z632,Z632⟩,⟨Z1571,(R Z5403 u90 90),Z1571,Z1571⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6110,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3521,(R Z7375 u52 52),Z3521,Z3521⟩⟩,⟨⟨Z783,(R (R Z4825 u76 76) u127 127),Z783,Z783⟩,⟨Z1739,Z5516,Z1739,Z1739⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6554 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3783,Z7587,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3860,(R Z7628 u52 52),(R u1 Z16 1)⟩,⟨(R u65 Z843 65),(R Z4852 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1792,(R Z5545 u106 106),Z1792,Z1792⟩,⟨Z2645,Z6698,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z304 7),Z4114,(R Z7792 u52 52),(R u7 Z304 7)⟩,⟨(R u7 Z1135 7),Z4983,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5661,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7072 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4451,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1391,(R Z5340 u90 90),Z1391,Z1391⟩,⟨Z2246,(R (R Z5773 u106 106) u127 127),Z2246,Z2246⟩,⟨Z3353,(R Z7217 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z679,(R Z4736 u76 76),Z679,Z679⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5437,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2429,(R Z6226 u52 52),Z2429,Z2429⟩,⟨Z3611,(R Z7444 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3947,Z7708,(R u65 Z32 65)⟩,⟨Z917,(R (R Z4874 u76 76) u107 107),Z917,Z917⟩,⟨(R u4 Z1831 4),(R Z5580 u127 127),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2664,Z6897,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4276 u90 90) u106 106),Z7829,(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),Z5004,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2016 71),Z5682,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3059 121),Z7103,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z519 u3 3),(R Z4514 u106 106),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R Z1473 u61 61),(R Z5358 u90 90),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2262,(R (R Z5806 u107 107) u127 127),Z2262,Z2262⟩,⟨Z3413,(R Z7249 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4788 u76 76) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1651,(R Z5463 u127 127),Z1651,Z1651⟩,⟨Z2472,(R Z6394 u52 52),Z2472,Z2472⟩,⟨Z3651,(R Z7512 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4011 u76 76) u106 106),(R (R Z7739 u28 28) u52 52),(R u65 Z70 65)⟩,⟨(R u20 Z971 20),(R Z4940 u90 90),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1869 u68 68),Z5606,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z6957 u52 52),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4332 u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1248 57),Z5031,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2069,(R Z5715 u106 106),Z2069,Z2069⟩,⟨Z3117,(R (R Z7135 u28 28) u52 52),Z3117,Z3117⟩⟩,⟨⟨(R u4 Z564 4),(R Z4570 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u126 (R u86 Z1546 86) 126),(R (R Z5383 u90 90) u107 107),(R u126 (R u86 Z1546 86) 126),(R u126 (R u86 Z1546 86) 126)⟩,⟨(R Z2321 u61 61),(R Z5852 u127 127),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3470,(R Z7288 u52 52),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z748 71),(R Z4807 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1698 65),Z5494,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2507,Z6498,Z2507,Z2507⟩,⟨Z3735,Z7547,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4071,(R Z7760 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u86 Z1103 86),Z4960,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1924,Z5630,Z1924,Z1924⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),Z7038,(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4394,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1366 u28 28),(R (R Z5317 u90 90) u106 106),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2131 u106 106) u107 107),Z5745,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 Z3303 126),Z7167,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z644,Z4643,Z644,Z644⟩,⟨Z1580,(R (R Z5417 u90 90) u127 127),Z1580,Z1580⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z6130 u28 28),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3564,Z7400,Z3564,Z3564⟩⟩,⟨⟨Z798,(R (R Z4829 u76 76) u107 107),Z798,Z798⟩,⟨Z1751,(R Z5523 u107 107),Z1751,Z1751⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6582,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3789,(R Z7591 u28 28),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3864,(R Z7689 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z851 65),(R (R Z4858 u76 76) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1814,(R Z5552 u107 107),Z1814,Z1814⟩,⟨Z2649,Z6885,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z315 7),(R Z4119 u127 127),(R Z7801 u52 52),(R u7 Z315 7)⟩,⟨(R u7 Z1143 7),Z4989,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1986 7),(R Z5665 u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3019 57),Z7082,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4467 u127 127),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5344 u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2250,(R Z5781 u106 106),Z2250,Z2250⟩,⟨Z3373,Z7224,Z3373,Z3373⟩⟩,⟨⟨Z686,(R Z4740 u76 76),Z686,Z686⟩,⟨Z1635,Z5443,Z1635,Z1635⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6310 u28 28),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3616,(R Z7449 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z3986 u76 76) u90 90),(R Z7716 u52 52),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u20 Z924 20),(R (R Z4882 u76 76) u127 127),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1846,Z5590,Z1846,Z1846⟩,⟨Z2700,Z6904,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z332 71),(R Z4286 u90 90),(R Z7844 u52 52),(R u71 Z332 71)⟩,⟨Z1182,Z5010,Z1182,Z1182⟩,⟨(R u71 Z2022 71),Z5688,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7118 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4531,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1487,(R Z5365 u90 90),Z1487,Z1487⟩,⟨Z2268,Z5817,Z2268,Z2268⟩,⟨Z3424,(R Z7254 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4792 u76 76) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1656,(R Z5467 u106 106),Z1656,Z1656⟩,⟨Z2488,(R Z6410 u28 28),Z2488,Z2488⟩,⟨Z3670,(R Z7520 u52 52),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4022 u76 76),(R Z7743 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z4944 u90 90),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z1893,(R Z5610 u106 106),Z1893,Z1893⟩,⟨(R u56 Z2831 56),Z6984,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u71 Z368 71),Z4350,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1279 121),Z5037,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2078,(R (R Z5724 u107 107) u127 127),Z2078,Z2078⟩,⟨Z3121,Z7145,Z3121,Z3121⟩⟩,⟨⟨Z620,(R (R Z4586 u106 106) u127 127),Z620,Z620⟩,⟨Z1556,(R Z5390 u90 90),Z1556,Z1556⟩,⟨Z2339,(R Z5868 u127 127),Z2339,Z2339⟩,⟨Z3498,(R Z7297 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z770,(R Z4814 u76 76),Z770,Z770⟩,⟨(R u65 Z1704 65),(R Z5508 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2541 121),Z6514,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3754,Z7561,Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z247,(R Z4082 u106 106),(R (R Z7764 u28 28) u52 52),Z247⟩,⟨(R u86 Z1110 86),Z4968,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u46 Z1935 46),(R Z5637 u127 127),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u57 Z2946 57),Z7042,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4418 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1375,(R (R Z5326 u90 90) u127 127),Z1375,Z1375⟩,⟨(R Z2160 u58 58),(R (R Z5755 u106 106) u107 107),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3319,Z7191,Z3319,Z3319⟩⟩,⟨⟨Z650,Z4651,Z650,Z650⟩,⟨Z1585,(R Z5421 u106 106),Z1585,Z1585⟩,⟨Z2401,Z6154,Z2401,Z2401⟩,⟨Z3570,(R Z7413 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R Z806 u76 76),(R Z4836 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1760 u106 106),Z5530,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2607 u118 118),Z6614,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3824,(R (R Z7595 u28 28) u52 52),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3880,(R Z7693 u28 28),(R u65 Z24 65)⟩,⟨Z864,(R (R Z4862 u76 76) u106 106),Z864,Z864⟩,⟨Z1818,Z5560,Z1818,Z1818⟩,⟨Z2656,Z6889,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z319 71),(R Z4260 u90 90),(R Z7813 u52 52),(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),(R Z4993 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1993 7),(R (R Z5671 u106 106) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3029 57),Z7090,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z499,(R Z4480 u107 107),Z499,Z499⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5350 u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2254,(R Z5794 u107 107),Z2254,Z2254⟩,⟨Z3380,Z7240,Z3380,Z3380⟩⟩,⟨⟨Z695,(R Z4745 u76 76),Z695,Z695⟩,⟨Z1640,Z5448,Z1640,Z1640⟩,⟨Z2454,Z6350,Z2454,Z2454⟩,⟨Z3633,Z7479,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3994 u76 76),(R Z7728 u52 52),(R u1 Z40 1)⟩,⟨Z956,(R Z4889 u76 76),Z956,Z956⟩,⟨Z1852,Z5596,Z1852,Z1852⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6915 u52 52),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4308 u90 90),(R Z7851 u52 52),(R u7 Z336 7)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z5015 u106 106),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u56 Z2044 56),(R Z5697 u127 127),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3103,(R Z7126 u52 52),Z3103,Z3103⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4554 u106 106) u107 107),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1497 u125 125),(R (R Z5372 u90 90) u127 127),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z5826,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3430,Z7268,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4798 u76 76) u90 90) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1663 1),(R Z5475 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2498,Z6426,Z2498,Z2498⟩,⟨Z3692,(R Z7526 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z160 4) 20),(R (R Z4046 u76 76) u127 127),(R Z7748 u28 28),(R u20 (R u4 Z160 4) 20)⟩,⟨(R (R Z1047 u22 22) u53 53),(R Z4950 u90 90),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨Z1899,(R (R Z5616 u106 106) u127 127),Z1899,Z1899⟩,⟨Z2842,(R Z6997 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u1 Z389 1),Z4374,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5046 u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2082 u120 120),(R Z5731 u127 127),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3206 126),Z7153,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z626,(R Z4598 u107 107),Z626,Z626⟩,⟨Z1560,(R (R Z5396 u90 90) u127 127),Z1560,Z1560⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6062 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3505,(R Z7354 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z777,(R Z4818 u76 76),Z777,Z777⟩,⟨Z1726,(R Z5512 u107 107),Z1726,Z1726⟩,⟨(R u121 Z2548 121),Z6530,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3775,(R Z7578 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u86 Z287 86),(R Z4087 u107 107),(R (R Z7768 u28 28) u52 52),(R u86 Z287 86)⟩,⟨(R u86 Z1119 86),Z4972,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1951,Z5645,Z1951,Z1951⟩,⟨(R u121 Z2952 121),Z7048,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z452,(R Z4431 u106 106),Z452,Z452⟩,⟨Z1379,(R (R Z5330 u90 90) u106 106),Z1379,Z1379⟩,⟨Z2204,(R Z5761 u106 106),Z2204,Z2204⟩,⟨Z3328,(R Z7200 u52 52),Z3328,Z3328⟩⟩,⟨⟨Z654,(R Z4670 u127 127),Z654,Z654⟩,⟨(R Z1601 u127 127),Z5426,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2408,Z6178,Z2408,Z2408⟩,⟨Z3579,Z7419,Z3579,Z3579⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4840 u76 76) u107 107),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1764 u106 106),Z5535,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2613,Z6638,Z2613,Z2613⟩,⟨Z3829,Z7608,Z3829,Z3829⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38682 ok38682)
