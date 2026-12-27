import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s29771 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 119856096428122) (lf 1044953873154637912) (lf 286725)) (node (lf 12819243183) (lf 1035951066443415592) (lf 12819243183) (lf 12819243183)) (node (lf 1108007568218308758) (lf 1035944469642133588) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3326217) (lf 7010456379322219577356) (lf 3326217) (lf 3326217))) (node (node (lf 112710479093893) (lf 868404) (lf 112710479093893) (lf 112710479093893)) (node (lf 136352328261814) (lf 100064014286900) (lf 136352328261814) (lf 136352328261814)) (node (lf 9445746397716005191840) (lf 1130496975025029142) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3162439) (lf 7453223277486374420500) (lf 3162439) (lf 3162439))) (node (node (lf 119857170497674) (lf 1032298) (lf 119857170497674) (lf 119857170497674)) (node (lf 46734412161093) (lf 7822338321638029361206) (lf 46734412161093) (lf 46734412161093)) (node (lf 109412288176133265261609002) (lf 1130534360165761072) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3359103) (lf 6493992588950267789338) (lf 3359103) (lf 3359103))) (node (node (lf 94569074278532) (lf 8486484144393913319452) (lf 94569074278532) (lf 94569074278532)) (node (lf 7315496973) (lf 900825487046672448) (lf 7315496973) (lf 7315496973)) (node (lf 8121147447) (lf 828752500516749320) (lf 8121147447) (lf 8121147447)) (node (lf 981879286095626284) (lf 828759099599880230) (lf 981879286095626284) (lf 981879286095626284)))) (node (node (node (lf 1597579) (lf 10469408796) (lf 1597579) (lf 1597579)) (node (lf 106114751766673) (lf 7084369473998944649260) (lf 106114751766673) (lf 106114751766673)) (node (lf 136903762026697) (lf 1117015861346893920) (lf 136903762026697) (lf 136903762026697)) (node (lf 3490077) (lf 828753600296828940) (lf 3490077) (lf 3490077))) (node (node (lf 1695919) (lf 14630469690) (lf 1695919) (lf 1695919)) (node (lf 8523358271) (lf 1035933474257109044) (lf 8523358271) (lf 8523358271)) (node (lf 129757943185572) (lf 1130507970409906202) (lf 129757943185572) (lf 129757943185572)) (node (lf 3424597) (lf 8560081965106489327636) (lf 3424597) (lf 3424597))) (node (node (lf 6936696433977169445004) (lf 918820090991247388) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4899528773) (lf 1008906379203444790) (lf 4899528773) (lf 4899528773)) (node (lf 69826438324327) (lf 138003205521476) (lf 69826438324327) (lf 69826438324327)) (node (lf 1105978) (lf 8191264180520473935898) (lf 1105978) (lf 1105978))) (node (node (lf 57727649128487) (lf 981879282806915112) (lf 57727649128487) (lf 57727649128487)) (node (lf 630857) (lf 1008911878103760960) (lf 630857) (lf 630857)) (node (lf 141303956185273) (lf 828755799051681800) (lf 141303956185273) (lf 141303956185273)) (node (lf 864791193073483830) (lf 7453376409769309945894) (lf 864791193073483830) (lf 864791193073483830)))) (node (node (node (lf 10000343173) (lf 475176) (lf 10000343173) (lf 10000343173)) (node (lf 11363716796102272647188) (lf 8265042159511796252716) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9224371956382669815962) (lf 1130496974085505032) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178801) (lf 7969849200743446724620) (lf 3178801) (lf 3178801))) (node (node (lf 12013723795) (lf 116561655005256) (lf 12013723795) (lf 12013723795)) (node (lf 106115691421881) (lf 1035944469373550644) (lf 106115691421881) (lf 106115691421881)) (node (lf 128108608413863) (lf 1130496975964553252) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424615) (lf 8781623037976501747732) (lf 3424615) (lf 3424615))) (node (node (lf 1318945) (lf 918820090991296540) (lf 1318945) (lf 1318945)) (node (lf 128107668906183) (lf 981894675969933370) (lf 128107668906183) (lf 128107668906183)) (node (lf 860209) (lf 828739306377019400) (lf 860209) (lf 860209)) (node (lf 1106046) (lf 8191264183819008819232) (lf 1106046) (lf 1106046))) (node (node (lf 94569476931722) (lf 918834384642424872) (lf 94569476931722) (lf 94569476931722)) (node (lf 1744981) (lf 1008916274808094792) (lf 1744981) (lf 1744981)) (node (lf 2056413) (lf 7305766411889671651336) (lf 2056413) (lf 2056413)) (node (lf 136348770959418) (lf 8781695107665167712298) (lf 136348770959418) (lf 136348770959418)))) (node (node (node (lf 900799099506311300) (lf 116559775957036) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 101717107859607) (lf 9150593961442522431532) (lf 101717107859607) (lf 101717107859607)) (node (lf 123710025195727) (lf 1130496974353940492) (lf 123710025195727) (lf 123710025195727)) (node (lf 3473723) (lf 6272613642368306118676) (lf 3473723) (lf 3473723))) (node (node (lf 116558232961156) (lf 14227947604) (lf 116558232961156) (lf 116558232961156)) (node (lf 9445602264933595545776) (lf 954863182198292534) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 66527500754985) (lf 1130500274902138922) (lf 66527500754985) (lf 66527500754985)) (node (lf 3375481) (lf 891813891356016662) (lf 3375481) (lf 3375481))) (node (node (lf 3422904355) (lf 864776898818342940) (lf 3422904355) (lf 3422904355)) (node (lf 1486246157188948034) (lf 116556688949306) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 2023651) (lf 8781316786604770230280) (lf 2023651) (lf 2023651)) (node (lf 9328558120) (lf 7010555471708161441828) (lf 9328558120) (lf 9328558120))) (node (node (lf 103915460059277) (lf 1035937872303685672) (lf 103915460059277) (lf 103915460059277)) (node (lf 14564352151) (lf 1008918473831350348) (lf 14564352151) (lf 14564352151)) (node (lf 17248821441) (lf 6124985642184786214924) (lf 17248821441) (lf 17248821441)) (node (lf 109960223506504) (lf 104465953226814) (lf 109960223506504) (lf 109960223506504))))) (node (node (node (node (lf 1161964990027153412) (lf 1117015861950873696) (lf 972886377069330500) (lf 1161964990027153412)) (node (lf 16040452267) (lf 1117019159478976552) (lf 16040452267) (lf 16040452267)) (node (lf 66526426865737) (lf 8486511200076538052698) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293453) (lf 7969687071156861091852) (lf 3293453) (lf 3293453))) (node (node (lf 7526974222789667537028) (lf 105565330604086) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11585104751532957909034) (lf 116553870164020) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1859683) (lf 1130514567211335702) (lf 1859683) (lf 1859683)) (node (lf 3293511) (lf 7010510426915794632724) (lf 3293511) (lf 3293511))) (node (node (lf 15944730714125) (lf 918820090991149084) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630279) (lf 9150503894947532996662) (lf 1630279) (lf 1630279)) (node (lf 7315742797) (lf 138001998348358) (lf 7315742797) (lf 7315742797)) (node (lf 3506559) (lf 7453232287984164061210) (lf 3506559) (lf 3506559))) (node (node (lf 1324114369164148775) (lf 8486511165991677591580) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 120960038027404) (lf 9150503900445091135552) (lf 120960038027404) (lf 120960038027404)) (node (lf 16712130791) (lf 8781388844198808289288) (lf 16712130791) (lf 16712130791)) (node (lf 9328607284) (lf 8560081975002093977638) (lf 9328607284) (lf 9328607284)))) (node (node (node (lf 7158066364012550996100) (lf 109961632350236) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105564995960976) (lf 819749698637578284) (lf 105564995960976) (lf 105564995960976)) (node (lf 52232909840411) (lf 136347898544234) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162407) (lf 7969759128750899150860) (lf 3162407) (lf 3162407))) (node (node (lf 11879456909) (lf 16643981370) (lf 11879456909) (lf 11879456909)) (node (lf 105565935550638) (lf 918844280247222324) (lf 105565935550638) (lf 105565935550638)) (node (lf 1892455) (lf 1130522264061280282) (lf 1892455) (lf 1892455)) (node (lf 3359067) (lf 891813891221798932) (lf 3359067) (lf 3359067))) (node (node (lf 8117414155484147122316) (lf 1116978477548339228) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7047028807) (lf 1116992771602710582) (lf 7047028807) (lf 7047028807)) (node (lf 16040706222) (lf 1130534361642156102) (lf 16040706222) (lf 16040706222)) (node (lf 13691314252) (lf 828755800662294560) (lf 13691314252) (lf 13691314252))) (node (node (lf 57727112224777) (lf 94566456066088) (lf 57727112224777) (lf 57727112224777)) (node (lf 1728595) (lf 1116998269160849472) (lf 1728595) (lf 1728595)) (node (lf 1153058410315055288) (lf 7969786148149640167432) (lf 1153058410315055288) (lf 1153058410315055288)) (node (lf 1008906381149601846) (lf 8781695105466144456742) (lf 1008906381149601846) (lf 1008906381149601846)))) (node (node (node (lf 11074183301) (lf 14227767336) (lf 11074183301) (lf 11074183301)) (node (lf 34638307581975) (lf 8043699245025388494892) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832853149) (lf 137997836648456) (lf 14832853149) (lf 14832853149)) (node (lf 3424565) (lf 7969669061156398088212) (lf 3424565) (lf 3424565))) (node (node (lf 7748434236364146507923) (lf 136352864600136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 141300197744825) (lf 119853881704500) (lf 141300197744825) (lf 141300197744825)) (node (lf 135805189808295) (lf 1130534359360454692) (lf 135805189808295) (lf 135805189808295)) (node (lf 3441003) (lf 7010456384819777716246) (lf 3441003) (lf 3441003))) (node (node (lf 106113677893777) (lf 1035913683047759900) (lf 106113677893777) (lf 106113677893777)) (node (lf 127557845983430) (lf 954875276826345530) (lf 127557845983430) (lf 127557845983430)) (node (lf 958515) (lf 5903624711100845686792) (lf 958515) (lf 958515)) (node (lf 85770967089180) (lf 6494001601647080685604) (lf 85770967089180) (lf 85770967089180))) (node (node (lf 26941055131661) (lf 1116992771199516712) (lf 26941055131661) (lf 26941055131661)) (node (lf 12544308436063486623764) (lf 1035937873914544200) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2105533) (lf 972852292208853000) (lf 2105533) (lf 2105533)) (node (lf 1035933476740448320) (lf 909828291610361904) (lf 1035933476740448320) (lf 1035933476740448320)))) (node (node (node (lf 1155211) (lf 11543593004) (lf 1155211) (lf 1155211)) (node (lf 135802505322647) (lf 1116987273641803820) (lf 135802505322647) (lf 135802505322647)) (node (lf 1843297) (lf 1130485979774369812) (lf 1843297) (lf 1843297)) (node (lf 3375425) (lf 720657308803399700) (lf 3375425) (lf 3375425))) (node (node (lf 152835740327954) (lf 126458467762266) (lf 152835740327954) (lf 152835740327954)) (node (lf 9445602263833815416992) (lf 1116992771199549494) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7047028777) (lf 1130512369530224682) (lf 7047028777) (lf 7047028777)) (node (lf 3473785) (lf 8191210135125922136086) (lf 3473785) (lf 3473785))) (node (node (lf 15235063971) (lf 8265060165114212745244) (lf 15235063971) (lf 15235063971)) (node (lf 927853687049044106) (lf 119855223881786) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056403) (lf 7305586267904576503816) (lf 2056403) (lf 2056403)) (node (lf 105562176487464) (lf 8560081973902582349860) (lf 105562176487464) (lf 105562176487464))) (node (node (lf 103915728511117) (lf 1008918473160097832) (lf 103915728511117) (lf 103915728511117)) (node (lf 16577667271) (lf 1035940072937799756) (lf 16577667271) (lf 16577667271)) (node (lf 3227907) (lf 7010429357724455305228) (lf 3227907) (lf 3227907)) (node (lf 1035940073541779532) (lf 1044939579503476798) (lf 1035940073541779532) (lf 1035940073541779532))))) (node (node (node (node (lf 1335429) (lf 126453166194790) (lf 8781695125257353756746) (lf 1335429)) (node (lf 8781505959783715651750) (lf 819749693805723692) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101272277) (lf 1035947769519194202) (lf 15101272277) (lf 15101272277)) (node (lf 3227925) (lf 720652910756888588) (lf 3227925) (lf 3227925))) (node (node (lf 1187979) (lf 119858981978166) (lf 1187979) (lf 1187979)) (node (lf 12953559213) (lf 7114014772) (lf 12953559213) (lf 12953559213)) (node (lf 1892579) (lf 1130491477735243802) (lf 1892579) (lf 1892579)) (node (lf 3244363) (lf 8560036929110215540756) (lf 3244363) (lf 3244363))) (node (node (lf 1279038238836817932) (lf 1116978477548240924) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 179227241013314) (lf 8486457137089800208438) (lf 179227241013314) (lf 179227241013314)) (node (lf 7315497005) (lf 138004682702958) (lf 7315497005) (lf 7315497005)) (node (lf 1105960) (lf 909828290133966874) (lf 1105960) (lf 1105960))) (node (node (lf 1035923583015338118) (lf 1035913683316555804) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129757137707148) (lf 954868681233039424) (lf 129757137707148) (lf 129757137707148)) (node (lf 16577781943) (lf 747672309497905160) (lf 16577781943) (lf 16577781943)) (node (lf 123154631229492) (lf 891813892429758502) (lf 123154631229492) (lf 123154631229492)))) (node (node (node (lf 2483101701) (lf 123155772080156) (lf 2483101701) (lf 2483101701)) (node (lf 3959857203) (lf 94565114003500) (lf 3959857203) (lf 3959857203)) (node (lf 12765696389844702937114) (lf 138004682154094) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3326247) (lf 7969786150348663422988) (lf 3326247) (lf 3326247))) (node (node (lf 1204243) (lf 116561118134336) (lf 1204243) (lf 1204243)) (node (lf 12819284142) (lf 954875276826345524) (lf 12819284142) (lf 12819284142)) (node (lf 65428391780423) (lf 1130494776672829472) (lf 65428391780423) (lf 65428391780423)) (node (lf 3490139) (lf 1044936278552674324) (lf 3490139) (lf 3490139))) (node (node (lf 516129) (lf 7379517370382741323804) (lf 516129) (lf 516129)) (node (lf 5973286981) (lf 981890277923356730) (lf 5973286981) (lf 5973286981)) (node (lf 909421) (lf 1130534363923857512) (lf 909421) (lf 909421)) (node (lf 14630838362) (lf 101165807730720) (lf 14630838362) (lf 14630838362))) (node (node (lf 1400875) (lf 112155286732840) (lf 1400875) (lf 1400875)) (node (lf 14698586323) (lf 918844282260521032) (lf 14698586323) (lf 14698586323)) (node (lf 1007723) (lf 855785093397463048) (lf 1007723) (lf 1007723)) (node (lf 100064887128118) (lf 8560081977201117233194) (lf 100064887128118) (lf 100064887128118)))) (node (node (node (lf 1630343) (lf 868392) (lf 1630343) (lf 1630343)) (node (lf 11437512784544503578646) (lf 9150503889449974857772) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832804045) (lf 1130525561388253192) (lf 14832804045) (lf 14832804045)) (node (lf 3359031) (lf 6493947549655459119124) (lf 3359031) (lf 3359031))) (node (node (lf 46732801187861) (lf 123158993305676) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115557171377) (lf 123152416636980) (lf 106115557171377) (lf 106115557171377)) (node (lf 9076843046387410583718) (lf 101166210834470) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3408241) (lf 6272631657866327261206) (lf 3408241) (lf 3408241))) (node (node (lf 123158188531868) (lf 7379562406379015110684) (lf 123158188531868) (lf 123158188531868)) (node (lf 1044953874296258696) (lf 112157300195386) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 974899) (lf 828743704423596040) (lf 974899) (lf 974899)) (node (lf 918820095219302428) (lf 8560036937906308562980) (lf 918820095219302428) (lf 918820095219302428))) (node (node (lf 26941055082509) (lf 119852807700520) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510599237781) (lf 9150539935839179931724) (lf 121510599237781) (lf 121510599237781)) (node (lf 1153058959399813308) (lf 8191246156226359771144) (lf 1153058959399813308) (lf 1153058959399813308)) (node (lf 918844284475113544) (lf 7453340386469849055280) (lf 918844284475113544) (lf 918844284475113544)))) (node (node (node (lf 1155085) (lf 475188) (lf 1155085) (lf 1155085)) (node (lf 9076626847213796245654) (lf 900819985864507444) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288929) (lf 1130496974890811412) (lf 6510288929) (lf 6510288929)) (node (lf 3506497) (lf 8191075026037589147668) (lf 3506497) (lf 3506497))) (node (node (lf 3959660571) (lf 126458870415456) (lf 3959660571) (lf 3959660571)) (node (lf 6644342851) (lf 8265006136212335362102) (lf 6644342851) (lf 6644342851)) (node (lf 136904835915977) (lf 138001058758704) (lf 136904835915977) (lf 136904835915977)) (node (lf 3219847) (lf 6272613645666841002010) (lf 3219847) (lf 3219847))) (node (node (lf 12013887651) (lf 918820094346887196) (lf 12013887651) (lf 12013887651)) (node (lf 1679437) (lf 123153758814266) (lf 1679437) (lf 1679437)) (node (lf 1728691) (lf 7305604282303086018568) (lf 1728691) (lf 1728691)) (node (lf 9329000488) (lf 1044936279626416164) (lf 9329000488) (lf 9329000488))) (node (node (lf 6936768500368374268044) (lf 1008922871206674472) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14161600663) (lf 8486484175180238897236) (lf 14161600663) (lf 14161600663)) (node (lf 3482023) (lf 7969660049559096819724) (lf 3482023) (lf 3482023)) (node (lf 1008922873824018516) (lf 118759604551748) (lf 1008922873824018516) (lf 1008922873824018516))))) (node (node (node (node (lf 1335431) (lf 136348770959466) (lf 1335431) (lf 1335431)) (node (lf 4362477613) (lf 94565113954348) (lf 4362477613) (lf 4362477613)) (node (lf 16711950553) (lf 1035951066711900256) (lf 16711950553) (lf 16711950553)) (node (lf 3277079) (lf 828752500785184780) (lf 3277079) (lf 3277079))) (node (node (lf 1433739) (lf 12885426234) (lf 1433739) (lf 1433739)) (node (lf 35738356244535) (lf 918839882200645684) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504007331) (lf 1130496975293464602) (lf 15504007331) (lf 15504007331)) (node (lf 3244369) (lf 7969759133148945661972) (lf 3244369) (lf 3244369))) (node (node (lf 86322065875085) (lf 774704904928591900) (lf 86322065875085) (lf 86322065875085)) (node (lf 15503777987) (lf 981884781439172662) (lf 15503777987) (lf 15503777987)) (node (lf 1957999) (lf 1130522266477199422) (lf 1957999) (lf 1957999)) (node (lf 1105972) (lf 8191210137324945391642) (lf 1105972) (lf 1105972))) (node (node (lf 26940786663461) (lf 94561490010152) (lf 26940786663461) (lf 26940786663461)) (node (lf 14966972615) (lf 981890278997311552) (lf 14966972615) (lf 14966972615)) (node (lf 1693419988264583272) (lf 8191102041038283653128) (lf 1693419988264583272) (lf 1693419988264583272)) (node (lf 136348502523956) (lf 1044936279760633894) (lf 136348502523956) (lf 136348502523956)))) (node (node (node (lf 4630618117) (lf 10470015004) (lf 4630618117) (lf 4630618117)) (node (lf 100067571941522) (lf 9150449846254446313516) (lf 100067571941522) (lf 100067571941522)) (node (lf 9224371956933029675210) (lf 1130488177992351752) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195179) (lf 891813890684928012) (lf 3195179) (lf 3195179))) (node (node (lf 10403094675) (lf 12885770304) (lf 10403094675) (lf 10403094675)) (node (lf 175926223028256) (lf 1117004865827602484) (lf 175926223028256) (lf 175926223028256)) (node (lf 128108608643271) (lf 1130514567882424352) (lf 128108608643271) (lf 128108608643271)) (node (lf 3490145) (lf 891794094777991188) (lf 3490145) (lf 3490145))) (node (node (lf 778267) (lf 8486322014807327686684) (lf 778267) (lf 778267)) (node (lf 7047159881) (lf 1116998268757737530) (lf 7047159881) (lf 7047159881)) (node (lf 909361) (lf 6051162634893771505672) (lf 909361) (lf 909361)) (node (lf 1106026) (lf 7453340377673756033056) (lf 1106026) (lf 1106026))) (node (node (lf 1342130966965354539) (lf 126450682724392) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 1728707) (lf 954873079279550536) (lf 1728707) (lf 1728707)) (node (lf 958573) (lf 972878683709308936) (lf 958573) (lf 958573)) (node (lf 126452897726522) (lf 1071957877793341482) (lf 126452897726522) (lf 126452897726522)))) (node (node (node (lf 1188989886728839172) (lf 11543199788) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 101717107957911) (lf 954857687458938924) (lf 101717107957911) (lf 101717107957911)) (node (lf 69825498701915) (lf 1130485979237498892) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522871) (lf 7305604288900155785236) (lf 3522871) (lf 3522871))) (node (node (lf 117108525670533) (lf 13691240524) (lf 117108525670533) (lf 117108525670533)) (node (lf 141300197695665) (lf 136347495776308) (lf 141300197695665) (lf 141300197695665)) (node (lf 8121032807) (lf 1130525563401519142) (lf 8121032807) (lf 8121032807)) (node (lf 3359091) (lf 7453232285785140805654) (lf 3359091) (lf 3359091))) (node (node (lf 2617548835) (lf 8265006121918684200988) (lf 2617548835) (lf 2617548835)) (node (lf 58829979607107) (lf 1008922871206674490) (lf 58829979607107) (lf 58829979607107)) (node (lf 811059) (lf 7453151213295266594824) (lf 811059) (lf 811059)) (node (lf 85771235967004) (lf 7010528450110397169700) (lf 85771235967004) (lf 85771235967004))) (node (node (lf 103915728511147) (lf 954868679756480552) (lf 103915728511147) (lf 103915728511147)) (node (lf 120960574963860) (lf 981896876067078220) (lf 120960574963860) (lf 120960574963860)) (node (lf 14093884496544902398014) (lf 5534689831825006821388) (lf 14093884496544902398014) (lf 14093884496544902398014)) (node (lf 1035937874518523976) (lf 8781560002974881234992) (lf 1035937874518523976) (lf 1035937874518523976)))) (node (node (node (lf 1207006484530044932) (lf 14227767348) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 12886417590) (lf 1008906378532012084) (lf 12886417590) (lf 12886417590)) (node (lf 123709890961569) (lf 1130514567077117972) (lf 123709890961569) (lf 123709890961569)) (node (lf 3195205) (lf 6272631656766815633428) (lf 3195205) (lf 3195205))) (node (node (lf 85772310036618) (lf 15435907174) (lf 85772310036618) (lf 85772310036618)) (node (lf 15235342531) (lf 7527172402059630149686) (lf 15235342531) (lf 15235342531)) (node (lf 61030211084331) (lf 909823890007081008) (lf 61030211084331) (lf 61030211084331)) (node (lf 3441021) (lf 7305631313796454940698) (lf 3441021) (lf 3441021))) (node (node (lf 88253503491431971867082756) (lf 954848890023739420) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 42336231399437) (lf 136347898544186) (lf 42336231399437) (lf 42336231399437)) (node (lf 958517) (lf 7453205256490795139080) (lf 958517) (lf 958517)) (node (lf 94567328546860) (lf 828755801064947750) (lf 94567328546860) (lf 94567328546860))) (node (node (lf 8707709974640019669132) (lf 116556688949288) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 999917878626533526) (lf 8486511196778003169364) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3211529) (lf 7453160222693544607756) (lf 3211529) (lf 3211529)) (node (lf 1117009264881107028) (lf 999907981276201030) (lf 1117009264881107028) (lf 1117009264881107028)))))) (node (node (node (node (node (lf 548869) (lf 1117012563684425818) (lf 1071975470918910040) (lf 548869)) (node (lf 16040468655) (lf 123152416636968) (lf 16040468655) (lf 16040468655)) (node (lf 1777753) (lf 1035944470984310868) (lf 1777753) (lf 1777753)) (node (lf 3178765) (lf 693631312992616460) (lf 3178765) (lf 3178765))) (node (node (lf 112711552835717) (lf 16643981364) (lf 112711552835717) (lf 112711552835717)) (node (lf 16644571321) (lf 105557411708980) (lf 16644571321) (lf 16644571321)) (node (lf 1153045214564941984) (lf 1130500273559961622) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3211591) (lf 8191093040436098662420) (lf 3211591) (lf 3211591))) (node (node (lf 1286173) (lf 16644030584) (lf 1286173) (lf 1286173)) (node (lf 97926090784102505085681668) (lf 8043699250522946633782) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 109412288176133265261412394) (lf 104465953628222) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3383707) (lf 7453223280784909303834) (lf 3383707) (lf 3383707))) (node (node (lf 56628540153895) (lf 981870487788011548) (lf 56628540153895) (lf 56628540153895)) (node (lf 121509793849485) (lf 7822338327135587500096) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523800679) (lf 7010501413119470108680) (lf 8523800679) (lf 8523800679)) (node (lf 1035922481624170540) (lf 7305703377987562766374) (lf 1035922481624170540) (lf 1035922481624170540)))) (node (node (node (lf 1335443) (lf 100066027552796) (lf 1335443) (lf 1335443)) (node (lf 864788446912544912) (lf 7379517379178834346028) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 136904298930377) (lf 1117019159479009382) (lf 136904298930377) (lf 136904298930377)) (node (lf 3522845) (lf 7305658327697637818380) (lf 3522845) (lf 3522845))) (node (node (lf 927837190414745734) (lf 15033172026) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 4228341815) (lf 105560230330420) (lf 4228341815) (lf 4228341815)) (node (lf 15571108004) (lf 137999044608026) (lf 15571108004) (lf 15571108004)) (node (lf 3490133) (lf 8781442893991406600212) (lf 3490133) (lf 3490133))) (node (node (lf 8117288054694580748428) (lf 954848888547082268) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 48933166964805) (lf 1008906380545622070) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040902862) (lf 138004682096708) (lf 16040902862) (lf 16040902862)) (node (lf 1138746) (lf 7453223284083444187168) (lf 1138746) (lf 1138746))) (node (node (lf 57727112241161) (lf 1008900880973791272) (lf 57727112241161) (lf 57727112241161)) (node (lf 794701) (lf 1035933474525855808) (lf 794701) (lf 794701)) (node (lf 136904835801273) (lf 7305676339897124077576) (lf 136904835801273) (lf 136904835801273)) (node (lf 900819990092513334) (lf 7969885243834116915238) (lf 900819990092513334) (lf 900819990092513334)))) (node (node (node (lf 11074084997) (lf 12885426216) (lf 11074084997) (lf 11074084997)) (node (lf 11363716796102272647188) (lf 900814490588217388) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101305051) (lf 1130500272620437512) (lf 15101305051) (lf 15101305051)) (node (lf 3244337) (lf 8781695091172493295628) (lf 3244337) (lf 3244337))) (node (node (lf 14161207443) (lf 123158724870216) (lf 14161207443) (lf 14161207443)) (node (lf 106115691421857) (lf 116555346772020) (lf 106115691421857) (lf 106115691421857)) (node (lf 131407143526567) (lf 1130500274499485732) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457383) (lf 8781695095570539806740) (lf 3457383) (lf 3457383))) (node (node (lf 4362346525) (lf 954848888547131420) (lf 4362346525) (lf 4362346525)) (node (lf 119310502125705) (lf 1008916274136809530) (lf 119310502125705) (lf 119310502125705)) (node (lf 1657385143260479536) (lf 7305541231908302716936) (lf 1657385143260479536) (lf 1657385143260479536)) (node (lf 1138814) (lf 8560199065293870940192) (lf 1138814) (lf 1138814))) (node (node (lf 95668988559498) (lf 1008906378532012072) (lf 95668988559498) (lf 95668988559498)) (node (lf 48933972369429) (lf 9150593976835685220424) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056381) (lf 7453340364479616499720) (lf 2056381) (lf 2056381)) (node (lf 900825487650652224) (lf 855785096081817648) (lf 900825487650652224) (lf 900825487650652224)))) (node (node (node (lf 900799099506311300) (lf 119858310889516) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 105015642841239) (lf 1008900882987483180) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101321423) (lf 1130500272888872972) (lf 15101321423) (lf 15101321423)) (node (lf 3506491) (lf 6493974571253223391252) (lf 3506491) (lf 3506491))) (node (node (lf 954848892909928580) (lf 136353669906516) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9445602264933595545760) (lf 981884780365168694) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 57731273269289) (lf 138001058709546) (lf 57731273269289) (lf 57731273269289)) (node (lf 3408249) (lf 909828289865531414) (lf 3408249) (lf 3408249))) (node (node (lf 11208532131) (lf 7527172387765978988572) (lf 11208532131) (lf 11208532131)) (node (lf 120410416455883) (lf 1008926169741606970) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023635) (lf 828744803935240200) (lf 2023635) (lf 2023635)) (node (lf 100064618266664) (lf 7305703376888051138596) (lf 100064618266664) (lf 100064618266664))) (node (node (lf 130303739125901) (lf 109958276907048) (lf 130303739125901) (lf 130303739125901)) (node (lf 14967054535) (lf 9150593979034708475980) (lf 14967054535) (lf 14967054535)) (node (lf 3162371) (lf 6272559594774731063308) (lf 3162371) (lf 3162371)) (node (lf 954875280517398604) (lf 891817192172601406) (lf 954875280517398604) (lf 954875280517398604))))) (node (node (node (node (lf 1106053) (lf 123154363039840) (lf 1044943972181000260) (lf 1106053)) (node (lf 12819226791) (lf 136347495776296) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769417) (lf 1008926170412744794) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326221) (lf 6272613637970259607564) (lf 3326221) (lf 3326221))) (node (node (lf 7527046280383705464964) (lf 109963377180726) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11585104751532957909018) (lf 119852807700532) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7181492323) (lf 1130522263792844822) (lf 7181492323) (lf 7181492323)) (node (lf 3342663) (lf 747678906567671828) (lf 3342663) (lf 3342663))) (node (node (lf 18143888187405) (lf 954848888546983964) (lf 18143888187405) (lf 18143888187405)) (node (lf 179225227747394) (lf 918834387998048310) (lf 179225227747394) (lf 179225227747394)) (node (lf 7315742765) (lf 138002266783818) (lf 7315742765) (lf 7315742765)) (node (lf 3539327) (lf 828755800259641370) (lf 3539327) (lf 3539327))) (node (node (lf 1324114369164140578) (lf 1008892085552283676) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 129756131049612) (lf 8043735284817523802176) (lf 129756131049612) (lf 129756131049612)) (node (lf 2040055) (lf 6272640657369000624136) (lf 2040055) (lf 2040055)) (node (lf 105562176487476) (lf 8781442903887011250214) (lf 105562176487476) (lf 105562176487476)))) (node (node (node (lf 1089541) (lf 112160655638556) (lf 1089541) (lf 1089541)) (node (lf 105564995944592) (lf 864785690750566444) (lf 105564995944592) (lf 105564995944592)) (node (lf 50033349713947) (lf 137999045009434) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211559) (lf 8560054939110678544396) (lf 3211559) (lf 3211559))) (node (node (lf 10805715081) (lf 1032250) (lf 10805715081) (lf 10805715081)) (node (lf 12886466742) (lf 1008916274136809524) (lf 12886466742) (lf 12886466742)) (node (lf 61029942616135) (lf 1130525562596212762) (lf 61029942616135) (lf 61029942616135)) (node (lf 3391835) (lf 909828289731313684) (lf 3391835) (lf 3391835))) (node (node (lf 8117414157133615890572) (lf 85770363109404) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4899528713) (lf 900825483422728250) (lf 4899528713) (lf 4899528713)) (node (lf 131407076245678) (lf 1130522267282505802) (lf 131407076245678) (lf 131407076245678)) (node (lf 13691347020) (lf 7453250305681208459296) (lf 13691347020) (lf 13691347020))) (node (node (lf 57727649128457) (lf 100059182432296) (lf 57727649128457) (lf 57727649128457)) (node (lf 6107603027) (lf 7822338331533634011208) (lf 6107603027) (lf 6107603027)) (node (lf 1121531562716496056) (lf 8191147077034557440008) (lf 1121531562716496056) (lf 1121531562716496056)) (node (lf 1008906381418037302) (lf 828759099868315690) (lf 1008906381418037302) (lf 1008906381418037302)))) (node (node (node (lf 1122439) (lf 14630469672) (lf 1122439) (lf 1122439)) (node (lf 65425170161687) (lf 8265060173910305767468) (lf 65425170161687) (lf 65425170161687)) (node (lf 15101305045) (lf 1130512367248523272) (lf 15101305045) (lf 15101305045)) (node (lf 3473717) (lf 5903651739295679725588) (lf 3473717) (lf 3473717))) (node (node (lf 1220629) (lf 13422805064) (lf 1220629) (lf 1220629)) (node (lf 106115691323553) (lf 1117012562409111604) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870068535266394310) (lf 1130496976098770982) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3457387) (lf 7453178242589612261398) (lf 3457387) (lf 3457387))) (node (node (lf 123708011454621) (lf 85769020981276) (lf 123708011454621) (lf 123708011454621)) (node (lf 118760746303624) (lf 981896874993221690) (lf 118760746303624) (lf 118760746303624)) (node (lf 1007735) (lf 6051198663690790535176) (lf 1007735) (lf 1007735)) (node (lf 85771235524636) (lf 828753601907441700) (lf 85771235524636) (lf 85771235524636))) (node (node (lf 24741897609229) (lf 100064014286888) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544308434414017740820) (lf 109959619362888) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1941725) (lf 999873890375729160) (lf 1941725) (lf 1941725)) (node (lf 1116998269764829248) (lf 972878686393663536) (lf 1116998269764829248) (lf 1116998269764829248)))) (node (node (node (lf 1269899) (lf 136350985551916) (lf 1269899) (lf 1269899)) (node (lf 7010591510958326464662) (lf 94566456573996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510338137) (lf 1130488178797658132) (lf 6510338137) (lf 6510338137)) (node (lf 3408193) (lf 7305631310497920057364) (lf 3408193) (lf 3408193))) (node (node (lf 12282159251) (lf 14630600794) (lf 12282159251) (lf 12282159251)) (node (lf 1597507) (lf 100064014319670) (lf 1597507) (lf 1597507)) (node (lf 66527500509225) (lf 1130514568553513002) (lf 66527500509225) (lf 66527500509225)) (node (lf 3506553) (lf 891795194289618966) (lf 3506553) (lf 3506553))) (node (node (lf 11476983971) (lf 8486421093999130017820) (lf 11476983971) (lf 11476983971)) (node (lf 981897982156300426) (lf 1035951066443415610) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2056371) (lf 7453160220494521352200) (lf 2056371) (lf 2056371)) (node (lf 105562444922920) (lf 8781442902787499622436) (lf 105562444922920) (lf 105562444922920))) (node (node (lf 130304007577741) (lf 112157300195368) (lf 130304007577741) (lf 130304007577741)) (node (lf 14564253847) (lf 1117004865827848268) (lf 14564253847) (lf 14564253847)) (node (lf 3252619) (lf 666609715228344332) (lf 3252619) (lf 3252619)) (node (lf 1035940073810214988) (lf 1071961177267748926) (lf 1035940073810214988) (lf 1035940073810214988))))) (node (node (node (node (lf 1597573) (lf 1117019160754192486) (lf 8781695132953935151192) (lf 1597573)) (node (lf 1450033) (lf 900814488306352172) (lf 1450033) (lf 1450033)) (node (lf 14564368585) (lf 1117012562409242714) (lf 14564368585) (lf 14564368585)) (node (lf 3326229) (lf 7305631306099873546252) (lf 3326229) (lf 3326229))) (node (node (lf 1187975) (lf 123157516910646) (lf 1187975) (lf 1187975)) (node (lf 12953559197) (lf 136347495383092) (lf 12953559197) (lf 12953559197)) (node (lf 1859779) (lf 1130493676758532122) (lf 1859779) (lf 1859779)) (node (lf 3293515) (lf 6494019607249497178132) (lf 3293515) (lf 3293515))) (node (node (lf 1279039888305586188) (lf 6715389547731715719196) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 13490512067) (lf 954863183674900534) (lf 13490512067) (lf 13490512067)) (node (lf 1941709) (lf 138001460527166) (lf 1941709) (lf 1941709)) (node (lf 1138728) (lf 972878684917268506) (lf 1138728) (lf 1138728))) (node (node (lf 1035927981061849222) (lf 1035913684658733084) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893198023) (lf 9150539929242110165056) (lf 13893198023) (lf 13893198023)) (node (lf 2023607) (lf 7305658325498614562824) (lf 2023607) (lf 2023607)) (node (lf 126452897726516) (lf 909828290939273254) (lf 126452897726516) (lf 126452897726516)))) (node (node (node (lf 4630585349) (lf 126454307012636) (lf 4630585349) (lf 4630585349)) (node (lf 3959873587) (lf 1116987273641410604) (lf 3959873587) (lf 3959873587)) (node (lf 12765696388194831515674) (lf 1130480481410842632) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3408169) (lf 8560081960708442816524) (lf 3408169) (lf 3408169))) (node (node (lf 1543675923) (lf 119859653066816) (lf 1543675923) (lf 1543675923)) (node (lf 1581121) (lf 981896874993221684) (lf 1581121) (lf 1581121)) (node (lf 61029808136231) (lf 1130496975696117792) (lf 61029808136231) (lf 61029808136231)) (node (lf 3318163) (lf 1071957876316946452) (lf 3318163) (lf 3318163))) (node (node (lf 778273) (lf 7527091322972686172188) (lf 778273) (lf 778273)) (node (lf 7047028805) (lf 1008911876090232890) (lf 7047028805) (lf 7047028805)) (node (lf 7449976881) (lf 5460866824533992112136) (lf 7449976881) (lf 7449976881)) (node (lf 14630871130) (lf 891813892027105312) (lf 14630871130) (lf 14630871130))) (node (node (lf 58827831877675) (lf 116553870114856) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295916739) (lf 9150503904843137646664) (lf 14295916739) (lf 14295916739)) (node (lf 1007707) (lf 101164197117960) (lf 1007707) (lf 1007707)) (node (lf 1116992772475125814) (lf 855785095679164458) (lf 1116992772475125814) (lf 1116992772475125814)))) (node (node (node (lf 1122313) (lf 16643981352) (lf 1122313) (lf 1122313)) (node (lf 11437512780695877238806) (lf 918828890439909420) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832803997) (lf 1130531058946473992) (lf 14832803997) (lf 14832803997)) (node (lf 3408183) (lf 828747003763834900) (lf 3408183) (lf 3408183))) (node (node (lf 10182836931262867980292) (lf 126457528238156) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 106115557171361) (lf 1117015860944044084) (lf 106115557171361) (lf 106115557171361)) (node (lf 9076870068535266164902) (lf 138001058676774) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3441009) (lf 6493992586751244533782) (lf 3441009) (lf 3441009))) (node (node (lf 1008911880453062800) (lf 7527136358968959959068) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 127557845983368) (lf 1117004865827602490) (lf 127557845983368) (lf 127557845983368)) (node (lf 1007699) (lf 7010429355525432049672) (lf 1007699) (lf 1007699)) (node (lf 954848892238331932) (lf 8781397866791225835556) (lf 954848892238331932) (lf 954848892238331932))) (node (node (lf 59926403915789) (lf 123151745237032) (lf 59926403915789) (lf 59926403915789)) (node (lf 120960776315090) (lf 954875279644983372) (lf 120960776315090) (lf 120960776315090)) (node (lf 69826438225983) (lf 8560181037701221892104) (lf 69826438225983) (lf 69826438225983)) (node (lf 954873081494143048) (lf 8191210149419573297200) (lf 954873081494143048) (lf 954873081494143048)))) (node (node (node (lf 42334217805837) (lf 12885426228) (lf 42334217805837) (lf 42334217805837)) (node (lf 9076653869361651826838) (lf 918834384642424884) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1585320401457315872) (lf 792714906532446228) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3522881) (lf 8560009907512451268628) (lf 3522881) (lf 3522881))) (node (node (lf 50031738724379) (lf 15033253984) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033746499) (lf 864791191127326774) (lf 5033746499) (lf 5033746499)) (node (lf 16712016073) (lf 1130507971886301232) (lf 16712016073) (lf 16712016073)) (node (lf 3375485) (lf 828750302701420570) (lf 3375485) (lf 3375485))) (node (node (lf 15235113123) (lf 8043735265026314502172) (lf 15235113123) (lf 15235113123)) (node (lf 5167996997) (lf 126450951569466) (lf 5167996997) (lf 5167996997)) (node (lf 1126035161941164210) (lf 7453178234893030866952) (lf 1126035161941164210) (lf 1126035161941164210)) (node (lf 136348770959400) (lf 7453340379872779288612) (lf 136348770959400) (lf 136348770959400))) (node (node (lf 8707709976289488486564) (lf 1035944469373550632) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16577716423) (lf 981901274113589332) (lf 16577716423) (lf 16577716423)) (node (lf 3547567) (lf 8191020978444014092300) (lf 3547567) (lf 3547567)) (node (lf 1008922874092453972) (lf 127555697705028) (lf 1008922874092453972) (lf 1008922874092453972))))) (node (node (node (node (lf 1597575) (lf 136348771008632) (lf 1597575) (lf 1597575)) (node (lf 4362477609) (lf 1116987273641361452) (lf 4362477609) (lf 4362477609)) (node (lf 16711885001) (lf 9150621011627589025888) (lf 16711885001) (lf 16711885001)) (node (lf 3375389) (lf 7453223273088327909388) (lf 3375389) (lf 3375389))) (node (node (lf 1695883) (lf 13422362682) (lf 1695883) (lf 1695883)) (node (lf 4362592315) (lf 954868679756480564) (lf 4362592315) (lf 4362592315)) (node (lf 15638225061) (lf 1130500273828397082) (lf 15638225061) (lf 15638225061)) (node (lf 3342673) (lf 828759098391920660) (lf 3342673) (lf 3342673))) (node (node (lf 88521223348365) (lf 9150359765465805717532) (lf 88521223348365) (lf 88521223348365)) (node (lf 15503843527) (lf 9150566945342316298294) (lf 15503843527) (lf 15503843527)) (node (lf 7449960551) (lf 1130525565012131902) (lf 7449960551) (lf 7449960551)) (node (lf 1138740) (lf 909811792090791962) (lf 1138740) (lf 1138740))) (node (node (lf 22542605918217) (lf 819749693805658152) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040714439) (lf 9150566950839874437184) (lf 16040714439) (lf 16040714439)) (node (lf 1693419988264583256) (lf 8560036922513145774088) (lf 1693419988264583256) (lf 1693419988264583256)) (node (lf 136348770959412) (lf 1071957877524906022) (lf 136348770959412) (lf 136348770959412)))) (node (node (node (lf 2483200005) (lf 11543085096) (lf 2483200005) (lf 2483200005)) (node (lf 29140480991253) (lf 864785694911365164) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956933029675162) (lf 1130491476527284232) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244331) (lf 909828289194442764) (lf 3244331) (lf 3244331))) (node (node (lf 12013707411) (lf 136352327729216) (lf 12013707411) (lf 12013707411)) (node (lf 1441187619047604256) (lf 112158642372660) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 131407277777095) (lf 1130525562998865952) (lf 131407277777095) (lf 131407277777095)) (node (lf 3514795) (lf 909808493555908628) (lf 3514795) (lf 3514795))) (node (node (lf 516119) (lf 819740901202378780) (lf 516119) (lf 516119)) (node (lf 5973286921) (lf 105561572507706) (lf 5973286921) (lf 5973286921)) (node (lf 893033) (lf 6124949611188743929864) (lf 893033) (lf 893033)) (node (lf 1138794) (lf 891800691847757856) (lf 1138794) (lf 1138794))) (node (node (lf 1342130966965346338) (lf 8456142888) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 1728659) (lf 954873080621727816) (lf 1728659) (lf 1728659)) (node (lf 208915397509228) (lf 999900281473581064) (lf 208915397509228) (lf 208915397509228)) (node (lf 126453166161978) (lf 7453340383171314171946) (lf 126453166161978) (lf 126453166161978)))) (node (node (node (lf 1188989886728839172) (lf 105564659515436) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 105015777091751) (lf 981879283881033772) (lf 105015777091751) (lf 105015777091751)) (node (lf 8523620447) (lf 1130488178260787212) (lf 8523620447) (lf 8523620447)) (node (lf 3359035) (lf 7453178241490100633620) (lf 3359035) (lf 3359035))) (node (node (lf 85771907383428) (lf 119860995244116) (lf 85771907383428) (lf 85771907383428)) (node (lf 141300197695649) (lf 8456585268) (lf 141300197695649) (lf 141300197695649)) (node (lf 7047274569) (lf 1130531060959739942) (lf 7047274569) (lf 7047274569)) (node (lf 3391859) (lf 7453250300183650320406) (lf 3391859) (lf 3391859))) (node (node (lf 2885984291) (lf 8486367050803601473564) (lf 2885984291) (lf 2885984291)) (node (lf 1486237360156401730) (lf 1035944469373550650) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 679987) (lf 7969660047360073564168) (lf 679987) (lf 679987)) (node (lf 1116978478823964700) (lf 7969759141945038684196) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 97318390292621) (lf 1116998268757737512) (lf 97318390292621) (lf 97318390292621)) (node (lf 120960776315028) (lf 9150566957436944203852) (lf 120960776315028) (lf 120960776315028)) (node (lf 14093884496544365527102) (lf 5682263784414951669772) (lf 14093884496544365527102) (lf 14093884496544365527102)) (node (lf 1035937874786959432) (lf 8560262124484747264048) (lf 1035937874786959432) (lf 1035937874786959432)))) (node (node (node (lf 112710479126669) (lf 14630469684) (lf 112710479126669) (lf 112710479126669)) (node (lf 136352328261814) (lf 1035927976698888244) (lf 136352328261814) (lf 136352328261814)) (node (lf 141302345441441) (lf 1130534358286712852) (lf 141302345441441) (lf 141302345441441)) (node (lf 3227973) (lf 6493992585651732906004) (lf 3227973) (lf 3227973))) (node (node (lf 981870491076804746) (lf 136354877866086) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 14161633475) (lf 8265042165009354391606) (lf 14161633475) (lf 14161633475)) (node (lf 59930564976683) (lf 1130514568956166192) (lf 59930564976683) (lf 59930564976683)) (node (lf 3473789) (lf 7453205266386399789082) (lf 3473789) (lf 3473789))) (node (node (lf 10773096719422698307588) (lf 9150539909450900865052) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 59928551710733) (lf 7822320312737077985344) (lf 59928551710733) (lf 59928551710733)) (node (lf 2023543) (lf 6125057697579801018376) (lf 2023543) (lf 2023543)) (node (lf 94567328596012) (lf 7305676356389798494246) (lf 94567328596012) (lf 94567328596012))) (node (node (lf 8707709976289488437388) (lf 1008926169741606952) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1108007568621060246) (lf 1008922871877861460) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3227913) (lf 6051225687487578062860) (lf 3227913) (lf 3227913)) (node (lf 1117009265149542484) (lf 1044943977549987910) (lf 1117009265149542484) (lf 1117009265149542484)))))) (node (node (node (node (node (lf 548883) (lf 1035951068926492768) (lf 1071984267011932264) (lf 548883)) (node (lf 11745452199) (lf 1117015860944044072) (lf 11745452199) (lf 11745452199)) (node (lf 53332287332425) (lf 116556689129556) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195149) (lf 7305604284502109274124) (lf 3195149) (lf 3195149))) (node (node (lf 112711552966797) (lf 1032244) (lf 112711552966797) (lf 112711552966797)) (node (lf 34638576050203) (lf 109955995090996) (lf 34638576050203) (lf 34638576050203)) (node (lf 1153045214564909216) (lf 101165137092630) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3227975) (lf 6494001592850987663380) (lf 3227975) (lf 3227975))) (node (node (lf 18143888236565) (lf 819740897712603164) (lf 18143888236565) (lf 18143888236565)) (node (lf 11953832472922519257092) (lf 8265060179407863906358) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1941613) (lf 104465953677374) (lf 1941613) (lf 1941613)) (node (lf 3408255) (lf 828753601236353050) (lf 3408255) (lf 3408255))) (node (node (lf 1324087979945549858) (lf 9150566931048665137180) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 130305886871693) (lf 8265060184905422045248) (lf 130305886871693) (lf 130305886871693)) (node (lf 8523800631) (lf 7305649318299359805448) (lf 8523800631) (lf 8523800631)) (node (lf 1116987274916986924) (lf 7453277330577507614758) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 1597587) (lf 10469457948) (lf 1597587) (lf 1597587)) (node (lf 105564995961004) (lf 7527091331768779194412) (lf 105564995961004) (lf 105564995961004)) (node (lf 1117015867454554312) (lf 126452293779558) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3195173) (lf 828755799320117260) (lf 3195173) (lf 3195173))) (node (node (lf 9731940489) (lf 15435874362) (lf 9731940489) (lf 9731940489)) (node (lf 69823216705591) (lf 1116998268757737524) (lf 69823216705591) (lf 69823216705591)) (node (lf 15839543460) (lf 1130512368456482842) (lf 15839543460) (lf 15839543460)) (node (lf 3539285) (lf 855785094202769428) (lf 3539285) (lf 3539285))) (node (node (lf 8117414157133615939732) (lf 981870486713958428) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 40136939708425) (lf 1035927978309894198) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040902830) (lf 1130514570432561222) (lf 16040902830) (lf 16040902830)) (node (lf 13422878792) (lf 828753601639006240) (lf 13422878792) (lf 13422878792))) (node (node (lf 26940786647049) (lf 1035922479140667432) (lf 26940786647049) (lf 26940786647049)) (node (lf 794697) (lf 1116998268758081600) (lf 794697) (lf 794697)) (node (lf 1153058410315186392) (lf 828759097586614280) (lf 1153058410315186392) (lf 1153058410315186392)) (node (lf 954863185889493046) (lf 8781541983078813581350) (lf 954863185889493046) (lf 954863185889493046)))) (node (node (node (lf 10000375941) (lf 13422362664) (lf 10000375941) (lf 10000375941)) (node (lf 1387172460461588500) (lf 900814491930394668) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14832853205) (lf 138001058430984) (lf 14832853205) (lf 14832853205)) (node (lf 3375413) (lf 5682272796012252938260) (lf 3375413) (lf 3375413))) (node (node (lf 12013756563) (lf 126457259802696) (lf 12013756563) (lf 12013756563)) (node (lf 106115691389105) (lf 1117009263874179124) (lf 106115691389105) (lf 106115691389105)) (node (lf 127008828350631) (lf 138001058660388) (lf 127008828350631) (lf 127008828350631)) (node (lf 3359083) (lf 6272586621870053474326) (lf 3359083) (lf 3359083))) (node (node (lf 6510092321) (lf 981870486714007580) (lf 6510092321) (lf 6510092321)) (node (lf 128106595147913) (lf 109958276907066) (lf 128106595147913) (lf 128106595147913)) (node (lf 974965) (lf 7453115184498247565320) (lf 974965) (lf 974965)) (node (lf 85771235426332) (lf 8781559994178788212768) (lf 85771235426332) (lf 85771235426332))) (node (node (lf 1417261) (lf 1035927976698888232) (lf 1417261) (lf 1417261)) (node (lf 48933972254741) (lf 1008916276150272072) (lf 48933972254741) (lf 48933972254741)) (node (lf 2105581) (lf 8781505937789120135176) (lf 2105581) (lf 2105581)) (node (lf 1008911878707740736) (lf 101166881472560) (lf 1008911878707740736) (lf 1008911878707740736)))) (node (node (node (lf 109960357789828) (lf 123156845821996) (lf 109960357789828) (lf 109960357789828)) (node (lf 100617327796375) (lf 1035922479409578028) (lf 100617327796375) (lf 100617327796375)) (node (lf 14967070927) (lf 1130507969470382092) (lf 14967070927) (lf 14967070927)) (node (lf 3522875) (lf 828750302298767380) (lf 3522875) (lf 3522875))) (node (node (lf 116558702747780) (lf 14228111444) (lf 116558702747780) (lf 116558702747780)) (node (lf 9445602264933595480224) (lf 1008906378532044854) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8121032777) (lf 1130507971483648042) (lf 8121032777) (lf 8121032777)) (node (lf 3424633) (lf 1044936278686892054) (lf 3424633) (lf 3424633))) (node (node (lf 11476967587) (lf 7822320292945868685340) (lf 11476967587) (lf 11476967587)) (node (lf 120410282221763) (lf 119853881704506) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023603) (lf 7010438362724686807048) (lf 2023603) (lf 2023603)) (node (lf 100064886702120) (lf 7453277329477995986980) (lf 100064886702120) (lf 100064886702120))) (node (node (lf 103915728511141) (lf 954875276826345512) (lf 103915728511141) (lf 103915728511141)) (node (lf 16577716441) (lf 1008918475173527628) (lf 16577716441) (lf 16577716441)) (node (lf 3187075) (lf 6493920523659648335884) (lf 3187075) (lf 3187075)) (node (lf 981896878281670732) (lf 909831590682116158) (lf 981896878281670732) (lf 981896878281670732))))) (node (node (node (node (lf 1138821) (lf 123154631475296) (lf 1071984262045827140) (lf 1138821)) (node (lf 16040452263) (lf 8456585256) (lf 16040452263) (lf 16040452263)) (node (lf 1549291054346960968) (lf 9150593986731289870426) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3178773) (lf 828750301761896460) (lf 3178773) (lf 3178773))) (node (node (lf 7527046286980976582794) (lf 112162400469046) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11585104751532957843482) (lf 123151745237044) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6913024067) (lf 1130525562327777302) (lf 6913024067) (lf 6913024067)) (node (lf 3162443) (lf 7305658332095684329492) (lf 3162443) (lf 3162443))) (node (node (lf 1279039888305635348) (lf 1008892084880736284) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1468229558448218178) (lf 8043735279319965663286) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 893005) (lf 138003608961118) (lf 893005) (lf 893005)) (node (lf 10470088732) (lf 7453250302382673575962) (lf 10470088732) (lf 10470088732))) (node (node (lf 100617059360931) (lf 9150593952646429409308) (lf 100617059360931) (lf 100617059360931)) (node (lf 1062970472097464460) (lf 8265096213702441074752) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16712130743) (lf 6494001586253917896712) (lf 16712130743) (lf 16712130743)) (node (lf 112159514787892) (lf 855785095410728998) (lf 112159514787892) (lf 112159514787892)))) (node (node (node (lf 872488965) (lf 116558702215196) (lf 872488965) (lf 872488965)) (node (lf 1466419) (lf 918828887084318764) (lf 1466419) (lf 1466419)) (node (lf 12765696389844703002698) (lf 137999850315814) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3227943) (lf 828759097855049740) (lf 3227943) (lf 3227943))) (node (node (lf 11879456905) (lf 109964048269376) (lf 11879456905) (lf 11879456905)) (node (lf 12886466734) (lf 1035937872303685684) (lf 12886466734) (lf 12886466734)) (node (lf 61029942616103) (lf 1130531060154433562) (lf 61029942616103) (lf 61029942616103)) (node (lf 3440987) (lf 972878684514615316) (lf 3440987) (lf 3440987))) (node (node (lf 270363) (lf 819740897981153308) (lf 270363) (lf 270363)) (node (lf 48933166964745) (lf 918839882200645690) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407076245678) (lf 1130534362850115672) (lf 131407076245678) (lf 131407076245678)) (node (lf 14228185172) (lf 7453277327278972731424) (lf 14228185172) (lf 14228185172))) (node (node (lf 10920940892388331929636) (lf 3892740136) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 5704933443) (lf 8043699260418551283784) (lf 5704933443) (lf 5704933443)) (node (lf 2056315) (lf 8560081958509419560968) (lf 2056315) (lf 2056315)) (node (lf 1035927978913873974) (lf 7453277332776530870314) (lf 1035927978913873974) (lf 1035927978913873974)))) (node (node (node (lf 1237127) (lf 15033172008) (lf 1237127) (lf 1237127)) (node (lf 11437260579116744491030) (lf 8486421102795223040044) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15101305037) (lf 1130514566271811592) (lf 15101305037) (lf 15101305037)) (node (lf 3506485) (lf 6125012668180596998164) (lf 3506485) (lf 3506485))) (node (node (lf 46731190509587) (lf 116561923440716) (lf 46731190509587) (lf 46731190509587)) (node (lf 141300197744817) (lf 119855223881780) (lf 141300197744817) (lf 141300197744817)) (node (lf 9076870068535266394278) (lf 1130500274633703462) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3285391) (lf 8191048005539336503318) (lf 3285391) (lf 3285391))) (node (node (lf 105563922071696) (lf 1116978477548388380) (lf 105563922071696) (lf 105563922071696)) (node (lf 127556839325832) (lf 1008918473160097850) (lf 127556839325832) (lf 127556839325832)) (node (lf 974947) (lf 6124985639985762959368) (lf 974947) (lf 974947)) (node (lf 819740903416971292) (lf 7010510435711887654948) (lf 819740903416971292) (lf 819740903416971292))) (node (node (lf 59926403964965) (lf 112155286781992) (lf 59926403964965) (lf 59926403964965)) (node (lf 12544308436063486509076) (lf 1117002667207360584) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1941693) (lf 1044909887320522760) (lf 1941693) (lf 1941693)) (node (lf 1116998270033264704) (lf 1044936280431722544) (lf 1116998270033264704) (lf 1116998270033264704)))) (node (node (node (lf 1400971) (lf 11543756844) (lf 1400971) (lf 1400971)) (node (lf 9076653869361651925158) (lf 1116987274044571692) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690018337) (lf 1130491477332590612) (lf 53332690018337) (lf 53332690018337)) (node (lf 3440961) (lf 7453205263087864905748) (lf 3440961) (lf 3440961))) (node (node (lf 100065692762246) (lf 136354072559706) (lf 100065692762246) (lf 100065692762246)) (node (lf 4765294659) (lf 7379562420672666271798) (lf 4765294659) (lf 4765294659)) (node (lf 16712016103) (lf 1130525563669954602) (lf 16712016103) (lf 16712016103)) (node (lf 3539321) (lf 7969903249436533407766) (lf 3539321) (lf 3539321))) (node (node (lf 12013854883) (lf 918820093004709916) (lf 12013854883) (lf 12013854883)) (node (lf 981896882577490058) (lf 123152416636986) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1859795) (lf 5903651732698609958920) (lf 1859795) (lf 1859795)) (node (lf 123154362794024) (lf 909828290805055524) (lf 123154362794024) (lf 123154362794024))) (node (node (lf 103915460010125) (lf 1117004865827602472) (lf 103915460010125) (lf 103915460010125)) (node (lf 16577667223) (lf 112158642618444) (lf 16577667223) (lf 16577667223)) (node (lf 3318163) (lf 7305577262904345001996) (lf 3318163) (lf 3318163)) (node (lf 112159515033676) (lf 108863999754308) (lf 112159515033676) (lf 112159515033676))))) (node (node (node (node (lf 1138823) (lf 126453166358630) (lf 1138823) (lf 1138823)) (node (lf 35737416605737) (lf 918828887084269612) (lf 35737416605737) (lf 35737416605737)) (node (lf 16711885013) (lf 119855224012890) (lf 16711885013) (lf 16711885013)) (node (lf 3162391) (lf 7453205258689818394636) (lf 3162391) (lf 3162391))) (node (node (lf 1433745) (lf 12214681654) (lf 1433745) (lf 1433745)) (node (lf 12684992669) (lf 8456192052) (lf 12684992669) (lf 12684992669)) (node (lf 1859747) (lf 1130494776270176282) (lf 1859747) (lf 1859747)) (node (lf 3178833) (lf 828755799856988180) (lf 3178833) (lf 3178833))) (node (node (lf 88521223397525) (lf 774704901707366428) (lf 88521223397525) (lf 88521223397525)) (node (lf 13893181639) (lf 9150539923744552026166) (lf 13893181639) (lf 13893181639)) (node (lf 1941677) (lf 1130512370872401982) (lf 1941677) (lf 1941677)) (node (lf 11543830572) (lf 7453340374375221149722) (lf 11543830572) (lf 11543830572))) (node (node (lf 1035927981531652230) (lf 85770363551772) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14966972619) (lf 954868682575216704) (lf 14966972619) (lf 14966972619)) (node (lf 2039929) (lf 7453232278088559411208) (lf 2039929) (lf 2039929)) (node (lf 126453166161972) (lf 972878685722574886) (lf 126453166161972) (lf 126453166161972)))) (node (node (node (lf 1409392645) (lf 10469851164) (lf 1409392645) (lf 1409392645)) (node (lf 12282388643) (lf 94566456180780) (lf 12282388643) (lf 12282388643)) (node (lf 122610245066955) (lf 1130484879457419272) (lf 122610245066955) (lf 122610245066955)) (node (lf 3457321) (lf 8781442889593360089100) (lf 3457321) (lf 3457321))) (node (node (lf 1812111379) (lf 123158187999296) (lf 1812111379) (lf 1812111379)) (node (lf 35738356162593) (lf 1008918473160097844) (lf 35738356162593) (lf 35738356162593)) (node (lf 108203214782563847118798886) (lf 138001058627616) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408225) (lf 7453340371076686266388) (lf 3408225) (lf 3408225))) (node (node (lf 221207) (lf 8043600157037493141532) (lf 221207) (lf 221207)) (node (lf 4899512329) (lf 1035933474257109050) (lf 4899512329) (lf 4899512329)) (node (lf 909417) (lf 5682227753418909384712) (lf 909417) (lf 909417)) (node (lf 15033491552) (lf 909828290536620064) (lf 15033491552) (lf 15033491552))) (node (node (lf 1342104577746755618) (lf 119852807651368) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 14295916691) (lf 918844283602698312) (lf 14295916691) (lf 14295916691)) (node (lf 1007675) (lf 891813890416492552) (lf 1007675) (lf 1007675)) (node (lf 100064618856502) (lf 909828291207708714) (lf 100064618856502) (lf 100064618856502)))) (node (node (node (lf 145138219294724) (lf 1032232) (lf 145138219294724) (lf 145138219294724)) (node (lf 11437512784544503480342) (lf 954857686116761644) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14832738461) (lf 1130534357481406472) (lf 14832738461) (lf 14832738461)) (node (lf 3424567) (lf 7010456383720266088468) (lf 3424567) (lf 3424567))) (node (node (lf 10182981046450943836164) (lf 13691076684) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106115557105825) (lf 123153758814260) (lf 106115557105825) (lf 106115557105825)) (node (lf 9076870067985174806694) (lf 1130507971215212582) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457393) (lf 7453223278585886048278) (lf 3457393) (lf 3457393))) (node (node (lf 123158188531856) (lf 7822284264148849655836) (lf 123158188531856) (lf 123158188531856)) (node (lf 1663051) (lf 112158642372666) (lf 1663051) (lf 1663051)) (node (lf 1007667) (lf 666607516205088776) (lf 1007667) (lf 1007667)) (node (lf 981870490002604060) (lf 6494019616045590200356) (lf 981870490002604060) (lf 981870490002604060))) (node (node (lf 11068532859376786292772) (lf 7114014760) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 990910679573217428) (lf 8265123241897275113548) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 14093884496544902529118) (lf 8781541966586139164680) (lf 14093884496544902529118) (lf 14093884496544902529118)) (node (lf 981894679258415176) (lf 8560145030894435418160) (lf 981894679258415176) (lf 981894679258415176)))) (node (node (node (lf 1206988891270258692) (lf 13422362676) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 9076653868811560468630) (lf 954863182198259764) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025212065) (lf 138001058529300) (lf 123710025212065) (lf 123710025212065)) (node (lf 3547567) (lf 8781370836397368541204) (lf 3547567) (lf 3547567))) (node (node (lf 6107389979) (lf 136354475212896) (lf 6107389979) (lf 6107389979)) (node (lf 13624729795) (lf 9150449851752004452406) (lf 13624729795) (lf 13624729795)) (node (lf 136355080093896) (lf 1130512369932877872) (lf 136355080093896) (lf 136355080093896)) (node (lf 3391869) (lf 7010483408616565243930) (lf 3391869) (lf 3391869))) (node (node (lf 1351717) (lf 8265096193911231774748) (lf 1351717) (lf 1351717)) (node (lf 7315497035) (lf 126452293746746) (lf 7315497035) (lf 7315497035)) (node (lf 991349) (lf 828750301493461000) (lf 991349) (lf 991349)) (node (lf 9060728872) (lf 8781695104366632828964) (lf 9060728872) (lf 9060728872))) (node (node (lf 8707655931444491223180) (lf 116555346772008) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966907031) (lf 9150566961834990714964) (lf 14966907031) (lf 14966907031)) (node (lf 3383707) (lf 8559955859918876213260) (lf 3383707) (lf 3383707)) (node (lf 1035944471588290644) (lf 130854232637508) (lf 1035944471588290644) (lf 1035944471588290644))))) (node (node (node (node (lf 1204363) (lf 10469310492) (lf 1204363) (lf 1204363)) (node (lf 1369129474381414440) (lf 94566456131628) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 123709622493385) (lf 1035951068054077536) (lf 123709622493385) (lf 123709622493385)) (node (lf 3391773) (lf 7969732107153134878732) (lf 3391773) (lf 3391773))) (node (node (lf 1433735) (lf 13690830906) (lf 1433735) (lf 1433735)) (node (lf 69823350956091) (lf 981890277923356724) (lf 69823350956091) (lf 69823350956091)) (node (lf 15906709669) (lf 101165405528090) (lf 15906709669) (lf 15906709669)) (node (lf 3375445) (lf 7010555462912068419604) (lf 3375445) (lf 3375445))) (node (node (lf 103914654638221) (lf 819740897712701468) (lf 103914654638221) (lf 103914654638221)) (node (lf 8486430125394151096454) (lf 981884782781349942) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8523735147) (lf 1130534361105285182) (lf 8523735147) (lf 8523735147)) (node (lf 12214919222) (lf 7453376403172240179226) (lf 12214919222) (lf 12214919222))) (node (node (lf 57727112241189) (lf 94561892663336) (lf 57727112241189) (lf 57727112241189)) (node (lf 16040845519) (lf 981890280339488832) (lf 16040845519) (lf 16040845519)) (node (lf 1693419988130267224) (lf 8781397851398063046664) (lf 1693419988130267224) (lf 1693419988130267224)) (node (lf 9060728884) (lf 7453340380972290916390) (lf 9060728884) (lf 9060728884)))) (node (node (node (lf 4630683653) (lf 426024) (lf 4630683653) (lf 4630683653)) (node (lf 1387172460461703204) (lf 7527172396562072010796) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 9224371956933029609626) (lf 1130493675550572552) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3309867) (lf 1044936278015803404) (lf 3309867) (lf 3309867))) (node (node (lf 14161191059) (lf 12885934144) (lf 14161191059) (lf 14161191059)) (node (lf 1441187619047604256) (lf 981901273039798324) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 131407277777063) (lf 1130534359092019232) (lf 131407277777063) (lf 131407277777063)) (node (lf 3539297) (lf 7969885233938512265236) (lf 3539297) (lf 3539297))) (node (node (lf 778263) (lf 9150404801462079504412) (lf 778263) (lf 778263)) (node (lf 7047028745) (lf 918844280247222330) (lf 7047028745) (lf 7047028745)) (node (lf 7315726385) (lf 6272523563778688778248) (lf 7315726385) (lf 7315726385)) (node (lf 16644104312) (lf 909815090625675296) (lf 16644104312) (lf 16644104312))) (node (node (lf 783720904639398026) (lf 100059450884136) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14698569923) (lf 8265123239698251857992) (lf 14698569923) (lf 14698569923)) (node (lf 2105595) (lf 1044936277747367944) (lf 2105595) (lf 2105595)) (node (lf 9060565050) (lf 8781505956480817807402) (lf 9060565050) (lf 9060565050)))) (node (node (node (lf 145140367032329) (lf 109962706092076) (lf 145140367032329) (lf 145140367032329)) (node (lf 105015777091735) (lf 9150566939844758159404) (lf 105015777091735) (lf 105015777091735)) (node (lf 8523604059) (lf 1130491476795719692) (lf 8523604059) (lf 8523604059)) (node (lf 3391803) (lf 7969687075554907602964) (lf 3391803) (lf 3391803))) (node (node (lf 954848892909928580) (lf 123159530176596) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 141300197630113) (lf 136347898544180) (lf 141300197630113) (lf 141300197630113)) (node (lf 7047274537) (lf 1071947978631921702) (lf 7047274537) (lf 7047274537)) (node (lf 3473779) (lf 828759098526138390) (lf 3473779) (lf 3473779))) (node (node (lf 3422855203) (lf 864776897476165660) (lf 3422855203) (lf 3422855203)) (node (lf 1486246156249423938) (lf 116555346772026) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 111830139851395718072385586) (lf 8191020976244990836744) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 85771236130844) (lf 8560054952304818077732) (lf 85771236130844) (lf 85771236130844))) (node (node (lf 103915460059301) (lf 918844280247222312) (lf 103915460059301) (lf 103915460059301)) (node (lf 14967054547) (lf 981896877409255500) (lf 14967054547) (lf 14967054547)) (node (lf 17249018081) (lf 5903624713299868942348) (lf 17249018081) (lf 17249018081)) (node (lf 109960491778120) (lf 8781623053369664536624) (lf 109960491778120) (lf 109960491778120)))) (node (node (node (lf 112711552868493) (lf 15033172020) (lf 112711552868493) (lf 112711552868493)) (node (lf 136352328261814) (lf 100062672109620) (lf 136352328261814) (lf 136352328261814)) (node (lf 1153045214564942040) (lf 1130488178931875862) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3260741) (lf 828752501322055700) (lf 3260741) (lf 3260741))) (node (node (lf 119857237680266) (lf 15436071014) (lf 119857237680266) (lf 119857237680266)) (node (lf 15235375299) (lf 900819988146356278) (lf 15235375299) (lf 15235375299)) (node (lf 61030076604459) (lf 1130525564072607792) (lf 61030076604459) (lf 61030076604459)) (node (lf 3506557) (lf 7969714100451206758426) (lf 3506557) (lf 3506557))) (node (node (lf 11611185315) (lf 954848891365916700) (lf 11611185315) (lf 11611185315)) (node (lf 7315497029) (lf 8265042170506912530496) (lf 7315497029) (lf 7315497029)) (node (lf 8523817079) (lf 6272631650169745866760) (lf 8523817079) (lf 8523817079)) (node (lf 900814492802809900) (lf 7453250308979743342630) (lf 900814492802809900) (lf 900814492802809900))) (node (node (lf 11879702699) (lf 119853881704488) (lf 11879702699) (lf 11879702699)) (node (lf 1108004269683425430) (lf 9150593983432754987092) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3260681) (lf 6272586616372495335436) (lf 3260681) (lf 3260681)) (node (lf 1008926172627337306) (lf 1071965575314260038) (lf 1008926172627337306) (lf 1008926172627337306)))))) (node (node (node (node (node (lf 548899) (lf 123154631311456) (lf 909831583300091966) (lf 548899)) (node (lf 12819226795) (lf 126450951569448) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769429) (lf 1117009264277127252) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244301) (lf 7453178237092054122508) (lf 3244301) (lf 3244301))) (node (node (lf 6346382602072256233604) (lf 12214288438) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 32439015923739) (lf 112155286782004) (lf 32439015923739) (lf 32439015923739)) (node (lf 1153045214430691488) (lf 1130507970141470742) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3260743) (lf 828753600833699860) (lf 3260743) (lf 3260743))) (node (node (lf 18143888236557) (lf 85765799608348) (lf 18143888236557) (lf 18143888236557)) (node (lf 11953868503918762827780) (lf 918834386655871030) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 893035) (lf 138001461477438) (lf 893035) (lf 893035)) (node (lf 3441023) (lf 7305658335394219212826) (lf 3441023) (lf 3441023))) (node (node (lf 1324114368224616482) (lf 981870489130188828) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 129757137707210) (lf 918839884214009920) (lf 129757137707210) (lf 129757137707210)) (node (lf 7986798647) (lf 8560027915313891016712) (lf 7986798647) (lf 7986798647)) (node (lf 100064886702132) (lf 8191147093527231856678) (lf 100064886702132) (lf 100064886702132)))) (node (node (node (lf 1597603) (lf 105563585773596) (lf 1597603) (lf 1597603)) (node (lf 97318457409680) (lf 819749697295401004) (lf 97318457409680) (lf 97318457409680)) (node (lf 1794139) (lf 1117019159881777254) (lf 1794139) (lf 1794139)) (node (lf 3227941) (lf 7453250294686092181516) (lf 3227941) (lf 3227941))) (node (node (lf 10805715085) (lf 868410) (lf 10805715085) (lf 10805715085)) (node (lf 8523341883) (lf 105561572507700) (lf 8523341883) (lf 8523341883)) (node (lf 15839592612) (lf 1130514567479771162) (lf 15839592612) (lf 15839592612)) (node (lf 3277145) (lf 101165002424340) (lf 3277145) (lf 3277145))) (node (node (lf 8117414157133615939724) (lf 1035913683047710748) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 5973286983) (lf 100064014712886) (lf 5973286983) (lf 5973286983)) (node (lf 131407076245678) (lf 1130525565549002822) (lf 131407076245678) (lf 131407076245678)) (node (lf 13422911560) (lf 7453232291282698944544) (lf 13422911560) (lf 13422911560))) (node (node (lf 57727649128485) (lf 1116987273641295912) (lf 57727649128485) (lf 57727649128485)) (node (lf 184724396539976) (lf 105561572851776) (lf 184724396539976) (lf 184724396539976)) (node (lf 1153058410315186360) (lf 7453277314084833198088) (lf 1153058410315186360) (lf 1153058410315186360)) (node (lf 981884783653765174) (lf 8781559997477323096102) (lf 981884783653765174) (lf 981884783653765174)))) (node (node (node (lf 11074117765) (lf 13690830888) (lf 11074117765) (lf 11074117765)) (node (lf 1499191) (lf 7822338316140471222316) (lf 1499191) (lf 1499191)) (node (lf 14832853197) (lf 1130507969201946632) (lf 14832853197) (lf 14832853197)) (node (lf 3391797) (lf 828744804740546580) (lf 3391797) (lf 3391797))) (node (node (lf 14161240211) (lf 13422641224) (lf 14161240211) (lf 14161240211)) (node (lf 106115691389089) (lf 116556688949300) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407143297191) (lf 1130507971080994852) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391851) (lf 828747003898052630) (lf 3391851) (lf 3391851))) (node (node (lf 53330676293661) (lf 1008892084880883740) (lf 53330676293661) (lf 53330676293661)) (node (lf 128107668906121) (lf 109959619084346) (lf 128107668906121) (lf 128107668906121)) (node (lf 958563) (lf 5534689829625983565832) (lf 958563) (lf 958563)) (node (lf 774704907143184412) (lf 6272640672762163413028) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 26941055131685) (lf 100062672109608) (lf 26941055131685) (lf 26941055131685)) (node (lf 12544308436063486623812) (lf 1035937872572366920) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2105565) (lf 891787497708224520) (lf 2105565) (lf 2105565)) (node (lf 1035933476472012864) (lf 891813893100847152) (lf 1035933476472012864) (lf 1035933476472012864)))) (node (node (node (lf 109960827576454) (lf 126455380754476) (lf 109960827576454) (lf 109960827576454)) (node (lf 105015642742935) (lf 9150620983040286703660) (lf 105015642742935) (lf 105015642742935)) (node (lf 123160269373646) (lf 1130534357749841932) (lf 123160269373646) (lf 123160269373646)) (node (lf 3350935) (lf 7010483405318030360596) (lf 3350935) (lf 3350935))) (node (node (lf 1237015) (lf 123159932829786) (lf 1237015) (lf 1237015)) (node (lf 9445602264933327044768) (lf 100062672142390) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8121032745) (lf 138000118349866) (lf 8121032745) (lf 8121032745)) (node (lf 3449251) (lf 7453340372176197894166) (lf 3449251) (lf 3449251))) (node (node (lf 12013838499) (lf 8265042150715703230492) (lf 12013838499) (lf 12013838499)) (node (lf 8043708269824413548682) (lf 1117012562409111610) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056419) (lf 675614715459846152) (lf 2056419) (lf 2056419)) (node (lf 9328607272) (lf 7969786163542802956324) (lf 9328607272) (lf 9328607272))) (node (node (lf 97318390243469) (lf 981896874993221672) (lf 97318390243469) (lf 97318390243469)) (node (lf 14967054487) (lf 1035940071595622476) (lf 14967054487) (lf 14967054487)) (node (lf 3195139) (lf 828743704692031500) (lf 3195139) (lf 3195139)) (node (lf 1008918476045942860) (lf 972881985465417790) (lf 1008918476045942860) (lf 1008918476045942860))))) (node (node (node (node (lf 1204357) (lf 126452897759334) (lf 8781560015069509140550) (lf 1204357)) (node (lf 16040583343) (lf 136347898544168) (lf 16040583343) (lf 16040583343)) (node (lf 1549304248486494280) (lf 1035947768177016922) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3195157) (lf 7010483400919983849484) (lf 3195157) (lf 3195157))) (node (node (lf 7527046286980775231620) (lf 116560447045686) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11585104749883086422042) (lf 126450682773556) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6913024035) (lf 1130534358420930582) (lf 6913024035) (lf 6913024035)) (node (lf 3195211) (lf 8191102047635353419796) (lf 3195211) (lf 3195211))) (node (node (lf 1279039888305635340) (lf 85769020833820) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 179227241021511) (lf 8265096208204882935862) (lf 179227241021511) (lf 179227241021511)) (node (lf 892973) (lf 127555697860712) (lf 892973) (lf 892973)) (node (lf 10470121500) (lf 7453277323980437848090) (lf 10470121500) (lf 10470121500))) (node (node (lf 819750800901554310) (lf 1008892086894460956) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1062970472097464460) (lf 8486457142587358347328) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2023655) (lf 828753600028393480) (lf 2023655) (lf 2023655)) (node (lf 119856096297012) (lf 101166210383910) (lf 119856096297012) (lf 119856096297012)))) (node (node (node (lf 1409359877) (lf 119857237147676) (lf 1409359877) (lf 1409359877)) (node (lf 3691421747) (lf 981879282807029804) (lf 3691421747) (lf 3691421747)) (node (lf 12765696389844703002650) (lf 138001460928574) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3309863) (lf 7453277316283856453644) (lf 3309863) (lf 3309863))) (node (node (lf 11879587985) (lf 112163071557696) (lf 11879587985) (lf 11879587985)) (node (lf 105565935550638) (lf 109959619084340) (lf 105565935550638) (lf 105565935550638)) (node (lf 57731273252903) (lf 1130534358689366042) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473755) (lf 999900282278887444) (lf 3473755) (lf 3473755))) (node (node (lf 270359) (lf 7084369465202851627036) (lf 270359) (lf 270359)) (node (lf 57729259986953) (lf 954868679756480570) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449976937) (lf 1071984262918291560) (lf 7449976937) (lf 7449976937)) (node (lf 14228217940) (lf 855785095008075808) (lf 14228217940) (lf 14228217940))) (node (node (lf 10920940892388331913224) (lf 109955995041832) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1745107) (lf 8265060189303468556360) (lf 1745107) (lf 1745107)) (node (lf 1040507) (lf 8781442887394336833544) (lf 1040507) (lf 1040507)) (node (lf 1035927979182309430) (lf 7969786166841337839658) (lf 1035927979182309430) (lf 1035927979182309430)))) (node (node (node (lf 1368199) (lf 15435874344) (lf 1368199) (lf 1368199)) (node (lf 11437512784544503578662) (lf 918828889097732140) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101304989) (lf 1130522262853320712) (lf 15101304989) (lf 15101304989)) (node (lf 3522869) (lf 6272586620770541846548) (lf 3522869) (lf 3522869))) (node (node (lf 46731190509573) (lf 119860458373196) (lf 46731190509573) (lf 46731190509573)) (node (lf 141300197744801) (lf 1035951066443415604) (lf 141300197744801) (lf 141300197744801)) (node (lf 8781695141208057757862) (lf 101166210785318) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375473) (lf 7453205264187376533526) (lf 3375473) (lf 3375473))) (node (node (lf 123156108116112) (lf 85770363158556) (lf 123156108116112) (lf 123156108116112)) (node (lf 1044953874296258696) (lf 1035940071326974010) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 974931) (lf 6493920521460625080328) (lf 974931) (lf 974931)) (node (lf 900805696709787676) (lf 7305658340891777351716) (lf 900805696709787676) (lf 900805696709787676))) (node (node (lf 59926403964941) (lf 116553870164008) (lf 59926403964941) (lf 59926403964941)) (node (lf 119311307530389) (lf 954875278302806092) (lf 119311307530389) (lf 119311307530389)) (node (lf 1810621) (lf 7969885227341442498568) (lf 1810621) (lf 1810621)) (node (lf 105562176995392) (lf 1071957878195994672) (lf 105562176995392) (lf 105562176995392)))) (node (node (node (lf 1663115) (lf 12214255668) (lf 1663115) (lf 1663115)) (node (lf 9076653869361651925142) (lf 100059450884148) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510338081) (lf 1130494775867523092) (lf 6510338081) (lf 6510338081)) (node (lf 3473729) (lf 7969714097152671875092) (lf 3473729) (lf 3473729))) (node (node (lf 1269787) (lf 14630764634) (lf 1269787) (lf 1269787)) (node (lf 5033730115) (lf 7822284278442500816950) (lf 5033730115) (lf 5033730115)) (node (lf 15638257865) (lf 1130534359763107882) (lf 15638257865) (lf 15638257865)) (node (lf 3187075) (lf 8560199059796312801302) (lf 3187075) (lf 3187075))) (node (node (lf 15235080355) (lf 9150503880653881835548) (lf 15235080355) (lf 15235080355)) (node (lf 981897982089117834) (lf 1117015860944044090) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1859763) (lf 7010456377123196321800) (lf 1859763) (lf 1859763)) (node (lf 126453166161960) (lf 972878685588357156) (lf 126453166161960) (lf 126453166161960))) (node (node (lf 130303739076749) (lf 981901273039798312) (lf 130303739076749) (lf 130303739076749)) (node (lf 14967005383) (lf 1117004866230616140) (lf 14967005383) (lf 14967005383)) (node (lf 3449251) (lf 7453151215494289850380) (lf 3449251) (lf 3449251)) (node (lf 1117004867103031372) (lf 111063023042628) (lf 1117004867103031372) (lf 1117004867103031372))))) (node (node (node (node (lf 1204359) (lf 136348502524010) (lf 1204359) (lf 1204359)) (node (lf 3288703017) (lf 1008900880973856812) (lf 3288703017) (lf 3288703017)) (node (lf 15101272265) (lf 1117012562812010586) (lf 15101272265) (lf 15101272265)) (node (lf 3211543) (lf 7969714092754625363980) (lf 3211543) (lf 3211543))) (node (node (lf 1695889) (lf 12214845494) (lf 1695889) (lf 1695889)) (node (lf 1564735) (lf 900825483422728244) (lf 1564735) (lf 1564735)) (node (lf 15504007363) (lf 765696606900404250) (lf 15504007363) (lf 15504007363)) (node (lf 3211601) (lf 7453250299084138692628) (lf 3211601) (lf 3211601))) (node (node (lf 88521223397517) (lf 7527046286976412385308) (lf 88521223397517) (lf 88521223397517)) (node (lf 15503794375) (lf 954863185017077814) (lf 15503794375) (lf 15503794375)) (node (lf 15906480301) (lf 1130514569895690302) (lf 15906480301) (lf 15906480301)) (node (lf 11543863340) (lf 7969849208440028119066) (lf 11543863340) (lf 11543863340))) (node (node (lf 8486322024707295297670) (lf 1116978477951549468) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040714443) (lf 8265123235300205346880) (lf 16040714443) (lf 16040714443)) (node (lf 13872496543863466164312) (lf 7969741112153366380552) (lf 13872496543863466164312) (lf 13872496543863466164312)) (node (lf 9329000500) (lf 999900283486847014) (lf 9329000500) (lf 9329000500)))) (node (node (node (lf 2483134469) (lf 136349911810076) (lf 2483134469) (lf 2483134469)) (node (lf 12282388627) (lf 864785693569187884) (lf 12282388627) (lf 12282388627)) (node (lf 122610245001371) (lf 1130485978969063432) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162411) (lf 101164465553420) (lf 3162411) (lf 3162411))) (node (node (lf 10134659219) (lf 126456722931776) (lf 10134659219) (lf 10134659219)) (node (lf 175926223028272) (lf 112157300195380) (lf 175926223028272) (lf 175926223028272)) (node (lf 108203214755541699262988326) (lf 1130507970812559392) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3440993) (lf 7969849205141493235732) (lf 3440993) (lf 3440993))) (node (node (lf 516123) (lf 8264961085922410414108) (lf 516123) (lf 516123)) (node (lf 48933166948361) (lf 105560230330426) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449944113) (lf 5903588682303826657288) (lf 7449944113) (lf 7449944113)) (node (lf 15436144742) (lf 972878685319921696) (lf 15436144742) (lf 15436144742))) (node (node (lf 1342130966025822242) (lf 123151745187880) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 1794259) (lf 8486457146985404858440) (lf 1794259) (lf 1794259)) (node (lf 2056411) (lf 909828288926007304) (lf 2056411) (lf 2056411)) (node (lf 119856096297018) (lf 1044936280029069354) (lf 119856096297018) (lf 119856096297018)))) (node (node (node (lf 145140366778372) (lf 11543150636) (lf 145140366778372) (lf 145140366778372)) (node (lf 105015777091763) (lf 9150539918246993887276) (lf 105015777091763) (lf 105015777091763)) (node (lf 1826911) (lf 1130484879725854732) (lf 1826911) (lf 1826911)) (node (lf 3473719) (lf 693635711039127572) (lf 3473719) (lf 3473719))) (node (node (lf 117108525670547) (lf 136353133035596) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115288670369) (lf 126452293746740) (lf 106115288670369) (lf 106115288670369)) (node (lf 1908841) (lf 1130514568285077542) (lf 1908841) (lf 1908841)) (node (lf 3482023) (lf 828753600967917590) (lf 3482023) (lf 3482023))) (node (node (lf 1335331) (lf 8043645193033766928412) (lf 1335331) (lf 1335331)) (node (lf 58829979623499) (lf 981901273039798330) (lf 58829979623499) (lf 58829979623499)) (node (lf 811091) (lf 7305577260705321746440) (lf 811091) (lf 811091)) (node (lf 1008892087766876188) (lf 828755800930730020) (lf 1008892087766876188) (lf 1008892087766876188))) (node (node (lf 97318390292645) (lf 136347495383080) (lf 97318390292645) (lf 97318390292645)) (node (lf 118761551708308) (lf 8486484170782192386124) (lf 118761551708308) (lf 118761551708308)) (node (lf 14093884496544902529086) (lf 8781695088973470040072) (lf 14093884496544902529086) (lf 14093884496544902529086)) (node (lf 1008916277022687304) (lf 8560199074089963962416) (lf 1008916277022687304) (lf 1008916277022687304)))) (node (node (node (lf 1207006483456303108) (lf 13690830900) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 136902151184567) (lf 981884780365135924) (lf 136902151184567) (lf 136902151184567)) (node (lf 123710025179297) (lf 1130507970007253012) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178821) (lf 6125057704176870785044) (lf 3178821) (lf 3178821))) (node (node (lf 120407060603027) (lf 15033417824) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161600707) (lf 864791192469504054) (lf 14161600707) (lf 14161600707)) (node (lf 61030211084363) (lf 909823889604427824) (lf 61030211084363) (lf 61030211084363)) (node (lf 3416479) (lf 720660607338283034) (lf 3416479) (lf 3416479))) (node (node (lf 29140078370853) (lf 8486457122796149047324) (lf 29140078370853) (lf 29140078370853)) (node (lf 5167996941) (lf 8456585274) (lf 5167996941) (lf 5167996941)) (node (lf 958549) (lf 7305631303900850290696) (lf 958549) (lf 958549)) (node (lf 9329164328) (lf 6494019617145101828134) (lf 9329164328) (lf 9329164328))) (node (node (lf 8707709976289488486540) (lf 1117009263874179112) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1108007568621060294) (lf 981901275455766612) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3178761) (lf 8781316788803793485836) (lf 3178761) (lf 3178761)) (node (lf 116557561544788) (lf 972886383511928902) (lf 116557561544788) (lf 116557561544788))))) (node (node (node (node (lf 1335435) (lf 94568469331996) (lf 1335435) (lf 1335435)) (node (lf 106114751783085) (lf 819749694074175532) (lf 106114751783085) (lf 106114751783085)) (node (lf 136904298930389) (lf 123153758896224) (lf 136904298930389) (lf 136904298930389)) (node (lf 3440925) (lf 8560027917512914272268) (lf 3440925) (lf 3440925))) (node (node (lf 1695879) (lf 14227767354) (lf 1695879) (lf 1695879)) (node (lf 69823350956087) (lf 1008911876090232884) (lf 69823350956087) (lf 69823350956087)) (node (lf 15839592674) (lf 138001058578458) (lf 15839592674) (lf 15839592674)) (node (lf 3391829) (lf 7453277320681902964756) (lf 3391829) (lf 3391829))) (node (node (lf 121506840682637) (lf 85765799706652) (lf 121506840682637) (lf 121506840682637)) (node (lf 1646665) (lf 8486511180285328752694) (lf 1646665) (lf 1646665)) (node (lf 8523735143) (lf 138002265882692) (lf 8523735143) (lf 8523735143)) (node (lf 12214951990) (lf 7969903251635556663322) (lf 12214951990) (lf 12214951990))) (node (node (lf 26940786663433) (lf 918828887084204072) (lf 26940786663433) (lf 26940786663433)) (node (lf 6510190665) (lf 9150593972437638709312) (lf 6510190665) (lf 6510190665)) (node (lf 136905775456441) (lf 6494019600652427411464) (lf 136905775456441) (lf 136905775456441)) (node (lf 100064886734902) (lf 972868784883269670) (lf 100064886734902) (lf 100064886734902)))) (node (node (node (lf 9463472261) (lf 12214255656) (lf 9463472261) (lf 9463472261)) (node (lf 1387172460461703188) (lf 8043681230626878980140) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 9224362949183415074970) (lf 1130494775062216712) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3457325) (lf 7453340366678639755276) (lf 3457325) (lf 3457325))) (node (node (lf 10403111059) (lf 112163608428616) (lf 10403111059) (lf 10403111059)) (node (lf 175926222913568) (lf 1008922871206674484) (lf 175926222913568) (lf 175926222913568)) (node (lf 135805324288199) (lf 1130494776941264932) (lf 135805324288199) (lf 135805324288199)) (node (lf 3359079) (lf 8560181044298291658772) (lf 3359079) (lf 3359079))) (node (node (lf 778303) (lf 819740902544556060) (lf 778303) (lf 778303)) (node (lf 57730333745161) (lf 954873077803057210) (lf 57730333745161) (lf 57730333745161)) (node (lf 892977) (lf 6493884492663606050824) (lf 892977) (lf 892977)) (node (lf 16644137080) (lf 7453376406470775062560) (lf 16644137080) (lf 16644137080))) (node (node (lf 95669055742090) (lf 900819985864507432) (lf 95669055742090) (lf 95669055742090)) (node (lf 14698569875) (lf 981894678385999944) (lf 14698569875) (lf 14698569875)) (node (lf 2056429) (lf 1071957875511640072) (lf 2056429) (lf 2056429)) (node (lf 9329000506) (lf 8781541985277836836906) (lf 9329000506) (lf 9329000506)))) (node (node (node (lf 79174032212100) (lf 112161729380396) (lf 79174032212100) (lf 79174032212100)) (node (lf 135802505339063) (lf 1008900881645305900) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101321435) (lf 1130493675819008012) (lf 15101321435) (lf 15101321435)) (node (lf 3440955) (lf 8781343814799604269076) (lf 3440955) (lf 3440955))) (node (node (lf 116558702747794) (lf 126458065109076) (lf 116558702747794) (lf 116558702747794)) (node (lf 7121298999747529801888) (lf 900819985864540214) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 66527500755017) (lf 1130534359494672422) (lf 66527500755017) (lf 66527500755017)) (node (lf 3252619) (lf 7453277321781414592534) (lf 3252619) (lf 3252619))) (node (node (lf 2886000675) (lf 9150449837458353291292) (lf 2886000675) (lf 2886000675)) (node (lf 1486246157188956235) (lf 1117009263874179130) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 2056439) (lf 8559955857719852957704) (lf 2056439) (lf 2056439)) (node (lf 94567328481320) (lf 828759099465662500) (lf 94567328481320) (lf 94567328481320))) (node (node (lf 95119232770189) (lf 954873077803057192) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564352199) (lf 8486511192379956658252) (lf 14564352199) (lf 14564352199)) (node (lf 17249018049) (lf 6051198665889813790732) (lf 17249018049) (lf 17249018049)) (node (lf 1117002668079775816) (lf 8781695110963702595632) (lf 1117002668079775816) (lf 1117002668079775816)))) (node (node (node (lf 95118293049477) (lf 15435874356) (lf 95118293049477) (lf 95118293049477)) (node (lf 16644513974) (lf 1116992771199516724) (lf 16644513974) (lf 16644513974)) (node (lf 1013431976714764448) (lf 1130491477466808342) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3342661) (lf 7010501419716539875348) (lf 3342661) (lf 3342661))) (node (node (lf 981870491076804746) (lf 16643981418) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1017928978064261315) (lf 900819989488533558) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 109412288176133265261609034) (lf 1044931878425788464) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3539325) (lf 6272631660065350516762) (lf 3539325) (lf 3539325))) (node (node (lf 11611185285) (lf 8265123215508996046876) (lf 11611185285) (lf 11611185285)) (node (lf 5167947789) (lf 9150485886046581620800) (lf 5167947789) (lf 5167947789)) (node (lf 8121147495) (lf 6493992579054663139336) (lf 8121147495) (lf 8121147495)) (node (lf 918828891312324652) (lf 8781415882289246978086) (lf 918828891312324652) (lf 918828891312324652))) (node (node (lf 11879702695) (lf 1117012562409111592) (lf 11879702695) (lf 11879702695)) (node (lf 1108007568620961942) (lf 1008922873220038740) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3293449) (lf 828747003226963980) (lf 3293449) (lf 3293449)) (node (lf 1035947770391609434) (lf 1044946176573243466) (lf 1035947770391609434) (lf 1035947770391609434)))))))
set_option maxRecDepth 524288 in
private def p29771 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41f4145511f8e06196a88ec579047a42342cc511b825e04d46484c5f838e317a030c04100c144660178054a22f15ac2af90d504e20ac288accd709663492889c6f10c0944462db8c95194e12cc82f8ca4a05715742dd902b0db1443e31b910d81ea06ea885d0a90bb144262ba90a9211d17d62fa87012101441e0238086a20b1bc431c510380d200fc0434b7596ea14745b950cf8b86170401f80410251179601685ed00b2061c2fb80070bca1a0418645ed8c5218bc2f285ed0bee1a248678058a2031b7c34250ff8c5e1acc34450fd997642ec68650fb82be061a87cc023038543de0c28a6702ae3384876c207038542ce03590b299e3337c8768cf0a1e7010402f50ed8416439612d82b0a1af4344655813d18f9434609a81391919433e001830ca193326c85bc135190530c6034811b1861337e29c806498f733c40d28c4480cb170c2df806521da01a463d8cbd041643440f9816b03853326162825b055532f663d8cc921da439466f8cbd0336432265ecc7b1992337c0ac8065038a170c2df90b7197a438468081f3040e0ac415690cb848e0acc87846418c820872864cc55007e40fa677d0cf0c5131ee864824721da01940f38d0121e6315485b8cbd03be33bc87290cb055a0534105811b19be31ec0cf8a67005e435c31450cba16e432a87ac11721bd432685b8cbd21920aaa879d0b7197a43b40239040a1e308743208184a1df1bbc31450ed80ca43ac868d0e121a143ae2e185bf21d307dc0fd806d040e439a872c0650b8616fc0488095055a088487281f703f6439e0b281c2a1cb029c86850e38dde1a022f5c5eb0d0a0c2a870c2011a230b2c156406580ca344286fc5b721bb01ac07e50db8b8616f415582b104020ba24d2c56b0abe013402782711349019603290d521a1436616282aca1af17942fb8054a1ab0b1c15650d3814a017a032c06505560b1c868d0b71979319e05b80ec80cb42f46778065040234040e38cc90392319c12e8c8f008e0604011909d026a32ba867c6ef0bed4336378860ea19732f4864c2c71a2142f603690bca09f01bc82750c78bda18ba862c03f00bd430e38286c78dee1b1a860c25d01d942fe10080a9044d42ce2db90b2a17b081c0df50bb84ba42e616382aaa16f16dc096812f195e323c85ac06b2165299e0af818480cb299c4d28064a16702fc0804c31808a021a4d2c09d056101960328a67213e30c42d685670abe0a5c859820b0402337c68090b5134e26a481084d7099a13644d250b5833e40c462a50b394ce427c155903118aa20ec68882c51a02067c0d28cdf1a463322818d03100bd427e04a82b09a47058c0c7406594ce0aac69184ed00ca002c00890310326315466f8d11058a34040cf883a80cb348c2798a670556427c68882c50302340400c81631076019466f819f18a9427e1558cc91a220b14680883b034a3154698c04b00c9348e53382ab0b7a157c69885a7058a427a533c5bf0ace299c6918c55009640c40328347093d348e69185bd0abe42cc69885a704b6337c0d1883aa167348c53385a31a2142c6027820b02c6064236ac5430be317c436a4d23a12e21ac26b8a67080616b414b8d2310d940c62df856700861292691c57d0bae407c2cb4a67852e40c45338d2310b942be00980270301348e69683311a45299e61885ad212e13cc2778a6914da299c28390ad8b0642ae2eb90a98e0217d4379c6f30b75425e2df8567093d40c684b9030a14f02b411350a58b82428e2b483d2a14302ac02f509d8b6e42660358100a06342642db856b0ad2157c14b8271213a34c41fd83fd0732119c81882c7055a080484fc5411a01427661885ad09ae21b4810c57d2041426e2b4855f063a0e641fd509984b6344284bc25d1a21196622883d28be717cc32c507da0fa196a84ac4150b5105b60b6816f0ae501ee03d8390a12715fc26f8596a12303cc086508f8afa4202846c6e30c8f1bdc32345ef8dca17bc33682b6a11716342ef82770b5142268288028a10f17d433450858b0a1762841c2b904a219a4328c7030ca142062d785d88c93192415c85ef0cd941fe380907d8e06191283dc23f20a716ec8298648a0f315d42cd46a18dce1a8283bc6b10d76198a354c7030d5141d62f7865504a141ce30f90718dce1922837c2930ba141b6228906b8a260e1a35bc6e50dce1ada834c49f20cf172c1e95065809602b402f506380960d1c03250618176036a1ffc2f507fd417e037839305ea0dba82ec0b701b5190631486ef0c81416e2c585aaa0b30a442e84061809602ac03046198d9a186282bc31d097f12e425f8572a0ab026c04f8028a0a71b9c37c505182ce05a42b9504f872a0dba826c58b0b49412e2d18424a09302ac0a65047873a028a822c5610ada0fea821c0ab029d4106055903f8096017a81ec44d072140ee02580ad00c540e6057903785ae08a281ac3a70d021bbc34a5033840614aa1ffc06f07260d9a1fcc3ff0ac60fe2818c5bd0b82121a628cc4d0852314223ac14d029e178423a85d0a05f16ec15b86f50dee19aa816c4550ba140ae38186f28a0716cc28483570a0540a62b490278a2e409622685d0a04716cc1ab8432a04316642eb901f8dc24076381870081f7031c07d501b8aea16042cd43b587660ed4014501982d608140cb5017830606b22cbc5750b2d40561d083a517c5) (ReplayFast.packedGroup 6 0x2b445358a3114d2166c13b8a3695a3170c2df81fb03f219760fe81c28bb3090c85988170b5a2b6c56c8a9115a209dc55182bf053a19ac33986f70cea1974385828b0aa2176232dc56b0abe09bc8708c7a8b370a74118912b0516069484340fd902e166c07e82770b5a2404453888111fe08c432d813d0276423c145913d8e0a30ae37b865c8cb7166c07e82431102229c85988510b8616b42de865b19060b940d282972255196e12190b318fe0b14098914881fb166c12185c30b7a0ba407e856b0abe090c859881704de2694100827110a242740118191052e16b42de8901114e2204118828b0cb61c0c3708c2b11fe44e627685a6985715e453e81a91989166e42891691172166c15b81a522da22022cdc5b711d6229c4808243216617042d685bd0cd619b433986f70dce19d432e86e50e160a2c2a485510bb2115c8a9845911fe23cc2cd84030901090e40b88510b8616f41218c9b185644e461c819f193e325412d8ca105ca45a289cc24319364584635804b0082017c04a913d0a7232ba615d16118d630ac61c8cad809601048504c2b90a2090c64d819f192a06ac656913f097a08342924243a2c231ac121804b2281090e61c916b227245ac8b08c2b102e21442b5855f048609bc13b8901114e23fc4408231047e193c33a86ed22c5090e8b5915b03fe229c48091611856205c428856b0abe09b464a82770336068c47f888114fa08c48468242a2b745ac8b08c6b016e205c42885c30b8215ac2af917b04da325416b819b1926012406d81270152456a8bdc81704c2327a8bcc0af045145de34d86670c1545ae8b5917584020ab28b9c1b700ea18f43598608a2e302a40f38222a2df07fc114510780d202a40f39106a2cf452c33651619102459c8b0916d8b5a240445388b9053a44aa8b3d16110a2220464f9167187206940cd8c9b192a33248b5cca122d32404453829d1171459e06585c10ad2459c1ec915ca2cf012c2e185c10252433c869516582d608140e15161902e327c13b8c2b10a22404453888111fe458437b86e322c7139c53e5161846216b432e82a70515457e440915d91c2034441a515b83ce089a8abc1ff031d453e2cc90db8b761b8c37b86f4a0fb192c31ac6d70c69348e007803f025603fa40bc8a7102e22541528900985f07fc69146b78d6e11ca40bc8a7102e225253ec57d0b31205e53e85ad0466205c0ba90db055630bc83e8aa2a1b7205c8a78d0721b6327c8a8d0e1213a43d4011800f21d606028a7c8510ace157c8a882c50562082c107914f030609fc47c84ed0999454640b88511942455c67982d701fb01ac2db810101fa170c2e08023001e02e48a88180a2af01ac2e185b70b7a16fc10982e5020203f487a8023002e003c0a4818100be07dc62381c3033e081466a515183ce04aa8a7ccdf19991aae37b86aa902f24042c2823310a216b48a791570af20a2c32d865f0cca1c0c37386750c8a1954385823d04a2093c0cd80e70306454440b827f1a0e311484f9030a2a316b484285670b7e456422b85b70abe15a4607845922a230628acc4ed0941455e480914f15b245642d691570ca5456611985850b5a09440738ad1210a455c3824ad18b6e2b242af856908ae11648a88ad0a29f16142d68575229e166437191578dee1974628514f8ace16fc26b84a094fb21442d68a7d0466453a8aac5810b32093c0d082b6a2a7115c2db855f0ad22404475845911e6454620c83fa94fb21442d68a7d0462453e145865b0e0619a48a6c21b056d452e37386e4a29332848598c86a28f43848755145a166327a34fc6f70d3d450e2bc8231047d450605690f2a27f32bc29c8c9aa27710441ea5139858a327a843c2b7210e196a89bc4a90a4544c6118823ca24b01ac0e090d580464272631c1b105ae43d462f8c630396330a66dc06b0b6e00b40178c6518ee02e408c80fe98a308cc152828a9863029c61847018e061c04847460f8c1e1bc42fc499d993213f4653464199be19041078cdb133a334c0cc819f198a311402191309353314461c499d8abe15ac10782b10c82336c13890b30b6e26a44ce89a10a520e7407a845d1955336e10782b104ce14942af8569098e32fe2008c6f873a14a2616c39d08cd19063208cdf041e435428c8297226e44e4637913b04b630b464a913d187e06940d58cbf19b601240c08023224944f60209130a277337c872c20f056131be10790d521ca170c2e08125196232546378105103d44e666f820f213a0ac4011800f04b644c461f8181034a32fa881c0a5220544de3208cdf226e16dc4d089a9041e43542e085bd073a0ac4241825b1346116466c513799be44d61078528a26702e484e4c6d98da44cc62b810518b544ce085810718d531b66368c9102123172895c579225544c6025805f012e14a2860c04d218144962e185c10b6e16b42b4886d10c6216481080f310d6207c2d1812507a60382320ccdf041e435485e85c30b8216dc89482b1055a091c12e82b3223601ac84e80fd0046005c00780b90256060486991250c82299a897ccb9025e3222896c2c7209144ae118907ca237446c63e812d18fd44a6659812d025e32648598c80a2471bbc31b4c5fa246317c63050638086418a893c15f0966062a316c6df0c5944960cc819f1879448e0e881c91981448636f85faa233067c88c507d847a)) (q (ReplayFast.packedGroup 6 0x2d3e07885b7194233940358b4e981f03c42db8ca519d22d3e87c81008c7304ec09f8c8d216632aa1b0ccd51a3a16dc2b3855f09aa34542598c0e861f067c65a40f181e218e41b08cf1197a14e418780f10c720d846788cbd19ea03bc09c90c907ea33f231cc30f06c244d41ce839b0272349a1b0cd0b061f03c431c85b70ace157c184830f06c233c465e84d50a723044666436181e20c3c09b91851a390c3e078830f231604dc684430f81e218e41878a69169e33c41b0813714fb14e468e43618b6e29f41b08d00969f0c3c050839d168a2d3c868430f86560c2407886390b6e159c2af8cc909aa04dc09c8d1d0a7233cc6668cfd061e12cc1ca8c0f09fa4592187c0a1199a330418784b3033617b2664c0a1065603c41ce8139168a336467e82ad0562067c1598247196a45846764cb58142026c0e181bf02ae07148784c2f80b21a162fb86ef0d020c2a187c0a10562091c04d8ccd1982066c87b40f1985e07fc02786390b6e0c3c09b8135199243840578b45190e028c1fa806900de1edc68a8c651a2e03c48c6430f985e07fc1878297216d0c3e1878137168a0e6468a436196ca14745b4430f996a30bc31c832b026e04d45a28d1d190e0e5468b82f306c21a4436f86851a0e07fc0278261032a12a41874cb5873a2d12617cc2f04020ab416290e1025a32d262ec139025a32ea608c4b3182130be09b8cd5168a18e48c78c2f1a3a31742db85670abe0c2425984d51823304428e8c0ea31f18e41cc839d072a345468e8d1709660bcc8b18361230f1a0c347c6f10d1d45fe03681fd014544de037836aa22b02bc0a7436186c20d6c672837718c6319287ec2d702992d1609b81391a3518e631c8b45231643f46789114a1fb04dc5a281ff222a42de8708cc8968b2d1487e8639026e44dc68e911522fe33d41fa8539216d45fe2db84670b8215ac2af85bd0402438415682b1090e0b141f38270a26f18e489a9115968a342e87e813718bb34541fa8135190d2d165a28639026e31748c591871a3931765a28639026e342468e80f50abe0c242b384d518b934261958529041e08246728cd519e6057c0cf8ce306160bac1798cb11a2d338e34486b30c5e44dc0c34cc981de04b488d8cb7169f099c1584b45969e16dc87e863908ce465c09b8b451a2e43840968cb8968b18e487e85b708ce11a45a7832b0b8216f4179830b0d021bbc34a83a706ae03d43df8b45233a105c8c74cb18b6e2dd6037836e969f04dc31c8c2f1a3a2d3c2598cd521c204b46584b4f8c7204dc1848c2f1a3a157c2b384d501ea2dd231cc13721fa0e641ce8d1d0c7233d4050813721fa0e646848639826e43f41ce8d1d0c72461c87e839d19c618e609b90fd072a445431c8d171992342a31cc0f5222a04dc87e839d1a3a2d3c19580970142027c17984fd0c7206440ab81bb0bd618ea31cc4a922c61a0c11386f1038a18e40dc5115826e43f45a78395014203d488a8d17055a0b146855115a1fa0e742af83990ace135409b8d1d014213f45b984b322fd2d3e87e839d026e2d3c88a8a6919e2339288ad0fd073a2d3c671c1371a3a0e642b3855f09aa03d462ecb75096614e46664b4f826e2d3c5348ce319c92d3e09b90fd073a34741ca83990ace157c26a80f5222a2d3c62e8c6319ca43848944c5d826e3194870812d18b92d3e2e085bf00e20ddc1c68b5116aa14845a7518d805a0bcc1bb80770c0e1b7c342918ca33b013c0ff80a2a33717e437886790609348619683251a41466619a83a6a32f01bc2db836f00360dac2df81ff014602a481e5087841a421a694c399073a34a28cac0970142089a88ad11516e9464e1ce918a99eb14e467a51918b8216dc2de839908ce028c1f1918f815e121a8c6c32b0615462e1068528a3130e7461750fd827204dc68d90d1025a43f2631c1fd18c5461e67891858a7233ca684cd15055a0b14684517f99aa45fc1565183848e0ac28c0c0a9072145fe1628cd2a2fb147428f8b7501e6264268ec0651a3945ee377916d8cee0c128b5c02d00f145a604b8228a2cb14e467d516385e60cac186516194ce17b42548524a2b70e5c2944ce39992338a8a9c0fd228f2674657436189fa0d828a0c3090abe15a42005125a2421a6236dc6f70db61572873c04901b543560cd803100a9190e8908642a10f131c296505d838a088a662c2d703ce08aa661c201056118f6359863c9983330c670806d21cd075e0b281d68cf71b7c33d4c7b816e4302345c6670d15318e03481db037d30be101852895b3046c82e4aa3808e077c0b2818094fb33841428cf294d301b48b24817a2ce0afa0ebc06d03ae0702372c07500ae176689086068b37013c61740fd902e090c2cd80fd216601ac2e1856b0abe16fc87a91470bb209ba32dc57514f9166e32d859b198a166c32d80fd04864494660888110d2318c8b6465b8486196c86a81808cb701ac2db800f0201176613a916503ee02bc16b916e8b37090c035885102ea166c07e909d21ea008c5688adb02ee29aa2cdc59b01f916b614e82b68b3721440d4859b0aea29f437286e70cda06940ba8243216601ac40b80530282196c84e90f500462b4489285ad02ee0afc5518c6305ae33822d6c24300d605d487a909d00462b44434459b90a206940ba8243216601ac40b80530b5a03f40a0909d21ea008c32d85d902ee) (ReplayFast.packedGroup 6 0x28c4517838d0c812dce4ce81fd14d21acc02780f1188202ac6758ce10b8617042df830f00be07cc020803f219e31c46308c5f19ce2d3e1c7810906f2245a31ccb4f0c7202bc0ff8226969f013c02190a08d6704dc0fe80f10d66311a4d0c39b210d1ace2e1836b015a07fc534804f0b7e089c31cd0c503f10dae021906483fb07f44d08ca7169e18e41b582b501e21acc61c436b992a16dc1ce846708ee32a464d80f1187232841878c9302b2066409d8c7d07ea0dac6524639934218e46504b4f934229f66488131194126860fe81371a2e33cc4ce8a7d19aa33cc0788c470b6e26841ce846708ee34645a7830f198d2d3e1ce8159033204d464383f51a2a0dae179832706d5268666a8d1b085233cc0788c47061e331c0cc86b319e6331c2e185b70b7e33940f981c71341267609b899c968b08242964ad18096010c031499d825a32da215c42b20551ace055804b00da0c3c02f8011007e2b440e04685a1e631b2320c357145918be01f904086df00fc02590d2861f010c82041fd861e03c40fe8c38861f04dc0788c4703fb02b4187806d03fa0dbc0e145e5868a018a1b7c01906c3004402f430f8ace157c18782b5026e04d45a28d1719aa339468e8c8707ea13f426a8d1506c212cc07a8b72861f0c3c65091890c710c3e8c48b44856b451c12141d781da003c8504157807e434a07ec4291a1903c60eb80f104160ac413380fd02ae438488d862f072a318a0abc0fd0bca03c207ec1d701e2082c158825b055a29a42e185bd01fa055c17490f521d60ad4320915118bd0ad607881d702ae33c407e806b0416013c86f82ad0b7a170c158825b05d20524051839d04ce320c09e8cfc82af03f40eb80f104160ac41338a6921c2318c342862f073a019207ec1d701e2082c158826714d2435c8c98c0e81e3075c2db80fd00de03c48598101004a0dbc0508395222e18ba078c0fd00de0ad40eb80f10b6e325464d81571932081c15682b103860acc1238027061e0dba0abc2b501e2326c64a819f0b6e03f482f8ca506aa075c0ab806522221a0687d832b0bd9055e0eb820f22b503f60eb85b702ae01ac080802321da16dc0ab806b0202003c01190b3056a075c07880fd0d0201945a7868521ea43ac320818118bd1a1607880fd225213f4897468183ae42cc107911718de18be859862f025e04f465d462f98fe04cc6464157856a075c0788c951936067c317806d217a081c0e181c5055a0ac40ab90ca8c5f067c0788ca703ae303c64c820f0562091c533862f0a521494359839b09521a248b18ca48c0b0e8c45142eba2ea330c1628270856b075c078856b0abe080415682b1058a451413841d781e216dc0eb82b5194233cc0358101004a0bac68b836f072e29f2175c0f1056a452407e82eb19aa29a467284fd1a3a04f48c98d1a85d703c415a9149194216dc0358101017231dc86f810303ae336c67991190bf21bc4302812f196e43d4632837700ed0ad60eb82b505d617962f285b720be01bc2af8569133a1a04342499da1661a122f2c39723150bae2db82b520be075c0788639072a32c42f282eb21660f9c6518c9b194a32546908033033e30ba340c101004a0dbc1ca8400856b267415a81d70d0242cc09d8c830a72323a5a7ccfb19c213f4680499d86120ad40eb8685216626742f2468581e244fa15ac2b51982075c07885b70d0201ac85990df0202040c05c8529041204ec09886390bca320c6348c8118fe0f8c01790f5191631640e4833b0dc91a060788ca5196a0fd430ac13b18f90ad66608309056a42cc2f2c0f10b6e157c2b4813b026218e463f846708ee0ff215accc101e2329c8c582f303ae03c464d85c30b6e15ac2af85bd192a067c29482091932057c65a84670bca32a41f3841708ee31f413a82e51922092419582b515d91796196836b99c60c2a0ebc0f101fa16dc34281d71942452468e806b020200941b584fd1a2e0dbc1ca813d1a350dae0eb8b4f03fa33920ebc6850b8216dc2df85e503ae29a40ff8c63181e01bc1b591812339075e2f280f10b6e075c30a806f20be0dbc6528025020118560eb86850bca03c407e85b70d0201ac85990df0202318c08180b1017207f465a8caf197a13f466b8d25191231e41f18249005e34ac07486150dde183406a83c51a3d32f6859813b190132be09d8c8e8d0303c46528c0f00a201b40fe91910c71075e34285e501e216dc0eb835500de0dac1b78371004a0bac84e8ca3195e44440198325062245ec34041d78bca16dc65a846706121a142b5855f0ad2075c859827507fa105c195888b11960a9444d41d781e232bc64a8ca7181e12cc17981d70622324c344815903361acc317818698c7170c2e085b71979303e07891528bcb03c42f286390142027c04d80f101fa34a48c88395181e13f469245e58d0a17944cec0a1013616dc0808023038642cc07880fd133a0e5409d8c8f191213f4640499da16645022f2c0f101fa32bc2f28a69133a0e5431c45e581e232bc19580fd192a12cc2f2899d072a32d22f2c0f103ae318c6498c5b0336179265ac0f10c711a1607885c30b8216dc1018cc9194201ac86f8101002e02e465a80f11942336c1cb839b1a2e345417986849993080c2948cc181e20e7431c4cbd80d6437c0808017017232d605180a9015e04aa342c32b0d0a015a608d0e30bed))) (q (q (ReplayFast.packedGroup 6 0x57c0bd8e07039206dc31d862d030a06640cf8f03061e35ca381c0b721cd05ee0af86ff0c7618b40c2819f026e05ec6e146ff837606dc14281c91c7d09ce13986148c5704b479646158c2a3f42139c2730bff3c3409b8fba84e71bec1b7805f01da17fc1398b731e2909ce139815f048e299c315910503760a144d045ff82be091c37f8dc3033e299c31590c7220a17fc0db81c51862446475a46ff848e09cc0af8a670c56431c88285ff037606dc14281c51ae630c488c8e5a84e7067c09b8d7284d709ac2b282728dfb43fc18646fb9e1204dc7ce46f78b5e442a37ac05120ad1bc62d791088ddf014484d46e78b5e40822f2c0510bc91b7e2da912a8daf16d462846cd80920602365c5af210914062d8850089ff16c427f44318b6610c2216c5b3085909062bc8240847f15e411f42458af209121e6c57707990f2e2bb83ca879315dc1e4423d8af208f22ccc5750b3117562d785d4851316d414444338b6610ca217c5b3085d0a3e2da828e851b16d4146428b8b6a0a2a2cec5750b390f1e2bb83c68baf16bc2eb45db8b5e176a360c04d21e51aee37386c08cab1b9c32a468d8dee1bd230ec6f70c39002636f80088c231b7c30845e38dde178a33ac6ef0d1919ce33a86728ccb19d4332464f8cea193a311c6750c451ae635d86b88d631aec35846a38d761a8a310c6bb0c411b1636b86ca8d871b5c36145e98e0617a235fc7030d891a6e38186be8ccf199c34d467f8cce19fa353c6cd0d4d179e37885e68cf31bc433c46258de218922ddc6ff0b751be637e85ba8deb1bd42dd46dd8df616ea36cc6f90b75157636e855c8bd31b642ae40098bd200222f3c5e70011178e2f1800898ab013c8ab4c538af244c2627c58b21293136024906086cf01bc1b3408f80d2023a045c0690115063e027818e86d301bc1b4436d80de0db20cbc04f032d064e02781928323013c0c84195809e06520e1c06d038506f603681bc837f01b40df41c180da070221dc5b7087510f62db843c887f16dc21f44398b6e10e218ec0510639019e0258066811301a4044408780d2021a046c0690119018e025806281f701ac07d40f980d603e207fc06b01fd11062db844081fb0d5407e465d80da1972625c043207531260279018988f03c462a4c4581e2313a621c0f1189931060788c4a987f03c46244c3d81e2310a61dc0f1188130e60788c3e986f03c461d4c3581e230da619c0f1186930be0788c38856b03c4623412381e2314a076c2b502463e7478a80ed16e704b479c40ed9f76057c78a8fd10bf63ad40768e3f1663072401a810922e503b62fd8eb51e2a1a146e18fd11f76057c02680ed001e030c598811f087e44642fb86ef221e23aa342c04d0d0918fe6ac81091a8917ee0268c668247185409185fa8c6f192c314c6d70c7d0b7e1f583d28247048c15a82df009a03b405b81371ae6396c0cf802f02be04fc79083f507ce3c7478f832d00b217dc37786290c6e299c15181ba969f144c2e84b31814e01a40448087029a2cc428b829103e52a468ae8a909663029c0348089010e053c0a6851703da178481249a5809a03b2091c9a50569048609185cf024129f628b81f29353106c82649a583ae04dc4d0c1311df526764ce8107020a37ba4cece15021239b20ebc04d03ad26060e481c71c351ace2f08291204d05ee3178e3f02f6189e1878f7282f7057c0e481b70c761b7c3138199006e05ea342c03f2141185609b8f0e8bf704dc7864361812a14aa173c517070d0ad617382b485d7005c012831c85cf04dc09d8eca85bf04dc78442b59e2a04d4773424388ce0edc21f41fd8c761b7c2fd805482af3f240cf8db682030b9c2e482de81fb017c2b5855f01fa42cc17540fd80be0804158805f020226940fe80ad01fa01b41b0865c81fb07f402f855f0ad6040413889a521c2159c0ab82b501fa0fd48c484d500ca090c2e185c1024e02b42db90f318da260c8be899481fb438412185c30b82049c05689a50b6e43cc63680fd1305055e02f89a502ad0ad602f855f0ad6040413890e10b8617042db85670b7e049c30a83f52312135403282b509fa332c6598c6119d2041c259898106ae0e344b546158b86170402f90e1024e07f40568101134a16f42df8615192232ac62d838d090611bc1bb868512d1185602f90e118b907f631c810180be080486c405f80be01ac07885b703fa040400b800f21421acc62341fd80be03c430a805f03fa1ace85980f1027630da30acc4703fb44cc30a804b0b86170486981fc8c8307e405482288c7303c46224615808201ac2e185c10b6e348a0fec12b21bd017e0fe863914fa328464f80f1187202ac027805f001e1acc30a46398c8207f44ce863919e603c462380ab14d2339468b804f0b8617042df830f00be331c0f98041007e433c0e38c7718ca2d3c689463981e2311c0558a69009e170c2df86388d67013c13080ec8c8319040fe804f133a02ac818464196e60a14359899d03fa29a407885c30b6e16fc6218c0f0c8226a44e88b31042a28bc62281f302c626824d4c0f1232626a2320c1fd0b8616f432082e0981f03c4621853918a919065348641014e01a40788c43009e170c2db85bf041a26840b18c3d03e6071c5179047135126864d0820d009e157c2b4818f04c232fa320c0f1188631342e185c10b6e16fc0fb8c330392) (ReplayFast.packedGroup 6 0x32861db843a993f459c15c4c9b81a2044264cc6c50db932562dd854b20f1324e3798231223e0a3a648d0db0b2d323e118828e991b05940de4c8ba2961b22644d0db20f1321e0a3810e99071ab4640d14b20f131fe1d5843298fb081c1584c7180d2029c0514c67801e0602632c5cd0b9e0e1a62ec447087d157625a86c30ab92dce62e813516e5317662e8ec9027a3c6262ec13b026e04fc7664b73827204dc774499d861a304402c46ff889e04aa340c03f011118fe05f89a48c7711941db84388c5f02fc07c462d8a2e0e3a242c097012a14a223fc4850b8e11fa313c493005117fe1db844308be10e22cfc0b9022a03e217cc03906fe01e217bc043068e018a16ac4530ba10a9e17c82f70ae50a6e345830a83df0b7416a85d083770384229812680eb0ebc1e9403780ea00dc0dd81ef1f690a1e10080af0596088a0f7cf0d0c5a07ba0fec34300c506ee2ff80378b3e01d40af80370376080414381fd1c0e00b478882c518fa015c2fb91230c5d07f6143820103fa066c7818f11058a45c20fec2871e2202a410082c522e23c0c100905d03f90a1e100812d050e344479a4287825a04d414d819b054e08040af82c50c4e38544ce82868c4f0b1409681350536066c1538201015e088c0e2862d02be06dc31d91210c7d0a9e5b98f6d0dfe3cd214dc12d04020a6c1538e15005a01542fb90ef2306299a153c29b18ba080416582a685373174632829b015201a409c812d0402189c7a0804d18e2034c1cc8f451e7e12cc3404c65825a080486a85f718ca0b2c79a4c5d826a04b410082c518ca17dc86a8055005a00bc5b98c5d1bf12dce162820122e23b5485d8f228c5f18bc0db4287850e18be0e28224854f31942fb8c6685371bfc7b641bb806e167c0af807516e63c5431781311df631fc2fb912303760a6c1538f1105ae22f263fce07005a015c63ec3351e351b363668c778046036a317c0a901e221440cd8f030c5e3c42168c2d10ba12dce03a8c77015e2dca618c02d066a0dfc02b85d900ed26764ce8c311bf2041c7674c77806e167c0af807510a2066c09b8b731ee63f9416b90fd198a040c71f8287038a08aa618c1030e06386c0838f228c7f068c7778ee31bf200b414180570b460cec776462fa20e079c023808b08aa18bc63e8b4e8c5f0b64115403780ea00dc3178d73015a080411482c51e2118be31780ad04020ab41628db68c5f18bc31f8db68c5f31dc31789a1025a3cd24d0d0c1001e40fa317cc770c4d18b610082c504ba0aa2313c12d026a3b3a01bc0750c4e3c546b989a10c5a040c3178e07006e0dac781462da0920b5c78846278c5a2dcc63f8c31006e04dc3134c7f821230c409b8cad1d6931f6168822a8c5b2dcc3168c3098e30134051462d8c5e18b25b9c13716e5167e784859f00ea43846384c79840245e263bc201059608a2638cf091efa3e7414288a683d707ac2e84c6388a2174237fc2cb040245c231fc2c5040208a2315c4130c130ebc32c426988e20e9a061c2ed061501d603a8fc900ea030c7da425f873a055a076c26904c615ca069c20f208d030e03a863f1e2101d607686ff00ea3e14787862b1f5a3c3c717825f1b4e030c74f8c7b18c5030e67c8cf701a6066c0d18f651fae0b1c67d81351dbe09744d28281018603042c58c5a850f00b48b940d3821202d4016815f00aa17dc2fc90ef2246178c8668a6721f606dc0dd8587091a072c14380d284bf3eb4717830f225a3d940818037839600da03ac6ff01da097c03a812d1e1a381c0af86091cb631ec0978eca8c13042c01a860898df08c41444c6986fe01da62ecc7b1bdd18260e4917280eb097c37f80ed00ea3c347038efb02be07240db863b0c7a44843048c5d1ae6067c0168059074245aa62ec30f225a3c0c081803680eb03b403a8c5d1e551bfe07686ff1e1e31a43154c6d847a191c33582b698d33c3c85d8c63826a3b7a37fc0ed0dfe3c34631812d1e55318e7868c5da17607be09a8eda83db07bc0f685d098b7126c2b942c985921742598c4bb0a55260688f86f28dff097c1b78851033e35cc31fc12d00e9097e37f8f0883eb0f1406a4157841e14aa03ac6ff02be03b44288199033e068462d8157197238546bc8f231e6a3d0c0e48043036e18f430481f504be040c03a80391e79055e0cf819902be18fc656815718f631a231fc63f1c762cc4755463f930206dc31e86090c7e4104187912d0056318c70d4981839226041878d4498b7067c62e8c5b0c5e055a62dc19f058e0dbc62d8c69826a35aa633c055005a38ea632c15f21de061412382a898c7040c03a4c6199de299a1d6d12100b1034e06980d518a60eb42f4864483eb38544ce81f51cd918fe6a2863f03ea356262fc6730b7507d601a807483e307d42e681f098bb0dbc6bc46958d2a0e9a37fc6ff0b3f04b4793425f989a036c24d80bd0ae6097c2cf827e83fb056c01881fd036d00de01b815b22e5316e12e827898b316ec33982b88dff1bfc0768f9304ba04d476c46ff8dfe3e4a628c20f055d1bfe85c80ec8c2b194432240ed81da185237dd0a90ba905ee020903e81db17fc076817b13423c52139c34515a105ee37d815f04e605ec31e860901da1bfa618c1371b851bfe31681c9026e3ce408380750072401a316c1371c7d05ee0db86ff0392381a076c5ff0df609cc02f80ed048e)) (q (ReplayFast.packedGroup 6 0x1ac07982330b6a3c2c6ff8ec7039e16ec332828b0492063c782471b9c9a1d5c3aa871b0e5601bc03685130ea21cbc3ac471b88961d2c38d82330b0215d42da85bb0d1a193c3718c53047e41e42cc81750196100c26b83d50ada12823a2c717039a1cac0e987450e7606cc285823300d20074006806d192e389408480dd1d290a8e1528cf483a71e243d581d30f1201bc03682a308aa11243f387fd100e1cbe0d983571f690a8e1498069003a003403580e10251074e1198789052601a403584530252032c3c891430c8a447c40381b305120a9440641cd8e2e0a8c0e681d30e1d1c6e285875883a715d42da806900d60a4c22981290196074c2dd864f22861c6a0e9c45300de01a42828511071a1d0a0e6c71f039a1cbc20385750b6a01bc034901b0dc61a3428285110e8611541c641cd8e561c7c2c085750b6a01a40368753080e1d2c83c86e30c8e1a3462981d3039a38923c6c5110e850a8e38f87170e56160423485750b6a143c34686e320f21e3411982a302e51e36201810300d201ac3fb8e4d075e1e3432c87ed1bfd3c461bf83731c753c3e32391429e1b08fc784c64f0dda41e2781c06900da3bfe28a81f69df710741e94ef58f2e1d9a778c22f047d1e26149806900d61e22777c50b0f7d389e0bb822f1c4e08f2665c44b19951fb603987ec9ddb356472687329dd315d415286e699b7336c2dd4ed18b0215fc3d74eb5a0a6314a730c6e30c8e314a3a2c7450e9616040bb8c531c4f193c37687968e571cac13f4e0b8b02328e2ba8ca29bfb452c3cb4dfb8eaa20040d98d8380da37f46c18107021239826c1cdfd00d201b46f181051c1533ce04c806f0562017a651d0db0f2f139c2cc478d9d6a1d623c4c44f0296049a3bcc575080e1be436c86a319451d0e28587ec8e57380404c809100de01a4006806d003e177c81f818f0e860a4c0dd82d7058e052c02f871f0e561e243b08cf303021de46c18797036637ec2e8845508921e343c783571c4e07447d64dfb8f22144c1d1878c9b0701b46c14cf3858e0b5c149806d0a2a33ca395c06f052606ec163805f05ae177c034806b0e56114c72685d10252032c282822f0af208fc32790711dd216cc2dd4d839bf63b441428f4d1b06067c7b04ed19eb23b441248f469dd314142bc87b70b6a1b62395c069003a0034036806b01c204a42e58455089207dc399822f0e5608f438981770e2d1cae2bc864f0b661cac38b85110b753b9e1ab842c9dc70eac1e447438e8600740068edf81b63b5620a8cbe9c9b01bc03584451da91d0e6ac87430e3d39162ff87a69ab31c3c38d80d10e5d1d0e3878723003a003406d8099003e063c7008743046601ac38d8733047e03cc3228e451c9a447c124828a8e87385c00e800d01b60244221814f01320ac43a182a51ab13b6e1e4823f1db3193c35241bb80d20074006806b037604826fdc06900da01ac6fd8eff03923c0276ac3b1087d3b3e2bc879a9c9f177c7274c978b6a01b4035828f192e2602330c6c50cc11b5636a86dc9c9f1ecc152881a9bfb01a4036806b1bfa3bc40858e4e9d9b07dc765c099012208a2764c4910ae53ade64c85009d6b03cc4004e558b6a1a320b9c5b502e53566034806b1a8b35146ac4e418b023952707ceb7021239026a2cd451cce04247074eaba0ea1c1a6accd591de935ae3278d6a9cb701a40358ef31bfe042c7294e5584a241e42f9c5f30dd938fe28587b09c5f08c483d4e1b88b210ba70bc06f00d638561db843e8bb300b402b85d922d518562c08233047e185412847f78fee101c4034e078b0208cc14c90829c0300744d24df98b1616a26e1c0990122089a6dbc5f10db932ae65586d89b4f33541e34d798b661a326b9c5cf05d135ae37685989ab339540858e009a8b04140838de89a57042470b4d29840a05ac0c84d2783fe348a692c5af0a16148485641738a1606cc379911f051105c60b881730ae5348e0b181909a43160c2eb4d1f815e028a68ec3351fe11c0638086e09a370eac2174d19862600a212ac04d04a9345e1bb83731bd5342668482809a2b15d486d901a9a2708648174d1199161402686c5430be21ba2684c58b02aa10642ee8d089a1717742c584191a1309e42d4425580a20fe2126c24d0aa20952680c04901c133f627e837700ee180c891867506ba0d7c003910c99f71ae437c41f5807a07d2307c06d040e028a206c3c50819035619b83c500ae183c06a4cf98cd60ae2670c4a50a26145404747098142025c0c8801100c51abe1c98ce08553081c154454d8d621c2435786c50a3a13fc2a685d4845702a40454225845602541124cf7a0e219b267ac1b30a3a3ef2679c1f303ee0c3c08f811703da30bc61d8285056933c6152901b203e4202677c455010a04aa676c6b90e1133ae2ef85d099d3112c1e940e5817203e206fc0e5001e037a673c51d0bad339627989a899c70ec41e94ce185ea0c7266dc6230221336628a85d099af15e436e4cd58d461be2666c44507620f52665c3af227533261d883d8851b0a741464cc78a1a1b62662c593080133062c9826e997f0ebc1eb4cbd8bc211f265dc22f053e094265cc3af07a932de32f9071228532d622b843a9967188437c4cb18a6a1752657c459086132ae35083c8995315f483c4ca7840e0ab2652c6e320f1328e8a583c90a9e41e2313c4950c4d) (ReplayFast.packedGroup 6 0x1cf4665872d0e82196c371869f0799351e1958d468edb067c3b64d4780963574025804d1a8e3bb46ad812f1a913bb60258d51009a012c6a38093027604bc6a98eed1a91356e23b83271ab53c6e24884a09b3715b42b083fc9007200c6cd4f1989ea124425244d3886e119a267c4d30ac2133a77cc4511971384e04981549c0b381477c81091c25381608581051c093c561d78f0b88a20f6277ac57d0ba93bbe28b808507213bb616381549dbb0a748474edb85e60d6a6b6c017213134de3718647047934d669a8d37021235b269ac10b020a34d2768ceb51b69267600380011339337666e841b0e493b3e66e841b1c9e1c92763c0511d8e3ae619583351d713b1e028804b1aab355c1908d549d8b106c66e4eb586560cd47f64e958b1a09dc38f4e5b8b16169a727c3a50e6931b61178c6c9c8b086c15f4e3f80a2013c0258d931e9e06947c14e17864e0cec6c94dfb84361e82679c09f00a201346794cfb80a201341d783fc99e70ff41db846699df19e418147f78e221fdc38e4cdd84aa027c028804d08ce162c1db83fc993b177c6fc4c97802e002c0704c858b161c7a627c51f0ba9206e14f86cb10270adc406c6730e15200e0cc8dac8ffb0a5467747fb8c8e08fa3fbc1830e6d1fce04e809304511fbe22485d08fdb3a846a781a31d091f9e76c91428fcb067c0cd8f5e8fc7145425347dd892213423ebc34700cd17b62f681868fab04d409b90828fa7112409547bf85da0c8c18547bb81c2036c3d8c45307a50eb61d383ad0d311e7e01f879e8f57415418e47a787360c721b0c09706c11e960b6818e8c770ee417e857286c7111c1b1863a8f3f029403147958d7e19123c8c70d0e5a034438c478f809e064400f80a28f1b15fc2cb4787875e1e062c985728eff178482c477d808234c23bdc54f0aa23b6a3b8c44f09051d961db84390d5e10023b0c50708b21d842ab854f09fe430c2ea406580ca083c292476188b2141c2a687508eb715f42cb474f89221d3a3aac59307ed1d4622c842c8b53146c24584fe85ef0a7c15c41738e461cac04d809902e61d943b782b10a5a1ddc152851f1fd505ce0b982f7006e1ebc3a887230b6a0a44034806d0a2a1ec40fb87870a0e084c2bc86d485ef00dc39185b5052201a403682f70a2a20440fc87950a0e05d42aec5791d690bde39182330e5600dc0b987550bbe026400f818f0b6a0a44679809b012201a4010801d00da161c0c185150a4e1d6c0fc82390e3e16a417b84f309360c742b983a90ec2146c2458cdd0ab91d863ee875d9b1e3e3c1928f908eb7162c3aac17301321c8c01b82910e56026c034806d0a2a149c0fb81f9042605d43aa47599ef23e4c27e8f9a8eab026400f818f0eaa204c3d987731032060c28d8f9a8eab3b442cc86e30dd2191c31a8c530f0e1e5480b87608ea3146c3d841738e56135c0b987510e3e1d543abc81309ba1dca3a8c1730ea21d5627384d90edd1d460b987510b161dca3a8c4d709d2137440987db0e9b177c4d441738e461cac04d809902e6162415887510f66206c152874d10311d4604d809909ce1d943bb82a50ee21d36294851d1fd51d0e248831709a105ce39185b5006e0a44034806d02e615d427385150ee207e43b0850702ea3ad20b9c72b09ae1c7c39185b5006e0a44034806d0f6608cc28a881903f21e6c28381750af205ca397c5890e3f177c2d341738db241c411e4037806e05cc3e0872b0f3e16047008ef50aea1dec777806b0dc61a34642813519390a8e76e8f8104923f0a0e6cfb71c7a07247e64173806e1e7c39585df0e9a162c2d384ed0f761dec04d8099012201bc0368767044e085c0c18f851eee1efc29384fd1f1500de39580370bc2073c38f81cd0136026403687850562206c29482a3103100de38f8233039a1cac679806f00da00dc3c287431c9a200c0b987ef0e5e20620b9c8190f0a3b3c28581b308a239344018173192e393c079875b05262d3a3a1c1cd006e1e1438f87fb10321d0c40d474f89de127a3a1c57704661cce15281728e37074471240378e5601a42ef80370e661d3c6fc871b0ea6100c3a887430fe61f5c3fe87e707560c041e38e370d3a1aa41bb842c8e871cac2ef8753006e1ccc3a78df90ea2100c38d82930b6a33cc3ac8757073e1dfc3a187550fc91d5e3be87d50eae1d561d587548eb31f4c1cf87e28eaf1414816878c8eab15dc034806b03a61be40a086a30242032c1e4474f8bbe313a399c72b0bbe313c2ef872b0e661d5c3a983a50e9d1cce3958091003a003438d814f01ba396c0798732806f1c6c39587550eb220042ef874d00de01ac0368037012200740068429189e053c06e8e5b0e1d1d662ef8759189e1c5c0d98091003a00340a780dd1b061d5c22c875c8eb3177c048801d001a1e04627814f01ba37ea3aac2930bbe1cac04c80910562089c1704753883637e23a8c4550e891d3604c874b803e063a3a2c06f00d2144c1c6471b8bbe1cac04c80911c2e173c22482b1029e0b8a0e9ccfb08e5073e20c8df8839b1cac700806f0e2e07340e981cf0e9a1eac38d8e450f4a38fc2ba85b501e60eac37986a9085e03cc036806b0f6206cc09e8ec48e3739343d380f300da01ac78581b30f61073e700872b0e2e07340e987450e36073c2878e4d0f1e15d42da85bb0c9e3bb48a141cf8aea0264034806d003e)))) (q (q (q (ReplayFast.packedGroup 6 0x42de2a790809903051c41a465f8cbe15f464050ad852233aa854c59f0901428615e87e08f870af43e1509b9e32129a84ac5750af21e626fec02500260382364cdfd0d91421e0a082b8a10b17742e84817902e41e2367c6bf0d9d420e2c2829f0bad41d617e8b74a0cb163c26a50618b62122c2bf86db204141762da8e2f8af238ba82cd143211a196a80bc2fd093d322e55e90171585320e2bf8c8b0b511d462be840719061d4282bc4d9189e3e2e7c58706a097101c2048bc08f1b13643c6504789ca165a81cd0791e571b8c323869f1e5540c62ad83c8a05b34dc2ce502b8c923bc2813c5af1ee540863718598a02f405c5634d478d1a1b6437190711a8e166280cc63b16e9132e276849109953d367a683c89e7b13b479e4cd599aa0f2a627c583189d405e3b08abe899716242654ba38a3e2e8a805c5391d65401e28f8c009ff341c41224ff781a220e23a8c3ab0ea13fb61dd85729fcb03444134fd781d60eec0644fd199ee0afa7e4c2bf22ce166200cc019013a070a15dcc5f05753ef628d8c029f7714fc15f4fb58e0241e27d6cc9f20353e760bf84a49d5f3a9475985d31d5d3e2e8a5865a9f0b105c1a54f7d8cbe3dde838823e958b15d42bb8ac49a43147c6904f738d1a1b8c32d4f6d81a220c27b2c29d0dbd3d8e2d7868d0dc61d6a7acc5af1e9f15f46514f4d9db209127a3c14702193cee06881471cdd3cae1e48f278ab608fa649c5b51925336e2bb80d119b53c8e2d7857d19113c7686d859c95b716bc2d88ada9e2f101c4414cf18b0a33c277ec0ab00cd1d8628e87608a9b141c2a64efb8402347a372c02d0dc91b9e2ba86e68ff3112c77d4035806a1fe2777c4551ddd3bb610190388b53141c2d44eeb853e1b2a4d0c0ad1341179605685e49dc3005c84e804d009630d409a8c2e839f17740e74e3f896617b2707c41300e9382606582448ee3052c3b84dcd82c6063a6e5c1ff032937060b181929917322c83c4d098ae209c25a2c2c71a1126761cb8b448bdb26742f64dbb9ffe401427e8fb69aef143c52a4d2b9c1e3c5a38ac7151a563bf26b8c44b07a92f261958dd0978f2f1c5e4851b17952f1e28f851d178d359e2c884910995278626c84e713c11a0605286809ac70ec421d4499893200a21adc2ef06e60d6a3d3c4bb0f4d1f5e05587d689a70e542694cdd817e4302292c58f0995148e29180a10a4917ae0ff819085f30bb417c85eb0c0d2d3e0a7877f0299202e05687d690131cd42038cdd0e7911e62598186879b115409542bd879a0af41958d66879b0af419583cc88ef045c04443cd88f211dc15e83cd063e20245a7880b08492d3e06580930096005c00583af07b2114c2288445029e1c3407f80891a69202e02585a31b99202623c880908321cf2404c4e508f2100c1e682bd0196332c396859d0dc61a7c19083c700961cc422f813d1b950f1e1d583c68fe711545a747f18196332a3e2c2d105051ea621b80fe8e2b042c0828e0888f311e478e447b8ae209d223bc04b08f201346b1813d08f611e402582bd06523bb4027804d1b7611dc1d28ecf10121f143d4826b052e1c523e2cecf1012012c0268d63009e363c12487159e12202a23dc479009601346b1812f1ae911e619582bd8fe2014423c82bd067a3fea15ec479009a01447708d7108f60af423b813d1ff10af623c80511ae20134770847b09ae100c0278f911d9e0e944048715057a0a5c124826b0f510af60288fc702823f8c16587c5057a1db68b3859c8e2b1fc40288479074a013c3b68f9088f73cac3f844798fe201446e88d710fe20f34065831f012601446e084792096053c2298ec688f31fc40288d711b82168c39e85750806135c0258c41012611e423d87f30ba20b4c0a68d77052a40f438a87210b3a1ca42da86e31ad3144434647f38fe235c43f98711093a35a2709c219057d374619a833d2015370619d8f268fe70b5c3f94d778126384c0a6847908f6047608e85d09ae31fc46b88051066a3cea6b8c7f1066a04bc028804d1dd535b6223838c9ad33c8c0288e3f03363d8a3f8c04b00a201346b483cd1b6a1fc46bb47f9821601da3f8c7f11c26012c028804d1ad20b1c09d8dc08fe3014402587f11b9e01346b48477027a37423f8c04b00a21fc41e28dc68fe3032c3f8804b00a201346b48d6d026a35c23f8c40300a2013466683f908be3b3c3f8840b0ff13cfe24f8f398ada0f62790cf1508493b1e1d783d8879b3cfc028804b1e8e3cfc1e68051009637346e383331ba537361948c97864237321e6c3cd08ae01347638f21192e0c7c02885a320960f3c79c4f479b6a3d161908db29e870144027858f09a1359e026804b0642359a64bcf21192e3b1a7a0c58f08013cfe19a832b079a0144026813d1dd53cf6248849e9e7310042c9827e85a30b641684f2d80a201342b6856108013c861e6845704a93c7e2cc908d047d3bb60288eed06563c821e6cf1f06560f3478f8f2b86760144793c33520113c8e109819f1c7d3c8619d8ff69e3f0f3478ec05100963c746e783311b8d35de0978d769e3b012c19383211b913c26380865a9ddb01440258db5064e36e2674c3af19d13af66b58ef09c9f141c82940fd81fa310a1e6c3cd192e393a6adcf092285325e2088c969a8f154411f43cd9c9e351c028804b1aae0cf419d833500a23af475f8ea90b46) (ReplayFast.packedGroup 6 0x81c0e146ef8dde0ff217dc2fb06cd1926324823c958b15e4562524f99e60952926c20b032148861cc831c94db4884536524b8b0a32ea915cb7905322ca282ac29d05710efe22483bf01ee41548df843ea0ab1124915843b06d203dc82a52418b2236ac2b95233a46649027c3c29d15bd360601780569a4b15dc69247e59f0e36043f28f4a835b05dc0d64b3f88162cfa924c17718a5491e04a82ac9a4b0a74692523f84b20ff2910cc2903662de2644c575164a32226d5c2351b550fb6027809d24410f861f683e10ae541862ba9060a46f0edc9154f87a47e48da6d5c237005136666d58f87035636626d5c1a1034636aa922c20d0321407e2be901ea48715dc629850920a5490659c82a515e948fe0d281991b1d48ee6de8bcd9f9a067c7cc43d588a60ed401480d707a92eee5e6923b1775324e2bc8c92a47b101c5704b7b96f62dfc5c98405173d2dee5bd8409080e2df25e6cbcd180e1014610523b8812101c5e25239853222aa91bcf810fca369291acb2f054a2bba919c29f053a2ba2918cb9b08b22e7a917c44f210902ee05d80bd0ae548b6276858909a1487e90f8f8103463692316c4550c5948ae224843885ff0ee417f5229846208bc57252279cc2196a912c0b9024d488e14e8d20a4430134156826aa35b166432d91aca43f06840d58d8ea43b14346514bad874a0e8c5d6521b84361b527c5cf8b1de948662c784cca42f26941fe521588ae3baa909c317082e0d3a908c5af0b623012907c29f056d483622b847c901b20342eb520b875e4822888c68d2221482611792072195465e8ea9196a40f100c8fc83d4a40b18ac52444998b1e15cc24bc4970931480e2ad842e9f6b15f47da5201882632e28ffc217035d47f61dc8497217945de8bb83a68a4b15bc29251fb8d52346a652c5811949472e8e58644a38b14748e251f9819641ea8fbc0ef024947d620a8cb8a3e713c44d451f18aee074a8f7c54f085d40c636c907b0d4240c22d5c41b0b55384e346866b1c2547b62bc86f70aa241ea8f5c5830ded296e2d985b114b547a68f282b88cdf19bc15b51e7815604aa8f2ccf7047d478e24585870a3612d60c184b48ea709e43a951e187f60ff41cc8466a3bf0494093804501c1477610687a4a03f41e480f85d68cdf17c433746c98afe1b242d451db89ce26fa8ecc355070d475e1dc831305fd3c8e2ba8f228e9b13cc3a651d5872a44da8e9c2170a8547461dc8572a39f14748b251cd84321b528e5c6a9085d47262d985b117b1471e10c8542a38b146c60e51c38b5e16c461451c18d1a1c142ed51bf872a0da28dec5b10d192ade2488ab6a2db1494645c20d031d2b0e117907a8bc7178c8b64abd8922128a55bc3170a49291e2d890ca94332864288850914a928665e7850b148d285650a8ab714312ac65588abd15860d5c64550238756408a60ac5b1182946ee64a864f047a15542a88c889c370eac70d4d119a2216628dcc5b30b622fca8dbd05f07ed46d62c285d6a367139c26c8a0081031154289808107212eee5ff840b177535de2838d76a363085c0ea51af845e16041274b7b96f62e328d6c57f15ad2dee2058b7aa35723d4464840511c546a68d48407081623028d4c8c308122372392c2bd0e492c962be85810afe2c92554c3a3074a2aa28d3c5750d194696245851b0a012b262d985b11591468e55a83a1155526be27284e7135d3c762ba8f1c956f144455b41bb812205540dd51a182aa049a8cfc069072141ee2bc907aa32f417c4d28400a327049409480a702a946462d985b1182532563768c94a31f0bfc014518d8afa3c328c5c51d1de91d861ab8760a3134624284850b14a54626535851117d945162839144a30b13942ce51838a0e143c52d518189da16aa8a0c507228145f62878a26a2f7204c2eb517382ee08f28b8c49509221eaa8b2cd0d0cb5458e2299131875e44c28b0c5130e9d455e841829f1025326664c85a8a2a741440c0515181a23d1a60ac5af0b6630528a4c17721e1432e2c090ca9b4f16cc6d351478d1a19ac15f51458a1e29aa434c50f10d14506286850f149d44fe2be8581164d3dde7bb854b0aaa3c3289dc14708e544ce2018ccc8c3f15e430f862320e216ec2aa823ea26310541e9512f8b621b627bbc5751eed44b62ba8c88992315d46484fc9828e3f22895c40300e91ade35b9078a253032c7784f77a1961b642a88f76a243432c2bf899297d315f42bf8be8a237051c17b5119888a0ec402483d8a21f142c34650ed8af21a32636c29f18d9430e87690c3221d01ee22a807a8ef303443bc510b8c9e442a88bc18f09a14446382910f8a42160c2ea4da78756369a652c22f0db63292886d0712217154411e5109828e40aa34dc69b0dc143fe2d7857d219543f61db87549d93164c7644da78aee369a69bcd37203543e68188240a1ef106423e50f5828e21f2879c407219543c6117823ca1db122c29084fe942b142c2848a14a1d7101c873c0d12071438615e87a2a1b7011c0444e75845e39d286cc14718b1435e10981f2a1ab101c81cc77b2071434e1db8cc4a0570a7c81550d18ab60f2a846d08d0b2d39d60ba823c9cbf397c73a81071bed433e0778ca0a19b193432786a30b76154c1e550cb8af23222864c2f507260da269bc22f1a6d431624890bd8b1e15ca85dc06f076a0f4a85cd08d0b39)) (q (ReplayFast.packedGroup 6 0x65e0e481cb1afd00de03580371b2a065c3d987cd1c021f0414c8d6f026a35920cbcd95006e135c26587af032e1f223d7c099003e12442c491168997365426587af032f026404d852d003e065c4038d928f5f026404d852d102a1ebc408851d053e3712265c09b013214a42654807895e35f2400c29d00da086467a8fd3100e1164400403780d201b401b8515052207da267c091002a026c04c80550a52133a975c06900da378c6ef81c71bc9367e04d806f00d6162c34985a50b8e495a6cac091001a40fa3ffc805102220543ff87610fd535f604c809b0a56026400f819700de36540368d7d1b3a12ac4084d7d9b1613f46ce4d3d9a7a35f40e88d9e9b2737542568d92a517147494552e9804e009411c52e78a26127a79cc4511e724a12972c5b10a121a3262ec01922fd0ef601283bd01f23172971c5b716c93e7628a8f9ca5c307e40548088a5bf12540be9284a5bb16c4283912c901b0a744069054a5370a7494d9054a5b70dac17452d991ea4b5e1d188d6a5ab02ac56852d390de4b4644780d110454b3e05980e8a54716046b590f09823304495252958296120285cd0e30ced40d681a92a4993f160464f504b880e23c27f4c03d25453e9611881b3051d12d62c384b49dcb3e6477282491fd13446245851b09b234427c4d07d03593e0e2da902e85ab0a5416a4f518196450c20190b89c4716cc36c4d878a2a1282401c39d209517ce152858109c2200c2f9865a9007060c94a421d843a200c6c3421d843a067c0cd8f68843b3d440d28f8880f33e947c180791c4500c601881a504394b362db84450ba14b2e22c8ef4a593110c22780fea58f172c2e781f6a4e300fc93852c5889610441e952c3854a08cc14452c18b021e5a807c39d226937fe2bb857910f11d2e807874b1bfd4afe28984a6a57b02e405e843aa3df114c1ec500f821637fa7e6cfe3095e3e327d3c03305de0de48cd80589f4308240e14f719f423dc47e681991f313e867d081a7033a3e027d0cf5f03423d2a77bc459203a1aa48f785d49cd715dc3464e119c223e842558fa69c2312bc256900e9c07380c08481051c21380e701810b1ded396672c8dec9cd337c472e81071cdd395e72b81071cd1396673581071cb111e66f58de11bda0564176832308f137fe70681051bfd1d2e0848ef280ab1d2c05140318062015295dc5150efd190e1498126843b190c10e40bb8176036a02ac1a500a94ae686f8c2ea56f01cc43552b5880644b2959c233051547b62d791ec8c1719fc30552b180860604957c515093d4ab62ee8486a2b312448ac420582d608140c74dcd9b9a010c04a903ea2df02b48b752ab80820382947c0ab02a9204e690821b102549fe45e88f7028e20e292ac20322d240ca134c32704d146de106819488c3118423e4ca58af23292891c4031a6d16ae2ee927e85fb162c2d542538ada10ec21f82fd237d093e127813b04a541de1ca8366a04f219420388609dd3147c26c8ee89d57339c14b928e99fb15d48134cb18a3a4954172821322c92f3682791b693d71c1465846938bba108c2d2463da0ee10ba301c053243e2f321afc4b3095a3fea0dcc5070a1a27aa0dbc5851d561b2a08ec11f023901e627e837700f20724001800106ba06dc31e869280f30ddc0e484fd19fa01e430191230cea06e4079835ea55305b40c952a780da01a40f8875ea54b0bcc18542cf817e1ea206ac02f01a90b0e16782c30ba14a8e1768323078a0c0a94dd29b0cd5358e2228d62a31b08c48c652a1a0fe450a94fc58b0f954a7614c9296a53730ac94b47bd8b6a16c43de529981a23bc2894d12907ad4a5e118828aa52b08cc127529381de1b5a84ac09f0826095467184668d6f101c35b47398b161cf42c787370b16425426c8741204e141c39c4cfb882633ea948c56f0ac209c2916c49100a2013c916528f84260b82946c5151e721292945c4e7042e143c8b2528982e2070a93fc58b24fd18b6042862c8ee317843b852878a2e3e72942c513094949662219258a4cb145493251558b5e3fb2671c44519c51f562ba9154871704b43ea43898716172c1c4447989661bf423c5283866a00cc02b5281808642227e8cfd1228549fe20c85a4a4fb0104031527b81a2450a8f2d09120e741cc8a14c9f993e1662825c2031a3d2fae8f290549773412c5dc840b17f51d6e283850d17d51c06380875a843f07ec0fc821f038538c603580691c6149e6035806f087d49de3578386a4eb03ac6cd527381d609c23dbc571198110a614284290f6d49c6052808aa4df124c24f526d8ade158413746ff8526052c37f526b87560f2a934c4570901499e14e8886a4cb12540be84a0a4c704ac09380b91a01498611b9098a45748ac5d451d18b264742281c1b30a0507560d981d4a4b3117c6504795836649243ca8500a34308c492f4fed8b6a16c45bb4faf8b6616d45b44fab87660f627b3c551210131be0d88c6e9eb7163c7f64f578b9204aa38dcfab0e363d5a718c091234138a62db92589c3b38747d78e3103963d9a70ece1d038e07447144e1d9c3a07247ad4a1f853e0a7450f525f853a0a2a92ec28304d9496e14c8a80a4b336ac3c0c3b70f01495e121843ca4ab0a5c3734c69807231a2633c02318cd494e1b3839507f12cfe59f8b4308122d6259fc407167d3d8e2ba8f62a4a30db424984a4840f) (ReplayFast.packedGroup 6 0x1a246ec90c703ae091c18781591bbd34fe1a28efc82b305640c281991a7b379c7768de484cf37641338de89a7704bc6ee4a3b827a04e451d8dd89a270d1426087090639330602580ad014518962a08df480f333d402580791bca04c4099812d1bd237cc3128dda98f30f9c6f8462580d614e46fb848501a501e668b880b1be209a403c869882d705ac0b181f11bea344c312829103f2171463c82c51bcd31e66f48cc105c518960b5816322de07c20bcc4791bc21f5c6f88deb1bce0c3c8208ddf005605640cc87bf026a1a0c34491050c4a431c0c28247049237a40bc82c70552378a23cc18b1bee083425e8191002241020c5c51908f237640c586fd8a7237920c5cdeb0fae37c43df8689218e0dac6ef818b03fe1bf20c5cde1096605640c58de704920b5c63c8de888f337dc055830915e23794405836b208237c46ef800d08f2028437ed17905ae379a23cc04b233a45fc6f084790dfa378a69ccd131a6b15046f24d139bce344c10180ab206d344e29a8df699eb0c846f54cc1827604dc6ec8ddb04c218fa65bc2611bcd096e12d8de6992f067c1958e3e98a310dc82f4b45825e2d125f5cdd907ea37ca5b9ccdd1bcd2d161fa8dd895cb10dc84c49a19bce2b946ee89a5017e26846ed8de5026e37a41638c5115e314e46fb4ae5825a28ee31f8dda934318fc6ed812d026e37746f480af16891bf637e8df5033a0dac6ef46fd8e460c7c6f583451bda12cc17686fd224e091c0eb8ddd1bce26840dac1311bd105e60ad81c702f206d451accb7252d28ae190832b1b9128868d491aa943f102c46e4819905a20c42038836902b20545108a2b054a28ea40aca1f14520a6451a48118ee648e445e47738ee6225a403d233245520169198805053a1cac14f923c900b48d4203880195e20a9459947ed880e2a7c20380d112b11fae5c9895f01a22a923efd02710d51f6e3b788e48f9b164c1fd47c990c2207c06888568f8311541c3474b8e9639923d9c37f06e637ba3d5c01306391e6e41e884901a220723c1c28319811dde90f923a8ee7499c444476f9fee22123a3c19d03463622395c29d053e2b9238bc84d1086051c40e401f88ce007c05141a18fda06846af819f1d21132e06280f883431c5c0d08d4c843b08743a384cb0e5608743a384cb1afd1dae1e2832311811d9e14f8f868ebf2c5c5b0829917291d5e2c584150b491d1e10e81a7035206746c6472b834235ea393c32b192d1c8e05680668e2b0344868907a8e270a747c14603828e42422e9c3af2179133e068907a84af144c12b44298e2a39a220ec74f0b96383a00ac01509ce1c4a12bc451233d065e2ba914681bb10746b84015802a1cfa00fc5b7013601bc0359256802b0054010801d001a007c26b82570f56106c4d485c700ea026426b8015001a008400f801d04ae1eac04d841b1352177c2de8d9f032e133c156809102a601bc295806b0b8e090c17e80dd1ab2180c214927f04f21c4c0c887b3207e1c5c6cc8d610ba6354a267c5df0e45095e0cb809104ae003426784d702aa01a40358121003a1c8c826841501c11c8e2e385c91c61095e2c484d704ae1054387c5a50b8e01d221ec06900da17142e481f884af003400e80dd099e02440cb8589013201a4036801f09ae356430182570b4e17142e482290e8e1c3a12bc4cf012202641148256885301bc0358e671ce2392c2148e6c84af133c13c8197001a007406e8d590c0610f404880631866005400f806b09ae1c3c0c08f030b9241341f583df07c63b2412b8b728e2f068c0d58e848e1f01a403681f10e2e0cbc97546038122054c6c1870e899f135c74a872b0e5d10f618b8014865f072c0e48e7a832f135c2d58757002a0c5c3ef84e90ee503c62878d1280ab08c45f5403789ae0cbc6e84015806e02640488197099e03c400a82291e0500563898015099e024404c8223035206ac006801f00d6060402a8f5f1e02098409a8ed281e31c4c0d481ab002a1634267809901220034036801f00d6135c2e485a70e4603c4111818100aa3c047aa825b050a3d82078c5c9052a02440a6870f001a007406d84d700d201ac3d7832f13521c9a00ac4cf04f2005202ac0990122003400f82230302132a00ac0150136024404c8055099e135c1578e5b09ae03c404d8099012201bc034806d00d617142e385c90bba14a41218229087a07dc3018091013208a43b587770ece20043af44cf89ae3a54395872f02e5132e0d181ab03523d220cbc7c10ee620642d880370352141c2ae879a81c716d40a3914680f344049524037899e007c04c81910f9200dc04d84d70a4e1d5c2c68d9501c61a4c03c876f09d21f6a071c4d71b2a3a5404d80990a4e007c0c8809100d20074006806d0f9a1d14963845508a2054c0c080e3032e132c3c147cd803e02640c88079100a0e8c3f5407980f21f346ce407980da201c0378e1100d201ac25684ab00f23c1a403c807095a12ac7bd48079f7e12bc7bf47cd895e37523e4c4cf006e1ece04c809109ae08a474a8756899f00dc26b84cf1acd1d1e0fb8180899f026c04c8528806f135c2678036899701a4036806b09961ecc2578da31b0a1d1c6ab47b380d201b40358d8b1af635343a3c1cb1a6a1d1a01bc1731d9600da3d7ce051cb1132e6a184af1a7500de01b80990561065e034806d1a7a065c69c81c71a7d))) (q (q (ReplayFast.packedGroup 6 0x2dc90b4d5789ba478a6a1c231048109be13782710416056269fc415211532ae2bb8caa82db05b49224d3d8b0234ee2ba914e9a7316d411986da8c1715e42d7868d0de243fc335846d057117d62be823118a633d4324864508da17d203bc0390606182c03b4d35846216bc2e792069a6719cc82a4d19836e1c146158d189977161411785790b5e1a342dd86530cca32ec68cc13524bd33d67308ca89983102c6544cb781b2463a659d2871c51325e25e91b68eab1f343aa80eb1a3131e6847870518af30ac355920305152fae03881c90e352e0604a814c96e720cc5a2c8df01a221fa578c391088e2dd41c4434b87fe0d2a572c0590bee43bc5338a61168e0a7c5954a6185320a945c04a3b88da239a0a9c09102a526860d9825a8cc3140433082889007039470a478f996642423b9c0b901fd1d1e0538709808a022237ed23316511a266d283351f8919be0218d308c6316d489646258af240ba307c60f1f523dd40cd8dd68c1f1d1c6ce81a91ea517b693a8626898f124427784a28977171c1c844798a9e152c655439d852a0492196c57d11dd0cae3378542861b009400980da861729841d18a5085530d0426086ae8537412c46f407980f238cc70f81c71c5509b62e285cd05c1099e46688d1080e235a12fca2b066a373a12dc5072349083e28a84a483fb41fc36541b5a0a645220c5c1b3258505e62b7856104d905ae39c924e82bf083c05141578ee6204414f82a5113103a614982e4818f01040fe407980f23ec40e58f6880f307440e48f5c8007171c7ab400180f2000c6ec80011a760b1c6f3400180f2491c000407980060aa202ec41b0505000e4d08001000602bc6ee8d610369000e0018ded1bca150429c8df51bee12ec0ab4003800617dc8718cf51bca031c6f080791a66067c877805d0616001c0c58184800701744d28de5018e378412380791a66067c67a825b01d2000c14d8630818f017465b89a4800300046f6817900f234cc18682671bc2067c0008ded00a2031c6f4860f1bc605ac25490fb21de17dc0af8dea82d7031c6f4830d02d6376409e8d591be505ae0008ded07ea05aa063c001018e37b20afc033066a016a063c13b027e2faa000c309061a099c6f080791a66067c64b8001065637dc2f684a9018e378c0368209014601346ec813b04be37a2063c2671bc201e4699830d033e0cac2f684a9192e37dc184800102be031a12fc13d04be37ca0afc2671bc2057c03c8d3306560c341338de1033e0cb40c2863121de17dc69f800305350cb609d832c84cf0c34133820d15e1099e186821304ce34d46fa4267861a099c25e8af084cf0c3410986fd04ce1e3a186c30d1bc90cb612389a11bb10c3618682291bce08046a1430d9bce0b146a1425b8656016a0bcc39902d72dcc6f9415982da064203cc07909521a2423c81591bc901e603c8df50c4a131c6f680791bea05ac6f084af1a6a05662638ded04b637dc03c8df5002a05646ee804b04060cb40518def06520e741798df3061a11bc88086991a2e0e9a0b5c25b1bee01e46fa820d248a1a240b5854102f11a2603c8df50c4b02b469a44c784b637dc69e8de508f301e4312433f80c61c243d5425b968a01e60ac8ddd04b605646ee805d026604b46f98ddb07ea37b403c8ae51bdd0cb61cb8203198100066f68de10a7237dc1cb839d1bde37cc67a805d026604f46ee8dd902b234cc95286890d16431c300818b0001099e6fb839d1be628ec09e813f04cd0aa663c8dd88317091c4d2415796e637cc1fa81571ab237a20abc13b1bb1031e0ab8de880bb01741548ddc80bb01746f6818b1bc233d40638df71aae37cc19f81591a6617b4254832d1bb204ec12f8de8867f031c6fb818b1bc2355c6f98017003a0aa46ee8159100634cc0cf8de485530cb412d40c7865a376469d82a90a72379419680c71bb10aa61968dd9055237dc09d8de904021bf2154c32d1bb2083c63c418b83160cb46ec820b18f1062e1968dd90046063c09d818a830f11a41d340c7827637a46f382c522f102c606280c7099101766b28d3308f212a40588247065a37640128017003a315c2638de1049237a46f3813d025e04d46f98ddd1bb60e6416380c5018e0aa477d8de31bca057c0cf818721de17dc02e831f0dea0f8c19f8df4898f11e405882470046131c2608c551a71359623c8317001e34c223cc479065a376400b801d1aae37cc097813b1bba37a477d8de51ab314e412f8df688f30cb46ec8399027a37ca058cd571be611e469980b10c3217f46ac4d57865a355a6acd2831bd50006000805881d3067c69f800180020612058c32d1bb202c40744c79827637a219fc33f1be10cb66ac80a1012a02fc6ed8017003a04e409681371be637746f480d302b23bec1058df71a6637946f0819f07ea37b471f832d18f135666ac8de901d60ac26b0c25d1bcd356605f81371bb5132626284c90ae52dce09e8139027e37646ed8b731bd1355e09e8dd89a8737a409f81311be637740578de90276376409b8ddb017e04c46ee82d702aa117c84c4d3f833e016269ec39b0406330400680150bca37d269ccde51bea14dc6fb4b458a6a37d223cc159168a377212dc12f1bb1075e19080c28317096c6f44179844e37920acc1591a7237d20accd3f1bda062c6fb8d3d0fae37c46f584791bc2062c6fb87bf02f2) (ReplayFast.packedGroup 6 0xedc2e78439052a32843178cc507260bd42c982910b9a0c74715828324d911ce32f91a08497170c2648274841706dc2e78ca1052a132c3c0862f0b260a44156820b04e20edc21c8cc507260bd43e6849100ba0c720dbc1b708060f9414a829104961b2c444847305320a7449f875f01a240e437e841901be054493f82791cc911ce2e785c908e605044e5845f09052bd65ff814712f9272e2398291052a49fc23988890d960a4414a83e5036e092c1db85cf1396051c57a929701de10ec22b8d1910452bd614a86cb104630ac33586650e16363484149cb912604cc68c447385220a541f281b70496222411886cb08060edc2e782b90cd619c43238c2b0d7208fc94b80ef24b210ec22b8473139603444c78d19126d272e5ff8d19161d2226444886e925f360c654488985220a541f281b70496100c4978889110924be0db892f0832220a497c2950522054443e8295104206dc365814705220a541f2824b05320aac13c8f2e8d970a4436588729113161415285cf1f6a41e422b86e3194230ac94946cb85220a541f281b70496100c1db85cf0d960a444448291052a0f940db824b13962bd420c8ba9246624ba57ac5cf13963284077829507ca0a440db824b05562bd45ca89611fee49fc5c1d0731af52bd614a8291054a161436b86650e16175c28c8af496ef03444584af581be09e45778eae93970a541f280df052206dc12582ab08be09e44e582a51d4a2bbe7f288b0939705445ca8ff71c2124be14883e5052a1fac57a82310b9e32840778f7d25651b2e365892f21ce2bba365c58120f2356c37186e11ade30ac80e82a50dae32d4365424b8b9e380412588988dbf168c739424b84961b7c4384887929e2d848758b788dbf22ac0ee888711464424412424b8556100c20c827d049629bc5708ae9087f077481c424b90e2037c11781dd1c8e3a94125829f087e2de20eec82501a2227a0dbc3e5052a0a444e581b703ba17242e78e0d0dbe2a462838a908dbf07f42838b77110244244a541fd8a0e2db20eec507166d06de4e582910b9e0a541f2850d0b9a399c5d381b7054a2e0c54c89530dbe034422b81fd228506de4e58291052a0f947338ba7054a08cc2e782ab076e17241de83631c1a39b40ee856117460c746cd81b707ed2e8e14882ab1cda148c2e48ce504f63fac28e8ba283bb0f9414885cf0556399c4e58ba7054a17247068e6d0b9a39a4672827b094a148c0ee8feb1f6613e45d14e6987ca0a442e782950556399c4e58ba7054a17247068e6d06c60ef411983b7063a39a42c583f707fa06de22b80e7036d39b614885c90b1e45846c98e6984f62dec7f34ba78a0e2e9a733c29507ca173c4e58af30b9a0a6436f84571a32117c2838b769a330a641198d191dd5396628389948dbf3284077862f0dbe41140ba84a49397272c579c5071101272e14a83e51cb217244e58ae1125a43ac5748ce5074a2b7a4e5c291052a0f9472c8af3162e2bdc49f80d1028e3f4410d89ca95e70a44733850715e5399e14a83e51cb20a7411883b70b9e39a4736814701a24a6c15c80ef0cd619a421d8c2b203a115c5898e67051139b6283893a9cd30a74118823f00aa19140a3901d223e0a2c14480ef0876115c49d8e6789f2176a72cc5cf0b9238342838b209c1b117c23e4b779102307c4ca8b77164e3014117814701a20a648f44e058c5e0fea6bac457219d2fbe264827097c70a441414b53876e3c2a572cab912de2d4c5c48be31c0a2fba1f2c3b7052a173c67183d915ca15841f28e5895cb173c707829522620edc1ec8ce3082238045728d7501770a542e18f9d017535d624884f495cb0a54186829102a20edc2e785c30b921734253849f03da07940ee8c4d0ac21244141877d0eca09bc91082ab1b821ddc38b8f311c1a3ca47998d751e5e3c9401c832515c939667ce92bd01b5392e9508edc9c67041482a4e31853a3ed2715c40107f60d0424f4e1f951a2a7c76e8ad49c2349fc7324e05828e0152700c3e70c5e32826fbc73919e5342614a8d089beb496422f90a8996b03bc65a4df38aca15ac2b892889be304d4959443f9e1a2a5207fc0f9087d031606280fe9bdf0e845ea4ded8a1e471a393c3290e4d0ef61b283bc83ab142c0ea4461888611821dfc023077d36662f08d9880b300b402c4deb882632fa3a3c11b0e8d37a608a87729bcf0ebc962439b8abe159c29184d1073616dc82f913500bd3796025928085f30c8417c421f8522087a6f1c579237532562ba8c949bc315dc86643bf801e0efa6efc45321751e062db87809bbb124c8b84ddb8aea15e45654477814e11da6ecc0492111342667180de841308246464a2b8ac6342212fc25f064e28aa12fc25f06620cec6e3425f84be40226eac44d20d534ce10581949903320445c42bb8b6a0aea35ecd330d7933b6676913a9ba31114707448f891e178a6e7c1911a4e12542504dc988a6383a6e2c5191f151a4e27986929b47178422784869a1b34342cc4d9f819647da6cec491250917be2f787969b33113c94a4d958b12364e27685a49b1b14cc15b4d8b8a1e1b626c2c0ef24b1360e8b390549aff13b474a4d7d8a1e46c26bdc0d10219305e60b80f3132d308e28e851f184535c6613851b185123e628e851f11f11c0609981310e0135be5ca80d112c1359605781549ac34ba41534d5987fa)) (q (ReplayFast.packedGroup 6 0x12e625c8ae90dfa4a5a25cc4b90dae4a745d444b996f22ce488d894c88f33c8c8658aea87cb0edc2e78439052a18bc20090c9076e0a54317840107f60f941a084b887cb0a5400f83b701ca18bc1fd8b5308490bde4c09296821b0a7414c893e803f0a5400f80758b160edc92c845f0832381200fc5cf052a007c89880b1052201d40868a83123e2a545448a8d0b5e39ac0a3866b057e086c4d6410d85220a54058801f00ea173c898882508f22d842bc82950b9e44c405885af0df21ae42dd86230ce60a445978b59028e0edc17b8ae101be05440ee8e65021a0f9407784031c2a18ec21d447980ea11e459683a3166511e62e48075104a15e423c86f90d461c542a48b4d060233945a145498af216ec33981471c8a210223cc0d10c3e16bc2aa8b5516e208fc0a38de106fe044a03ac5c90b9e173403a43e5a27635d47a340ff970a0c045be4075a26201d441085b507ca03fc23c8e6b0cd6152455d8aaf073e2b522a4d0f520a911e62da8ac7157e0a740a3905518b219ac33485450a9230ac80e90811aea497a07fd1f308f22b0456380ff136511e62da85771cd619ac3828479159e488c56a4479828e038c82a821b13750f9654c8a9f073e339454b4075a26201d20f4c951080a256203ac2310af216d403a84cf07c901d641682310af216d42dd907b0cbe19cc5b98ff70b06209c14e86f70266415200fc58b01620a5414885c90b9a007c3ab85a50b56100c8aa807503d211e42f6865f8aba05d48ac45ed9cd619ac410887d110a097c439447990f215e41f2ce2f0b7619cc1dec82d0fb622c446e825f828e41520f4c89f10e215dc0ee903080eb0a542e4801f0eae02c4064858b0b4a173c70084030b561d9422b80751c2a0d540f4420b8af2074a0f4c52322aa097c0f48885041623920f4cdff01be23e40f48b7311be3b0c735847913d507a662790c30e0a39ac4704075803e16ac2c585cf052a17242d28e01052202c4064876508ae45543ab80ef139601d403881e9077a21cc4588cdb104d0ef61de87171082215494d883c877b148c0a880df077a0d8c93f821b11f23a8a1decdff22aa1f6c5b9911122bd0d8e7398d490356398a03ac4370b9a35b200fc291052a02c4064858b0b9e01d420a8e010832168c06f84ed0eca148c76783bd003e10dc632401f88ae0d8c05883b7052a173c70a801f06aa097a1dec2950b9e0ef41db92790b8632cc150c56f04dd007e148829502a2173c2e182ab2552055c6a281e103d201f4108801e84bf20cc41a90c3107109767e185391fd501d627685c90b9e38340648363077a162c1db831d00ea0fdc1fe84570c5e38541aa915504ba097c1508b9504162582150c57922aa1bcc2dd901d0c9e313c59a8b8f24f6256a12fcaa71542430c440425da2aa0d5412e88810542430c557892b158e097c56a42a1955a2b3c560892704bf10140a391f084bb0d5431783e5054209745ae90c316b509761aa85ed0af2346414e91eb1bf22edc588825d01be054412f8d448bdb25e486189768543455415085ed0af21bcc2dd911f0ce6468409690548bdb252c86189488543034415091ec87cb45541f28b6104621f6c83d43e58af2455410589951932264a105c57901a21be483d86a30ab608c41e48b47080a2dc20dbc0d11c5d03262e48ce4816317240588ce5019202c4105845f08ae0a541f2850d052207b40db42a98a0e2f3a133c56f093d06de13387cd0cbe2fa483c86eb0d7206dc45741ed8b9a1d3a0dbc1b722762d320dbc6cb1c621322064c2950b9e0ef4105845f036e164c1f283b70522170c2e681ed094a15bc1c3839109a6020c0648e010551032622f856f076e49e46fb85ed0c4e0fd406f80c888cb141c50641ed8b86173c14a83bd041611942e485cd03da2bc2154c283055112e62e785c30b92173495f81ed072103fe14e8812816303fc10581b70b260edc14a82910b861724490862f099603e41fe8781054e488405884b904e21694141492181fe082c22f8457052a06dc1f2850d076e0a442e785c91c2a254c4908df90c77164c2e191bf219248fc31d49538b9e385414a81b70416117c07f8df7076e49e42e683bd1966124435785ed1283020c1c8492182a2037c1418a210f9a3c4c79b81051d591f364a08953124225c43e6896e8bdb17b471447cd84621f3212fc79f04bd272e2e785cd11131e7c1c847cd8afa38c47868b4901a22502365ca871c622aea07fc20b08be0f9407f84248d132e3c2908b908cbf2f4455c80d115c913265f2897121d62f4a154cec904dd03fe14a850d0522173407f801309260ef424f85a3094a34c40f28847117e22bc10d868881ff0a541f280df0416117c76785cf1c0206dc2c9850d076e49e414885c30b92173407f8dab1c52189c764826f0192168c0778437055205d40f6838f0a0e22045c38b511eca2fb2154c5cd094d03fe2e782951c02082c0db8593076e170c2e6800f02fe03fc8ac82a90ade09bc8df83938b464afa154c20b08be3b3c2e781b70a1a0edc93c8cb311a20e9445f420b836e164c1db85cf24f20a542e185cd194210e431787cd198a014417a820b08361d9476484c922b1082e10583b70b9e10e40db8295194218bc66287cd05220e4c154828304d50e4e1db85cf08720a54650862f198a0bd402892790b8617341c98ec91e3613260bf8daa8727) (q (ReplayFast.packedGroup 6 0x8c4079869d223e497a086c4110832043444288e501a240e4481410d852a24ac20c82950822007c4be882f021a10fc4a6410d832e043410541978fce3b8a086cff7207103d607a828a8163104400f8295052202c44138411154e04348738b94821b10645d440b185220a544398827116622c444c80f3075603441e4869d0d521174217401f852a0a44058801f021a117c0db81d3080617242e78197117a16bc56286d920e23c8c17b41d38b9e172423e41b7821a074c20185c90b9e065c92c80ef052a02c40db83e504fa1f6c23981dc87cb06dc0e9840301623ddc13ecf23110906de14a801f0b92173c086819703a6105c92c862f08be0a4405883b7036e09f42c98cc50eca0a0c31784cb0a9109f606f82ab04fa48cc752820b91c620dc068888283a717242e78e0d0219065e2088df5199504361058291052a02c400f810d0b26065c0e98f2308063424666420b85220a54058801f021a164c0cb81d30af60f9456a820b16e10f96086859305220a542e783b70162007c0cb81d310220f92105c5b50462082c318443ba4b62a521f2c575055610ec49583e5154d10ee23c8b3b08762bda23cc57505560f944a7893f087716d490443e5a1b209f468241d383a6265c6108add17522de459481470af20f920e9c8f5246616bc15581d3087622ec2d790d90bd910ee49490d91549074e13e8d02832f04342c9858f0af6007c14882950162074c0cb8ac5087611e430585450971182e4af85ed929a32ec49e44b98b5e12e42038c888973182c4aa44798b5e173c34686f30cd6447c23c85450dee115c65080ef09724a5c6448407165d15162d79233100a322223cc5af0d1a19ac86c825f2466201423c443b8b5e2b1421d854521b248cc4028f228a8b24a430f8407124510ee5528f23080e2a6a0e9c291052a02c400f810d0af6163c2c9819703a62b4c5678a8d1dd229e20e9c10d0b260a4400f8295016215ec2c781970b5e48a40e98947099e2d620e9c10d0b2648a4148801f052a02c42bd858f032e16bc0e984cf131a262449b85f31219074e08685930522007c14a80b10af6163c0cb8bfd17f22c3c2f989f0832f065c56a898f16e22ffc91485b5099d065e0db8ac5032e16d44438a94832f065c4b08aa70ef22e520cbc197125643cc4be4197828e322462c84070ebd043614882950162065c08681d28577069c2cc41d383a61f6c2a241d3952a2b1c2da85ec821b065c2e783b7021a10ec22b801f05220a5405882bb0c76100c93f88f70aea3fb40e9463b999a032c4428545a0ba22aa1f2c5b50532316215dc457132e308456e8ba916f2051c2bc82310b6a074c105c40323f233320cbc10d003e0a440588197057622ec10583b7115234d4441420b8b5e173c1db843b08ae007c14882950162082c14e83e50a8a15e48408ad319da24a21f2c5af11ea1a3435a913b106d0aee2d785cf076e10ec00f8291052a02c456286d920e20aec17bc65f16710aee14a80b1003e115c17b88a9158a16bc14e91c1106e2b140a3853905750bde56285af0db241c45fe8ad316de49ec4c6424ba0e2197a0cbc5af0b9e0edc086843b08ae02c42ba857d0d1a0bdc148819707ca092c20388b087cb065c148889901620f940658ccd08063c8a1f2c197052221cc11885af016241ea17bc9eb1ec5092e14888b5032f065c2e783b7021a10ec22b80b110e20a7437841978b9e0edc086843b08ae02c43788cfd053a065c27389d2832f0edc2e7810d087602c422b85750b5e1a3437186f10afa3304879829d032e383c44f4197853a226a086c291052a02c41db80ef0c5e0f9422b80e505ee15d408685af0d1a1ad438281970c76092c87f840319fa0ff46668b3f062e1a2420384d916d51a2626c8b5a8497387c48f913b0806101c6668a88832f02c417b857505220a5408685af07ca115c072868d0e0a092c0cb8e1f1e46100c2038ccd1535092e4ac8f230806101c6668954832f043417b80b10b5e15f495a82910162007c14a862f07ca039417b810d08ae065c2ba85af0d1a1c1477a857d076e0ff4666912d16f6101c18b8688832f16bc5998231099e3c8c8998b8c821f3b7489e91a0821b22ac17b8575052a0f94072845701de0a4405885b50de6447c0868ba1154e4a5c087840324fe074a087c9610aea1be43108ccd172a04c46bd410d81620bdc2ba82950b6a1a3435a83e501ca115c0868ad5125644ec2018407199a2b1a086c5b505ee15d414a83e508ae0a44058810d080649fc0e988f6821b16d4058829505ee15740ba85750de6447c0779297052e324c0d882310996039431783b707fa3334087898f021a25f4203824b2241043e2ba86f90c420a542678af5021e065c038821303e10bde14a83e501ca115c077801f052202c417b899718422b745d48b79028e15e42da81d30df2100c3108ccd1af6301a17bc29507ca039422b80ef003e0a4405882f68c770a742d786f30dee447c2a8925e85ef16bc35c8ccd0806082c17b863b15490bde17b8ad3125244ec0a386bc85ef0a742d7857905ed082e5b78b39129a2a4c0a3820a8d7316bc562868d0db21bcc37c870520e2447c31086b916de2ce44a68a9322a22d7a35cc65f053a3d9c92f465f8fd6450c55241b7932e2b745bc8c070b6a06da31dc5790b5e1bcc88f88bb234222a230fc9291e4624aa2a4c5c317dd) (ReplayFast.packedGroup 6 0x434775410f81ea182c0e9801f0b92173c0588403182a1a2414a857505ee10b408783e5028248340f043e58b020a64201848108ae0f9476e443b8b9e172433587050572043476e410f853224ac56680f32566199461585bb0cd6043a216c5810532327c2cc81410dc61b842408c2b203a115c9598edd125603cc56643e584661c143838c2b0caa37c412842f7853208cc30a823f0c8a447c6f841d381ea17242e780b108061a2430582f7087616040e983e5152a08bc78f8e0f09ca2d1a1f2c47d08ae0a7c8478f090e0a191c2728e0f1de22a120e9c60b01ea17242e782950162100c344829103a60bdc21d801f0b9a2b1421680df07c910ee5bc8a9320563bc40a086450902407490a442d8b02305414f843b0ebe2da411783ab1de23c7c32284d70bd2122424f43e58d120bdc14881d3055609ec75242f78c1602c434480f5003e305414a80cb19960bdc562829f0b0a10b41f285d70dce1c14385868d0ce614f490743e5853e0f9422b881b0a6e3c221f2c4030b9e172424083e502823162216ca93087e25321f2c4030b9e17242408141051b14bc64f40f58d12074c30580b1003e0a5414880f5051a032c66583e4851b02c42e485cf080611f430581d305220a5400f80b10d1203d45378ae915c62bac60a85cd08ae0a3477a861b0dc6191c793842c8c372bac2be8797137910b622b8a6f0af21aac346842d09ee2b9a146c7050e0e191c8a582450cb605d413ec4d7094d043e29e82b681eb09f414e828d08ae043c07a8e4b127a2c6c079863d234103d614e810f0196332c07a410f94ee247425c8a7e81eb03d4068861b162a041408740f584620a7449a893d1dba1c1461580f4851b0a742e485cf080630542408141051a032c6658ac510de186c49e85ed0afa20342978c588c37034458680f325350a3614e805514ee247453f80f3212215d42be861b0f1e407488f85d7051a13e4440427d963a24fc540827d01e608c48a18645223e055c145427d8196332c13e45db8466191c615823f2566032c0798ccb0bb51a260e982911a15197e2838e6a8c7b198c33286b10e1642dc217463b843616b230ec53d1e1117b615c91670cb5176e5fb80d11599078614e8055057219ac334861d203a423c0eccacb212224a20e9c1d90162100c00f82950b9e17246f381d303c211f422b883911de23942f6888483c30a543ed41d3852a182c0ec81e11bce176c10581d308ae0a74847870b0ce616b4784853d0de1074e058840303a5176e0ec860b052a007c05881e10806173c2e4920d053a18ec14e91430c8a191c80e866b0bb616b429991ec8c77220c41084b910f50786058840319d20782298c01d01b5078600f82950b92173c058840308fa115c0ec81e1110a1f6c41c88ef0bda23920f0c2950b92173c058840308fa115c2d581d90c1613b414e81e108c6207441e884f24f641fc6274463853a086c40985ad16e621fc1c6cf0f0cd5078646f88131091076645588710c160a542e4863b0b9e02c420185ab19d20e04148847d08c6037c2e6863d03b2078432f8487071a05045c0869d0af216bc29886890df241ec4e789cd0d46156c3d983ca8d3b13b4295465f803e18ec0588403039e164c32f869d0ae2417c1fe469d803e18ec0e7865f0522329c2d5859304ea13b469446898af216bc722853118bd197e2c985c304b2406231ec5c901620a5414885cf0c7a15e42d785c90162100c14a82910b9e121c0a680a7015e07c40ba82450c9e197c29885ba8cbf33a406f463d880611f42438463170214a2298c53f0a623a8a31dcbe31bce17242e78291052a02c4201801f21ba170c2e680df0702394c2438b4f248e04dc7524631a442366a317c50720f5182e058840319d202c4201860b03a5187e07980d11705182e00f82950522115c45988b1104e22641d580f3085e1ab4838927b10e5152607985488bdb03cc1d58549a396450a2a2c0f3075618f495944b981e631e221fc0d116bd0f96537892d01a22b8217bca95129e03445b0427d950224fc0688b16836f2e745538b951ade065a058cde704fa06dc058801f052a173c2e480df05ee118c21f804d07ca121c14a90dd1cba01341488b8118e20ab409b8d2a87cb0a5486e80df052212e45c08c7107ca0ab469544b98b9e1724243447991b6034443d443f852a02c414885cf0b9210fc923814d090d10fe00f829521ba037c13e81b701620a442e785c30b9217342438b4f014e34ac1f28e5d026a39221f2c381053a2ddc439438183ba21c217bc0b103a509f605885cf0b92121c00f8295110a06dc05885cf0b8617345a780a711563054118814119d2037c3ed800123ca41ec1c0903d17b906de14a88210162007c14a82910b9e172441788251072209c0db91310b560a741188579105a065c13e814120aa19a480e84ed1a4220ca13ec29d0902115c13e866b0b5a086c40e427d905a0eac2d98c2b0d561a34144842d09f6457a0dbc827106e24bc718810d828249a2058c01f052a106420880b1021a06dc13e82f70afa41e4371882f104a30ac118829d01e90bde4c2820b12f6065c4a6427d8b5e24a448f857d225a41e414e86ed203e19cc29985ac836f043405884190822007c14a81b710f621c4441829d01e6117463c41b7836e082c06881dd08e603cc46d41b7836e238c8c6889e836f40e447688a91dc6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4340f08231018a02c400f82950522173c1478b7d172e256470780f3171a0eac8a186450d52447c217813f05150a3e058810d03c2031400f91430c9e1bb414782bb01e62ef40f68c09051a27ea15dc10d018a07848a1864f0dda02c414a896703da2624146890c851f043406281e12286191488f80b1052a468415d828f131d0aee08680c503c208c4058801f177a0cb478f81ed23650a3e08680c503c2450c322911f0462468432686210d5216d405885cf20f604440388bc51c1e0a3c1bd8c7f17fd0a3e08680c503c2450c322911f234202c414a85cf1c1e13242e781fd8b9a0e420f0c28f021a02c40f0801f16c616cc06285cf1c1e2d0c27281fd056f15d46a3428f821a02c40f0801f16c616cc06285cd16b240e459f828f09de2dac4e9857f03fa328a147c1fd0aea1b64838824502ea129a0f0c2b7052a0784062810d051e101c4a182bb16b615fc4e784e104363f2215dc1e1018a043405882b7051e07b459f428f852a40e44a18147051d0ade0f0810d018a0a4486a8b2e83c30a440f088988177124405d41e1852a209408680c5028e0784147c28f057e205c33585510ff50a3e29f8f7683c3173c2058e0f1135074e3b38b46828b05c40f8410d81ea02c400f8291018a21c443d887d10e603cc7a386210ce2097c44240f5852a2082062c0f5018a007c14a8145021a11e44924145818a03d443c410d8162031443e810d0b2a0a4478b887303a6221207ac5cf01963b1a062c0cb0b9e3b1c06240e3851e051407a8430818b0a4406280e31161051627d8b9081eb11645ca40e38522007c14a80c501a2255c1d5810d046217340718175094e135c107849112ba41844ad40e385220a5406280d101621fb40868cf512c103160a280d10b9e032c0629201021a15d40f08e550dc60adc2e680c5021a16d400f85cf019648040f0855d02ea09440a285751caa1b8c06880e301ea03cc5f8857f057627ba0f0c14501a20a542e780cb018a480408681e102ea314c32786470dda19ac15b825f0fb50ade05889f103da2fe4146c57f09c21662144c1471c8907862e680c503c209462778f1a83c3051406880cb018a173c90081e10a0e27d42708c0083c3173c90080b10a0e27d428381e10cda452c2cc857f180107867228507028e2fea0eccf6f1f9606647ca4145819602c414a85cf028a100c65c81d9131e101c4be41d98196173c2018cb9021a007c14a829d03b2101c2fa890b03c211644b941e1853a3b74784870b0ce6069c2d641d98afa043414e80b1052a03141188575121a076432d84e103da26220ecc5b50dc61b84615868d203a0a242eb84f91315051608680b1052a05144c7892f025a11ca0a2c295003e02c40868145018a074c0ec90790afe07b44c941d9852a043400f80b1028a074c2da85750dc61bb434686731f760a54058829124fd05164bf8987028a24ba0e9c4591c6106de275890c81eb16d4071855d0b76324c10981750c4606c40f88071190d031606585950162173c062840319722882062c295018a043411880cb003e173c41788291d8e20b407a8b7309222074275902d02ea083a07ac3ab09be418441a40c5819603d408681b701a2007c0e98725028e0a44058829502a216542e785c303b2078424882831e6e10941d78fab0ba63e740628ef30e9603cc0349241112107860658b451e2a07761cf88d283b324bc06590930dda19cc1cf88d91e2a0ef20e9c5cf1d8e23020dbc10d0162007c14a88e7106203cc23988f682af141c78e410d8b9e032c763801f02ae2a2c2d980b1151a04342ba81b70db2452c1d183a50f1a2a1c5429161151d06de14a8a9082af0a54086801f02ae03444a285b3120e139c78e85071295055e1488899021a0a544a180b116b2051c4e784e70eda3912086c2950196173c2018cb9016204340ee8a88821b101c4a380d1151903d614a80f5104a173c148829501ea226412380cb01620e044518cb9028e100c0ab8fac81eb16042ba80b1003e0a5414885b501ea04343f681d3063e44b483c92dd0a1a1b8c34f81b7019a03440678a9d15320eac1e391611a720bc42478aa083a70a4414a80b101ea04343f6858125ba06dc0688a9f074a2a5a0dbc29505222572086c0b1003e0a4414a80f50b6a032c2e781e1036e0ebc0e9810c836f091c5c68b8b12aa07640db41e18b9e0a442ba84031972078437192c113b1078634685071721076691a84590971074e2c090790dc630ac12381d302ae4aca0e9c0f3116504361ec895481eb08cc14c80f51f5a04bc72040f58532032c05882950b9e100c65c80f518564acc08681351c0d043614c80f518564acc2ca8105103103d614c82330b6a16042ba86530cd61b8c12882b70b3214f44c08df08163007c14a80b10c161a2460a80f503a604340658ccb158a043c0ec8403053210ec2e785c90d1a07840a0848108ae187440d41e18b020a64146880c83b3032c665810f03b21dbc4be41d98196332c0ec82990466176c06886530cd61b8c3ea89f883b30a6420185cf0b9207644958acd158e03cc2a292b308ae30ac240866b210d076614c8403087630ac95982330b020e2a087c0cb1996082a086c0f50c16074c14c82330b92173c05884030d12007c14a810f021a08fc3228651223e4acc60b8055025e492a086cadd159624a407986d70cc61994310870b03b2) (ReplayFast.packedGroup 6 0x1c741db8d3720361cc40ba86e30b661a3428284a4855f105c15742a3809e01347da8eeb052e0a8a157c051009e013439e82551b36115c3a084630e6e13647848297053e0a8e135871c851b0144027804d14563312114c3ed05460274157828d00ba027c049922d045214ac850829f057a0bf2151d0e1051b0274049822900ba013c02682af05460a34278809d013e14ac049822909021eb43b1851f1bf63f3a240c05d051a13c404e82af013e14ac0498229063e0a7c17e42a38f6a1dd410d82a285fb0144027804b1f863fac7f18db11f1a086c71f428d85fa0274157805d057a014402787a30fc20a7c91684811f9a1f6202ec7c300ba0a3414787ca851b12343e3805d013a024c027804d00961da4114828d0fca1b8c37081750c8e407424787a104d60a5c69087ce891f43c43c5448d89de017404e8093009e012c3b482290eed1206027804d1dc9017602e87ce88db1234247405d890211b402e87c288db014402682551b36115c679846d253d12063e184170f86014402682551b36115c23687cb08e713cc2d5446d88c6415c3e3446380a2013c7a1906509ae371221fc57f0b02271221dc56f0aca15ac2b884d123ba149221acbc90e4e374a219c3a507462cf2218c233046229e2217c51308a23cfa216c175257d08fe6f0823f0aaa156c66a442189e6108438743e58ac2128a1e6c5610ac6108483443cb892a058c25041fd879a11540fe43bd8a6a15047ee438f8d02440c22682e6871701cc000437b838e38621b1c01f03f50cfe0f4866e85f710d41ca82fa86730ed41ec432f94d207da0f4c043207e0254691816303d212f426192b083d30ce40f4832e86733734021903f012a092c691432f808640fc04a8d2302c6131495842f7934e08644ed42f18bba43da15dc57f1a210a3e27982fc85173c8c19c8cfc849713bc6b341e9868a344c2608027067e02540c841e59cc2165a0d7c6312089065e1db83fa828740141af8f9882430cbc00040ff82421f4c85a40f5984635c2064cedb230e4a9205dd07d035d02c632c856d2509007e14a80c5017620dc05880c5017623d406280bb115202ec062801f11da03d407f80f3028e03140f280bb81fe03d405d80b1052a0a442e785c92262050c064819703d2227c2e48291052a02c405d80f501fe173c89881430192065c0f4814701e64a6c47241e9828e187c068814702a2037c73280d1028e21044528ce51136101427186df1e75065e07f82950b9e02ec898881d104a118c41c40c9803e0a5441785cf2262007c46d814301fe007c0588295017603d414880d1028e173c898815101be39940648197080a39bc2d18e7311d2138c425419781a2051c5a08055177d050e00f80b1052a03fc07a88e70b9e44c4451883111ba050c30f40ff81ea0314058801f052a0a442e785c90b9a065c5998b9712b22e7c0799131171a339493d80d10756191432686a90c421a8c63f8c9b07960d54038838f01fd065e0cb801f052222ca0cbc5cf052203140cb81e91726383c1d28b7e83d3173c14882bb032f02c4148829501ea17240cb824b11320a2c67281e8851703cc30f927b08da47ec322424b87820314058801f052a0a4459c895f01e60a2c68d824b0d59065e148829501ea22647f2819683c33b6477140f5852221cc05d80b101ea078441e425f90ea21f4202887883c3086c438887d10fe051c15f8669203a488c442410d882a182205dc0c50162007c0f080bb15a62b2c086845915b9043606281e101762a4c086801f159603cc1488aa501622b4c0a3825f18ae33e212fca93154a0a7456e40bb8162031414a801f03c2043414885cd04be2ce45cd80f301761fac5c9828b1a361ab483886a11a863b8c0ba825116f50a2e9188ba881770a4406281e104be2ce4086801f173603cc0588b9f0b1e2ea4145850d171202ec78a428b85222ce42da857919261be437986b11dee32bc27e8ba484bf043400f80c503c223b445480f3016223d40a381e5a536240a0f0c58f0b920794145825f021a078414885cf051e0bc406580d123ea22c2178c197057744c4458428f83c20434145825f01620a54148828f228603cc322864d223e18848d0927f21210a3e086825f0162173c06580d123ea23742e780cb23ea097c08680d10b9247cc1d288c0851702c42e488a323e60e9444d425f8b9247cc43a80b103db0e9443e41e58806364a0f0c01f052222cc14880b1052a172400f810d02a247cc2e688e71096051c27691590eae079406f866f08f20d8a086c0b1052a20c40f68295021906de2028828821b0e9441440e38b023c7a062c0e3021a078411885b5018a02c400f91430c8a1aa488f81b704be0a2c82c8f1f0a9e0cb4079907b191e10cc27d8c1e85171394071425fa286193c376825e836f043406281e101c602c414a828b036e41644c7428b821a03140f091430c9e1bb4071825f88164612071c10d03c2031400f82950b9e0a2c071828f04be383c414425fa286191c335864d0c42097c3018bbf0b9e383a147c10d018a078407191430c9a1884145801f052a0aec301828e85770314086828b052a43540f091430c9e1bb44b281ed12ee0a34485428fa1aa450c323866b12e6097c5fb40e3803e0a4414a828b021a078406285cf01c6383c45640e3a1aa450c322911f0d5208c42da907b1716255407980e28517)) (q (ReplayFast.packedGroup 6 0x100c2ba84e50c3a0134379901d0a9e112c2398881155e48348c544738a9e1394026861d2415062e27284d70b3619040c58bc507462ed20c5c4e509ae153c2cd861d031611cc51e8a430ec229020c5c4e5009a135c2a781e90b3615d430e86f3223e125c0c58b43167a1d8423d464189ca189a31ec04d0aea1bcc904901d152e420c55746318c6228f42848a428c63142c2888bb08c5f145c631459b89224b9a197c58f2432166c3d2832f012a436a01bc03706520ccc6e3454f8922153c26b89af09ca01346c3817503d215d427389bf13c6393c878454f8a9e139427389de8c53037c000454f8a9e102430e84d70c4e18a44d78e75157918a6204804d0aea414a313c1e923b51876283850f1485153e2a7817503d2139430e862711022abc2858f228c4f05d40f48d3723b518765118d371425186e2da85b11461185614a8cd88c1702a438445459a5215121a7c34f0fb90aa628682a88c07011c024812a8bff00a412591d08bd3139c2f445f589b2158a29fc1750bb510be22984d70a2610bc95f80d70a7d17ce22785e120dd12e62ff90c9097117be283850f14c9158e283850d17cd12162d785b1184907a627381e90ac5118620b85ff08c20da20f4c1e909ae1644248854f0bde121490945ef89ca21120f4c4e703d2158a2f4c4d91371176e25184a70ada419a264c4e709b21324500456389b2213a294d12d1e4614a2297c025002642bc28a852e8a8b06440ff81f288cb13944f042d989ce11920f4c1e905b11216021903f067e121426641e98922164426b83170fba07a425142d985b2135c24892ae85b312442c8854f18ce42bc2a283af002a135c24f85bf0b960b62164c2c1059115162a78595144205d44d7849109ae151424f454f89ae2af22a2c5051bc509f6007827d0a7f135c9378015093e15b42b3856105b114f606b91ee8a6b1f24285915e8a5f005426b824b093d14a664a85510afe193c11e8ad68a4b03ac13a44fd9066051c47844fba1b607da27cc1e50f0d137e33784a6835f124c0d7434f867e0d3a269c0d11955134622185d08993101c4f944c59ac60e54261c445100507a60f4834c8983007c0fc44bd881221d216cc2d907b112e622f90fc8943314c67b85ac89330ee4146449797820e8c5d8448f8a7a14bc8ab447d88ae112c208847c891b0a540428455024d03a62f0814b01d112060a58da283a7074c57681d314c22caa0e9c1d305321d9c57f42a7854e1bd2239ca3f088a11ca23dc04d16822b7c54283b1088a4822239c04d142628fc1d89208829b025c0a643d587aa0ddc1b98e3687ab3fbc1bf8e3a8253426409443b5a132190a12dc1b30a36096c3678dec86eb19040f94339845e18ba04ec09d1051002e005833885b3002c6ec42cd801632da15ec00b092d0a36005849884ab002c3aa415f8016057a125c00b0c4d07ae00583d483cb002c6d5416b8016377a08ec00b1a3d03860058c7081a7002c06940a38016028a014c00b0051027e00583b4813b034443a4093809a3c72045c517215901763148d7c80a3101c78e404f8afe34ea026c5b10b5e2f2a025c21b0bdd006e3a3811b01b6037c05e86588017002c02e85df19ca1c9200cc2ed0605002e0058710802f08bc0658f1e80171c9400c82550e72002c39a831f0e3209fc39e8cfb002e1cb4398880921ce1c3422a87290e821d441ba8f22802f33ec0058255002e1124025401984aa1ce400585cf0b8e172c39a805d013e006c67d87190e5a1cf420390e70e1a1154224872906ce1cc42d983ab00320b8c14b804d0e3a406c65286e1091219448d787f709de3d0a026c09f08ce0a3200cc7310e6a101c38c90e70e1a3b8404f811d009a1c742338018809b101c80d86e30d3e3c441e3400b8016095484a404b8e6a33cc201873d0f221cb402590d50e91002e12a800b02d6100c386873d0e5a012e87387188017002c0a082550e6a1cf43968741009a115c22c804b0e3a1cc41db808a809b15f435b401980ba0144027804d0031012e02e8051009e013422b8019851a164c66282c708f5005e028804d21a5002e12a8735063e005c005801901c21cf4396871d1012012c3a0408b80a20134200858f0e4217cc39b404ba0361b8c355805d05260144026812501de386c39883b70e4217cc678873708ae3d0200cc05d0526002c00b80e104aa477c39c809f013a0144026808b0ffa00640ba9099076e33141fe8457080614a4125804b057a1cf4270857f03ca1c82025c7990f3a415c3c9401980ba0a4c0958051009e013402580170032024c10e80e909ae0a5c84c83b7198a115c23940939dc207aa00cc05d009e013400c82d9059a09aa00cc5c5003207ca045c05d0526002c00b80e10256477c049808b00a2013400b9099076e3314269906a88e71cf4784874087db3a146a7819b1cf5095620b873d04aa1d0422b905707da1cda17ec4451991017617e805d0e4a3b1414142fd8e4a11cc17e42af89b20aba231c51505a90fb6028804d04aa366c22b846285fb0a0c02e42af8afe0aba15ec7bd0fea1fa43dc9243101d0abe283851b1a19038e11780e284530a5428a922e80bb1c9402e872d04520a8e2258e0e8453017439690950e49017638c8725063e08a402e82af0e721cf440482bd08ae0a8c2be8740854741e4370901d05461d0215ec57700a2013414684011e5a) (ReplayFast.packedGroup 6 0x11f23faccfd10a91cc633887ed0a2a1cc43f7c567041d1fb68a080c509911fae56d8f1c81cb0c3407247e98a0e14345d8840b17c11f9e283850d11a911f63f385750d1a34f4382847d16151f9e69e8b068fc330542ba87e11a7a1a3438283a108fa2bfa3f0cd3d07422bf223ec47d23151f768de86e286eb4724346418d9a5206341ba47678ece1c2404a81c28a031db415485011626300425a89f48fb3105c24047d58d3628a2281c503119518c6318840914311f4e2f084d088c3178423047d18a0e45f23e7ce891aa6066c73f47cd8a1e143451647a58a0e21a217bc7a505ed06463e68f1c82df05bc125809903211f2e036801500d21f2a3e6c04f05351f2e03c821d254d1f1e2e785cd06de0e423e1c36f06d607da3dec8ed06ae235a039c91113da01cc4d347b991e623c434d88928f4b086c3d2479d8a1e1e723dac4dd18351ece5b5869b16d908ae023822a8f5b2d6c5ae869b15c10b6678e82d91a751e9610b8a388f47032c005469ba5821a6c6ab47a1874620aa005c2fd00151e7610b8d0c8f33143c286899e8f27143c8e647918a0e146c2cd478f8122018a39bce031cae000239ac7350e6d1e361c88045010e0e1c04b90748f17048473c4781809e33f447e47798afe23f23bad1d919050b662bf858105b11cae20588f685330a6439588008ecb1d9441b476d8eda1474803476f8b6e1fba14ccb7117420a64591476d9f7a301237dc5af0df51da62878a588ecf4b840f94739a02a1ce23b2c8f5028e22ea268c5b709a113f627e88b688cb16bc232476381ea01923b0c5fb0562119c20045658aca15c41fd834108011d7e1f882708eaf01bc03483d50fa11ca62e085b70b7e1ca402f47558bf60fea397c88d0306234a396c72f0e591d46096812f185e42cc61a474ba0be485c0128bcc8e93465c012836c8e8f060c41944999eb61264014431b8f66345c75d4211863608420cccd4b03323532108c21101451d0e1c386af006d1d061d283a113d11cf61e985cb09491ce65d983a317851cde45f83a311851cd61d283a111a11cc6225877e895712ac25684af1ff912ae7c884ab1f351cbe19d83311b211cb66cb83351f3d1c9e3938d968e530e4489b47279f3e0c947d14725812a053a21ac02f005a000201bc03708690cf661f832118810cce392833d066636ca392cdbd066a3fca38ac7151da10ef61de90130a723f6a390c9ed06ae27fa38ec1b30b351c66276872e8e2b3ad47a242b181420ac2388cffd1f3612bc802470fa49a09c2386c2e919860b8a25cc41709711bf62db844919b113e612584f888f7095c23d400b9e72095c22885131f560e44023800b25be021c04b8b7520d91be62bf857d065d1bde2be88848deb143458346f1a34238cc8a146eb8a1e34ea36fcaf908162c12367c91901a22952365c06d0d7f01a476646bda42234ea35ccf3925be05fc005453d89de14f235bc48b0a4212d235ac507234d1ac62d8910e8d5b141c69d46a98a263c6495f46718ce2225433880c50b0222e42cc86e10dda407433989012106483c2998cfc8ce3031433885070d3b33f444b468999fa2c5a338c0c50b62141c69e466d90f2101c43e46698556341a331c5750cbb141c8de46558922174a0abc5b102ad194e033879f0efa479a322c5b11a79190606c80d7049518f60cf8fc28c4f0c946de461d970203820d7c491035d17d62bc92e48577141c15d44c58a0e13122f4c4ef156d062e277818a879b13cc1e643bf804a0efa1d9c3b31e15175e0fd865d03f116d62bc8e54859b0f3c166459b8b623ada2aec1ff1b9d13861098bea898b138467e44c38b6a1572072c4c306d20394262453f818a34ea281c40911c913ee18c84d48993455478e443b8a3a1b443828eab0a8510b618b858f075e356465f441d861e4b6a146c14b089e1bfc05c8642818b132426c84e7051a07a44e281e9051a03148b0888d03d20a341d18892851b0a34062841d08590a362738497018a10b48b084d709b2139c2cd84c903d200542ba86f30d7e175c0c58317156e13ec106843b0a32063c0088023079616fc14683b70a7e27a44d18a0313a6140c4fd45d789ce031426c859b1a2914f60c58c8b156d10b626b80c509b2139c2cd84c903d2281c2d885e90a7a10b22cdc507140e45840dc44c989ce136406284d70b36213a216c58109ae13242eb8d37085a17d22ebc4c9225903de07b92588b37105c2a7c317069108ae0f3822a8a7f101c1d189e48a7b271450385b10aea16ec865822f0c9e100c29f823c89f70c5c932849122da062a24bc5b50b62275223dc56d0a7a092a239c3ab1dcd11962d89211080e307a197cc03080e307216ccb1f080e2c4213ec2a5122507ae2d785b1164d062e2c78742818b031423240f189f607ca062c0f109ca153c00a84d7018a114c248851524ca09f46c3926f02ea07ac4d791230c4d031607880c50315074e05381f6831703c44d784d70922361c0ba859b09ca01340f48575031643c432785bb05b2135c07884911b0e05d44d790f10c8a407427285810a9e3e7493280150a2a027c2cd81e90b2a226c13f866f054a18e42eb8519065d062e0268afd14e22be456f85090ab903c623984e50a9e07a40c5844b0c3a01342ba83af03a603c4904863d1102147455740f1809a288c0788aec88e7139430e804d031617843208581225a))) (q (q (ReplayFast.packedGroup 6 0xed224cc375098e031424c86e30bb71664280c65b0ef113461ba82a9018a167437184990fda132628a820f0442125410f87091bd51266154804f0906145414881fb03e6083c2b685670ac24a2404a87250e120b942e3928c890745542ba848285530dd4263809283b3147c28d89008127013c0498465018a0762049c04f018a13241548af30126439c3d08f6c89074504346443f818a45540ec404f86ea0a8c027843d898e0dd2027c0c5009e145414887d3182a07663f38780809f45548a080c503b2013c47e43dd841e1254103437587ba0dd42018595075e10f4248873c887b13d42ed43dd87ba14542ca909a87bb0dd431880c519fa140a049c2a901262bca1dac57f17d20e8c60e439f8ea230da1cec48307ba121a18cc499005215c418c840086eb16543f6851521350d5e928805e851b052c227828d0769076632d8cfd0dc6286450a87cd0f32191c93d9249103d055e13f8638802f005c06282af0d390146283839e802f455400b8581018a06e469d401780a203140ab81d906ae100c2298581002e0f6a1abc05102ae076406283570fde118c21e8453041e19049464357a282200430d8e0a83b30d5c2c0839d06ea101c204835700a219c40ec85150b021e5c3f785f30dc61aac0628595087e09445dc8bbb177a2ebc28e86e7026e408a21fc0510ce2076428a87ef0be60dd420387b886eb07641078491091203142c085970dd21b0c37186c706ae14540288295182a0dd415485010eda06c486b8d0c86eb03142c085970dc615d40ab822f03b2083c24486db09220d5c1d5837517b21a6c5eb439d855246e465143758b0248721abc1d90a2a014414a81570b0203142ba84490dfa1664371914b0c8e30ac1ab867122aa0dd421f86452286032c1ce80ef0dae1b6428384d08c8b2cfc12887b3080e1eb203fc515092a092c03f821e887f055c062805103b2112414a86fd0a2a19c41ba91550b0216643718c2b1d7a032c1ce80ef087e1b5c65192dd09a314345f6443fa2aa328c96e839f8a1a2d421bac29505ba07ec0f9836f14d20b7416d87e486af014422485b70a2a1dfc33841d982ae160471381d90b2a055c3ef91410c36432a0ecc0510ce2052c2f082930b2a09fc38640e581a2024e3bd8f2b0b2d014604980c503b2014407281eb055e19c40628375073e26ac5398881018a0e7c1ab8a1125162a021abc2910a2a1f4c53b8357087e1b2453d443f8a2a09441d08a70873f034415b437583d60abc062857512762474499890506ea244c36c8d3b02ee44321bac671052214543e9893506ae0dd4364893886eb145412883a1126101460ec82af0126014458783a316010abe28386f480a30abc0ec80c506ea29e456d805086eb034487582b70b622c82157c1d912660e8c49b41d9812603142ba85810b32452c0ec82a924221b620ecc0c50b021664371864702ae4a641578157018a16042cc86e30c8e4a648a5857503b244bc48741d982ae03142c085990dc6191c94c867103b217848a5822f0aea45cc1ba8919052214542688e2313050dd6062864483b303142c0809303b20aa435e41d9818a16042cc86e30c8e055c94c81d9055f141c286896c83b3055c06285810b321b8c32392990dd21b0c11781d9121225a44b691731aae245c4b5851504a20e944b141d982ae03142c085990dc6191c94c914b0aea44bc1d1898a82af220428380c50b022b6c69d40e59602143434440938126131c07280c502ae0e7c1d1888c82af160415781570806338c06285990dc6191c1ba81d90b02166437186472292450452d8d3a86eb16042018ce3018a220456486ac855f055c2018093098e0394062843f0b321b8c3ee87e10fee191c062873103b3083c2b6912882af024c26380e5018a16543588515041e129c2b685670ac24aa43f581d90426167437187fd055e0dd40ab83a3160d0dd61ba8b04855f29ec15788808ffb1ee43fe869b0746234a3fec3a311a91fee0ab88808fd70394062859d0dc61f743f087eb0fef27042fa89c68fd70314072859d0dc61f743f087e7148e21423f0c3a313611ac606287e1228215d42ce86e30fd61ac43fd8a270bea2892358ca110d6222023f5c99b0d62271a3f0c0e5018a16042cb86e30e6216042cb86e322821f843f587fb0fd30e8c42f41d98fd209fc0ec47e9868e09fc3f247e18aea1f843fd8a5f0bea292a3f0cab525ca2202398c6470b0245042ba87311de234ec06585b30b621fda3eec9b7100a27a236fc0ad03f50e7e2ba8b050ffa2c843ee859886eb17d4590409381ca031404983750dbe0e8c2868cfd16450dd60498403073e03943f087e9018a16042cc86e30c8e15d477880cb199a0dd23f0c7e10a1a16041d0804d1945024e072809310062c141d28af89007024c1cf8803101a0e94404480d874a141c5d848038b02024c07292dd17c1024e06280e5101a024c401480d8a1a0e7c1d08809809a432a3eec5090fb90e7e5548808812714341cf8092901303948d147e181ca03143a0804d13ba14343f048058bea280a401c3a115f520062c0908d22911ff62bf8581163d1fee0bb8de28fd728543f547f785fa27f23f0cf1d1a7a270c20589be8e632b6c4cc8d69136111f628a81fa81cb112c70787310806112c33885e101ca0a448518cd881cb1cc433885e10806031423e80e5199911f68a08c150fc2) (ReplayFast.packedGroup 6 0x1ca41bf8603019230b42348897074d03261bf8603084e21bc782843701923e4a437c0ab025a3c92176c6971c420f2c7c883411b1e15044378f8f1e4a180c176888d00b2229444ac8950c0d22960488097012a04747c0821722d5225e34c8895a202075a446c02d233521be34b88871c411a5e1a080a71e4a15061f3846f825e3b5a1f4c0a51b1e3e44301803300ae17dc1efd0e303ad0f2e1f18341812e334c7cb83cb08de11ac7928f95015e3e040708f9104120a9e1a083e907be0a9a104c5411f3103867cb83a3012a025c2378f2501c238840578f810d2e07140e881c91e963de410487288d2f025404b846f1e4a038471080ab1b1e45ac303910103ae3e3a29cc1c503a207244378f4a87973e5c4388e2102663c941d6c0ab1b1e00b40578f810a72180c44383a7075a1a5c3f2911322d607140e483ca910f0dfc7c745399f3614e47c080af106521c67cb80a7106514de29c85411f3614dc7cc486f991a3de2434c1331f2d180e3018f9510bf0cc47c748438e523e0241dce8701723e4a419c1331e49180e2df8603105b3e5c3c8c3eb0f1704f476b47298a723e6a35cc5391f01180e1f185bf9f220c847c74537812e025459840b98206041c78280b90f510f2e1048f7887230f2c645438791ba051c41642bba1d20b82106c5232009027604e88c083f3183c92a821c83bf122c3c8415f84162dcc15d915e80fb170428a807d099a077c1c8407d8ace4a1c2e18eef0a2a01f467081f880fb170428a839100fa3bbc28a85c1233e159c9438387041a40fc95c8c47072e057c09b82b4841b01f477791070ace4a1c81f820c899b15a42af85670ad6133211fc577047d14d622886b889f7141c2c282a5184642aa266c4a50b7e15ca090c1210f150e7e0088c768737092c973433d8eae082c3ed853503d245920c7c6030301048e00987290c72004c3948123031e017c1558249858e0e7a0c7c5b720be0cf2091c0130e52009c091818f192e3154607420d8a7230f20c7c025004e30e40c790e51f420ad461d909d185e0a144d28adf049230d20c7c5670abe311c27d8bc68247159c2af8123031e0e6c62384cd178d063e62a818f187a083429b8c468e531e7c0318097213e1ca2415c5950d520ada414c44f24c520762c491809037143c8e948198b76442c69d481782ea1aa2408d28525ce05d426b9226901f162489c480d82a239923cac50b0f29202626e821703063e248a44661854a19820eac21503a9201610b81d48f3b139c3ce4803818a33f2400c21b18d918de28380c5239d07560bb81d50c6e49223c7c00d0f1d1ff6339864f0cca1bc23fbc17f02fa00a221ac43500ad1fbe05390da8977171425d419d833a01ca3f6c5c522b11fae095812701724aaa3f0c5c90b8a089462e81f88fbf13b46c347dd818a0a823ecc21b09411f3620b8d9885cf141c17384fe8f7303142cc47b39092101c42643f387e60fbc82847af86e646623d6c2170436216a3d0c0a122d11d1e3a388228f33019c05592ac83e308146e581f08f2f0dbc36f80668f0317142d084a68ef7144c8124779a0163a6a3b7c79f255601849124003a51e000a00bcf39002d1d9e2e38d728dcf07a437347578fb6147c5b9421990760864421475193ee276c50789d71412269c6928a0a8e6f1bf404f87f88443158411044298a46311a191c73708520c8c3d7473d8a2a175a356c6ad05c51cc62b685670926013e2c981e5009e00a2386c51502fe426a37ec515092a05f4252409f8ada3e7404f41d383a603c237dc79f07111a762c9869c84ab475412a46f98aea167437186470d3e1a3450c8a150a6a43e237ac2371fad0e2e2088608811b21ac46b80df041602341c588368b3730a45368c270916166a36bc3b10b6e44648a946c98a1e36dc8e946bd8aee15e455846b18a4603d47ef46ada22a0b82355d1c511e50486000812103a23a4a34ec23724e51a6e75c8d548d2b0c341d946898b8a1734174467581b247ba07ec56701fa417c8ad906485cf0d5417346458a3e1bea320c0f51c863f040e48fde8c6342e400c461b80da01a40fb4545a286367c94b412598f63374092452588163c72268cd3d162d12f614885e120521fe224cc6750d29087e10f85d6890716bc36c4421897a21e21e6c3cd08410b3606b82cc887b141c658434f89de0d3a00dc04500350e06081838087bb102407243b5a2aa1a321bac2930edd0ade21e801685530a5437e420f8e2a1d5a03fc50d14a5013e075826e802f013c00b8595041e145403f420f818a45048aa878080ff083c24a828300fd06360c68544854315f469d421f808a1d9a0c8c567094901fe00f854502f2081c8ba81f2809f0dd4263837500fe372402740938ada19048f7407f809e0314049807f042606440ecc5150fde17ca03fc0930542013c0498515043e01fc10980c50323064437c829b03b21f9c6864191818a45540c8421f852617cc3e9835683231f9c78e407f809e024c28a829303e63c0c6948017041e164c2b7852500fd024e0278375018a45048aa87d90321013e1ba84c706ea024c10f84c9009e03141da421f86ea024c10f9155018a0a848a084830dc637ac06582b723590a8628a829107ba07ca110c56d0ace0a8210fc49906ea0aa42688403098e013c06283b50a2a083c110856d092a0f5c384821e876b120c37185990cb6)) (q (ReplayFast.packedGroup 6 0x16fc0198f931f224a943458601007200fc7928103000a388400480191d0e36043428d8e80733e4401f8f2500663e4c00c8e870072410c03b403980123e440198f9308d200e41c78e2106ee40d418f832906b603247cc40399b1e00cc01c8f9280133e440198f9305e63b5c02b80b506220024254852280133e440198f9305e63b5c02b80b50622002430b868f06ba122c76d92a5063e021400c8e87016600d46678cd11f3612c427b8ad11e9600ec2f3815d014610ac78240a380663e4c3478edb084e0c7c01a9099001e018a004c0331f263e4476b8057016a4a9418f82f3010a006474380b3006a4b3c09e81350276091c7cb8f051f1a2b447a5803b01460d74348800902b631f47bc40a3806a01ac0698033014502d600c8e8700663e4c17980350d061a1c347861906ba4b3c09e81350276091c7cb8f051f1a01ac06980a398fa1d62042cf9100663e4c00c8e8700ef363c017875d00ed015e0198f9306e63e3a01fc133007e041a01cc0391f1d00fe1768e21007e3e547cb80331f26006474380571f223e3c1b980bf06e63fa202bc03500d2034c7cd83990146080435c403f8a823e5a019c03f1e4a00cc2a0803f10d23c9201fcf8f00ae17dc941803f1b1d015e7c7803321c6075c08e403f81723e3c01f80571f2200141bf81d70642040c8808699030e410a02bc03f006a0114019403f80e200cc0638d8f1f1e00647c8875d086a17dc87180c28067015c782803302723e5a019c0191d0e015c78280b5021238847ca803519a600cc1c183851f1e00fc04280e11b1e03540828b4f1e4903860198f8f06e23e5400c8e8701da03847c840ed80660424710803f01060e1417a80ed094e0d142f287a7108503b601981091c4200fc0428035220e09cc1048f80807f00647438f95021238840198f8f078a00f4198837100ae3c1405a8035007e021c08181f50c2619fc183403f80323a1c7ca83c5007a0cc401f8d8f250617e433c8306806700cc00991be80670bec1ca80571e0a0424710803519a602240198f25023e44dc1df8253026a04dc76b8f8d01da2692019c057006503860708fe880af015c7cb810b02060c9a085cf9500ae3e5c7c780191d0e042c76b80b303ea183487187bf18a23e42085c0571f2e10dc85a40bf8cf61a6413440578212388402b81171065015e08581091c42015c7ca846b08ae006474386811f1e3be41e2897508fe02fc3c5410b8212388402b8f9508d6006474381030d020dc47c7803d078a0cc41d386990cf60c1a084c0191d0e04240858f248213006474382cf1e0a042400242cf8682015c7cb800502060b3c19b435b9f2a00647438f8f197e1daa1a0c0191d0e001408181091e0a02fc19bced7027a3e5c193c4370f52009482740bf859e412482180bf259232f2176c0191d0e042e085800480af3e5400c8e871b1e00bc19d846b00ae17f4353840d1f1d04be19b812d878a230203bcc1100ad00167c7800506420cc47c880c71f2900167c780191d0e00147ca8077023b031c7c84077912a31a2002cc690c0e18441e281f5000a01da063c3e3105901161a1806680734a0c89287ae803300e400c8de701bd00e601c8e21023604640198f2480733e3c081803500723b5c61886c11b1d00e609a812f1e0a04547924019806a0064063811d1f1e00e479240199f1e00646568d8e8033006406f81030236011208ec01901bd00e60818039008b30c47104039823200ce0968f04803300647ca803310be230c00c8f9500723b5c2388340807300647ca885f00323e5401980391f220fd47cb846b118500e600c8f9507820c9c176811d08e23c94022803885db0bb476b812f1e4a04d46f48f0486833c9409a859f1e090bb600c8ce2823b00647ca8327118600ce6e4801905da00cc7c8862b063e0f0401a8709007338847c781d700720dfc31840338c560c7c1e08035068a363c7c78ce31b9200cc94183ff0e1217e47c983d50cf20472176c0190c563e547c7835319c60d241ff8f9306e623442388f251b92410a00cc4130031031e0bd8d8e8033006420a82ec80333e3c06383c1006a230c93e8d8f00664a0c2fc867900323e441f188cb08b63e5a063c03506420cd47c880c71b1d0bb67c7840301960dfc1be8e210f3e363c19a88751eee2322156d28306e60bbc67785f8823b0bbc18140bd81be036c05e83d2808b011456c40e187be19da03bc37f00ed03267c783eb068e418c4058f910f3e3d2c7c08e2103a20be205cc36f1c4100d605c803501c23e447cb846b0f223e5205cc0c91e4a02e47108035075a3e5a064c03510d102e643880359f1e02e46c792830bee438c0eb8f9107ea3b5c01a813b1f1902e605580c91e4a02e47c840c99f1e02940648e20806b00d40978f24806b00d404a811d1dae04d478284cb02920ab208ec03504c603044d2410782623e3201ac0351f1d02e61fa846e806b00d471080a91f0214dc1f44035910e024404b8095006a3c9408e8f810172363c30185390bb100d67c780b91b1e0bb47ca802d0c06015c30086670bf2444c238834106fe31a43d78035107502e61768f950682180c05280ab1c423c942388f8f06fe0f2c081810b020e3a1c78280b90ee63e4c213849906b50f2e0528e211f1e0dfc1768f9501563c94238860322ee31a2176c34107963e4434b8e2105da3e3c064c0ad1f02) (ReplayFast.packedGroup 6 0xc540e490331b4900fe003801d000a00640c581e911f612b4123831f0082148c7dc403d8b26059c3af9050800f00b400e8005048e002418f8dbd007a001c71e80411f6d00b60048639003a00bc00a869d0b26011c12592af215e06040f29051008a09c2003c03d001236f400e818b005e0014123831f154638f47f9802d00b23e9c2fb85f91ffe43bc33c8189030a001c18283712192267401f403d8086002431c8593005e00f40b4816720a201161f083f106a100f600a801d031600bc01e817f0e624aba01ec01d03163fcc0218005001236f40cf87771a1e18e40178175003206041129195008e01248198deb1d62401419e876d0dfe0a4c1e280ff20020b741f587f3007e00f2021c01d000a00246de819f0eee062c017859300324a44138826b255e08d41338181050e172c2e68049031e383c19e8eb08083318402c401580da005403780411b761cea020c09b013200740c5852a803b007400483170699007601781630012006418f8d271a52370469180990c720074021826501d617fc023804902fe37ac02081e910a5010e00e802f1b82164c8588d2702ea006411087b7093e14142e5851504da383c02183fb08ae213c429905710a9010e24b84030a521d4200ec02f0012348c0b180a1248a42c469381750032010c24f92e70a0a14541368181215e4554023836906a6100c29482f70039010e0178dc10012348c04c81631a52349c00c831f0e62011c024817f1bd601040f484dd11f5010671e8dbd1d6207343e481030dc900be95f82b7003200bc25385cb1c1e27dc2bb8a0b098e23ec28d848b0fc6269c3ad871d13ad00be26392bf056e002400c802f0b6e0edc07a85230c1e01046e581ff0b26056201cc21d02da0102017d2bf056e006407a8009005e148c020402fa57e0adc00c919111f61f8c0178009232a40cc3078c471b9646742ae81ff0b2602bc2e285cb02b2383c1ce86bd09ba00e2020c0410086375c0d28f74808706ac0d38d8880833f7c6d781a91ed500be0368069005e00ce28a84c0805f0054034806d1b8601e43c2401d81ea23ec3588e351fb20ddc019400980120064141801d094e172c70792bf0fc649c400c82b7098e23ec2e685c50946125424480090eb600bc81f817b001e2b1402082d70382470c021812901ea1b74379859b0d8a40742c185d508ae48dc1aa84ff11fd010e1058141024203e450d8a57123628cc129861f14b9010647d812b041600040398041044e080c07a84dd1d8501061728207024203e429180f51cbe246a017c49509260adc04a8097015a02ac0de836924e21fac06f820b063604845284009803a4afc15b80190012128c25384c70fc6125492285eb249a09b40174035803e11f2004c36f003a4afc15b801903160024021903f0026128c25387e30b9617347078041008a1fac01a8f7110a500d647d8225044e4654165820306d205e48e18034808b082c0008e7d033a3ac2021c8fb012a025c05685271ee201144f690c907a900e68a086dd0d8a0c2c3648a0b0e4216a201acac5008603d401a84dd0071010e8a08076807b2b148a088fb018a1a34371865b15ae0cbc6f1401d803a010c81f80910496127c2e58e0f0b8a4abc04a8c8d0736450419f818b012e149c187836b06de006402b8085090e00f42bf83bd08ca328c3d9408580ae0074021903f0122092c24f85cb1c1e4abc04a8c8d0736450419f818b012e149c187836b06de00642018343082e3404042803d8616190401983a3007902162bf80c5010a031424f85cd0b9604ac3ab8ebf09663a42042cd2f1921015e00e8043207e0244125849f0b96383c2e685c5255e02541cd833f0316025c293830f06d60dbc0ba801911f6015c20180c5090a1fac37c4057890e015a03bc57f0a7d015e14d83bc808b002401fc35f0e2100f63da8a048077147c28e8a0680733ea48068e432022060c1bc8b08806b470c50589c9141e13ec4eb403389ba27b200ec33f003a1a74012818b008600641b7903f06d60c3c04a809718ce007c28a81f715e206c41b480330ece149c01a8e0f24c602f401c80f504163aca01ac043207e025404b852706d60c3c19f80330ece0dbc1a1841324c6037c01a8039818a057c758403591f603d4388403386de19c447d800907aa27b40c18b08805f03d417b8fce803b009400e833f00860064017859301d6079413a836f06d60a0c011820705823bfc633402f84fe006620d8349003226a42e2841b006600bc1f889a90b9216f42e285df0b16106c82d826101d609642b98495006a01b4006809101321afc81f822303021f2a01ac41b20b626a4189858b0b7a1e046f283528067411424f402f9352177c20d827920b5006600c841b005e010c1a9402f9352177c20d905b003209e42e2858b0b7a172424f83f307ea0c5c2b78181005e34a41038274805f1f0c1a940199352171425340059f1e00d47ca8005063e006474380091b1e00bc0198f93078a0ab2002c0091b1e3e3c19a80391f2e00143c88f8f00323a1c7ca8cbf025900e67c780091b1e001400c8e8707c60fbc7ca83d7025d00d60638004801300247ca800500663e4c00c8e871f1e00f4177833106e60f14181867d0d4e00d41a28f99018a103a01ac0191d0e3e3c0198f9306e600247ca83c5066200d437d8baa806b002400c8cbe8013001401a8044800b)))) (q (q (q (ReplayFast.packedGroup 6 0x2c406ac3a5005502c600c818680eb061c03a84f30b56061a03ac1870bba063c45380b10a2601d41ba889901aa0aa442c40d59156147406a4075816201d40c340d581aa22ac2d781890f2502c60c7844d030e066c0ce841f009b002c0588049009906760cd882501722284453802b01aa22ac2d7889f07020eac28386d909a61a84198926a8337063c45380d5115616bc0c48eef10b214743648160831f00ac1d0889c831305840c384e9003200aa0c3c8ab115202f4453417b8aa205be0f4859882870c040154139a2961ee205ec6630afa0314810404d817a0f6a015c02b118d00e60bb84c2805b15e431284c30b76084c0ba866518de07ca015c161007221740b7804d111600b4456802b119500b609c84d7007200b442e4139809a222c0b781610072217440d86d10c8e452405c404d82de01340bd81610072217426b8e95115a02e40ea889a809b058401c885d042e05ec0268139118a13b46bf88ad044a33fc3c94139807221740b0881b0da21b1c4d0889a8073141c0bd80390bbe0a4405c814304ee3a546bf84d71136232c46285830b6a04e20a1c14302df14744654143828605bc4654143911602e40b0817b0e0a1c1c32386bb1aae23140c4814282df222c0b7889a807300e426b8161115a086c283817b009a13b4462851b0a861b4487680b880730584456821b0a0e05ec0c388c509ba146c2a186d10da6191c36386bb0b52355c1aa888b0b1a02e419582970a2a137c02f8039031305d4629889a807314546c381f90ada157401c4187915a232c05c817b028605d40b0821b0942226a016c50b02c205ec0268e95017200b4445417b919201340bd88ca830b02c415b417b8a0e1f720bcc21b0c6d05be15291b482db1f940b0411d8b5e1a34382866b053e047415c4165889e18520b0c16102ca0a8c2088609108a0e84423416582da214c06281650fe905b6424857702ca05842d584ed109e006442283a1108e1134178885508ae160c32241658a0e21420b0c84d02c200641d2884482c3214c0b081650806182415b80c502ea215442980b9244e21020b2c85302c202e40b4817502ca211c2868de282cb214c0b080b902da1b8c323816482db41e42ce858103d220fa0b4c2b7257e3674058841309e905967048ef908263c820b0c8530f66058442382b702ea14344298de30171058642a851310a61ecc42683a5108a4584427905708b2212c223877510a1057e0f08ef080571614015415d992e0e420adcdc103e10566248816e828712443ef413d84ae14d209dc58f063104e6283843a826f0c7c3a14133a2562882097c413085904b61a784c6825315d440c411f8af2362c0bb8ff8823b04cc775410b8436032200ac5071c15002600a811d15a6047c54f810b142e22044518d7f14f210c40048ad4802b042c50b89b711022b3c26e88a313421b1c00a411f942e26dc440811f159e137412d88a2823f26dc08e8ad3023e13a400c8aaa823f220450b810b136e047456984ed0566089410b85b119fe1b22085c10b1101047650b88810a16200c56a410b8a3a2b52084c0f323ca04c451a41078aca13d2082c7ad043103fe46c863711a902ee10b8177017645ca07acda50b4636b2076c2830e1d038608b861c81ab15e405c40c7a50a0ada061c9010a3623f205fc79f00c2190a05cc0bf019e220c05c80c3018d02e60678883017e0dc405c8875074a379c43e40cf817e0f3408680ce81a7086c38940bf81a6006441e80bf10ee143444285af1e9e220a069c0bf019f21dc1d08874817f033c00c80be819f02fc06784031bfe221412f844d0b56177426b84ed10fe20f43cc851f01a610a43bd40d3910a16bc00f86c910ad033e05f80cf10ea00662798018819f02fc6ff81ed110a220428e85130b5e113420c85ab09ae13b4291883d1a5a1b240679084817f0dc443c88850b5e220c2be80b910ea02fc82386e30cbe2202067c01f10ad03361418006819316ec33982bf02824ab2063c877074621f2061c8770a1a0a8c43a828b110902fe2018609084102e643b851322c221fc05f80b90eea220205cc595063e21dc8b0887f017215fc05f85970dc61b1c2288455088e21ec34f88791dc60f1c41080cf019a15d42d983ab08da1b6c440815f0b520d640b085e2817f458443f857f017216643768673080618ac336844d110a415c22b8cbd08fe20f443981411c8902e627284d910ea458443f40b581a208fa059c7bd11fd028e02486cc8137160c8bd40998132026c29640918a221b62042c8d7256e20da03cc63d1b6101de5278521149901ce2c9925c80db12ac0a140098e66151c004406998fa07da02dc5770af229d202cd2e704ae024a02bc20b0c5101160c1800480873a0c747819b1ab9010624785ec805f07a4017403f889a421201ec66f0f2d00be373865b0dda19cc6c6402d8af206d2015c215053e45ea00ec5070a1e297a00ac6d11035002628581b304661982003c01d031600bc0048019063e091c34e8639000a0054016800703d214bc47d84af0082010c01f8e251a8238e4533803d21de00a42fb802b00b5010e003801d000a00640c581e911f612bc25680090eee068c6da8dbf062a40ca020c01d0d3a00bc00a80070a5e1fdc0b281c0807f007434e802f002a00240c580070a5e1fdc0f48019134e001447d84af095a00fc6da8da11b7e) (ReplayFast.packedGroup 6 0x1b0201bc413214900862288940800f010c003851500b6426a003c02100ba1e1c24d817f0086001c02d801f0cde01b402782fd00de377401b802a80df437437a406d8a2a114c04987c50c35013e00380430cde016c141802100ba1e1c24d83af218a14542c9801f0e0606bc1e887c5059209d46918d29012a03c409b802a80870ebc2c98deb08261fe46e88dc900861c0c8f040439b9237ac315802100ba1e1c24a8515003e087a003c02100ba1e1c24a8515003e013c3158deb1b92010c003404f804201743c38493092a0ebc862805b0b2609bc075806d08a201bc386804e80df00343c78ddd041d01b602e801f00420ebc8628787092a124c28a805b0e1a01b402792bb0d9501b62c98021075e0174862826f01d61e1c24a849300b613d4386804f02b2377472687450ffe0264036405d8b82383c2b38f9d00b601bc698805c80df01bc2e08e0f00fa16dc28a805b06da13d480b406f8b82383c2b38f9d00fa16dc02d8593075e34c431c805d00de0db417a91d5226e009c7d584010142025c1cb81c304c231ec07e81a280bb18e402f82490505016e20a80210b26007c1d7913122c6196465f85cb0b8e17042d28787073e010e24d821e804315bc11b8f9d0042458c76f40218ade14542528043093e135c0ba80211bce08b41d7805b08a647bc09980cb0e7216743718647048202e202dc56f0a2a1294021849f1f3a135c0ba80211bce08dc11680db197e100c39c859d0dc6191c02d40438ade3e7411b8deb1b92036a010c237046a00842288517233e010c78a802901b60bd43164021804208dc11a856f08a2145c8cf80431e2a00a406d82ff091a0d949304043803e0ebc28b80831e1601242eb4021804215bc7ce40219bce1454021856b00420b540a840438ad6007c010862f0ade145423184a50fde017416b8725008501762b78515010e08dc2b584a5003e008431784630fde08d4014926f1a7e0aec057847500ba04ec0834087804215ac00f80870a2a118c88a861a810f15ac00f802108963362010cde70b8a007c01081e50c360b7404440218b8e17142b5801f011607bc01086950e4a37cc0e940218b8e3eac04385c70b8a15ac04581ef046a0084161856f0b26007c1d7811b0b3e07dc9448a69014209ac777809d014e0f9c0b58242814f0ebc6509137059a0fda04ec3af05bd022e2e2801f02a2027408d808a813b171c0a885c5003e0ecc8c98477011705546b28095008502260dd8152810f171c16d9131050501c63cf86df00c5017613182590d59016e11e80b8804703ac11b80230b2603b43c140439be607da01fc4ef0a9d00960bb91fe800300040b0400f80860492000c1a70e9a048c8458001019601c4007866f197e2dcc04e92d303061cb2007c0cb0bbe162c2d284d72116003c1098cbf16e6457c283851b0a861b4436986bb1aae016c1da400f819632fc045807100ba021c8458b73013a4b4c07385df0b16169464e836f003e135c84581830b0e30e400782e5052e430412683bb0182195c2b986c3091212dc184819c801f007c05389a5029e003c012808903c600fa045c0870a2a06bc25240878196422c65f8b730f9202e440492d080bb032c2ef858b0b4a135c845805d0426021c65f8b730f9202e403a92490c9618d40d6880901161d1a043c0cb197e37fc5b98515098206c40ef915e80bb00d4065908b010e06c465f87c9017205dc02e864b22924b42045c0d1111d021e06585df0b16169465f87c9013a02e403a8e1d09ae08c419d80ba80e3032c8458c49032637040ca8dcb00220254012815b1daa1f6c5b987c922be02e403a848b0a421e52000c58b0246422c0008c49032637040ca8dcb0022008c013839f012a02844d2831d07fa0fe41d483b708ae00940ad8121017201d440f854910c500960438089003e29f2000c12300020094845858b024a01c4092869b005501c63cf80671a6202ac0079217076e03ec01583230e8d00962c581232116010c0d9802480870c3406f9221075e1d52012c1230d5e00042ef858b0b4a32748458c33032e18fc1f883f5088207040e48025003e063c04480710356022c0da80b90e8e1134162910703b61f3c021807522861934310811302220a140798a3b1d31063e84585df0b4a0094619818f004603042b9849b0e79063e84589a4804b26940128c67063a46540c741c9812e0bac4d241c1801e26920dacc33031e0b9486080c118b506ae61982d7134a029c0c7814f001e319c3598088832f422c09180010e8e30cc2c586af032e01c418d83890e5d065e05c8075228619343108d612442065c08880f311d2060c448414d867600aa000c1ab000206740154125829a037a000c7230f3e1df43378e85000204940e88e76835706ac0d9c0671a62025c3d541ab8e5a00aa091c1a70245068e10884d48247068c3a68123090223c40ee88c482471d342ef8293024615a43f941a78bbe36520d2c6530b9600f20d1c74d095206940d181238526177c3f984550b6e048a0d2c74d0bbe0a4c2b487f30347120439a40c38a3e030a092c0011d1a0be47454123993a422c091855f05261d2c02f82c7024a1bba0cfc5c10ca631120cece170e4d066e6998dcb05c106668a188a2831f0fb40cc81a5033e39da0c4c183160905361d78d58822f0e1c45840e198a6228a058c0e1022e053203ac0751146)) (q (ReplayFast.packedGroup 6 0x4e466340e381c6043c477807d018a15f42d78d3b0a0e021a071c10f11de15f42d780c50222095c228813d25be027c06583d30806324428380b901c62c62088c2b702ea34ec2868ab325462c0a087c0c511de16bc431850f019e376c7b941098a1e143452440cf91de000420a874d0056100c067882f11b6224423c81610b5e4a64561864b0c9a141436186a31e7a0f24474855709c6147c25a41079cd62fca080c8dd1eda02e207fc331005503f614e8c5881f7060c02285a31d2103d691187fd0e1503ce14e854481e315e408e405989ea0162077c07d0bc20aa40b280e904560232076c2930fe503ae062840721d61fea039c29700e5039e2048a1e81c3143c2838a3081bb2bcc34640db82ea1a3406ccaf318a6014206bc7411089015e38d805706f638b2051c00b0146005a060c01d080e35da00bc5131b3a031c228878d002d02fe07080b88177143404e40b795e634dc3e8405b80b601fa01cc50f007102be14b8544815741ec2ad8caa80fb113403e92ba814f01fc37181e90aea1a3467e8fae80ff02bc05581e90b3a100c1c5818502ea02bc00381e90cb6029c50e807f0139029e0b786f702de152c2ba80a71b1502ae057800703d21674201865b0156298c0c2850f02ea027400440ab83d2167420580b7015e001c0f4859d080605bc2a5865b0aea18240c2803f176a05d452280ab155d02de0f4850102dd02ce28a874e815f07a42ce840302de15fc2bd865b0a0623f418b812c8157029c04840a9a23213e2053d071229605ec11e40a582ea0276094854b0aaa447204cc4331145023e7f986271ff5023628a807d06ad022e3f6880e8113168c3cc85cf0079021e605898321d62fca042c5990dc6191c04382450f460212043c5990dc6191c629894500d62d5a042c0c50b321b8c3238c5316ca17d45a540818b9600b2038c4dd103501ae0688245065a35aa031c0f51b51018615b808108f6031a02fc50f028e384a02bc71b09c2072c7af402180224b6447f80b900423bbc0304021802223d40108451009a104c06a4021802223d403188ff0a0e008477792d6804302e4105905d030d00460358021010e0224059805f10d602146f3820b01be023402b8095012e023c054913700223a7c74081bd038e3a5a02fc021011202cc035805f11761cfc045844b0522145439b92bb24a2159c6218f9d00e1022e04488ed010e20dc05c820b0212061a044c4430b6e017c45d85e101120a4466c40899b0a021c010808511ae20dc05c857911fe14242d885bb0c46336c08888e301960ec406e8082810f008446b805f11761784227814b010e0aa41df886b01120ec43fc8082811302e402f88bb052623fc28485b111c6477c02e80ef0cca3e9403a408791da379c47180210166017c45d88d711fe1dc422b84730a9a240a041c3a10055008602f88bb00d6008414985e10fe6144c0c84021830e043c010886b11fe142c036d05d01710086087844d00be22ec14885170042037c3e9805f117620dc47680f32576437c63540218a2e017c45d8291106e01ac2f084bd0c5e4b3486f88ed01e630bc010807080d701b4838806a80db05d4034c069017101ae05c88ff0a0e15e4241890280d3314c03a406391fe02e4030c86b00ea2014429405f9206061c429829d0172017c46b87d9102605d46ce88fa80bf143405c857901a501762bb85ba80b71b8c2ba8d78809f1064000400d801a14c2021c0b9228601d201bc199017100a61d7802923dd00ce38a802a8053001c0198029055500ce01980298a2a00dc06b8007005212442e986fd047100a61d7867501ae001c0b9824b000e05cc01b80d722c60ebc33a801b000e1bf424f8029047247f427a4033803e006c2298033075e19d40219163000e0a0433888071fc236c4024c3350055010e0308063014a049a01bd1630066114c00d8007075e00dc2088043050219c44038668808700dc2db855f017e010c3b0805f1dde1d22021cc2f07d604d461a40378b6e157c3a5805f0bf60aac15883fb0902119a019d163006e046406b80d900d6006c00383af008601242c782bd009e40ec31c85d30472059c0b88032809f007c0038037023204540218049009e19c4155805b100e341a02dc06b006e036406b82bd0b1e046400383af0ba608e40b38144809f04043448068809300dc00d877d003600ac00d84f50666010e003827e806f3bbc66587350037006c6f580430092104c6718dc90c56001c1d7830d0f7602dc01b83ff24a500de70785c70ea6379c6e4841319c618ac02d401b8826000402e8dc91bd6010c62681750196383c2e38007025e0ebc67180370c56007c13f819b0ece107400d834b06a60f5426b849b0ae615ec60a806d0c9e1bb42cc804f11f501b646b806f1a7501766f580431b92001c2098ce30c56084c1b5860b00ba000413f834b00d901be1228af280db0f5407f88d680bb37242098ce300860dac70785c7000e379c31587530696016e14081510ce202cc3b28f348087383c2e3800700da1d4c003812f1c1e172c3158deb1b92017430584c1189201b42098ce3061a016c1ff907706ce0d2c02183f880b7182c15b805a80db01746e4862b0991017600f8e0f0b96372431585c7000e04bc20981f303f63124340816d00ba000413f816c80bb1d4c140405b84f623ec1ea804f93da01145844043812e) (ReplayFast.packedGroup 6 0x196c370901d0ce2023c8c58a3700b63b74070408f88ba0042046c1031dde011c2898dd5207a417c1b78f84808f16dc062865b0dc24074371864702c2144c02386710be602342be8ce7251609f448a408d92322204924894a808f011c289903d0886117c92c841708fe32f405840478b2a1aa41db85130b6e164c8288181008e40f2043c087010218ac00485930dae0212040c62b0101021e2228e0f0102021c15b90af1c9a0efc88c84450b6e383c27c8008810f0adc88c83b1088a1b341ec40858b2a05a2040c00700110156629817500a901ee777851501ee117c91b87f7202e12e427a405580aa0ada026c0c1016d012e4878995129618ec4ae40418872004200ec5750d1a33f47f6400d889e178495d82a9001a0a34077879f03b2079c61e8cdf201e1dc2006c5e105523bbc22792bb0a2a00740068251056e1d8c046400d8f121cdc22792bb029600341b781e701d230f466f900f0f9900762118000801b0a54931400b90561654015866f04fe0ccc00e8595105600240b0802b09d609fc006800b017219bc31c867102ea127402084251a39010607285f32546208a00ec595105600240b0802b09d609fc006800b0172039433786390ce205d46de8db9093a10942f98d371045002e05c800900560584415817509d6002a006c02b10561394004817508121084005d2a3111d0026415866f1bce00240058041003900262ca827f0c72002c004882b0056012c27a8715001a19542b883d708060072006c17d001a313404f84be809703140158dbd06760072005c00910561654015851308a20314005804d189a0f3c13f8639218a13d493b808e803b20ac0ba80b9018a167437186471a6e012c0f582af1a75002601480b90012450441580c501490026289882b02ea16540158671001217cc03d8ad102ad002612b80931dde10bc00e800911464a8c4088b22803b00748aa8524803b02dc205801c80d700ac204876909a101962238010809715442be8581047a2a02020c5750056102c395886511a216bc2be81390121005e2c685a6802301044598011002e0dc40258734802f013c00b4011802e000420c804b002e177c00080110526019422a87f30a26159c44486390b46127a032c04b175a2f5202fc2950349010602080b880bb136c015404191de0174431804100bd017600881c500ba3bbc467405d90c600441b888eb0052233c47785090b6215e402e814118b20a7c035405d8b62236c284805d0cca193c008806500e901ae020889080cb0a5414e808101e500b614e802c80bf143c078889080830104431805f002e0044114844f0b1a1a4c14a86531dde23bc0358051053a16ac15a84ed00ca147c2b1406b82c2005c02f84190022005c47785af089e15e4085405f8082218c025802b00223bbc6f7804b00223bbc5d6404b8032005a020c8ef02c205dc3ec8074802f010400b867100fe1bb4339804b173227f472281312299012e4778017008219c403f86e1203a15f48c5813f19cd010600b88ef018a196c8a580410aea460c2414041802e23bc0088eef056e05d406280b9244e005c47780c50a2a004402082930bc2052c2f9843d25c501060088eef0c0a2d2a00bc04117b614345b389ff159646446ed80170a2a004414a804117b61bcc36c84c3223e41c40ba804b17360e8c606844f0efe052c057808c8097034c477401794ba304c00b8b6680832d9c0088eef14ba304c00bc0e3159500460898017017222cc020804b002215e40b0805f11b6112c20f8c150215017e05c882f01a2417403a404b810a01fc3718575009619744c1404b80be01fc02586e30aea19745f9404b83d2012c02090e700d6100c0ba82b7018e37542b6856109262f32042c0170ce1012e477832d002e2a740428a77053e012c4da408595e6029a02fc0b90082112c196805f010a095c09e92df013e03140658659080616743718f1f0d8e23bc47585590a3a0b9a042c2b702ea233c06280ba80bf017c15b8175018a042404e405f8716010202ac0c5030a3d4479c4041802e22cc05c88e7105e23bc0a385790b5e017c042804100aa03f2020c5790b5e017c5b38a2f008243ac571800716ad01562868507053a015404385ed14ba04445ed4087818a304a042c147010a14142838b6504620a7407a864902ea456447440858af216bc0a380fd0d1a19ac14489d080830a7c2d781470082436200bc017021e0084067807f0dc6376c32e4017822a0214087802111de16bc067807f0dc6460c00b8106810b021c087802111de16bc067807f2296376c03e8085198e2aca042c10f0042021c03e82b702ea23bc2be80cf03d20212043c087021e376c067802100fe1b8c32e8c0a802f043c01088ef0afa033c0f4808502ea005c15b4087822a11a406a810f0042033c03f86e31bb6029c32e850f0a1a033c04380072409021e087808700410456087802111de15f42d780cf03d22bcc69d410f821e02e403a88db105e305411884cf0227141c475410f9a7e033a071c80513fd033e06780e315962c6c6ed810f14ba143c4ff914920e2120c477410f91de033c071810f17b6143428a8b1b1bb6120c35d89ff1826355c47d874f0105043e06780e3130a2b2c088810f11dd044606580d1027a2fd2087c5af019e038c58d8acb0672304a071c0b911de15f42d780cf1bb6038c08884e713ce))) (q (q (ReplayFast.packedGroup 6 0x3b43e4400f8016003413b80510a1e141c0158a2700161414000800d0b46425c05c84030bbe057c007914100ca00c667587c7006100ae005800d000e00042d190970a0a42b420180b90a0e143402c815f0022037c032827724ca00ac0c98be7006e06e202cc00b01720004201805900ca3b8c352864f048a05d402dc00b001a0e4c00040598016003413b8b0680a3002c0008403015602e2015cf3d00150036005874d0016001c0068001083200ac025c0d5020100ae006800701be012c0098d5100923a9a009c0671a623a9c04b801300560c74754404f839e002a025c71900150036005804b001a05240a582930bbe13cc03386390fe61cd2025cc8500150036005800d0526177c174804b04560144149800710510036027800d00a301640258734809f002c2ef829305c60ba410090a70016013c26687190526177c1748059232a0b8c85f800700a212942e5812b1bfa015618e803280a3002c00082930bbe0ba48ca80590ade0a9c019404f80160f9438f404b80161d3400585df0526115402587f2807f013c005403789ba03ea018c00b212e3a5400385df05920b4467582d300b2058401892d3004200fc3ed403180ea002c84b82d11d2a001c06f90ad02c20144164805900aa002c003800108060acc05c8021042e357c7618861006214cc01b40598e9a002a02ac1a1040a3a846a78e9d1d2606a41428e7b1ca2319c07c405182ba0682026c07714a5012e3298638808f002c2c480470b4d003e14980110ba1001e005804b079a162c20a8007075e3b543d8800e809710546ca804789da1244021c5c5093d001e00583cd082a001c0868de7197e032c8a0806d013101060a180231b4d00de05585531e9900263f88037001100fe17282910f92085c7ea82a500e900260278008806f002c20c8480805f0074020402b864200aa014c3250055008e202802a804313a401540118892004200ec3b70021006e2e1819e80130024105400b80420026005802300361244063817500124554003859100fe1b8480e86e30c8e15d436b80bf0022011c96585190bd2035200dc023010e00440048023003601840ba8595003a18ac02c401d80fe1b8c323914b0aea0364711401b8012008c0038023003602140118e4d0b6e002463390af0151006e00e801b001200bc00d80a30045007660a800900fe1b8c3238023018a02140ba82a1003a1e8c037401b8012001c01140098046002400d8029164a008c004862b056e05d48a0803e8053008c004862b00860ada011c0b9004600a401b804d0a2a012c0ba80c50a0e0272026c515009605d4062913f110216643718647013a4a8c1228b13055e0344777893a809709444154037804600a40058037009a1244025404d905622040ba80c5009a027201bc5b100521244011800b018a141c05e80370097031c021c53d02c6062a01bc59517763c72014c023001603148aa8029006e17bc16c4037805210fc00580c50aea3bbc01b85db0dc619744c880eb183100a621f91550046002c062816100523bbc01b85db0dc61ad4440804311462c847748c1e80532c94025802914d6289c7748a308097455459280c50dd5010e06285db0dc2194459290eb127626440c1822f049d00a601484c50fa900fe0628d3b013a2b6a01bc0c50bb61ba436185230eda008c06281610b2a037c13f8eb316e6457c3ed86b725a5008e011800b00fe1b8c32380c500860144025840301ce101c01580bf114600dc01f823b24f60f0c4c490611315014603f86e30046010c32385750cba2d748af9142809701fc3718023008603142ba80e50096455472c868c809701fc3718023008640e405e915e808745542ba80dc804745540118042808f4514346404380fe1b8c2ba87a50d19008e8aa807f0dc6191c2ba8eef01b60ada00ec2b702ea0362005c00b0716008c00e9145001605842ba80430dc6191c34685550b6229ac8b98ada8087031403f85db0b3216748b0854b00d50076005807d0ce201fc37180c5003a002c03e867100fe1b8c323808100463bbc2ba8e5915e600540688042802b1974602400b802a002c15b81750046012c25c80828017005422185b70ce24aec15b90af0ce211840054015856e05d40118161182a011c00a850d00a2382c54040518a1a014200acb0b002a2fb2028c0c50251012e03f86e30c8e2aec6298b54808f01fc37180230aea011c32e8bec808f1434053402fa312029a014c51b0f39008e0148023018a196c371864702c233f40708af32492015482c85070d9d00a6014807d056e05d4062865b0dc6191c06c8cfc805303142be85af1a76008c062865b0dda19cc3718c2b0c8e2bcc283804b005200bc02a86f1116100be028838b16b900a6062865b0dda19cc011850700962bcc33885150dc6191c2be83dd01a249ec015806f1e3e014459b916102ea08b400f818d0b2a19c4039802e80470584023805b004600ac00682b702ea0314046888100f6489c204802916b9023615b817502f20e8454c9227165901ee062807b07422e1a03dc65b0dda19cc3808e448047016c0068671008e0adc2ca80b30a2a0a5400686cb02fe05f403d8417019a126c01187f723ae0ee412a405b808e05848a08f58808f023401580470a1e0a2a023c08d02063bbc02380c50b2a016c2f08293029610f45188881102e489a02dc011018a) (ReplayFast.packedGroup 5 0x1c06f800500ba3ac43ab820c803b009c00b80850e6a012400e4027802e02140298032803b005c04286af07c6001c201801d08aa1f0401785050a46369c3b68ff4803b005c042800701be012c753400580e62dcc05d8e6480030584027800501720004045817511ee01ac4008892800b000406a8059008d000600b8085009e000401d80051a66372c8db804480030584000801d005206540c980a1004e0152014c4551dde001403b80170806014403c921f0122144c93b821700c63f1c0148fc4808b0354051825c8077020c06b80d503122f7a01bc1bf0106015c06a8a4a803b002400b836f0002013c00e83470fae07f439a401d809e0dbc000800900060272004c017010a1df2000c007009e00dc04b804b012e008400b807f01be100c0048c751d62000401580bb01720354449815f008a00749544037809e037c039879b011e3992012c09f0171005e04b80bd006e021c2e2879f002e19bc1b140178106029c00b85af010e02ac3cf84bb017215e48a0868d0c66014c26b8523017e0134012803a806f025c04380bd015e02b200bc0ab006e013c00b40ad815a312c3cf80b0817f400c07f8ff4817b02f46dc80491fe102f607f814d1b65005e06a88f68003000408b400b802e002a05dc00109f9018e031800a8117022c00540898112002a05bc001020902ce064800a816300043f040af80021e82055d05b001502a600087ac814f207400540038002000a052c80f0015028e0008298813f0004577409d9cb6002a04cc2290015025e147800a81270004640409180022052047c0010e2d0236000927e810f37e400540858836002a040c5a1001501fe2c5800a80fb0004458407b80022e1203bc001055501ce000815080df0004457406d8002209a035c0011169019600088b880c3000445e405b800222da02cc4f10015014600082248083168c005403f8002216a01bc4f3001500c62d5800a805713b400540198a1a0102007c0190015003600581610032003c276800d000222c44728015853a01d2007c00b0b56035446e400d80160064010800111624534335821b0eda0cac2dc8507002a204c6004009801600040e7880c8003001c0048001119a00fc1d188dc8003002c000800d0b46425c2ef80ed0016144c00682770012001c44780b90af2003c03285b300b605d4878864f0b76141c470400f8016000400685a3212e00c2004d155001200ac3f3800b0a2a000400685a3017200dc25340098056003c00481610172014401cc03900e901463f488648057003c01580b900b600de0ba84c300e900ae00380b90a1e141c0158eef22b900ae0058001001a168c84b80070bbe)) (q (ReplayFast.packedGroup 4 0x8f42aa8cd6800717c40018900804b058428f80250152005404d4025802e135c28f85af017215e4364803e8017002c00b40218b62146c36a401d8a463b0200bc031003a005c2838900802f001c00b801d004237fc0b0821b1fda451c0468eef11b2003c0414021817221b401c8160803b001c00e85af0172005c6ff80b700421894098914680431e9400ec017003a001c05c88f300421f9c77780df00e6457c049853b1ce5008600f85150b5e00b403a401d800e16bc6ff851d0a0e058400780212435005e00b80b900ea00c4003801d00de3bbc04f905d0a0e019200ec3a300d5005e003803f0a1e01842d78dff017216ec327816102ee01a2006c0070019004e06a808300f50006044800080170204000400980820002002c0b9038a00140b08009042a037c0288c73023d00260028161017201842d7811e800b00943cd915f0172075403a40038a3601c2000c04f00020294248802b008500060008017000e021400180050f3e418c56892d506d60cfc00583610d3a171c2e492ab0fd603540808778800b00740024003803a000c002c017010a148c6df80d50d55000e00b8085000e0024001804b0025000e0018009002e202c042879f00ce3bf40fe8095006a00da001c017010a1e7c00380010016171c2e480050ede000a002c017010a) (q (ReplayFast.packedGroup 3 0x8c00c806a8017003400380b9000201f406880170012000c00784a901be002c00e851f00c1002e003800b00fa034428a8023003e01ac01e8c330ef601bc2868143016900360368001804a0584001800f002200040068eef0e69003600681b71061000628a800f002e000400c80151071006625480990a46030c623401182c2000c01280b90af2001c00580170012003c0108015107223dc4728eef0036185446c80190021005600a88128043005c00484d70a2a003c0008c450132086c0108834804b02e40b08579002e135c10d8021120203d403a40218a0e0082001c02510da02e4012816102ee143c00180b90c96) (ReplayFast.packedGroup 2 0x3c0058017005602e40b0800100b623f410d80050106234c77780750006001a002c00111fa16bc05c816100b6086c00b80090af2219c2878005089e02ca005c0170056000406a88f0800f0e342d64005800e0012001c00716e5000600b80090006002c777800f0002017c006801b0132004a006c00700fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29771 : (runProg 6 (evenMask 217) (s29771,get4 s29771 0) p29771).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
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
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6711 := (m.poolC false [51, 54] [60] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h15 h28 h30 h40 h46 h56 h64 h76 h84 h90 h93 h98 h107 h114 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u15 (R u7 Z304 7) 15)
  have u5 := (R u15 (R u7 Z308 7) 15)
  have u3 := (R u15 (R u7 Z311 7) 15)
  have u23 := (R u15 (R u7 Z314 7) 15)
  have u39 := (R u15 (R u7 Z315 7) 15)
  have u79 := (R u15 Z705 15)
  have u104 := (R u40 Z2030 40)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s29771 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4636 u117 117),(R Z7764 u28 28),(R u1 Z6 1)⟩,⟨(R u71 Z1163 71),(R Z5173 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2241 107),(R Z5779 u117 117),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3359,Z6923,Z3359,Z3359⟩⟩,⟨⟨Z291,(R (R (R (R Z4795 u12 12) u76 76) u90 90) u117 117),Z291,Z291⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5326 u90 90) u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2503,Z6188,Z2503,Z2503⟩,⟨Z3642,Z7089,Z3642,Z3642⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R (R (R (R Z4900 u12 12) u76 76) u117 117) u127 127),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1723,Z5454,Z1723,Z1723⟩,⟨Z2741,Z6532,Z2741,Z2741⟩,⟨Z3880,Z7309,Z3880,Z3880⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5031,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u40 Z1940 40),(R Z5597 u127 127),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u57 Z3022 57),(R Z6796 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨Z4224,(R Z7578 u28 28),Z4224,Z4224⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4735 u12 12) u76 76) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1222,Z5209,Z1222,Z1222⟩,⟨Z2282,(R Z5852 u127 127),Z2282,Z2282⟩,⟨Z3456,(R Z6961 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4818 u12 12) u76 76) u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u15 Z1563 15),(R Z5347 u90 90),(R u15 Z1563 15),(R u15 Z1563 15)⟩,⟨(R (R u114 Z2608 114) u122 122),Z6260,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,⟨Z3710,Z7126,Z3710,Z3710⟩⟩,⟨⟨Z699,(R Z4941 u90 90),Z699,Z699⟩,⟨(R u40 Z1819 40),(R Z5490 u117 117),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2836,(R Z6616 u98 98),Z2836,Z2836⟩,⟨(R (R (R Z3994 u12 12) u76 76) u93 93),Z7385,(R (R (R Z3994 u12 12) u76 76) u93 93),(R (R (R Z3994 u12 12) u76 76) u93 93)⟩⟩,⟨⟨Z977,(R Z5065 u84 84),Z977,Z977⟩,⟨(R u56 (R u40 Z2042 40) 56),(R Z5637 u127 127),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨Z3115,(R Z6819 u28 28),Z3115,Z3115⟩,⟨Z4318,Z7612,Z4318,Z4318⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1312 u28 28),Z5251,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2347,Z5984,Z2347,Z2347⟩,⟨Z3545,Z7005,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4839 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1633,(R Z5377 u90 90),Z1633,Z1633⟩,⟨Z2649,Z6356,Z2649,Z2649⟩,⟨Z3787,Z7169,Z3787,Z3787⟩⟩,⟨⟨Z758,(R Z4968 u93 93),Z758,Z758⟩,⟨Z1852,(R Z5524 u93 93),Z1852,Z1852⟩,⟨(R u56 (R u40 Z2897 40) 56),(R Z6721 u28 28),(R u56 (R u40 Z2897 40) 56),(R u56 (R u40 Z2897 40) 56)⟩,⟨(R (R (R Z4046 u12 12) u76 76) u127 127),Z7476,(R (R (R Z4046 u12 12) u76 76) u127 127),(R (R (R Z4046 u12 12) u76 76) u127 127)⟩⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z5091 u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2136,(R Z5689 u117 117),Z2136,Z2136⟩,⟨(R u126 Z3198 126),Z6849,(R u126 Z3198 126),(R u126 Z3198 126)⟩,⟨(R Z4416 u93 93),Z7687,(R Z4416 u93 93),(R Z4416 u93 93)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4774 u12 12) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1375,Z5296,Z1375,Z1375⟩,⟨Z2429,Z6056,Z2429,Z2429⟩,⟨Z3594,Z7070,Z3594,Z3594⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z4864 u12 12) u76 76) u117 117),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1654,(R Z5421 u93 93),Z1654,Z1654⟩,⟨Z2675,Z6452,Z2675,Z2675⟩,⟨Z3858,(R Z7250 u28 28),Z3858,Z3858⟩⟩,⟨⟨(R u1 Z828 1),(R Z4990 u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1897 u5 5) u39 39),(R (R Z5550 u93 93) u127 127),(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,⟨(R u121 Z2955 121),Z6747,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R Z4128 u84 84) u90 90),Z7513,(R (R Z4128 u84 84) u90 90),(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨Z1110,(R Z5133 u84 84),Z1110,Z1110⟩,⟨(R u107 Z2219 107),(R Z5734 u117 117),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u126 Z3306 126),Z6888,(R u126 Z3306 126),(R u126 Z3306 126)⟩,⟨(R Z4510 u127 127),(R (R Z7733 u28 28) u98 98),(R Z4510 u127 127),(R Z4510 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4666,(R Z7799 u98 98),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u71 Z1171 71),(R Z5185 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2256,Z5818,Z2256,Z2256⟩,⟨Z3378,Z6928,Z3378,Z3378⟩⟩,⟨⟨Z295,(R (R Z4800 u12 12) u76 76),Z295,Z295⟩,⟨(R Z1469 u30 30),(R (R Z5330 u90 90) u93 93),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2507,Z6212,Z2507,Z2507⟩,⟨Z3649,Z7098,Z3649,Z3649⟩⟩,⟨⟨Z657,(R Z4910 u84 84),Z657,Z657⟩,⟨Z1765,Z5462,Z1765,Z1765⟩,⟨(R u62 Z2780 62),(R Z6544 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3885,Z7326,Z3885,Z3885⟩⟩,⟨⟨(R (R Z942 u3 3) u23 23),Z5037,(R (R Z942 u3 3) u23 23),(R (R Z942 u3 3) u23 23)⟩,⟨(R (R Z1972 u98 98) u104 104),Z5606,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R u121 Z3046 121),Z6805,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R (R Z4260 u90 90) u93 93),Z7586,(R (R Z4260 u90 90) u93 93),(R (R Z4260 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4739 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5221 u127 127),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2310,(R (R Z5871 u117 117) u127 127),Z2310,Z2310⟩,⟨Z3498,Z6978,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4824 u12 12) u76 76) u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5352 u90 90),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2613,Z6280,Z2613,Z2613⟩,⟨Z3733,(R Z7130 u28 28),Z3733,Z3733⟩⟩,⟨⟨Z703,(R Z4950 u90 90),Z703,Z703⟩,⟨(R u40 Z1824 40),(R Z5508 u127 127),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6652,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨(R (R Z4006 u12 12) u76 76),(R Z7424 u28 28),(R (R Z4006 u12 12) u76 76),(R (R Z4006 u12 12) u76 76)⟩⟩,⟨⟨Z986,(R (R Z5072 u84 84) u127 127),Z986,Z986⟩,⟨Z2083,(R Z5652 u127 127),Z2083,Z2083⟩,⟨(R Z3120 u122 122),Z6835,(R Z3120 u122 122),(R Z3120 u122 122)⟩,⟨Z4342,Z7632,Z4342,Z4342⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1358,Z5260,Z1358,Z1358⟩,⟨(R u126 Z2384 126),(R Z6000 u98 98),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3566,Z7049,Z3566,Z3566⟩⟩,⟨⟨Z436,(R (R Z4847 u12 12) u76 76),Z436,Z436⟩,⟨Z1639,(R (R Z5393 u90 90) u117 117),Z1639,Z1639⟩,⟨Z2659,Z6400,Z2659,Z2659⟩,⟨Z3805,Z7179,Z3805,Z3805⟩⟩,⟨⟨Z798,(R Z4974 u93 93),Z798,Z798⟩,⟨(R (R Z1865 u98 98) u104 104),(R Z5532 u93 93),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨(R u57 Z2937 57),Z6733,(R u57 Z2937 57),(R u57 Z2937 57)⟩,⟨(R Z4058 u90 90),Z7490,(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩,⟨⟨Z1079,(R Z5100 u84 84),Z1079,Z1079⟩,⟨(R Z2159 u46 46),(R Z5701 u127 127),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u126 Z3203 126),(R Z6859 u98 98),(R u126 Z3203 126),(R u126 Z3203 126)⟩,⟨Z4452,(R Z7691 u28 28),Z4452,Z4452⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4780 u12 12) u76 76) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1386,(R Z5308 u117 117),Z1386,Z1386⟩,⟨Z2454,Z6104,Z2454,Z2454⟩,⟨Z3614,(R Z7074 u98 98),Z3614,Z3614⟩⟩,⟨⟨(R (R (R Z517 u3 3) u12 12) u43 43),(R (R Z4878 u12 12) u76 76),(R (R (R Z517 u3 3) u12 12) u43 43),(R (R (R Z517 u3 3) u12 12) u43 43)⟩,⟨Z1658,(R Z5429 u93 93),Z1658,Z1658⟩,⟨(R u56 Z2685 56),Z6468,(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3862,Z7262,Z3862,Z3862⟩⟩,⟨⟨(R u65 Z847 65),Z5005,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1920 u117 117),(R (R Z5565 u93 93) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2959 121),Z6757,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4138 u84 84),Z7520,(R Z4138 u84 84),(R Z4138 u84 84)⟩⟩,⟨⟨Z1116,(R Z5141 u84 84),Z1116,Z1116⟩,⟨(R u107 Z2223 107),(R Z5746 u127 127),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3321,Z6892,Z3321,Z3321⟩,⟨Z4534,(R Z7739 u28 28),Z4534,Z4534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4696 u117 117),Z7842,(R u65 Z22 65)⟩,⟨Z1177,(R Z5193 u90 90),Z1177,Z1177⟩,⟨(R u107 Z2269 107),(R Z5831 u127 127),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3415,(R Z6938 u98 98),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4805 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u126 Z1541 126),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6236,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3665,Z7105,Z3665,Z3665⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4919 u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1791 u3 3) u39 39) u43 43),Z5468,(R (R (R Z1791 u3 3) u39 39) u43 43),(R (R (R Z1791 u3 3) u39 39) u43 43)⟩,⟨(R u62 Z2792 62),(R Z6568 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨(R (R (R Z3978 u12 12) u76 76) u84 84),(R Z7356 u28 28),(R (R (R Z3978 u12 12) u76 76) u84 84),(R (R (R Z3978 u12 12) u76 76) u84 84)⟩⟩,⟨⟨(R Z966 u84 84),(R Z5047 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1976 u98 98) u104 104),(R Z5613 u117 117),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨(R u121 Z3059 121),(R Z6810 u98 98),(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R Z4288 u90 90),(R Z7590 u28 28),(R Z4288 u90 90),(R Z4288 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4744 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u57 Z1242 57),(R (R Z5231 u93 93) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2319 u46 46),Z5950,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3506,Z6988,Z3506,Z3506⟩⟩,⟨⟨Z387,(R (R Z4828 u12 12) u76 76),Z387,Z387⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z5363 u90 90),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2630,Z6300,Z2630,Z2630⟩,⟨Z3739,(R Z7135 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R u15 (R u7 Z713 7) 15),Z4954,(R u15 (R u7 Z713 7) 15),(R u15 (R u7 Z713 7) 15)⟩,⟨(R u40 Z1829 40),(R Z5513 u93 93),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u56 (R u40 Z2881 40) 56),Z6712,(R u56 (R u40 Z2881 40) 56),(R u56 (R u40 Z2881 40) 56)⟩,⟨(R (R Z4018 u12 12) u76 76),(R (R Z7445 u28 28) u98 98),(R (R Z4018 u12 12) u76 76),(R (R Z4018 u12 12) u76 76)⟩⟩,⟨⟨Z1023,(R (R Z5077 u84 84) u90 90),Z1023,Z1023⟩,⟨(R u121 Z2115 121),(R Z5659 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6839 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,⟨(R Z4356 u117 117),Z7641,(R Z4356 u117 117),(R Z4356 u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1364 u28 28),Z5266,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2391 126),Z6020,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3572,Z7057,Z3572,Z3572⟩⟩,⟨⟨Z459,(R (R Z4852 u12 12) u76 76),Z459,Z459⟩,⟨Z1643,(R (R Z5399 u90 90) u117 117),Z1643,Z1643⟩,⟨Z2663,(R Z6411 u28 28),Z2663,Z2663⟩,⟨Z3827,Z7203,Z3827,Z3827⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),Z4979,(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨(R Z1869 u104 104),(R (R Z5538 u93 93) u117 117),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u57 Z2941 57),(R Z6738 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4080,Z7499,Z4080,Z4080⟩⟩,⟨⟨Z1088,(R (R Z5107 u84 84) u93 93),Z1088,Z1088⟩,⟨Z2175,Z5715,Z2175,Z2175⟩,⟨(R u126 (R Z3210 u122 122) 126),Z6866,(R u126 (R Z3210 u122 122) 126),(R u126 (R Z3210 u122 122) 126)⟩,⟨Z4472,Z7699,Z4472,Z4472⟩⟩⟩,⟨⟨⟨Z247,(R (R (R (R Z4785 u12 12) u76 76) u90 90) u93 93),Z247,Z247⟩,⟨Z1391,(R Z5315 u90 90),Z1391,Z1391⟩,⟨(R u40 Z2472 40),Z6124,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3618,Z7079,Z3618,Z3618⟩⟩,⟨⟨(R u15 Z602 15),(R (R Z4884 u12 12) u76 76),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨(R u1 Z1669 1),Z5436,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2700,(R Z6496 u28 28),Z2700,Z2700⟩,⟨Z3868,Z7295,Z3868,Z3868⟩⟩,⟨⟨(R u65 Z854 65),(R Z5011 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1924,(R (R Z5571 u93 93) u127 127),Z1924,Z1924⟩,⟨(R u121 Z2963 121),Z6772,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z4176 u84 84) u117 117),(R Z7529 u28 28),(R (R Z4176 u84 84) u117 117),(R (R Z4176 u84 84) u117 117)⟩⟩,⟨⟨Z1123,(R Z5150 u84 84),Z1123,Z1123⟩,⟨(R u107 Z2230 107),Z5763,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3335,Z6897,Z3335,Z3335⟩,⟨Z4562,(R (R Z7744 u28 28) u98 98),Z4562,Z4562⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4716 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u56 Z1197 56),(R (R Z5204 u90 90) u117 117),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u107 Z2274 107),(R Z5843 u117 117),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3427,(R Z6949 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4813 u12 12) u76 76) u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1554,(R Z5341 u90 90),Z1554,Z1554⟩,⟨(R u121 Z2548 121),Z6248,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3691,Z7114,Z3691,Z3691⟩⟩,⟨⟨Z683,(R Z4933 u117 117),Z683,Z683⟩,⟨(R u107 Z1805 107),(R Z5484 u117 117),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2825,Z6588,Z2825,Z2825⟩,⟨(R (R (R Z3986 u12 12) u76 76) u90 90),Z7367,(R (R (R Z3986 u12 12) u76 76) u90 90),(R (R (R Z3986 u12 12) u76 76) u90 90)⟩⟩,⟨⟨Z971,(R (R Z5057 u84 84) u90 90),Z971,Z971⟩,⟨(R u71 Z2021 71),(R Z5628 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6815,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,⟨(R Z4306 u90 90),(R Z7595 u28 28),(R Z4306 u90 90),(R Z4306 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4750 u12 12) u76 76) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5245,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2342,Z5968,Z2342,Z2342⟩,⟨Z3519,(R Z6994 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4834 u12 12) u76 76) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5371 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2642,Z6328,Z2642,Z2642⟩,⟨Z3762,(R Z7145 u98 98),Z3762,Z3762⟩⟩,⟨⟨(R u15 (R u7 Z720 7) 15),Z4961,(R u15 (R u7 Z720 7) 15),(R u15 (R u7 Z720 7) 15)⟩,⟨(R u40 Z1835 40),(R Z5519 u93 93),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u56 (R u40 Z2888 40) 56),Z6717,(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩,⟨(R (R (R Z4034 u12 12) u76 76) u117 117),Z7455,(R (R (R Z4034 u12 12) u76 76) u117 117),(R (R (R Z4034 u12 12) u76 76) u117 117)⟩⟩,⟨⟨(R (R Z1047 u5 5) u23 23),(R (R Z5083 u84 84) u90 90),(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5668 u117 117),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u62 Z3188 62),(R Z6844 u28 28),(R u62 Z3188 62),(R u62 Z3188 62)⟩,⟨(R Z4402 u93 93),(R Z7651 u28 28),(R Z4402 u93 93),(R Z4402 u93 93)⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u8 8),(R (R (R Z4770 u12 12) u76 76) u93 93),(R (R Z164 u3 3) u8 8),(R (R Z164 u3 3) u8 8)⟩,⟨Z1370,(R Z5276 u127 127),Z1370,Z1370⟩,⟨Z2404,Z6036,Z2404,Z2404⟩,⟨Z3579,Z7061,Z3579,Z3579⟩⟩,⟨⟨Z484,(R (R (R Z4858 u12 12) u76 76) u127 127),Z484,Z484⟩,⟨Z1650,(R (R Z5413 u90 90) u117 117),Z1650,Z1650⟩,⟨(R u56 Z2671 56),Z6440,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3833,Z7221,Z3833,Z3833⟩⟩,⟨⟨(R u1 Z814 1),Z4984,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1888,(R Z5544 u93 93),Z1888,Z1888⟩,⟨(R u57 Z2946 57),Z6742,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4108 u117 117),Z7503,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩,⟨⟨Z1104,(R Z5117 u84 84),Z1104,Z1104⟩,⟨(R (R Z2187 u98 98) u122 122),(R Z5728 u117 117),(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,⟨(R Z3234 u64 64),Z6884,(R Z3234 u64 64),(R Z3234 u64 64)⟩,⟨Z4494,Z7722,Z4494,Z4494⟩⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R (R (R Z4789 u12 12) u76 76) u90 90),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5320 u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2493,Z6148,Z2493,Z2493⟩,⟨Z3633,Z7083,Z3633,Z3633⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R (R (R Z4894 u12 12) u76 76) u117 117),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R u65 Z1701 65),Z5443,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2723,Z6511,Z2723,Z2723⟩,⟨Z3876,Z7300,Z3876,Z3876⟩⟩,⟨⟨Z885,(R Z5017 u117 117),Z885,Z885⟩,⟨Z1931,(R (R Z5586 u93 93) u127 127),Z1931,Z1931⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6787,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R Z4192 u90 90),(R Z7568 u28 28),(R Z4192 u90 90),(R Z4192 u90 90)⟩⟩,⟨⟨Z1127,(R (R Z5156 u84 84) u127 127),Z1127,Z1127⟩,⟨(R u107 Z2237 107),Z5769,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3352,Z6911,Z3352,Z3352⟩,⟨Z4582,(R Z7751 u28 28),Z4582,Z4582⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4644,(R Z7765 u28 28),(R u1 Z7 1)⟩,⟨(R u71 Z1165 71),(R (R Z5174 u84 84) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2242,(R Z5782 u127 127),Z2242,Z2242⟩,⟨Z3372,(R Z6924 u98 98),Z3372,Z3372⟩⟩,⟨⟨Z292,(R (R (R Z4797 u12 12) u76 76) u90 90),Z292,Z292⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5327 u90 90) u93 93),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2504 u104 104),Z6192,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3644,Z7092,Z3644,Z3644⟩⟩,⟨⟨Z652,(R (R (R Z4903 u12 12) u76 76) u127 127),Z652,Z652⟩,⟨Z1734,Z5456,Z1734,Z1734⟩,⟨Z2743,(R Z6533 u28 28),Z2743,Z2743⟩,⟨Z3881,Z7314,Z3881,Z3881⟩⟩,⟨⟨Z926,(R Z5032 u117 117),Z926,Z926⟩,⟨Z1959,Z5598,Z1959,Z1959⟩,⟨(R u57 Z3029 57),Z6797,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨Z4236,Z7581,Z4236,Z4236⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4736 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1229 u84 84),Z5210,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2285,(R Z5864 u117 117),Z2285,Z2285⟩,⟨Z3458,Z6964,Z3458,Z3458⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R (R Z4819 u12 12) u76 76) u93 93),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u15 Z1565 15),(R (R Z5348 u90 90) u117 117),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R (R u114 (R Z2610 u98 98) 114) u122 122),(R Z6264 u98 98),(R (R u114 (R Z2610 u98 98) 114) u122 122),(R (R u114 (R Z2610 u98 98) 114) u122 122)⟩,⟨Z3713,Z7127,Z3713,Z3713⟩⟩,⟨⟨Z700,(R Z4942 u90 90),Z700,Z700⟩,⟨Z1820,(R Z5493 u127 127),Z1820,Z1820⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6628 u98 98),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨(R (R (R Z3996 u12 12) u76 76) u93 93),Z7405,(R (R (R Z3996 u12 12) u76 76) u93 93),(R (R (R Z3996 u12 12) u76 76) u93 93)⟩⟩,⟨⟨Z980,(R Z5066 u84 84),Z980,Z980⟩,⟨(R u56 (R u40 Z2044 40) 56),(R Z5643 u117 117),(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨Z3117,Z6822,Z3117,Z3117⟩,⟨Z4322,Z7614,Z4322,Z4322⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1313 u30 30),(R Z5254 u117 117),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u126 Z2377 126),Z5988,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3547,Z7036,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4842 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1635,(R (R Z5378 u90 90) u117 117),Z1635,Z1635⟩,⟨Z2652,Z6360,Z2652,Z2652⟩,⟨Z3789,Z7172,Z3789,Z3789⟩⟩,⟨⟨(R u15 Z761 15),(R Z4969 u93 93),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1853,(R Z5525 u93 93),Z1853,Z1853⟩,⟨(R (R u56 Z2900 56) u64 64),Z6724,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,⟨(R (R (R Z4048 u12 12) u76 76) u127 127),Z7477,(R (R (R Z4048 u12 12) u76 76) u127 127),(R (R (R Z4048 u12 12) u76 76) u127 127)⟩⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R Z5095 u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2140,Z5691,Z2140,Z2140⟩,⟨(R u126 Z3199 126),Z6850,(R u126 Z3199 126),(R u126 Z3199 126)⟩,⟨Z4422,(R Z7688 u28 28),Z4422,Z4422⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4776 u12 12) u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1379,(R Z5297 u127 127),Z1379,Z1379⟩,⟨(R u107 Z2432 107),Z6060,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3595,Z7071,Z3595,Z3595⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4866 u12 12) u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1655,(R Z5423 u93 93),Z1655,Z1655⟩,⟨Z2676,(R Z6456 u28 28),Z2676,Z2676⟩,⟨Z3859,(R Z7251 u28 28),Z3859,Z3859⟩⟩,⟨⟨(R u65 Z840 65),Z4991,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1899,(R Z5559 u93 93),Z1899,Z1899⟩,⟨(R u121 Z2956 121),(R Z6754 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4130 u84 84),Z7515,(R Z4130 u84 84),(R Z4130 u84 84)⟩⟩,⟨⟨Z1112,(R (R Z5134 u84 84) u117 117),Z1112,Z1112⟩,⟨(R u107 Z2220 107),Z5736,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3317,Z6889,Z3317,Z3317⟩,⟨Z4516,(R Z7734 u28 28),Z4516,Z4516⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4670 u127 127),(R Z7801 u98 98),(R u65 Z19 65)⟩,⟨(R u71 Z1172 71),(R (R Z5188 u84 84) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2259,(R Z5819 u117 117),Z2259,Z2259⟩,⟨Z3380,Z6934,Z3380,Z3380⟩⟩,⟨⟨Z296,(R (R Z4801 u12 12) u76 76),Z296,Z296⟩,⟨(R Z1470 u30 30),(R (R Z5332 u90 90) u93 93),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 Z2518 57),Z6220,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3651,(R Z7099 u98 98),Z3651,Z3651⟩⟩,⟨⟨Z663,(R Z4911 u84 84),Z663,Z663⟩,⟨(R (R (R Z1787 u3 3) u39 39) u43 43),(R Z5463 u127 127),(R (R (R Z1787 u3 3) u39 39) u43 43),(R (R (R Z1787 u3 3) u39 39) u43 43)⟩,⟨(R u62 Z2781 62),(R Z6548 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3886,(R Z7333 u28 28),Z3886,Z3886⟩⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R Z5038 u117 117),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R (R Z1973 u98 98) u104 104),Z5609,(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6806,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,⟨(R Z4262 u90 90),Z7587,(R Z4262 u90 90),(R Z4262 u90 90)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4740 u12 12) u76 76),Z35,Z35⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5222 u93 93),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2313,Z5890,Z2313,Z2313⟩,⟨Z3500,Z6980,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R (R Z4825 u12 12) u76 76) u93 93) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5356 u90 90),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2619,Z6284,Z2619,Z2619⟩,⟨Z3735,(R Z7131 u28 28),Z3735,Z3735⟩⟩,⟨⟨Z704,(R (R Z4951 u90 90) u127 127),Z704,Z704⟩,⟨(R u40 Z1825 40),(R Z5509 u93 93),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6660,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨(R (R Z4008 u12 12) u76 76),Z7428,(R (R Z4008 u12 12) u76 76),(R (R Z4008 u12 12) u76 76)⟩⟩,⟨⟨Z989,(R (R Z5073 u84 84) u90 90),Z989,Z989⟩,⟨(R u57 Z2089 57),Z5653,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3121 u122 122),Z6836,(R Z3121 u122 122),(R Z3121 u122 122)⟩,⟨Z4344,(R Z7633 u28 28),Z4344,Z4344⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1360,Z5261,Z1360,Z1360⟩,⟨(R u126 Z2386 126),Z6004,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3568,Z7053,Z3568,Z3568⟩⟩,⟨⟨Z440,(R (R (R Z4848 u12 12) u76 76) u127 127),Z440,Z440⟩,⟨Z1640,(R Z5395 u90 90),Z1640,Z1640⟩,⟨Z2660,Z6404,Z2660,Z2660⟩,⟨Z3806,Z7182,Z3806,Z3806⟩⟩,⟨⟨Z800,(R (R Z4975 u93 93) u117 117),Z800,Z800⟩,⟨(R (R Z1866 u98 98) u104 104),(R Z5534 u93 93),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R u57 Z2938 57),Z6734,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R Z4060 u90 90),(R Z7491 u28 28),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩,⟨⟨Z1082,(R (R Z5101 u84 84) u127 127),Z1082,Z1082⟩,⟨(R Z2161 u46 46),(R (R Z5704 u117 117) u127 127),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3207 126),(R Z6860 u98 98),(R u126 Z3207 126),(R u126 Z3207 126)⟩,⟨Z4462,(R Z7693 u28 28),Z4462,Z4462⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4782 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1388,(R (R Z5309 u117 117) u127 127),Z1388,Z1388⟩,⟨(R u40 Z2459 40),Z6108,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3615,Z7075,Z3615,Z3615⟩⟩,⟨⟨(R u107 Z535 107),(R (R (R Z4879 u12 12) u76 76) u117 117),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1659,(R (R Z5430 u93 93) u127 127),Z1659,Z1659⟩,⟨Z2686,Z6472,Z2686,Z2686⟩,⟨Z3863,(R Z7265 u98 98),Z3863,Z3863⟩⟩,⟨⟨(R u65 Z849 65),Z5007,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1921 u117 117),(R Z5567 u93 93),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2960 121),Z6758,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4140 u84 84),Z7521,(R Z4140 u84 84),(R Z4140 u84 84)⟩⟩,⟨⟨Z1118,(R (R Z5144 u84 84) u117 117),Z1118,Z1118⟩,⟨(R u107 Z2224 107),(R Z5748 u117 117),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3322,(R Z6893 u98 98),Z3322,Z3322⟩,⟨Z4536,(R Z7740 u28 28),Z4536,Z4536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4704,Z7851,(R u65 Z23 65)⟩,⟨Z1182,(R Z5196 u90 90),Z1182,Z1182⟩,⟨(R u107 Z2270 107),(R Z5833 u117 117),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3420,Z6939,Z3420,Z3420⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4806 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u126 Z1542 126),(R (R Z5338 u90 90) u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6240,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3668,Z7107,Z3668,Z3668⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4922,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u107 Z1793 107),(R Z5469 u117 117),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u126 (R u114 Z2815 114) 126),(R Z6572 u98 98),(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩,⟨(R (R (R Z3980 u12 12) u76 76) u84 84),(R Z7358 u28 28),(R (R (R Z3980 u12 12) u76 76) u84 84),(R (R (R Z3980 u12 12) u76 76) u84 84)⟩⟩,⟨⟨(R Z967 u84 84),(R Z5050 u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2016 71),Z5615,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6811,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,⟨(R Z4294 u90 90),(R Z7591 u28 28),(R Z4294 u90 90),(R Z4294 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4746 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u57 Z1248 57),(R Z5233 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2320 u46 46),Z5956,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3509,Z6990,Z3509,Z3509⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4830 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1606,(R Z5365 u90 90),Z1606,Z1606⟩,⟨Z2632,Z6304,Z2632,Z2632⟩,⟨Z3756,(R Z7136 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u15 (R u7 Z714 7) 15),Z4955,(R u15 (R u7 Z714 7) 15),(R u15 (R u7 Z714 7) 15)⟩,⟨(R u40 Z1830 40),(R Z5514 u93 93),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u56 Z2882 56),Z6713,(R u56 Z2882 56),(R u56 Z2882 56)⟩,⟨(R (R Z4020 u12 12) u76 76),(R Z7446 u28 28),(R (R Z4020 u12 12) u76 76),(R (R Z4020 u12 12) u76 76)⟩⟩,⟨⟨Z1032,(R (R Z5078 u84 84) u90 90),Z1032,Z1032⟩,⟨(R u121 Z2117 121),Z5661,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z6840 u28 28) u98 98),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,⟨Z4364,(R Z7643 u28 28),Z4364,Z4364⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4766 u12 12) u76 76) u84 84),Z141,Z141⟩,⟨(R Z1365 u28 28),(R Z5267 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2393 126),Z6024,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3574,(R Z7058 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4854 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1644,(R Z5401 u90 90),Z1644,Z1644⟩,⟨Z2664,(R Z6412 u28 28),Z2664,Z2664⟩,⟨Z3828,Z7204,Z3828,Z3828⟩⟩,⟨⟨(R Z808 u79 79),Z4980,(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R (R Z1870 u98 98) u104 104),(R Z5540 u93 93),(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨(R u57 Z2943 57),Z6739,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z4084,Z7500,Z4084,Z4084⟩⟩,⟨⟨Z1095,(R (R Z5108 u84 84) u93 93),Z1095,Z1095⟩,⟨(R (R Z2183 u98 98) u122 122),(R Z5716 u127 127),(R (R Z2183 u98 98) u122 122),(R (R Z2183 u98 98) u122 122)⟩,⟨Z3231,Z6867,Z3231,Z3231⟩,⟨Z4476,Z7702,Z4476,Z4476⟩⟩⟩,⟨⟨⟨Z267,(R (R (R Z4786 u12 12) u76 76) u90 90),Z267,Z267⟩,⟨Z1392,(R Z5316 u90 90),Z1392,Z1392⟩,⟨(R (R Z2477 u46 46) u64 64),Z6127,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3619,Z7080,Z3619,Z3619⟩⟩,⟨⟨Z609,(R (R (R Z4885 u12 12) u76 76) u117 117),Z609,Z609⟩,⟨(R u1 Z1672 1),(R Z5439 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u114 Z2706 114),Z6500,(R u114 Z2706 114),(R u114 Z2706 114)⟩,⟨Z3873,(R Z7297 u28 28),Z3873,Z3873⟩⟩,⟨⟨(R u65 Z856 65),Z5013,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u40 Z1925 40),(R (R Z5577 u93 93) u117 117),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6773,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,⟨(R Z4184 u84 84),Z7533,(R Z4184 u84 84),(R Z4184 u84 84)⟩⟩,⟨⟨Z1124,(R Z5152 u84 84),Z1124,Z1124⟩,⟨(R u107 Z2232 107),(R Z5764 u117 117),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3339,Z6898,Z3339,Z3339⟩,⟨Z4564,(R (R Z7746 u28 28) u98 98),Z4564,Z4564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4732 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u56 Z1200 56),(R Z5206 u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u107 Z2276 107),Z5845,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3451,Z6953,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4814 u12 12) u76 76) u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u15 Z1556 15),(R Z5342 u90 90),(R u15 Z1556 15),(R u15 Z1556 15)⟩,⟨(R u114 Z2590 114),Z6252,(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3696,(R Z7118 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z689,Z4935,Z689,Z689⟩,⟨(R u107 Z1808 107),Z5486,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u56 Z2826 56),Z6592,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨(R (R (R Z3988 u12 12) u76 76) u90 90),(R Z7371 u98 98),(R (R (R Z3988 u12 12) u76 76) u90 90),(R (R (R Z3988 u12 12) u76 76) u90 90)⟩⟩,⟨⟨Z973,(R Z5058 u84 84),Z973,Z973⟩,⟨(R u71 Z2022 71),Z5630,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6816,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,⟨(R Z4308 u90 90),(R Z7596 u28 28),(R Z4308 u90 90),(R Z4308 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1296,(R Z5246 u127 127),Z1296,Z1296⟩,⟨Z2344,Z5972,Z2344,Z2344⟩,⟨Z3521,(R Z6995 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4836 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5372 u90 90) u127 127),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2645,Z6340,Z2645,Z2645⟩,⟨Z3763,(R Z7146 u98 98),Z3763,Z3763⟩⟩,⟨⟨(R u15 (R u7 Z722 7) 15),(R Z4962 u117 117),(R u15 (R u7 Z722 7) 15),(R u15 (R u7 Z722 7) 15)⟩,⟨(R u40 Z1836 40),(R (R Z5520 u93 93) u127 127),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u56 (R u40 Z2890 40) 56),Z6718,(R u56 (R u40 Z2890 40) 56),(R u56 (R u40 Z2890 40) 56)⟩,⟨(R (R (R Z4036 u12 12) u76 76) u117 117),(R Z7461 u98 98),(R (R (R Z4036 u12 12) u76 76) u117 117),(R (R (R Z4036 u12 12) u76 76) u117 117)⟩⟩,⟨⟨(R (R Z1049 u5 5) u23 23),(R (R (R Z5087 u84 84) u90 90) u127 127),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5671 u127 127),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z6845 u28 28),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,⟨(R Z4404 u93 93),Z7654,(R Z4404 u93 93),(R Z4404 u93 93)⟩⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u12 12),(R (R Z4771 u12 12) u76 76),(R (R Z165 u3 3) u12 12),(R (R Z165 u3 3) u12 12)⟩,⟨Z1372,(R Z5288 u117 117),Z1372,Z1372⟩,⟨(R u15 Z2411 15),Z6040,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3589,Z7062,Z3589,Z3589⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4860 u12 12) u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1651,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1651,Z1651⟩,⟨(R u56 Z2672 56),Z6444,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3835,Z7232,Z3835,Z3835⟩⟩,⟨⟨(R u1 Z817 1),Z4986,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1893 u5 5) u39 39),(R Z5546 u93 93),(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R u57 Z2947 57),Z6744,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4116,Z7508,Z4116,Z4116⟩⟩,⟨⟨Z1105,(R Z5125 u84 84),Z1105,Z1105⟩,⟨(R (R Z2188 u98 98) u122 122),Z5730,(R (R Z2188 u98 98) u122 122),(R (R Z2188 u98 98) u122 122)⟩,⟨(R Z3235 u64 64),Z6885,(R Z3235 u64 64),(R Z3235 u64 64)⟩,⟨Z4496,Z7728,Z4496,Z4496⟩⟩⟩,⟨⟨⟨Z288,(R (R (R Z4791 u12 12) u76 76) u90 90),Z288,Z288⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5322 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2499,Z6168,Z2499,Z2499⟩,⟨Z3635,Z7084,Z3635,Z3635⟩⟩,⟨⟨(R Z647 u79 79),(R (R Z4896 u12 12) u76 76),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u65 Z1703 65),Z5447,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2729,Z6512,Z2729,Z2729⟩,⟨Z3877,Z7301,Z3877,Z3877⟩⟩,⟨⟨(R Z887 u50 50),Z5019,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1934,Z5588,Z1934,Z1934⟩,⟨Z3018,Z6793,Z3018,Z3018⟩,⟨(R Z4200 u93 93),Z7571,(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩,⟨⟨Z1128,(R Z5165 u84 84),Z1128,Z1128⟩,⟨(R u107 Z2238 107),(R Z5770 u117 117),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3353,Z6918,Z3353,Z3353⟩,⟨Z4584,(R Z7752 u28 28),Z4584,Z4584⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4656,(R Z7768 u28 28),(R u1 Z16 1)⟩,⟨(R u71 Z1167 71),(R Z5176 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2253,(R (R Z5785 u117 117) u127 127),Z2253,Z2253⟩,⟨Z3373,Z6925,Z3373,Z3373⟩⟩,⟨⟨Z293,(R (R (R (R Z4798 u12 12) u76 76) u90 90) u127 127),Z293,Z293⟩,⟨Z1461,(R (R Z5328 u90 90) u93 93),Z1461,Z1461⟩,⟨(R Z2505 u104 104),(R Z6195 u28 28),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3645,Z7096,Z3645,Z3645⟩⟩,⟨⟨Z653,(R Z4906 u84 84),Z653,Z653⟩,⟨(R Z1735 u50 50),Z5457,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2772,(R Z6535 u28 28),Z2772,Z2772⟩,⟨Z3882,(R Z7322 u28 28),Z3882,Z3882⟩⟩,⟨⟨(R (R Z938 u3 3) u23 23),Z5034,(R (R Z938 u3 3) u23 23),(R (R Z938 u3 3) u23 23)⟩,⟨Z1960,Z5601,Z1960,Z1960⟩,⟨(R u57 Z3031 57),Z6799,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨Z4248,Z7582,Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4737 u12 12) u76 76) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5211,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2294 u76 76),(R (R Z5865 u117 117) u127 127),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3489,(R Z6972 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4821 u12 12) u76 76) u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1566,(R Z5350 u90 90),Z1566,Z1566⟩,⟨(R (R u114 (R Z2611 u98 98) 114) u122 122),Z6268,(R (R u114 (R Z2611 u98 98) 114) u122 122),(R (R u114 (R Z2611 u98 98) 114) u122 122)⟩,⟨Z3715,(R Z7128 u28 28),Z3715,Z3715⟩⟩,⟨⟨Z701,(R Z4944 u90 90),Z701,Z701⟩,⟨Z1822,(R Z5502 u127 127),Z1822,Z1822⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6632,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨(R (R Z4002 u12 12) u76 76),(R Z7413 u28 28),(R (R Z4002 u12 12) u76 76),(R (R Z4002 u12 12) u76 76)⟩⟩,⟨⟨Z982,(R Z5068 u84 84),Z982,Z982⟩,⟨(R u56 (R u40 Z2047 40) 56),(R Z5648 u117 117),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨(R Z3118 u122 122),(R Z6829 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩,⟨Z4332,Z7617,Z4332,Z4332⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5257 u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u126 Z2380 126),(R Z5992 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3563,Z7037,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4844 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1637,(R Z5380 u90 90),Z1637,Z1637⟩,⟨Z2655,(R Z6364 u28 28),Z2655,Z2655⟩,⟨Z3801,Z7176,Z3801,Z3801⟩⟩,⟨⟨(R u15 Z768 15),(R Z4971 u93 93),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1854,(R (R Z5528 u93 93) u117 117),Z1854,Z1854⟩,⟨(R u57 Z2933 57),Z6725,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨(R Z4052 u84 84),Z7478,(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩,⟨⟨Z1076,(R Z5097 u84 84),Z1076,Z1076⟩,⟨Z2151,(R Z5692 u127 127),Z2151,Z2151⟩,⟨(R u126 Z3201 126),Z6855,(R u126 Z3201 126),(R u126 Z3201 126)⟩,⟨Z4442,(R (R Z7689 u28 28) u98 98),Z4442,Z4442⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4777 u12 12) u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1381,(R Z5303 u117 117),Z1381,Z1381⟩,⟨(R u107 Z2438 107),Z6068,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3596,(R Z7072 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R Z4867 u12 12) u76 76) u127 127),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1656,(R Z5424 u93 93),Z1656,Z1656⟩,⟨(R u56 Z2683 56),Z6460,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3860,(R Z7255 u28 28),Z3860,Z3860⟩⟩,⟨⟨(R u65 Z843 65),Z4992,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1902,(R (R Z5562 u93 93) u117 117),Z1902,Z1902⟩,⟨(R u121 Z2957 121),Z6755,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4132 u84 84),Z7516,(R Z4132 u84 84),(R Z4132 u84 84)⟩⟩,⟨⟨Z1113,(R Z5138 u84 84),Z1113,Z1113⟩,⟨(R u107 Z2221 107),(R Z5737 u127 127),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3318,Z6890,Z3318,Z3318⟩,⟨Z4524,(R Z7735 u28 28),Z4524,Z4524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4672 u127 127),(R Z7817 u98 98),(R u65 Z20 65)⟩,⟨(R u71 Z1174 71),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2264 u12 12) u43 43),Z5821,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3412,(R Z6936 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z297,(R (R Z4802 u12 12) u76 76),Z297,Z297⟩,⟨(R Z1471 u30 30),(R (R Z5333 u90 90) u93 93),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u57 Z2521 57),Z6224,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3661,Z7100,Z3661,Z3661⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4914 u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1788 u3 3) u39 39),Z5465,(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6560 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨(R (R Z3974 u12 12) u76 76),Z7337,(R (R Z3974 u12 12) u76 76),(R (R Z3974 u12 12) u76 76)⟩⟩,⟨⟨Z954,Z5040,Z954,Z954⟩,⟨(R Z1974 u104 104),Z5610,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z3048 121),Z6807,(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R Z4272 u90 90),(R Z7588 u28 28),(R Z4272 u90 90),(R Z4272 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4741 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1235,(R Z5224 u93 93),Z1235,Z1235⟩,⟨(R Z2316 u46 46),Z5902,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3501,(R Z6982 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4826 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5358 u90 90),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨Z2620,Z6288,Z2620,Z2620⟩,⟨Z3737,(R Z7133 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R u15 (R u7 Z707 7) 15),(R Z4952 u93 93),(R u15 (R u7 Z707 7) 15),(R u15 (R u7 Z707 7) 15)⟩,⟨Z1827,(R Z5510 u93 93),Z1827,Z1827⟩,⟨(R (R Z2877 u117 117) u127 127),Z6700,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R (R Z4010 u12 12) u76 76),Z7438,(R (R Z4010 u12 12) u76 76),(R (R Z4010 u12 12) u76 76)⟩⟩,⟨⟨(R Z992 u28 28),(R (R (R Z5074 u84 84) u90 90) u93 93),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u57 Z2091 57),Z5655,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3124,Z6837,Z3124,Z3124⟩,⟨Z4350,Z7637,Z4350,Z4350⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1362 u28 28),Z5263,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u126 Z2388 126),Z6008,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3569,Z7055,Z3569,Z3569⟩⟩,⟨⟨Z447,(R (R Z4849 u12 12) u76 76),Z447,Z447⟩,⟨Z1641,(R (R Z5396 u90 90) u127 127),Z1641,Z1641⟩,⟨Z2661,Z6408,Z2661,Z2661⟩,⟨Z3823,Z7185,Z3823,Z3823⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R Z4977 u93 93),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z5535 u93 93),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u57 Z2939 57),Z6735,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4064,Z7492,Z4064,Z4064⟩⟩,⟨⟨Z1083,(R (R Z5104 u84 84) u93 93),Z1083,Z1083⟩,⟨(R Z2162 u46 46),(R Z5707 u127 127),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u126 Z3208 126),(R Z6861 u98 98),(R u126 Z3208 126),(R u126 Z3208 126)⟩,⟨Z4464,(R Z7695 u28 28),Z4464,Z4464⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4783 u12 12) u76 76) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1389,(R Z5312 u127 127),Z1389,Z1389⟩,⟨Z2461,Z6112,Z2461,Z2461⟩,⟨Z3616,Z7076,Z3616,Z3616⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R Z4881 u12 12) u76 76),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R u1 Z1663 1),Z5431,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u114 Z2694 114),Z6484,(R u114 Z2694 114),(R u114 Z2694 114)⟩,⟨Z3864,Z7279,Z3864,Z3864⟩⟩,⟨⟨(R u65 Z851 65),(R Z5008 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1922 u117 117),(R (R Z5568 u93 93) u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2961 121),Z6764,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4162 u84 84),(R Z7525 u28 28),(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩,⟨⟨Z1119,(R Z5146 u84 84),Z1119,Z1119⟩,⟨(R u107 Z2225 107),(R (R Z5749 u117 117) u127 127),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3326,Z6894,Z3326,Z3326⟩,⟨(R Z4540 u117 117),(R (R Z7741 u28 28) u98 98),(R Z4540 u117 117),(R Z4540 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4708 u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1193,(R Z5197 u90 90),Z1193,Z1193⟩,⟨(R u107 Z2271 107),(R (R Z5834 u117 117) u127 127),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3422,Z6940,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4809 u12 12) u76 76) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u126 Z1546 126),(R (R (R Z5339 u90 90) u93 93) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6244,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3689,(R Z7108 u28 28),Z3689,Z3689⟩⟩,⟨⟨Z679,(R Z4923 u93 93),Z679,Z679⟩,⟨(R u107 Z1796 107),Z5471,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u126 (R u114 Z2816 114) 126),Z6576,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩,⟨(R (R Z3982 u12 12) u76 76),Z7364,(R (R Z3982 u12 12) u76 76),(R (R Z3982 u12 12) u76 76)⟩⟩,⟨⟨(R Z968 u84 84),(R (R Z5053 u117 117) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2018 71),(R Z5616 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3071,Z6812,Z3071,Z3071⟩,⟨(R Z4296 u90 90),(R Z7593 u28 28),(R Z4296 u90 90),(R Z4296 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4747 u12 12) u76 76) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u121 Z1276 121),(R (R Z5234 u93 93) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2332,Z5960,Z2332,Z2332⟩,⟨Z3512,Z6991,Z3512,Z3512⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4831 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1614,(R Z5366 u90 90),Z1614,Z1614⟩,⟨Z2635,(R Z6312 u28 28),Z2635,Z2635⟩,⟨Z3759,Z7139,Z3759,Z3759⟩⟩,⟨⟨(R u15 (R u7 Z716 7) 15),Z4958,(R u15 (R u7 Z716 7) 15),(R u15 (R u7 Z716 7) 15)⟩,⟨(R u40 Z1831 40),(R Z5516 u93 93),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u56 (R u40 Z2884 40) 56),Z6715,(R u56 (R u40 Z2884 40) 56),(R u56 (R u40 Z2884 40) 56)⟩,⟨(R (R Z4022 u12 12) u76 76),(R Z7447 u28 28),(R (R Z4022 u12 12) u76 76),(R (R Z4022 u12 12) u76 76)⟩⟩,⟨⟨(R (R Z1044 u5 5) u23 23),(R (R Z5080 u84 84) u90 90),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R u121 Z2119 121),(R Z5662 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6841 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,⟨(R Z4366 u127 127),(R Z7646 u28 28),(R Z4366 u127 127),(R Z4366 u127 127)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u12 12),(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),(R (R (R Z162 u3 3) u8 8) u12 12),(R (R (R Z162 u3 3) u8 8) u12 12)⟩,⟨(R Z1366 u28 28),(R Z5273 u117 117),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u126 Z2394 126),Z6028,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3575,Z7059,Z3575,Z3575⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4855 u12 12) u76 76) u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1646,(R (R Z5402 u90 90) u127 127),Z1646,Z1646⟩,⟨Z2665,Z6416,Z2665,Z2665⟩,⟨Z3829,Z7209,Z3829,Z3829⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),Z4981,(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨Z1871,(R (R Z5541 u93 93) u127 127),Z1871,Z1871⟩,⟨(R u57 Z2944 57),(R Z6740 u98 98),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z4092,Z7501,Z4092,Z4092⟩⟩,⟨⟨(R Z1098 u30 30),(R (R (R Z5111 u84 84) u93 93) u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2185 u122 122),Z5725,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R Z3232 u64 64),Z6868,(R Z3232 u64 64),(R Z3232 u64 64)⟩,⟨Z4484,Z7703,Z4484,Z4484⟩⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R (R (R Z4787 u12 12) u76 76) u90 90),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1393,(R Z5317 u90 90),Z1393,Z1393⟩,⟨Z2484,(R Z6132 u28 28),Z2484,Z2484⟩,⟨Z3620,Z7081,Z3620,Z3620⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z4887 u12 12) u76 76),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u65 Z1698 65),Z5441,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6508,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3874,Z7298,Z3874,Z3874⟩⟩,⟨⟨Z864,Z5014,Z864,Z864⟩,⟨(R u40 Z1927 40),(R (R Z5580 u93 93) u127 127),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6783 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R (R Z4186 u84 84) u127 127),Z7566,(R (R Z4186 u84 84) u127 127),(R (R Z4186 u84 84) u127 127)⟩⟩,⟨⟨Z1125,(R (R Z5153 u84 84) u117 117),Z1125,Z1125⟩,⟨(R u107 Z2233 107),Z5766,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3341,Z6899,Z3341,Z3341⟩,⟨Z4570,(R (R Z7747 u28 28) u98 98),Z4570,Z4570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1203 u8 8) u23 23),(R (R Z5207 u90 90) u127 127),(R (R Z1203 u8 8) u23 23),(R (R Z1203 u8 8) u23 23)⟩,⟨Z2279,(R Z5846 u127 127),Z2279,Z2279⟩,⟨Z3452,Z6955,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4815 u12 12) u76 76) u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1557,(R Z5344 u90 90),Z1557,Z1557⟩,⟨(R u114 Z2599 114),(R Z6255 u28 28),(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3707,Z7119,Z3707,Z3707⟩⟩,⟨⟨Z692,(R Z4937 u90 90),Z692,Z692⟩,⟨Z1814,(R Z5487 u127 127),Z1814,Z1814⟩,⟨(R u56 Z2827 56),Z6600,(R u56 Z2827 56),(R u56 Z2827 56)⟩,⟨(R (R Z3990 u12 12) u76 76),Z7377,(R (R Z3990 u12 12) u76 76),(R (R Z3990 u12 12) u76 76)⟩⟩,⟨⟨Z974,(R (R Z5059 u84 84) u93 93),Z974,Z974⟩,⟨(R u71 Z2023 71),(R Z5631 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6817,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,⟨(R (R Z4310 u90 90) u127 127),Z7599,(R (R Z4310 u90 90) u127 127),(R (R Z4310 u90 90) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5247,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2345,Z5976,Z2345,Z2345⟩,⟨Z3524,(R Z6999 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4837 u12 12) u76 76) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5374 u90 90),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2646,Z6348,Z2646,Z2646⟩,⟨Z3764,Z7154,Z3764,Z3764⟩⟩,⟨⟨(R u15 (R u7 Z723 7) 15),Z4964,(R u15 (R u7 Z723 7) 15),(R u15 (R u7 Z723 7) 15)⟩,⟨(R u40 Z1837 40),(R Z5521 u93 93),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u56 Z2891 56),Z6719,(R u56 Z2891 56),(R u56 Z2891 56)⟩,⟨(R (R Z4042 u12 12) u76 76),(R Z7462 u98 98),(R (R Z4042 u12 12) u76 76),(R (R Z4042 u12 12) u76 76)⟩⟩,⟨⟨(R Z1072 u117 117),(R (R Z5088 u84 84) u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 Z2126 121),Z5680,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3195 126),(R Z6846 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩,⟨(R (R Z4406 u93 93) u117 117),Z7659,(R (R Z4406 u93 93) u117 117),(R (R Z4406 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u12 12),(R (R Z4772 u12 12) u76 76),(R (R (R Z166 u3 3) u8 8) u12 12),(R (R (R Z166 u3 3) u8 8) u12 12)⟩,⟨Z1373,Z5290,Z1373,Z1373⟩,⟨(R u15 Z2417 15),Z6044,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3591,Z7064,Z3591,Z3591⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4861 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1652,(R (R Z5417 u90 90) u127 127),Z1652,Z1652⟩,⟨(R u56 Z2673 56),Z6445,(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3839,(R Z7238 u28 28),Z3839,Z3839⟩⟩,⟨⟨(R u1 Z819 1),(R Z4987 u117 117),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z1894 u5 5) u39 39),(R (R Z5547 u93 93) u117 117),(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨(R u57 Z2948 57),Z6745,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R Z4120 u127 127),Z7510,(R Z4120 u127 127),(R Z4120 u127 127)⟩⟩,⟨⟨Z1107,(R Z5127 u84 84),Z1107,Z1107⟩,⟨(R u107 Z2216 107),(R Z5731 u127 127),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u126 Z3302 126),Z6886,(R u126 Z3302 126),(R u126 Z3302 126)⟩,⟨(R Z4500 u117 117),Z7729,(R Z4500 u117 117),(R Z4500 u117 117)⟩⟩⟩,⟨⟨⟨Z289,(R (R (R Z4792 u12 12) u76 76) u90 90),Z289,Z289⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5323 u90 90) u117 117),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2501 u104 104),Z6172,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3637,(R Z7085 u28 28),Z3637,Z3637⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R (R (R Z4897 u12 12) u76 76) u127 127),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R u65 Z1704 65),(R Z5450 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2735,Z6524,Z2735,Z2735⟩,⟨Z3878,Z7303,Z3878,Z3878⟩⟩,⟨⟨(R u114 Z897 114),(R Z5020 u127 127),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u40 Z1936 40),Z5591,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u57 Z3019 57),Z6794,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨Z4208,Z7572,Z4208,Z4208⟩⟩,⟨⟨(R u71 Z1158 71),(R (R Z5168 u84 84) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2239 107),Z5772,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3355,Z6920,Z3355,Z3355⟩,⟨Z4624,(R Z7753 u28 28),Z4624,Z4624⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4660 u117 117),(R Z7770 u98 98),(R u1 Z17 1)⟩,⟨(R u71 Z1169 71),(R (R Z5183 u84 84) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2254,(R Z5788 u127 127),Z2254,Z2254⟩,⟨Z3375,Z6926,Z3375,Z3375⟩⟩,⟨⟨Z294,(R (R (R Z4799 u12 12) u76 76) u93 93),Z294,Z294⟩,⟨Z1464,(R (R Z5329 u90 90) u93 93),Z1464,Z1464⟩,⟨(R Z2506 u104 104),Z6200,(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3647,(R Z7097 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z654,(R (R Z4907 u84 84) u93 93),Z654,Z654⟩,⟨(R Z1738 u50 50),(R Z5460 u117 117),(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6536 u28 28),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3883,Z7325,Z3883,Z3883⟩⟩,⟨⟨(R (R Z940 u3 3) u23 23),(R Z5035 u127 127),(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,⟨(R (R Z1971 u98 98) u104 104),(R Z5604 u117 117),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R u57 Z3033 57),Z6804,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R Z4256 u90 90),Z7585,(R Z4256 u90 90),(R Z4256 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4738 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5218 u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2295,(R Z5868 u127 127),Z2295,Z2295⟩,⟨Z3491,Z6976,Z3491,Z3491⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R (R Z4822 u12 12) u76 76) u93 93) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u15 Z1569 15),(R (R Z5351 u90 90) u127 127),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R (R u114 (R Z2612 u98 98) 114) u122 122),Z6272,(R (R u114 (R Z2612 u98 98) 114) u122 122),(R (R u114 (R Z2612 u98 98) 114) u122 122)⟩,⟨Z3729,(R (R Z7129 u28 28) u98 98),Z3729,Z3729⟩⟩,⟨⟨Z702,(R Z4947 u90 90),Z702,Z702⟩,⟨(R u40 Z1823 40),(R (R Z5505 u117 117) u127 127),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6644,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨(R (R Z4004 u12 12) u76 76),Z7417,(R (R Z4004 u12 12) u76 76),(R (R Z4004 u12 12) u76 76)⟩⟩,⟨⟨Z983,(R Z5071 u84 84),Z983,Z983⟩,⟨(R u40 (R (R Z2052 u8 8) u39 39) 40),(R (R Z5649 u117 117) u127 127),(R u40 (R (R Z2052 u8 8) u39 39) 40),(R u40 (R (R Z2052 u8 8) u39 39) 40)⟩,⟨(R Z3119 u122 122),Z6833,(R Z3119 u122 122),(R Z3119 u122 122)⟩,⟨Z4340,Z7622,Z4340,Z4340⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1341,Z5258,Z1341,Z1341⟩,⟨(R u126 Z2382 126),Z5996,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3564,(R Z7043 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4845 u12 12) u76 76) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1638,(R (R Z5381 u90 90) u127 127),Z1638,Z1638⟩,⟨Z2658,Z6368,Z2658,Z2658⟩,⟨Z3803,(R Z7178 u28 28),Z3803,Z3803⟩⟩,⟨⟨Z774,(R Z4972 u93 93),Z774,Z774⟩,⟨Z1864,(R (R Z5531 u93 93) u127 127),Z1864,Z1864⟩,⟨(R u57 Z2935 57),Z6731,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z4056,Z7489,Z4056,Z4056⟩⟩,⟨⟨Z1077,(R (R Z5098 u84 84) u117 117),Z1077,Z1077⟩,⟨(R Z2157 u46 46),(R Z5698 u117 117),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u126 Z3202 126),(R Z6856 u98 98),(R u126 Z3202 126),(R u126 Z3202 126)⟩,⟨Z4450,(R Z7690 u28 28),Z4450,Z4450⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4779 u12 12) u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1384,Z5305,Z1384,Z1384⟩,⟨(R (R Z2451 u79 79) u127 127),Z6100,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3613,Z7073,Z3613,Z3613⟩⟩,⟨⟨Z493,(R (R Z4876 u12 12) u76 76),Z493,Z493⟩,⟨Z1657,(R (R Z5427 u93 93) u117 117),Z1657,Z1657⟩,⟨(R u56 Z2684 56),(R Z6464 u98 98),(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3861,Z7259,Z3861,Z3861⟩⟩,⟨⟨(R u65 Z845 65),Z4995,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1919,(R Z5564 u93 93),Z1919,Z1919⟩,⟨(R u121 Z2958 121),(R Z6756 u98 98),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R Z4136 u84 84) u93 93),Z7518,(R (R Z4136 u84 84) u93 93),(R (R Z4136 u84 84) u93 93)⟩⟩,⟨⟨Z1114,(R Z5140 u84 84),Z1114,Z1114⟩,⟨(R u107 Z2222 107),(R Z5743 u117 117),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3319,(R Z6891 u28 28),Z3319,Z3319⟩,⟨Z4528,(R Z7737 u28 28),Z4528,Z4528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4694 u117 117),Z7822,(R u65 Z21 65)⟩,⟨(R u71 Z1175 71),(R (R Z5192 u84 84) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2266 u12 12) u43 43),(R Z5828 u117 117),(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨Z3413,Z6937,Z3413,Z3413⟩⟩,⟨⟨Z298,(R (R Z4803 u12 12) u76 76),Z298,Z298⟩,⟨(R Z1472 u30 30),(R (R Z5335 u90 90) u93 93),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u57 Z2522 57),Z6232,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3663,Z7104,Z3663,Z3663⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4917 u84 84) u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R (R Z1790 u3 3) u39 39) u43 43),Z5466,(R (R (R Z1790 u3 3) u39 39) u43 43),(R (R (R Z1790 u3 3) u39 39) u43 43)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6563 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨(R (R Z3976 u12 12) u76 76),Z7347,(R (R Z3976 u12 12) u76 76),(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨(R Z964 u84 84),(R Z5041 u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1975 u98 98),Z5612,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6808 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,⟨(R Z4284 u90 90),(R (R Z7589 u28 28) u98 98),(R Z4284 u90 90),(R Z4284 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4743 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u57 Z1239 57),(R Z5227 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2318 u46 46),Z5918,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3505,Z6986,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4827 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R Z5362 u90 90) u127 127),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2623,Z6292,Z2623,Z2623⟩,⟨Z3738,(R Z7134 u28 28),Z3738,Z3738⟩⟩,⟨⟨(R u15 (R u7 Z710 7) 15),Z4953,(R u15 (R u7 Z710 7) 15),(R u15 (R u7 Z710 7) 15)⟩,⟨Z1828,(R Z5511 u93 93),Z1828,Z1828⟩,⟨(R u56 Z2879 56),Z6711,(R u56 Z2879 56),(R u56 Z2879 56)⟩,⟨(R (R Z4012 u12 12) u76 76),(R Z7444 u28 28),(R (R Z4012 u12 12) u76 76),(R (R Z4012 u12 12) u76 76)⟩⟩,⟨⟨(R Z996 u28 28),(R (R Z5076 u84 84) u90 90),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5656,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6838,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,⟨Z4352,Z7639,Z4352,Z4352⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1363 u28 28),(R Z5264 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2390 126),Z6016,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3570,Z7056,Z3570,Z3570⟩⟩,⟨⟨Z458,(R (R Z4851 u12 12) u76 76),Z458,Z458⟩,⟨Z1642,(R Z5398 u90 90),Z1642,Z1642⟩,⟨Z2662,(R Z6409 u28 28),Z2662,Z2662⟩,⟨Z3826,Z7196,Z3826,Z3826⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R (R Z4978 u93 93) u127 127),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨(R Z1868 u98 98),(R Z5537 u93 93),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u57 Z2940 57),Z6737,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4076,Z7494,Z4076,Z4076⟩⟩,⟨⟨Z1086,(R (R Z5105 u84 84) u93 93),Z1086,Z1086⟩,⟨Z2166,(R Z5713 u117 117),Z2166,Z2166⟩,⟨(R u126 Z3209 126),Z6865,(R u126 Z3209 126),(R u126 Z3209 126)⟩,⟨(R Z4466 u127 127),(R Z7696 u28 28),(R Z4466 u127 127),(R Z4466 u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4784 u12 12) u76 76) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1390,(R (R Z5313 u90 90) u93 93),Z1390,Z1390⟩,⟨(R u40 Z2463 40),Z6120,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3617,Z7078,Z3617,Z3617⟩⟩,⟨⟨Z599,(R (R (R Z4882 u12 12) u76 76) u127 127),Z599,Z599⟩,⟨(R u1 Z1666 1),Z5433,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u114 Z2695 114),Z6492,(R u114 Z2695 114),(R u114 Z2695 114)⟩,⟨Z3866,Z7281,Z3866,Z3866⟩⟩,⟨⟨(R u65 Z853 65),Z5010,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1923 u117 117),(R Z5570 u93 93),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2962 121),Z6770,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4172 u84 84),(R Z7527 u28 28),(R Z4172 u84 84),(R Z4172 u84 84)⟩⟩,⟨⟨Z1121,(R Z5149 u84 84),Z1121,Z1121⟩,⟨(R u107 Z2226 107),(R Z5752 u127 127),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3333,Z6895,Z3333,Z3333⟩,⟨Z4548,(R (R Z7742 u28 28) u98 98),Z4548,Z4548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4714 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u56 Z1195 56),(R Z5201 u90 90),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u107 Z2273 107),(R Z5837 u127 127),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3424,Z6942,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4812 u12 12) u76 76) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1553,(R Z5340 u90 90),Z1553,Z1553⟩,⟨(R u121 Z2547 121),Z6245,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3690,Z7112,Z3690,Z3690⟩⟩,⟨⟨Z680,Z4926,Z680,Z680⟩,⟨(R u107 Z1799 107),(R Z5472 u127 127),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u126 Z2818 126),Z6580,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R (R Z3984 u12 12) u76 76),Z7366,(R (R Z3984 u12 12) u76 76),(R (R Z3984 u12 12) u76 76)⟩⟩,⟨⟨Z969,(R Z5056 u127 127),Z969,Z969⟩,⟨(R u71 Z2019 71),Z5625,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3092 u64 64),Z6814,(R Z3092 u64 64),(R Z3092 u64 64)⟩,⟨(R (R Z4300 u90 90) u117 117),(R Z7594 u28 28),(R (R Z4300 u90 90) u117 117),(R (R Z4300 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4749 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 Z1277 121),(R Z5243 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2336,Z5964,Z2336,Z2336⟩,⟨Z3517,(R (R Z6993 u28 28) u98 98),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4833 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5369 u90 90) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2637,Z6316,Z2637,Z2637⟩,⟨Z3760,Z7141,Z3760,Z3760⟩⟩,⟨⟨(R u15 (R u7 Z719 7) 15),Z4959,(R u15 (R u7 Z719 7) 15),(R u15 (R u7 Z719 7) 15)⟩,⟨Z1833,(R (R Z5517 u93 93) u117 117),Z1833,Z1833⟩,⟨(R u56 Z2885 56),Z6716,(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨(R (R Z4030 u12 12) u76 76),(R Z7449 u28 28),(R (R Z4030 u12 12) u76 76),(R (R Z4030 u12 12) u76 76)⟩⟩,⟨⟨(R (R Z1046 u5 5) u23 23),(R (R Z5081 u84 84) u90 90),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5667,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6842 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,⟨(R Z4392 u93 93),(R Z7650 u28 28),(R Z4392 u93 93),(R Z4392 u93 93)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),(R (R (R Z4768 u12 12) u76 76) u90 90),(R (R (R Z163 u3 3) u8 8) u12 12),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨Z1368,Z5275,Z1368,Z1368⟩,⟨Z2401,Z6032,Z2401,Z2401⟩,⟨Z3577,(R Z7060 u98 98),Z3577,Z3577⟩⟩,⟨⟨Z473,(R (R Z4857 u12 12) u76 76),Z473,Z473⟩,⟨Z1649,(R (R Z5411 u90 90) u127 127),Z1649,Z1649⟩,⟨Z2666,Z6428,Z2666,Z2666⟩,⟨Z3830,(R Z7217 u28 28),Z3830,Z3830⟩⟩,⟨⟨Z811,Z4983,Z811,Z811⟩,⟨Z1879,(R Z5543 u93 93),Z1879,Z1879⟩,⟨(R u57 Z2945 57),Z6741,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4096,(R Z7502 u28 28),Z4096,Z4096⟩⟩,⟨⟨Z1103,(R (R Z5113 u84 84) u93 93),Z1103,Z1103⟩,⟨(R (R Z2186 u98 98) u122 122),Z5727,(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,⟨(R Z3233 u64 64),Z6883,(R Z3233 u64 64),(R Z3233 u64 64)⟩,⟨Z4488,Z7721,Z4488,Z4488⟩⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),(R (R (R Z4788 u12 12) u76 76) u90 90),(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨Z1427,(R Z5319 u90 90),Z1427,Z1427⟩,⟨Z2487,Z6136,Z2487,Z2487⟩,⟨Z3632,Z7082,Z3632,Z3632⟩⟩,⟨⟨Z632,(R (R (R Z4888 u12 12) u76 76) u127 127),Z632,Z632⟩,⟨(R u65 Z1700 65),(R Z5442 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2722,Z6509,Z2722,Z2722⟩,⟨Z3875,(R Z7299 u98 98),Z3875,Z3875⟩⟩,⟨⟨Z875,Z5016,Z875,Z875⟩,⟨(R u40 Z1928 40),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6786,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R (R Z4188 u84 84) u127 127),Z7567,(R (R Z4188 u84 84) u127 127),(R (R Z4188 u84 84) u127 127)⟩⟩,⟨⟨Z1126,(R Z5155 u84 84),Z1126,Z1126⟩,⟨(R u107 Z2236 107),(R Z5767 u127 127),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3351,Z6900,Z3351,Z3351⟩,⟨(R Z4576 u117 117),(R Z7750 u28 28),(R Z4576 u117 117),(R Z4576 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4734 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1210,(R Z5208 u93 93),Z1210,Z1210⟩,⟨Z2280,(R (R Z5849 u117 117) u127 127),Z2280,Z2280⟩,⟨Z3454,Z6957,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4816 u12 12) u76 76) u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1560,(R Z5345 u90 90),Z1560,Z1560⟩,⟨(R (R u114 (R Z2607 u98 98) 114) u122 122),(R Z6256 u28 28),(R (R u114 (R Z2607 u98 98) 114) u122 122),(R (R u114 (R Z2607 u98 98) 114) u122 122)⟩,⟨Z3708,Z7122,Z3708,Z3708⟩⟩,⟨⟨Z693,(R (R Z4938 u90 90) u93 93),Z693,Z693⟩,⟨Z1818,Z5489,Z1818,Z1818⟩,⟨(R u56 Z2830 56),(R Z6608 u98 98),(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨(R (R Z3992 u12 12) u76 76),Z7384,(R (R Z3992 u12 12) u76 76),(R (R Z3992 u12 12) u76 76)⟩⟩,⟨⟨Z976,(R Z5062 u84 84),Z976,Z976⟩,⟨(R u40 Z2041 40),Z5636,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z3106,Z6818,Z3106,Z3106⟩,⟨(R Z4316 u93 93),(R Z7608 u98 98),(R Z4316 u93 93),(R Z4316 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5250,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2346,Z5980,Z2346,Z2346⟩,⟨Z3531,Z7003,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4838 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5375 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2647,Z6352,Z2647,Z2647⟩,⟨Z3784,Z7156,Z3784,Z3784⟩⟩,⟨⟨(R u15 (R u7 Z725 7) 15),(R Z4965 u127 127),(R u15 (R u7 Z725 7) 15),(R u15 (R u7 Z725 7) 15)⟩,⟨Z1838,(R Z5522 u93 93),Z1838,Z1838⟩,⟨(R u56 (R u40 Z2894 40) 56),Z6720,(R u56 (R u40 Z2894 40) 56),(R u56 (R u40 Z2894 40) 56)⟩,⟨(R (R Z4044 u12 12) u76 76),Z7468,(R (R Z4044 u12 12) u76 76),(R (R Z4044 u12 12) u76 76)⟩⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R Z5090 u84 84),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u121 Z2128 121),(R Z5686 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3197 126),(R Z6847 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩,⟨(R (R Z4408 u93 93) u117 117),Z7672,(R (R Z4408 u93 93) u117 117),(R (R Z4408 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4773 u12 12) u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1374,(R Z5294 u117 117),Z1374,Z1374⟩,⟨(R u107 Z2428 107),Z6048,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3593,Z7067,Z3593,Z3593⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4863 u12 12) u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1653,(R Z5419 u93 93),Z1653,Z1653⟩,⟨Z2674,Z6448,Z2674,Z2674⟩,⟨Z3854,Z7242,Z3854,Z3854⟩⟩,⟨⟨(R u1 Z823 1),Z4989,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1895 u5 5) u39 39),(R Z5549 u93 93),(R (R Z1895 u5 5) u39 39),(R (R Z1895 u5 5) u39 39)⟩,⟨(R u121 Z2954 121),Z6746,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4124 u84 84),(R Z7512 u28 28),(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩,⟨⟨Z1108,(R Z5128 u84 84),Z1108,Z1108⟩,⟨(R u107 Z2217 107),Z5733,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u126 Z3303 126),Z6887,(R u126 Z3303 126),(R u126 Z3303 126)⟩,⟨Z4508,Z7732,Z4508,Z4508⟩⟩⟩,⟨⟨⟨Z290,(R (R (R Z4794 u12 12) u76 76) u90 90),Z290,Z290⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5325 u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2502 u104 104),Z6176,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3641,Z7086,Z3641,Z3641⟩⟩,⟨⟨(R Z650 u93 93),(R (R (R Z4899 u12 12) u76 76) u117 117),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1706 u98 98),(R Z5453 u127 127),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2740,Z6525,Z2740,Z2740⟩,⟨Z3879,Z7308,Z3879,Z3879⟩⟩,⟨⟨(R u114 Z909 114),Z5029,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u40 Z1937 40),Z5596,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u57 Z3020 57),Z6795,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z4212,Z7577,Z4212,Z4212⟩⟩,⟨⟨(R u71 Z1161 71),(R Z5170 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2240 107),(R Z5773 u127 127),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3357,(R Z6922 u28 28),Z3357,Z3357⟩,⟨Z4632,(R Z7757 u28 28),Z4632,Z4632⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29771 ok29771)
