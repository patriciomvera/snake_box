import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s40631 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 774702701744422923) (lf 999900284157935664) (lf 57349)) (node (lf 55528894308389) (lf 918844280247222312) (lf 55528894308389) (lf 55528894308389)) (node (lf 1892559) (lf 8486421113790339317824) (lf 1892559) (lf 1892559)) (node (lf 1630363545429098538) (lf 1103489671985922086) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 106507) (lf 981886982677020730) (lf 106507) (lf 106507)) (node (lf 95119232770189) (lf 8412580083304722071596) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 9150611993433217990732) (lf 1695823) (lf 1695823)) (node (lf 25233924184) (lf 1130534361910591562) (lf 25233924184) (lf 25233924184))) (node (node (lf 10134659219) (lf 837753097467265048) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 981894675969933364) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728663) (lf 1130500272620437512) (lf 1728663) (lf 1728663)) (node (lf 3293463) (lf 6272559594774731063308) (lf 3293463) (lf 3293463))) (node (node (lf 14698143899) (lf 981868288764755992) (lf 14698143899) (lf 14698143899)) (node (lf 1581121) (lf 8486457137089800208438) (lf 1581121) (lf 1581121)) (node (lf 17181712592) (lf 1130511268676403222) (lf 17181712592) (lf 17181712592)) (node (lf 3424585) (lf 792723697592205344) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1597573) (lf 105557411561483) (lf 127556503666756) (lf 1597573)) (node (lf 56628003282983) (lf 1117009263874179112) (lf 56628003282983) (lf 56628003282983)) (node (lf 128107132035269) (lf 9150593972437638709312) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040902862) (lf 1130517867088445482) (lf 16040902862) (lf 16040902862))) (node (node (lf 112711552868493) (lf 105560230330375) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719399) (lf 8043735273822407524396) (lf 3288719399) (lf 3288719399)) (node (lf 16040845519) (lf 123159530176596) (lf 16040845519) (lf 16040845519)) (node (lf 2007277) (lf 138004683096174) (lf 2007277) (lf 2007277))) (node (node (lf 10268876933) (lf 900803493190074392) (lf 10268876933) (lf 10268876933)) (node (lf 136902151184567) (lf 1035944469373550644) (lf 136902151184567) (lf 136902151184567)) (node (lf 1794139) (lf 1130484879725854732) (lf 1794139) (lf 1794139)) (node (lf 3309863) (lf 1044925282898968588) (lf 3309863) (lf 3309863))) (node (node (lf 2214846491) (lf 954857684640038952) (lf 2214846491) (lf 2214846491)) (node (lf 1153027620096901296) (lf 125356540198966) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 195719848542244) (lf 1130514567479771162) (lf 195719848542244) (lf 195719848542244)) (node (lf 3539285) (lf 6494001601647080685604) (lf 3539285) (lf 3539285)))) (node (node (node (lf 2483200005) (lf 1008900883859898412) (lf 127558247759960) (lf 2483200005)) (node (lf 26940786663433) (lf 15435874344) (lf 26940786663433) (lf 26940786663433)) (node (lf 120410416455883) (lf 8412697192288196706376) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056437) (lf 134705745100848) (lf 2056437) (lf 2056437))) (node (node (lf 647215) (lf 112157300195339) (lf 647215) (lf 647215)) (node (lf 4362477609) (lf 8486529189186280128556) (lf 4362477609) (lf 4362477609)) (node (lf 1008921229322191048) (lf 126458467762266) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3318163) (lf 792708304429383688) (lf 3318163) (lf 3318163))) (node (node (lf 10671546515) (lf 8043618169236979400728) (lf 10671546515) (lf 10671546515)) (node (lf 102816351084699) (lf 126450951569460) (lf 102816351084699) (lf 102816351084699)) (node (lf 745557) (lf 1130525561656688652) (lf 745557) (lf 745557)) (node (lf 3178801) (lf 127552744783884) (lf 3178801) (lf 3178801))) (node (node (lf 999903581552459926) (lf 125351036878888) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 55530505183301) (lf 8265060181606887161914) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074083391570215076) (lf 138001863180320) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359079) (lf 882795692824231972) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1122313) (lf 837769590141796359) (lf 1122313) (lf 1122313)) (node (lf 102266125508746) (lf 7822239236948668891180) (lf 102266125508746) (lf 102266125508746)) (node (lf 5436448781) (lf 8486457149184428113996) (lf 5436448781) (lf 5436448781)) (node (lf 2007269) (lf 138001460691006) (lf 2007269) (lf 2007269))) (node (node (lf 5435957257) (lf 1117012563684425818) (lf 5435957257) (lf 5435957257)) (node (lf 12282388627) (lf 864793387331960884) (lf 12282388627) (lf 12282388627)) (node (lf 14698569875) (lf 136354743648356) (lf 14698569875) (lf 14698569875)) (node (lf 3293453) (lf 855785093397463048) (lf 3293453) (lf 3293453))) (node (node (lf 101715094462613) (lf 9150485864056349065240) (lf 101715094462613) (lf 101715094462613)) (node (lf 35738356211759) (lf 8486367065097252634678) (lf 35738356211759) (lf 35738356211759)) (node (lf 14967070879) (lf 1130514567077117972) (lf 14967070879) (lf 14967070879)) (node (lf 3473723) (lf 828753600967917590) (lf 3473723) (lf 3473723))) (node (node (lf 11476967587) (lf 981886979388424232) (lf 11476967587) (lf 11476967587)) (node (lf 125907571875973) (lf 9150593969139103825978) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040911015) (lf 138001058660388) (lf 16040911015) (lf 16040911015)) (node (lf 3359091) (lf 1071957877524906022) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 548869) (lf 864774695634010123) (lf 855780692129726512) (lf 548869)) (node (lf 88255274378863047984037892) (lf 13422362664) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120437257) (lf 8043735284817523802176) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906480301) (lf 1130517866820010022) (lf 15906480301) (lf 15906480301))) (node (node (lf 1155211) (lf 1116994971498381370) (lf 1155211) (lf 1155211)) (node (lf 130304007577765) (lf 105564659515436) (lf 130304007577765) (lf 130304007577765)) (node (lf 6375989323) (lf 13691076684) (lf 6375989323) (lf 6375989323)) (node (lf 9445854497302812360888) (lf 138004280246352) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10403111059) (lf 774702702281457688) (lf 10403111059) (lf 10403111059)) (node (lf 135802505339063) (lf 13422362676) (lf 135802505339063) (lf 135802505339063)) (node (lf 135254830104726) (lf 1130511267736879112) (lf 135254830104726) (lf 135254830104726)) (node (lf 3244315) (lf 7231790286609372577804) (lf 3244315) (lf 3244315))) (node (node (lf 120409073901723) (lf 9150593950447406153752) (lf 120409073901723) (lf 120409073901723)) (node (lf 175926222913568) (lf 8265123229802647207990) (lf 175926222913568) (lf 175926222913568)) (node (lf 6778806339) (lf 1130525562327777302) (lf 6778806339) (lf 6778806339)) (node (lf 3195211) (lf 101166210138144) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1335443) (lf 125351036780551) (lf 999913478834339920) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 119853881704488) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1044949476249731208) (lf 125357211287616) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7449747505) (lf 138004279935018) (lf 7449747505) (lf 7449747505))) (node (node (lf 13758734477) (lf 918844280247222283) (lf 13758734477) (lf 13758734477)) (node (lf 4228243499) (lf 954857686116761644) (lf 4228243499) (lf 4228243499)) (node (lf 5436448841) (lf 125358553464916) (lf 5436448841) (lf 5436448841)) (node (lf 17249018081) (lf 666607513789169672) (lf 17249018081) (lf 17249018081))) (node (node (lf 954846693886673028) (lf 1008889885857579032) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 136352328261814) (lf 1008926169741606964) (lf 136352328261814) (lf 136352328261814)) (node (lf 6107586587) (lf 1103472078054785036) (lf 6107586587) (lf 6107586587)) (node (lf 3522857) (lf 765688908372852748) (lf 3522857) (lf 3522857))) (node (node (lf 2080595991) (lf 1035922479140667432) (lf 2080595991) (lf 2080595991)) (node (lf 1614019) (lf 136351656640566) (lf 1614019) (lf 1614019)) (node (lf 130307766132963) (lf 134705744920602) (lf 130307766132963) (lf 130307766132963)) (node (lf 3342681) (lf 828755800930730020) (lf 3342681) (lf 3342681)))) (node (node (node (lf 10000343173) (lf 94567328989228) (lf 10000343173) (lf 10000343173)) (node (lf 1333091880732508168) (lf 864785690750517292) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 927853687049044106) (lf 1008916274808094792) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056439) (lf 138001461477438) (lf 2056439) (lf 2056439))) (node (node (lf 1695889) (lf 13690830859) (lf 1695889) (lf 1695889)) (node (lf 105564995944592) (lf 126455380754476) (lf 105564995944592) (lf 105564995944592)) (node (lf 1008921229322158224) (lf 8486529217773582450784) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3547567) (lf 828752500516749320) (lf 3547567) (lf 3547567))) (node (node (lf 1253401) (lf 7379562404179991855128) (lf 1253401) (lf 1253401)) (node (lf 9224218816401005428890) (lf 7527109351664846848054) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 696397) (lf 1130485979774369812) (lf 696397) (lf 696397)) (node (lf 3375413) (lf 81369766297620) (lf 3375413) (lf 3375413))) (node (node (lf 10625612834976808763408) (lf 837769590141796392) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 97926090784102505085681668) (lf 112162668904506) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13208400242012121219110) (lf 16442392608) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3359083) (lf 1071946878650351652) (lf 3359083) (lf 3359083)))) (node (node (node (lf 79791760533807327459983364) (lf 918834388870463542) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941055131685) (lf 100067101294636) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082829) (lf 8265123241897275113548) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121147447) (lf 1130534361105285182) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731940489) (lf 15033171979) (lf 9731940489) (lf 9731940489)) (node (lf 169328347856932) (lf 1026922976333217844) (lf 169328347856932) (lf 169328347856932)) (node (lf 46734814781461) (lf 1130480481410842632) (lf 46734814781461) (lf 46734814781461)) (node (lf 3244303) (lf 882780299661443080) (lf 3244303) (lf 3244303))) (node (node (lf 84122707067016) (lf 8412634115505134338072) (lf 84122707067016) (lf 84122707067016)) (node (lf 11732417495893935505438) (lf 8265042165009354391606) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332690018385) (lf 134705744871444) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309887) (lf 936849887629803542) (lf 3309887) (lf 3309887))) (node (node (lf 12013854883) (lf 102261695397928) (lf 12013854883) (lf 12013854883)) (node (lf 125908377182341) (lf 136351925076026) (lf 125908377182341) (lf 125908377182341)) (node (lf 128108608659657) (lf 1103496268921569316) (lf 128108608659657) (lf 128108608659657)) (node (lf 3408249) (lf 828759099868315690) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 286731) (lf 1026904284635267079) (lf 127555160703024) (lf 286731)) (node (lf 125355869642914) (lf 1026932871938015272) (lf 125355869642914) (lf 125355869642914)) (node (lf 1477229061188648968) (lf 954868681233039424) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 7449960527) (lf 138004279902246) (lf 7449960527) (lf 7449960527))) (node (node (lf 1155085) (lf 900825487919087680) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 8265042159511796252716) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712335) (lf 8486484175180238897236) (lf 1712335) (lf 1712335)) (node (lf 2056411) (lf 16443572312) (lf 2056411) (lf 2056411))) (node (node (lf 14161240211) (lf 7822194189957278826520) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841239) (lf 1026932871938015284) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426865737) (lf 134699301928968) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244321) (lf 8191020978444014092300) (lf 3244321) (lf 3244321))) (node (node (lf 12684845205) (lf 10201415704) (lf 12684845205) (lf 12684845205)) (node (lf 141300197744817) (lf 119858981978166) (lf 141300197744817) (lf 141300197744817)) (node (lf 15369789635) (lf 137999044313114) (lf 15369789635) (lf 15369789635)) (node (lf 3178833) (lf 127555160375328) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1089541) (lf 327691) (lf 127556100227134) (lf 1089541)) (node (lf 127005875298467) (lf 123152416636968) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979623499) (lf 8043699260418551283784) (lf 58829979623499) (lf 58829979623499)) (node (lf 24696717360) (lf 1103489672657010736) (lf 24696717360) (lf 24696717360))) (node (node (lf 385041) (lf 1008916274136809483) (lf 385041) (lf 385041)) (node (lf 7449600047) (lf 8412697176895033917484) (lf 7449600047) (lf 7449600047)) (node (lf 101553310987325458780586000) (lf 136353669906516) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3187075) (lf 6124994647185017716744) (lf 3187075) (lf 3187075))) (node (node (lf 10256524826167014998022) (lf 7527091320773662916632) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 136352328261784) (lf 14630469684) (lf 136352328261784) (lf 136352328261784)) (node (lf 122610245001371) (lf 1130496974353940492) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260715) (lf 1044931879968833548) (lf 3260715) (lf 3260715))) (node (node (lf 6375596055) (lf 100059182432296) (lf 6375596055) (lf 6375596055)) (node (lf 1663171) (lf 864793390150582330) (lf 1663171) (lf 1663171)) (node (lf 125909316706469) (lf 137999715434528) (lf 125909316706469) (lf 125909316706469)) (node (lf 3318163) (lf 828759099465662500) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074117765) (lf 123154631229492) (lf 11074117765) (lf 11074117765)) (node (lf 58827831877675) (lf 981879282806980652) (lf 58827831877675) (lf 58827831877675)) (node (lf 1679437) (lf 125357748158536) (lf 1679437) (lf 1679437)) (node (lf 2056419) (lf 16845832280) (lf 2056419) (lf 2056419))) (node (node (lf 113260302041226) (lf 116555346771979) (lf 113260302041226) (lf 113260302041226)) (node (lf 12886352016) (lf 864791188308672564) (lf 12886352016) (lf 12886352016)) (node (lf 1745107) (lf 1035951066711900256) (lf 1745107) (lf 1745107)) (node (lf 3227913) (lf 747672310840082440) (lf 3227913) (lf 3227913))) (node (node (lf 18143619768329) (lf 8412580072309605793816) (lf 18143619768329) (lf 18143619768329)) (node (lf 1548475) (lf 8412553067204515938358) (lf 1548475) (lf 1548475)) (node (lf 1576312652513787934) (lf 1103473178103300116) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3522869) (lf 1044931880505704468) (lf 3522869) (lf 3522869))) (node (node (lf 87046201075363972919787536) (lf 981884780365135912) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125907571876035) (lf 954865382698156090) (lf 125907571876035) (lf 125907571876035)) (node (lf 135805726957799) (lf 16443572256) (lf 135805726957799) (lf 135805726957799)) (node (lf 3211631) (lf 1044931881713664038) (lf 3211631) (lf 3211631)))) (node (node (node (lf 110511187370117) (lf 1008906378532012043) (lf 110511187370117) (lf 110511187370117)) (node (lf 1351106279510458404) (lf 8264979109117012951084) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 114912724033677) (lf 9150566957436944203852) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712130743) (lf 138004280148036) (lf 16712130743) (lf 16712130743))) (node (node (lf 14026940553) (lf 15301959780) (lf 14026940553) (lf 14026940553)) (node (lf 169328347742228) (lf 954868679756480564) (lf 169328347742228) (lf 169328347742228)) (node (lf 5704818709) (lf 134699301470216) (lf 5704818709) (lf 5704818709)) (node (lf 3178773) (lf 1044949471886704648) (lf 3178773) (lf 3178773))) (node (node (lf 1269787) (lf 8043735262827291246616) (lf 1269787) (lf 1269787)) (node (lf 106115691405471) (lf 8043699250522946633782) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510288929) (lf 137998775877654) (lf 6510288929) (lf 6510288929)) (node (lf 3440961) (lf 909811792090497050) (lf 3440961) (lf 3440961))) (node (node (lf 8338730055520019054755) (lf 954868679756480552) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412670170696942895236) (lf 8265042170506912530496) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136355080093924) (lf 1103512761596231716) (lf 136355080093924) (lf 136355080093924)) (node (lf 3506553) (lf 127555698245674) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 77978150488493595035746308) (lf 94560953106443) (lf 104465953390654) (lf 77978150488493595035746308)) (node (lf 125355869642884) (lf 1008922871206674472) (lf 125355869642884) (lf 125355869642884)) (node (lf 13490495625) (lf 981890278997311552) (lf 13490495625) (lf 13490495625)) (node (lf 61030076833871) (lf 1130500274902138922) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 9887797121270329483274) (lf 981890277923356679) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 8707709976289488486540) (lf 8265060173910305767468) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14966972619) (lf 8412724220483030745172) (lf 14966972619) (lf 14966972619)) (node (lf 2056381) (lf 134705745477726) (lf 2056381) (lf 2056381))) (node (node (lf 10182981044251920580612) (lf 8486276976612030644248) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076653869361651925142) (lf 13690830900) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287234073) (lf 138004279656456) (lf 53332287234073) (lf 53332287234073)) (node (lf 3162407) (lf 1044919785340747788) (lf 3162407) (lf 3162407))) (node (node (lf 12617728140) (lf 837764092583575592) (lf 12617728140) (lf 12617728140)) (node (lf 9445602264933595545776) (lf 9150593966940080570422) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1035953273856082082) (lf 1130500273828397082) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3342673) (lf 127556502716448) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630585349) (lf 918828887084204043) (lf 127556905533514) (lf 4630585349)) (node (lf 15436529831) (lf 125351439925288) (lf 15436529831) (lf 15436529831)) (node (lf 99740291179273090748661770) (lf 8265096218100487585864) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 811059) (lf 1130517867491098672) (lf 811059) (lf 811059))) (node (node (lf 253959) (lf 954875276826345483) (lf 253959) (lf 253959)) (node (lf 4362477615) (lf 8412724198492798189612) (lf 4362477615) (lf 4362477615)) (node (lf 123709085556937) (lf 123159932829786) (lf 123709085556937) (lf 123709085556937)) (node (lf 3252619) (lf 1044917586049024008) (lf 3252619) (lf 3252619))) (node (node (lf 100615582834835) (lf 819738702179123224) (lf 100615582834835) (lf 100615582834835)) (node (lf 1414164371814629402) (lf 15033172020) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1126021967331803290) (lf 1130514566540247052) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3391789) (lf 7453340366678639755276) (lf 3391789) (lf 3391789))) (node (node (lf 14966579355) (lf 112155286732840) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 8043681238323460374586) (lf 15235375299) (lf 15235375299)) (node (lf 130307497435301) (lf 16443179040) (lf 130307497435301) (lf 130307497435301)) (node (lf 3391845) (lf 1044931881579446308) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13221798021) (lf 136348770959412) (lf 13221798021) (lf 13221798021)) (node (lf 90068884532267570048622602) (lf 1116987273641361452) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 42336231399437) (lf 136352864600136) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859763) (lf 138004682702958) (lf 1859763) (lf 1859763))) (node (node (lf 3288473613) (lf 1008926172627337306) (lf 3288473613) (lf 3288473613)) (node (lf 3557187603) (lf 1008906378532012084) (lf 3557187603) (lf 3557187603)) (node (lf 1794259) (lf 136354475212896) (lf 1794259) (lf 1794259)) (node (lf 3178765) (lf 765686709349597192) (lf 3178765) (lf 3178765))) (node (node (lf 48930482233365) (lf 7822320290746845429784) (lf 48930482233365) (lf 48930482233365)) (node (lf 1564735) (lf 7379562420672666271798) (lf 1564735) (lf 1564735)) (node (lf 123710025195679) (lf 1130500273425743892) (lf 123710025195679) (lf 123710025195679)) (node (lf 3522871) (lf 738672804677025814) (lf 3522871) (lf 3522871))) (node (node (lf 2885984291) (lf 12214255656) (lf 2885984291) (lf 2885984291)) (node (lf 117111747322053) (lf 981886980462428218) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257831) (lf 1130496975964553252) (lf 15638257831) (lf 15638257831)) (node (lf 3441009) (lf 936849888703545382) (lf 3441009) (lf 3441009)))) (node (node (node (lf 109960827576452) (lf 12214255627) (lf 109960827576452) (lf 109960827576452)) (node (lf 97318390292645) (lf 7379562415175108132908) (lf 97318390292645) (lf 97318390292645)) (node (lf 936861435992506508) (lf 1008918473831350348) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2039929) (lf 138002265997386) (lf 2039929) (lf 2039929))) (node (node (lf 1543675923) (lf 868363) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544503578662) (lf 1116998268757737524) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 134154714497172) (lf 1103473177297993736) (lf 134154714497172) (lf 134154714497172)) (node (lf 3162391) (lf 5682263784414951669772) (lf 3162391) (lf 3162391))) (node (node (lf 10404368998033136959498) (lf 954846691000483864) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 105565935583414) (lf 112162400469046) (lf 105565935583414) (lf 105565935583414)) (node (lf 140752589668560) (lf 1130496975025029142) (lf 140752589668560) (lf 140752589668560)) (node (lf 3195205) (lf 936849887898239002) (lf 3195205) (lf 3195205))) (node (node (lf 29140078370853) (lf 1035933474257109032) (lf 29140078370853) (lf 29140078370853)) (node (lf 15503794371) (lf 109964048269376) (lf 15503794371) (lf 15503794371)) (node (lf 136355080077512) (lf 1130500274633703462) (lf 136355080077512) (lf 136355080077512)) (node (lf 3416479) (lf 127554758049834) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 90117) (lf 774702708119928856) (lf 127555698294832) (lf 90117)) (node (lf 55528088969221) (lf 954873077803057192) (lf 55528088969221) (lf 55528088969221)) (node (lf 126457663258818) (lf 918839884214009920) (lf 126457663258818) (lf 126457663258818)) (node (lf 1630361895557480490) (lf 1130511269750145062) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 221195) (lf 102261695397895) (lf 221195) (lf 221195)) (node (lf 130303739125925) (lf 8486367059599694495788) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436465227) (lf 125358016593996) (lf 5436465227) (lf 5436465227)) (node (lf 141303956300009) (lf 1103503968455868496) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10403094675) (lf 954846689523728408) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957911) (lf 1008916274136809524) (lf 101717107957911) (lf 101717107957911)) (node (lf 2023647) (lf 138001058430984) (lf 2023647) (lf 2023647)) (node (lf 3326231) (lf 6493920523659648335884) (lf 3326231) (lf 3326231))) (node (node (lf 12550627475) (lf 9150566928849641881624) (lf 12550627475) (lf 12550627475)) (node (lf 35738356162593) (lf 954863183674900534) (lf 35738356162593) (lf 35738356162593)) (node (lf 1859683) (lf 1130514567211335702) (lf 1859683) (lf 1859683)) (node (lf 3457353) (lf 101166075904032) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1204363) (lf 116553870016519) (lf 936859785516154954) (lf 1204363)) (node (lf 56628540153895) (lf 14227767336) (lf 56628540153895) (lf 56628540153895)) (node (lf 114912455598217) (lf 123158187999296) (lf 114912455598217) (lf 114912455598217)) (node (lf 1958094) (lf 138000118513706) (lf 1958094) (lf 1958094))) (node (node (lf 11610988677) (lf 1116998270033264704) (lf 11610988677) (lf 11610988677)) (node (lf 4228259887) (lf 8265096202707324796972) (lf 4228259887) (lf 4228259887)) (node (lf 1712209) (lf 8486529211176512684116) (lf 1712209) (lf 1712209)) (node (lf 2007229) (lf 5460866824533992112136) (lf 2007229) (lf 2007229))) (node (node (lf 14295441557) (lf 918817891967991832) (lf 14295441557) (lf 14295441557)) (node (lf 136901614297241) (lf 116555346772020) (lf 136901614297241) (lf 136901614297241)) (node (lf 6376087627) (lf 1130485979237498892) (lf 6376087627) (lf 6376087627)) (node (lf 3408169) (lf 828753600296828940) (lf 3408169) (lf 3408169))) (node (node (lf 2214846487) (lf 981879282806915112) (lf 2214846487) (lf 2214846487)) (node (lf 1597507) (lf 1035927976967716918) (lf 1597507) (lf 1597507)) (node (lf 1603336999258325028) (lf 1130517866014703642) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3178841) (lf 828753601907441700) (lf 3178841) (lf 3178841)))) (node (node (node (lf 4630683653) (lf 1026915279751708679) (lf 130857453863000) (lf 4630683653)) (node (lf 26940786647049) (lf 868392) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410282221763) (lf 981894677043822664) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007267) (lf 138004279984176) (lf 2007267) (lf 2007267))) (node (node (lf 81605370723245044590002182) (lf 112159515033676) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4362477585) (lf 1026915280154820652) (lf 4362477585) (lf 4362477585)) (node (lf 8265082710607389065360) (lf 1117012562409242714) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3449251) (lf 74772696530952) (lf 3449251) (lf 3449251))) (node (node (lf 12282159251) (lf 8264979098121896673304) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150620029098) (lf 15435874356) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 745549) (lf 134705744805900) (lf 745549) (lf 745549)) (node (lf 3244337) (lf 675621310113693716) (lf 3244337) (lf 3244337))) (node (node (lf 35736342749209) (lf 126450682724392) (lf 35736342749209) (lf 35736342749209)) (node (lf 55531042054213) (lf 8412634134196832010298) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074085041038983332) (lf 138002265882656) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3408231) (lf 1044942876695887908) (lf 3408231) (lf 3408231)))) (node (node (node (lf 40134926016521) (lf 837769595577647158) (lf 40134926016521) (lf 40134926016521)) (node (lf 837764100167843978) (lf 8264961094718503436332) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5167947789) (lf 954875278302806092) (lf 5167947789) (lf 5167947789)) (node (lf 2007253) (lf 1130525565012131902) (lf 2007253) (lf 2007253))) (node (node (lf 3288604689) (lf 14630469643) (lf 3288604689) (lf 3288604689)) (node (lf 12550824099) (lf 900822184887795764) (lf 12550824099) (lf 12550824099)) (node (lf 1744981) (lf 15435907174) (lf 1744981) (lf 1744981)) (node (lf 3326221) (lf 936849886690279432) (lf 3326221) (lf 3326221))) (node (node (lf 101715094462601) (lf 109961363914776) (lf 101715094462601) (lf 101715094462601)) (node (lf 35738356211743) (lf 864791191127326774) (lf 35738356211743) (lf 35738356211743)) (node (lf 1008928926708908190) (lf 1130517865612050452) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162431) (lf 792716003695263766) (lf 3162431) (lf 3162431))) (node (node (lf 12013838499) (lf 1008908577555300392) (lf 12013838499) (lf 12013838499)) (node (lf 125908377247941) (lf 123157785346106) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577781927) (lf 1130507971080994852) (lf 16577781927) (lf 16577781927)) (node (lf 3391859) (lf 936839987864404006) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 155655) (lf 900803497686532120) (lf 882802289893998640) (lf 155655)) (node (lf 125905692565667) (lf 954875276826345512) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166948361) (lf 8265096213702441074752) (lf 48933166948361) (lf 48933166948361)) (node (lf 130307430383788) (lf 137999850078246) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1269899) (lf 12482723851) (lf 1269899) (lf 1269899)) (node (lf 103915728511117) (lf 7527172396562072010796) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449731147) (lf 136353133035596) (lf 7449731147) (lf 7449731147)) (node (lf 1153058410315284664) (lf 1130534362313244752) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12013723795) (lf 6862963498122637312024) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 954875276826345524) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287332425) (lf 1130514566271811592) (lf 53332287332425) (lf 53332287332425)) (node (lf 3277083) (lf 7453151215494289850380) (lf 3277083) (lf 3277083))) (node (node (lf 120409073868947) (lf 125354526933016) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691421873) (lf 8412697182392592056374) (lf 106115691421873) (lf 106115691421873)) (node (lf 6778806307) (lf 134705744887830) (lf 6778806307) (lf 6778806307)) (node (lf 3244363) (lf 1071947978161569824) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597587) (lf 7113867275) (lf 127557308973136) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 14630469672) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 12885770304) (lf 1663051) (lf 1663051)) (node (lf 24696963152) (lf 1130534359763107882) (lf 24696963152) (lf 24696963152))) (node (node (lf 7527046280383705464964) (lf 954873077803057159) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468971) (lf 9150539918246993887276) (lf 7449468971) (lf 7449468971)) (node (lf 6510223437) (lf 126458065109076) (lf 6510223437) (lf 6510223437)) (node (lf 17249018049) (lf 666607517547266056) (lf 17249018049) (lf 17249018049))) (node (node (lf 1237015) (lf 1026904284635496472) (lf 1237015) (lf 1237015)) (node (lf 1116998273120780440) (lf 1026940568519524404) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 6107521051) (lf 1130493675819008012) (lf 6107521051) (lf 6107521051)) (node (lf 3162411) (lf 1044928581433901068) (lf 3162411) (lf 3162411))) (node (node (lf 4228112411) (lf 94565113888808) (lf 4228112411) (lf 4228112411)) (node (lf 13624713411) (lf 7379562422871689527354) (lf 13624713411) (lf 13624713411)) (node (lf 128108474425541) (lf 138004279803930) (lf 128108474425541) (lf 128108474425541)) (node (lf 3162463) (lf 7674611236765148987428) (lf 3162463) (lf 3162463)))) (node (node (node (lf 11074084997) (lf 1116987274916986924) (lf 11074084997) (lf 11074084997)) (node (lf 1333091880732491784) (lf 900814488306352172) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 981897982156300426) (lf 9150593976835685220424) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2023651) (lf 138002266783818) (lf 2023651) (lf 2023651))) (node (node (lf 1302667) (lf 981901273039798283) (lf 1302667) (lf 1302667)) (node (lf 12886352044) (lf 1116987273641803820) (lf 12886352044) (lf 12886352044)) (node (lf 1008921229187940496) (lf 1026943867457142880) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3383707) (lf 738665111585325064) (lf 3383707) (lf 3383707))) (node (node (lf 18143619768341) (lf 7822284261949826400280) (lf 18143619768341) (lf 18143619768341)) (node (lf 9224227823600260169882) (lf 7822257256844736544822) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826911) (lf 1130488178797658132) (lf 1826911) (lf 1826911)) (node (lf 3391797) (lf 828753600833699860) (lf 3391797) (lf 3391797))) (node (node (lf 10625756950164884619280) (lf 864791188308672552) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 97926681079912863791333380) (lf 8265096210403906191418) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1612353544697692198) (lf 16845045792) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 3391851) (lf 828755801064947750) (lf 3391851) (lf 3391851)))) (node (node (node (lf 79791760605864921497911300) (lf 954863185889493046) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941055131661) (lf 7084387488397454164012) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886871749) (lf 8412697194487219961932) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986798647) (lf 1130514570298343492) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879456909) (lf 125351439925259) (lf 11879456909) (lf 11879456909)) (node (lf 169328347856916) (lf 1035930175722176564) (lf 169328347856916) (lf 169328347856916)) (node (lf 5973385285) (lf 1130484879457419272) (lf 5973385285) (lf 5973385285)) (node (lf 3260687) (lf 1044942874816839688) (lf 3260687) (lf 3260687))) (node (node (lf 101165338640532) (lf 8486421091800106762264) (lf 101165338640532) (lf 101165338640532)) (node (lf 11732417495893667069982) (lf 900819988146356278) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332690018337) (lf 138004279754772) (lf 53332690018337) (lf 53332690018337)) (node (lf 3350935) (lf 127555698081814) (lf 3350935) (lf 3350935))) (node (node (lf 15235080355) (lf 12482723880) (lf 15235080355) (lf 15235080355)) (node (lf 8412670172896167502018) (lf 7527172407557188288576) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 136904835915977) (lf 1130517866685792292) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424633) (lf 1044931881982099498) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 286739) (lf 1026904284635267083) (lf 1071953475720118320) (lf 286739)) (node (lf 1026915284114751620) (lf 1117004865827602472) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12101460473106039078920) (lf 9150539929242110165056) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 7449960495) (lf 1103512761730449446) (lf 7449960495) (lf 7449960495))) (node (node (lf 9887652990688889487364) (lf 918839882200645643) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 6936768500368374268044) (lf 9150485875051465343020) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14966989007) (lf 981901274113589332) (lf 14966989007) (lf 14966989007)) (node (lf 2056379) (lf 16846225496) (lf 2056379) (lf 2056379))) (node (node (lf 7748434236364146507923) (lf 8043555118842196099096) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 1035940071326974004) (lf 100617327796375) (lf 100617327796375)) (node (lf 48933972287513) (lf 137997836812296) (lf 48933972287513) (lf 48933972287513)) (node (lf 3277089) (lf 1044916486805815308) (lf 3277089) (lf 3277089))) (node (node (lf 12684796045) (lf 136349643374616) (lf 12684796045) (lf 12684796045)) (node (lf 106115557171377) (lf 8412724203990356328502) (lf 106115557171377) (lf 106115557171377)) (node (lf 15369789603) (lf 1130493676758532122) (lf 15369789603) (lf 15369789603)) (node (lf 3211601) (lf 104465953177632) (lf 3211601) (lf 3211601)))) (node (node (node (lf 872488965) (lf 94567328546860) (lf 936856480538820676) (lf 872488965)) (node (lf 12215181474) (lf 1117015860944044072) (lf 12215181474) (lf 12215181474)) (node (lf 58829979639883) (lf 8265060189303468556360) (lf 58829979639883) (lf 58829979639883)) (node (lf 974947) (lf 1130511270421233712) (lf 974947) (lf 974947))) (node (node (lf 647185) (lf 1008916277022687304) (lf 647185) (lf 647185)) (node (lf 1450033) (lf 981879283881033772) (lf 1450033) (lf 1450033)) (node (lf 114912858317001) (lf 8412724223781565628506) (lf 114912858317001) (lf 114912858317001)) (node (lf 3195139) (lf 6493929528659879837704) (lf 3195139) (lf 3195139))) (node (node (lf 10256632912558071889926) (lf 7822239225953552613400) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1531963) (lf 1026943867054456884) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 1103478675124649996) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309867) (lf 855785093665898508) (lf 3309867) (lf 3309867))) (node (node (lf 6375858207) (lf 102258474123304) (lf 6375858207) (lf 6375858207)) (node (lf 1728707) (lf 105565599039546) (lf 1728707) (lf 1728707)) (node (lf 130307766132933) (lf 137999849668640) (lf 130307766132933) (lf 130307766132933)) (node (lf 3342687) (lf 7231916400593078714404) (lf 3342687) (lf 3342687)))) (node (node (node (lf 13221601413) (lf 125351036878855) (lf 13221601413) (lf 13221601413)) (node (lf 58827831894059) (lf 1008900880973856812) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535388921925) (lf 126457259802696) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056403) (lf 138003608961118) (lf 2056403) (lf 2056403))) (node (node (lf 1187857) (lf 116557561544788) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 918834384642424884) (lf 1466419) (lf 1466419)) (node (lf 14698586323) (lf 126458870415456) (lf 14698586323) (lf 14698586323)) (node (lf 3260681) (lf 1044926382142177288) (lf 3260681) (lf 3260681))) (node (node (lf 48930482233367) (lf 8486367048604578218008) (lf 48930482233367) (lf 48930482233367)) (node (lf 12953559213) (lf 837769593363054646) (lf 12953559213) (lf 12953559213)) (node (lf 1576312102422429726) (lf 1130494775867523092) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3359031) (lf 1044942875622146068) (lf 3359031) (lf 3359031))) (node (node (lf 10625756967207516176400) (lf 1008906378532012072) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 117111747289283) (lf 9150539925943575281722) (lf 117111747289283) (lf 117111747289283)) (node (lf 16040927463) (lf 138004682096672) (lf 16040927463) (lf 16040927463)) (node (lf 3285391) (lf 855785095410728998) (lf 3285391) (lf 3285391)))) (node (node (node (lf 110511187435657) (lf 1008906381418037302) (lf 110511187435657) (lf 110511187435657)) (node (lf 1351106279510458380) (lf 8412553061706957799468) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 130306155323533) (lf 119860458373196) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023655) (lf 1103512763743715396) (lf 2023655) (lf 2023655))) (node (node (lf 14027202705) (lf 15435874315) (lf 14027202705) (lf 14027202705)) (node (lf 1499191) (lf 981890277923356724) (lf 1499191) (lf 1499191)) (node (lf 12544182333624451366932) (lf 137997836353544) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3195157) (lf 127552476348424) (lf 3195157) (lf 3195157))) (node (node (lf 50031738740763) (lf 8265096191712208519192) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691372703) (lf 8265060179407863906358) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510223393) (lf 1103472078725873686) (lf 6510223393) (lf 6510223393)) (node (lf 3473729) (lf 6493992588950267789338) (lf 3473729) (lf 3473729))) (node (node (lf 1351717) (lf 981890277923356712) (lf 1351717) (lf 1351717)) (node (lf 8412670172895966150788) (lf 8486403099391829803072) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108541542600) (lf 1130534359360454692) (lf 128108541542600) (lf 128108541542600)) (node (lf 3539321) (lf 7453367404769078444074) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1138821) (lf 94567328481320) (lf 127556101013566) (lf 1138821)) (node (lf 1368103) (lf 1026937269984591912) (lf 1368103) (lf 1368103)) (node (lf 15638077641) (lf 9150566950839874437184) (lf 15638077641) (lf 15638077641)) (node (lf 13503516619794991923246) (lf 138001058709546) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 9731940485) (lf 981890281211904064) (lf 9731940485) (lf 9731940485)) (node (lf 8707709974640019669132) (lf 918828889097732140) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040714443) (lf 8486511196778003169364) (lf 16040714443) (lf 16040714443)) (node (lf 2105589) (lf 138004280361054) (lf 2105589) (lf 2105589))) (node (node (lf 10268876947) (lf 9150359763266782461976) (lf 10268876947) (lf 10268876947)) (node (lf 9076626847213796245654) (lf 981901273039798324) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769369) (lf 1103512759717183496) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211559) (lf 909804095509102604) (lf 3211559) (lf 3211559))) (node (node (lf 103364428988556) (lf 864785690750451752) (lf 103364428988556) (lf 103364428988556)) (node (lf 1153027620231151800) (lf 123157516910646) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876069) (lf 138001058578458) (lf 1876069) (lf 1876069)) (node (lf 3277139) (lf 127557308121120) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1409392645) (lf 954857684640038923) (lf 999913472794493008) (lf 1409392645)) (node (lf 126456052375714) (lf 1117018059967332392) (lf 126456052375714) (lf 126456052375714)) (node (lf 99740291233317385855918090) (lf 954873079279550536) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 679987) (lf 134701986283568) (lf 679987) (lf 679987))) (node (node (lf 385031) (lf 981896878281670732) (lf 385031) (lf 385031)) (node (lf 35737416605737) (lf 1008900881645305900) (lf 35737416605737) (lf 35737416605737)) (node (lf 114912724066449) (lf 1026940568922259546) (lf 114912724066449) (lf 114912724066449)) (node (lf 3260675) (lf 7453178234893030866952) (lf 3260675) (lf 3260675))) (node (node (lf 10671562903) (lf 100065759117336) (lf 10671562903) (lf 10671562903)) (node (lf 1414162721943142426) (lf 1035953265466703924) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1126020317460381850) (lf 1103496267310956556) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3440941) (lf 882782498684698636) (lf 3440941) (lf 3440941))) (node (node (lf 12819095703) (lf 116553870114856) (lf 12819095703) (lf 12819095703)) (node (lf 1613893) (lf 8265042167208377647162) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229124) (lf 16845832224) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3424613) (lf 855785095276511268) (lf 3424613) (lf 3424613)))) (node (node (node (lf 73735) (lf 425991) (lf 73735) (lf 73735)) (node (lf 90068884532267569981440010) (lf 11543150636) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5167996941) (lf 8043735291414593568844) (lf 5167996941) (lf 5167996941)) (node (lf 1728691) (lf 1130511271360757822) (lf 1728691) (lf 1728691))) (node (node (lf 5435957261) (lf 1026940571136852058) (lf 5435957261) (lf 5435957261)) (node (lf 3959873587) (lf 1026920777309929524) (lf 3959873587) (lf 3959873587)) (node (lf 1728707) (lf 1035953265735155812) (lf 1728707) (lf 1728707)) (node (lf 3195149) (lf 828759097586614280) (lf 3195149) (lf 3195149))) (node (node (lf 48929945329673) (lf 8265042148516679974936) (lf 48929945329673) (lf 48929945329673)) (node (lf 35738356244535) (lf 7822284278442500816950) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321423) (lf 134702523645972) (lf 15101321423) (lf 15101321423)) (node (lf 3359035) (lf 82469277925398) (lf 3359035) (lf 3359035))) (node (node (lf 2886000675) (lf 864793387331960872) (lf 2886000675) (lf 2886000675)) (node (lf 125907840344261) (lf 119859250413626) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040911075) (lf 1103478676735262756) (lf 16040911075) (lf 16040911075)) (node (lf 3457393) (lf 101166210547750) (lf 3457393) (lf 3457393)))) (node (node (node (lf 109961364447364) (lf 864793387331960839) (lf 109961364447364) (lf 109961364447364)) (node (lf 103915728511147) (lf 7822284272944942678060) (lf 103915728511147) (lf 103915728511147)) (node (lf 1062963875027697804) (lf 9150593979034708475980) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 206716307161176) (lf 1130525565817438282) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1812111379) (lf 16643981323) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503578646) (lf 12885426228) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1098995421161226388) (lf 1130494775062216712) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3211543) (lf 666609712812425228) (lf 3211543) (lf 3211543))) (node (node (lf 10404369013426501148682) (lf 9150539907251877609496) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 105565935583390) (lf 8043735279319965663286) (lf 105565935583390) (lf 105565935583390)) (node (lf 15101313232) (lf 1130500273559961622) (lf 15101313232) (lf 15101313232)) (node (lf 3227973) (lf 101165405241370) (lf 3227973) (lf 3227973))) (node (node (lf 24741763391493) (lf 105560230330408) (lf 24741763391493) (lf 24741763391493)) (node (lf 1695945) (lf 7822338327135587500096) (lf 1695945) (lf 1695945)) (node (lf 61030076801067) (lf 134702523793446) (lf 61030076801067) (lf 61030076801067)) (node (lf 3383707) (lf 855785096081817648) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 155653) (lf 837753097467133963) (lf 1071957878195994672) (lf 155653)) (node (lf 29140078338053) (lf 1008916274136809512) (lf 29140078338053) (lf 29140078338053)) (node (lf 1646665) (lf 9150503900445091135552) (lf 1646665) (lf 1646665)) (node (lf 15906676941) (lf 1130514568285077542) (lf 15906676941) (lf 15906676941))) (node (node (lf 352267) (lf 102261695397899) (lf 352267) (lf 352267)) (node (lf 130303739125901) (lf 864785693569187884) (lf 130303739125901) (lf 130303739125901)) (node (lf 6376005711) (lf 126457528238156) (lf 6376005711) (lf 6376005711)) (node (lf 141303956185273) (lf 1130525566220091472) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12013707411) (lf 1026904284635398168) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091751) (lf 1035937872303685684) (lf 105015777091751) (lf 105015777091751)) (node (lf 1826967) (lf 1130507969201946632) (lf 1826967) (lf 1826967)) (node (lf 3162395) (lf 828743704692031500) (lf 3162395) (lf 3162395))) (node (node (lf 14698111123) (lf 119856968712216) (lf 14698111123) (lf 14698111123)) (node (lf 175926223028272) (lf 9150539923744552026166) (lf 175926223028272) (lf 175926223028272)) (node (lf 6913040483) (lf 1130517865746268182) (lf 6913040483) (lf 6913040483)) (node (lf 3490121) (lf 90165859352608) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1335435) (lf 116553870016523) (lf 127556906319946) (lf 1335435)) (node (lf 56628540203047) (lf 1008926169741606952) (lf 56628540203047) (lf 56628540203047)) (node (lf 128106595131529) (lf 8486529200181396406336) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040902862) (lf 1130525563669954602) (lf 16040902862) (lf 16040902862))) (node (node (lf 13758472325) (lf 12885426187) (lf 13758472325) (lf 13758472325)) (node (lf 7449485359) (lf 8412670155297269645356) (lf 7449485359) (lf 7449485359)) (node (lf 5436465225) (lf 1026937270387376212) (lf 5436465225) (lf 5436465225)) (node (lf 1941693) (lf 7453115184498247565320) (lf 1941693) (lf 1941693))) (node (node (lf 117108257235077) (lf 954846689523826712) (lf 117108257235077) (lf 117108257235077)) (node (lf 136902151184537) (lf 1117009263874179124) (lf 136902151184537) (lf 136902151184537)) (node (lf 6376087579) (lf 1130488178260787212) (lf 6376087579) (lf 6376087579)) (node (lf 3424553) (lf 828755799320117260) (lf 3424553) (lf 3424553))) (node (node (lf 4228128799) (lf 1008900880973791272) (lf 4228128799) (lf 4228128799)) (node (lf 5033730115) (lf 126456051843126) (lf 5033730115) (lf 5033730115)) (node (lf 1603336999258325028) (lf 137999044771866) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3227993) (lf 747687704002871332) (lf 3227993) (lf 3227993)))) (node (node (node (lf 4630814725) (lf 1026915279751708683) (lf 4630814725) (lf 4630814725)) (node (lf 1333091880732508196) (lf 16643981352) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 120410416439491) (lf 119860189937736) (lf 120410416439491) (lf 120410416439491)) (node (lf 2007251) (lf 1103512762401538096) (lf 2007251) (lf 2007251))) (node (node (lf 1187979) (lf 1117004867103031372) (lf 1187979) (lf 1187979)) (node (lf 91880723694654925561987088) (lf 9150611975841031946284) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 941365585509941392) (lf 14630600794) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3482023) (lf 127552475889672) (lf 3482023) (lf 3482023))) (node (node (lf 12282224791) (lf 8412553050711841521688) (lf 12282224791) (lf 12282224791)) (node (lf 9224227824150620029082) (lf 868404) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 794709) (lf 1103512759985618956) (lf 794709) (lf 794709)) (node (lf 3260721) (lf 675621313871790100) (lf 3260721) (lf 3260721))) (node (node (lf 35736342700049) (lf 136347495333928) (lf 35736342700049) (lf 35736342700049)) (node (lf 55531042086981) (lf 918836585679126586) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 134704133701664) (lf 1892455) (lf 1892455)) (node (lf 3424615) (lf 909817290588504100) (lf 3424615) (lf 3424615)))) (node (node (node (lf 40134926082057) (lf 864791188308672523) (lf 40134926082057) (lf 40134926082057)) (node (lf 102266058326154) (lf 8412535047308448284716) (lf 102266058326154) (lf 102266058326154)) (node (lf 114912724082885) (lf 9150539935839179931724) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023543) (lf 134705745215550) (lf 2023543) (lf 2023543))) (node (node (lf 5436088337) (lf 14630871130) (lf 5436088337) (lf 5436088337)) (node (lf 12550824083) (lf 954865381221548084) (lf 12550824083) (lf 12550824083)) (node (lf 5704933445) (lf 136354877866086) (lf 5704933445) (lf 5704933445)) (node (lf 3162383) (lf 101164197281800) (lf 3162383) (lf 3162383))) (node (node (lf 101715094446217) (lf 7822338305145354944536) (lf 101715094446217) (lf 101715094446217)) (node (lf 34638576148527) (lf 105565330604086) (lf 34638576148527) (lf 34638576148527)) (node (lf 1843297) (lf 137998642118676) (lf 1843297) (lf 1843297)) (node (lf 3244351) (lf 1044931880639922198) (lf 3244351) (lf 3244351))) (node (node (lf 15235063971) (lf 1026922976333217832) (lf 15235063971) (lf 15235063971)) (node (lf 117111747289221) (lf 125356808634426) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076870068535266394278) (lf 1103489671851704356) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3252619) (lf 127554489614374) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548871) (lf 1008889885857349639) (lf 1044942877501194288) (lf 548871)) (node (lf 125905692565637) (lf 981896874993221672) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933703852041) (lf 8412670166292385923136) (lf 48933703852041) (lf 48933703852041)) (node (lf 1957999) (lf 1130525563401519142) (lf 1957999) (lf 1957999))) (node (node (lf 1400971) (lf 12483387450) (lf 1400971) (lf 1400971)) (node (lf 130304007577741) (lf 7822320301741961707564) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449862223) (lf 8265123246295321624660) (lf 7449862223) (lf 7449862223)) (node (lf 1121531563521933496) (lf 134705073340504) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14161207443) (lf 7379472332187444281368) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 981896874993221684) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526963769429) (lf 1103496267042521096) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178785) (lf 7674512144379207122956) (lf 3178785) (lf 3178785))) (node (node (lf 8043618172539877081226) (lf 126454038577176) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691389105) (lf 981884781439172662) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181492323) (lf 138004279771158) (lf 7181492323) (lf 7181492323)) (node (lf 3260747) (lf 909820588183601184) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1597603) (lf 136348770959400) (lf 15570763864) (lf 1597603)) (node (lf 88859811120685952419553286) (lf 1026943867054456872) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 50033081294923) (lf 136352327729216) (lf 50033081294923) (lf 50033081294923)) (node (lf 24696963120) (lf 138001058758704) (lf 24696963120) (lf 24696963120))) (node (node (lf 139275) (lf 954873077803057163) (lf 139275) (lf 139275)) (node (lf 4228243495) (lf 116559775957036) (lf 4228243495) (lf 4228243495)) (node (lf 6510223433) (lf 1117009263874359380) (lf 6510223433) (lf 6510223433)) (node (lf 17248821441) (lf 675614713043927048) (lf 17248821441) (lf 17248821441))) (node (node (lf 30238650343447) (lf 10200973336) (lf 30238650343447) (lf 30238650343447)) (node (lf 136351858475160) (lf 119853881704500) (lf 136351858475160) (lf 136351858475160)) (node (lf 52232909840411) (lf 1103473177566429196) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195179) (lf 7010555458514021908492) (lf 3195179) (lf 3195179))) (node (node (lf 6375596059) (lf 1116987273641295912) (lf 6375596059) (lf 6375596059)) (node (lf 14161584323) (lf 7822284280641524072506) (lf 14161584323) (lf 14161584323)) (node (lf 130307497681093) (lf 1130534358689366042) (lf 130307497681093) (lf 130307497681093)) (node (lf 3211615) (lf 765702102512386084) (lf 3211615) (lf 3211615)))) (node (node (node (lf 13221568645) (lf 11543085067) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 918828887084269612) (lf 1400875) (lf 1400875)) (node (lf 981896882577490058) (lf 123158724870216) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2023635) (lf 134704134553680) (lf 2023635) (lf 2023635))) (node (node (lf 1695883) (lf 1026937269984591883) (lf 1695883) (lf 1695883)) (node (lf 11879678096) (lf 11543593004) (lf 11879678096) (lf 11879678096)) (node (lf 1728595) (lf 9150612004428334268512) (lf 1728595) (lf 1728595)) (node (lf 3178761) (lf 1044925282630533128) (lf 3178761) (lf 3178761))) (node (node (lf 13745439023113) (lf 8043645190834743672856) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559227) (lf 8043618185729653817398) (lf 12953559227) (lf 12953559227)) (node (lf 12913153249393756454942) (lf 137998641659924) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3424565) (lf 7453250299084138692628) (lf 3424565) (lf 3424565))) (node (node (lf 10625756967207516225560) (lf 918834384642424872) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 112713432342723) (lf 8412670162993851039802) (lf 112713432342723) (lf 112713432342723)) (node (lf 131407277777123) (lf 134705073340448) (lf 131407277777123) (lf 131407277777123)) (node (lf 3441003) (lf 828759099599880230) (lf 3441003) (lf 3441003)))) (node (node (node (lf 79791760605869320014209030) (lf 981884783653765174) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 24741897609229) (lf 7822257251347178405932) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 8486484170782192386124) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712130791) (lf 1103496271069052996) (lf 16712130791) (lf 16712130791))) (node (node (lf 14026940557) (lf 1117018061242564708) (lf 14026940557) (lf 14026940557)) (node (lf 1387137825643986964) (lf 12482723892) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 5973385237) (lf 1130485978969063432) (lf 5973385237) (lf 5973385237)) (node (lf 3293455) (lf 909801897425715208) (lf 3293455) (lf 3293455))) (node (node (lf 101165338640520) (lf 9150503878454858579992) (lf 101165338640520) (lf 101165338640520)) (node (lf 11732412989545260630046) (lf 9150485880549023481910) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332689952801) (lf 1130534358286712852) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375425) (lf 1044942875756363798) (lf 3375425) (lf 3375425))) (node (node (lf 12013887651) (lf 900825483422728232) (lf 12013887651) (lf 12013887651)) (node (lf 7822338331541218279556) (lf 7822320312737077985344) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136904835899593) (lf 1130525563267301412) (lf 136904835899593) (lf 136904835899593)) (node (lf 3449251) (lf 855785095679164458) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548883) (lf 83572212711448) (lf 1071984266475061296) (lf 548883)) (node (lf 125355399856260) (lf 13690830888) (lf 125355399856260) (lf 125355399856260)) (node (lf 14027399365) (lf 116561118134336) (lf 14027399365) (lf 14027399365)) (node (lf 7449927759) (lf 1130534359494672422) (lf 7449927759) (lf 7449927759))) (node (node (lf 9887797105876965343236) (lf 918839886428602432) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8707709976289488486564) (lf 109962706092076) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040730831) (lf 9150566961834990714964) (lf 16040730831) (lf 16040730831)) (node (lf 2105595) (lf 134706147213400) (lf 2105595) (lf 2105595))) (node (node (lf 1220629) (lf 8264916047727113371672) (lf 1220629) (lf 1220629)) (node (lf 105015642742935) (lf 112157300195380) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426865689) (lf 1130525561388253192) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326241) (lf 8781316788803793485836) (lf 3326241) (lf 3326241))) (node (node (lf 10335977612) (lf 94561490010152) (lf 10335977612) (lf 10335977612)) (node (lf 141300197695665) (lf 8486511180285328752694) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504007363) (lf 1130494776270176282) (lf 15504007363) (lf 15504007363)) (node (lf 3244369) (lf 114361557975072) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1409359877) (lf 819749699509993516) (lf 1044949475913236548) (lf 1409359877)) (node (lf 15436406946) (lf 15033172008) (lf 15436406946) (lf 15436406946)) (node (lf 58829979607107) (lf 9150503904843137646664) (lf 58829979607107) (lf 58829979607107)) (node (lf 974899) (lf 1130514568956166192) (lf 974899) (lf 974899))) (node (node (lf 253963) (lf 13422362631) (lf 253963) (lf 253963)) (node (lf 35737416622125) (lf 9150566939844758159404) (lf 35737416622125) (lf 35737416622125)) (node (lf 123709085573325) (lf 1008926170412744794) (lf 123709085573325) (lf 123709085573325)) (node (lf 3219847) (lf 828744803935240200) (lf 3219847) (lf 3219847))) (node (node (lf 10256632915856673923078) (lf 8043600154838469885976) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 34638576050203) (lf 1035951066443415604) (lf 34638576050203) (lf 34638576050203)) (node (lf 1126021967331868874) (lf 1130500272888872972) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3326251) (lf 101164465717260) (lf 3326251) (lf 3326251))) (node (node (lf 10671579287) (lf 105557411659816) (lf 10671579287) (lf 10671579287)) (node (lf 1859779) (lf 7527172404258653405242) (lf 1859779) (lf 1859779)) (node (lf 130307766132901) (lf 138000118136864) (lf 130307766132901) (lf 130307766132901)) (node (lf 3514795) (lf 7453277329477995986980) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074183301) (lf 126453166161972) (lf 11074183301) (lf 11074183301)) (node (lf 90067113590792198824411146) (lf 1026915279751774252) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436448843) (lf 1117002666804592712) (lf 5436448843) (lf 5436448843)) (node (lf 2056371) (lf 16443572408) (lf 2056371) (lf 2056371))) (node (node (lf 1140957193) (lf 1117009265149542484) (lf 1140957193) (lf 1140957193)) (node (lf 3691421747) (lf 954863182198259764) (lf 3691421747) (lf 3691421747)) (node (lf 14295916739) (lf 1117015860944126048) (lf 14295916739) (lf 14295916739)) (node (lf 3293449) (lf 8781397851398063046664) (lf 3293449) (lf 3293449))) (node (node (lf 48929945346057) (lf 105563317338136) (lf 48929945346057) (lf 48929945346057)) (node (lf 1581245) (lf 9150422830154240180278) (lf 1581245) (lf 1581245)) (node (lf 15101321435) (lf 1130496974890811412) (lf 15101321435) (lf 15101321435)) (node (lf 3408183) (lf 7674755343157132083220) (lf 3408183) (lf 3408183))) (node (node (lf 1335331) (lf 1026920777309929512) (lf 1335331) (lf 1335331)) (node (lf 125907840311491) (lf 116560715481146) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407277777063) (lf 1103473179177041956) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375473) (lf 882806693175001126) (lf 3375473) (lf 3375473)))) (node (node (node (lf 83572548509828) (lf 100064887128118) (lf 83572548509828) (lf 83572548509828)) (node (lf 1351104630041640972) (lf 837764095804915756) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 130305886822541) (lf 8412724216084984234060) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577781943) (lf 1130534361507938372) (lf 16577781943) (lf 16577781943))) (node (node (lf 936845489248239752) (lf 15436177510) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 34638307581975) (lf 1008911876090232884) (lf 34638307581975) (lf 34638307581975)) (node (lf 117112149942421) (lf 1103472077786349576) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227925) (lf 1071931485487562760) (lf 3227925) (lf 3227925))) (node (node (lf 50031738707987) (lf 8412670144302153367576) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015911309471) (lf 8486421108292781178934) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332287299617) (lf 1130493676490096662) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522881) (lf 828753601236353050) (lf 3522881) (lf 3522881))) (node (node (lf 29140078338083) (lf 1008911876090232872) (lf 29140078338083) (lf 29140078338083)) (node (lf 8412670172896167501956) (lf 900825485704495168) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1117020816129425608) (lf 1130496976098770982) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3187075) (lf 7674728333653995716650) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 3489988619) (lf 1071961177267748926) (lf 1204357)) (node (lf 30239321546787) (lf 1035944469373550632) (lf 30239321546787) (lf 30239321546787)) (node (lf 14027399305) (lf 119859653066816) (lf 14027399305) (lf 14027399305)) (node (lf 16040902862) (lf 1130507971483648042) (lf 16040902862) (lf 16040902862))) (node (node (lf 11611021453) (lf 1008911876090232839) (lf 11611021453) (lf 11611021453)) (node (lf 8707709976289488437388) (lf 9150503889449974857772) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1827023) (lf 1008922871877861460) (lf 1827023) (lf 1827023)) (node (lf 2105581) (lf 1130534363252768862) (lf 2105581) (lf 2105581))) (node (node (lf 117108257235091) (lf 94568200896536) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653868811560468630) (lf 1008922871206674484) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426767385) (lf 1130534357481406472) (lf 66526426767385) (lf 66526426767385)) (node (lf 3227943) (lf 7453223273088327909388) (lf 3227943) (lf 3227943))) (node (node (lf 12617678988) (lf 900814488306286632) (lf 12617678988) (lf 12617678988)) (node (lf 1153027620231151792) (lf 8486529194683838267446) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 55531981545509) (lf 1130507970409906202) (lf 55531981545509) (lf 55531981545509)) (node (lf 3473749) (lf 15569977376) (lf 3473749) (lf 3473749)))) (node (node (node (lf 2483134469) (lf 981879282806915079) (lf 127557308186704) (lf 2483134469)) (node (lf 26940786663461) (lf 15301640232) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291233317385788735498) (lf 9150539933640156676168) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1666396739890462770) (lf 138000521166896) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 385055) (lf 1008918476045942860) (lf 385055) (lf 385055)) (node (lf 3288703017) (lf 9150593961442522431532) (lf 3288703017) (lf 3288703017)) (node (lf 123709085556881) (lf 9150612001129799385178) (lf 123709085556881) (lf 123709085556881)) (node (lf 3285391) (lf 738665108095631368) (lf 3285391) (lf 3285391))) (node (node (lf 12282175639) (lf 7527109335172172431384) (lf 12282175639) (lf 12282175639)) (node (lf 105015911276699) (lf 1117018059967332404) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224371956382669815962) (lf 1130517865075179532) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3457325) (lf 1044942875085275148) (lf 3457325) (lf 3457325))) (node (node (lf 14966579351) (lf 119852807651368) (lf 14966579351) (lf 14966579351)) (node (lf 55531042021443) (lf 109963645616186) (lf 55531042021443) (lf 55531042021443)) (node (lf 9003074085041039229092) (lf 138001460477984) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3457381) (lf 101166076330020) (lf 3457381) (lf 3457381)))) (node (node (node (lf 188423) (lf 425995) (lf 188423) (lf 188423)) (node (lf 102815948431523) (lf 7084369473998944649260) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436448837) (lf 8265096220299510841420) (lf 5436448837) (lf 5436448837)) (node (lf 9224480056518695862450) (lf 1130514569895690302) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214731785) (lf 119853881704459) (lf 2214731785) (lf 2214731785)) (node (lf 12550856883) (lf 100062672109620) (lf 12550856883) (lf 12550856883)) (node (lf 1728659) (lf 126459138850916) (lf 1728659) (lf 1728659)) (node (lf 3244301) (lf 792708307113869320) (lf 3244301) (lf 3244301))) (node (node (lf 48930482233353) (lf 8412616101106624823320) (lf 48930482233353) (lf 48930482233353)) (node (lf 35738356244527) (lf 8265006136212335362102) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101321375) (lf 138001058529300) (lf 15101321375) (lf 15101321375)) (node (lf 3391803) (lf 127553415413782) (lf 3391803) (lf 3391803))) (node (node (lf 3422871587) (lf 918836583665713192) (lf 3422871587) (lf 3422871587)) (node (lf 125908377215173) (lf 8412724206189379584058) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504007335) (lf 1130500274499485732) (lf 15504007335) (lf 15504007335)) (node (lf 3482023) (lf 999900283486847014) (lf 3482023) (lf 3482023)))) (node (node (node (lf 109961364504713) (lf 864793387331960843) (lf 109961364504713) (lf 109961364504713)) (node (lf 97318390292621) (lf 8043645201829859950636) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062962225558880396) (lf 123158993305676) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 25233924214) (lf 134705745313866) (lf 25233924214) (lf 25233924214))) (node (node (lf 5570207763) (lf 774702701744554008) (lf 5570207763) (lf 5570207763)) (node (lf 11437512780695877238806) (lf 918844280247222324) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 134154714382484) (lf 1130496974085505032) (lf 134154714382484) (lf 134154714382484)) (node (lf 3227927) (lf 6051198665889813790732) (lf 3227927) (lf 3227927))) (node (node (lf 85232590957989897410068490) (lf 116558433779736) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105565935550622) (lf 8265096208204882935862) (lf 105565935550622) (lf 105565935550622)) (node (lf 17181712606) (lf 138001058545686) (lf 17181712606) (lf 17181712606)) (node (lf 3260741) (lf 909811793030365210) (lf 3260741) (lf 3260741))) (node (node (lf 55528357437477) (lf 1116998268757737512) (lf 55528357437477) (lf 55528357437477)) (node (lf 1892553) (lf 8043699256020504772672) (lf 1892553) (lf 1892553)) (node (lf 61030076604459) (lf 138001058676774) (lf 61030076604459) (lf 61030076604459)) (node (lf 83565568262151) (lf 936849889374634032) (lf 83565568262151) (lf 83565568262151)))))) (node (node (node (node (node (lf 286725) (lf 864774695634010119) (lf 7231979457584931782704) (lf 286725)) (node (lf 55528894341157) (lf 1026930672914726952) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852101) (lf 112163071557696) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906676909) (lf 1103496269055787046) (lf 15906676909) (lf 15906676909))) (node (node (lf 614411) (lf 102263910383674) (lf 614411) (lf 614411)) (node (lf 97318390243469) (lf 9150449846254446313516) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449747535) (lf 1117004865827848268) (lf 7449747535) (lf 7449747535)) (node (lf 1153058410315284712) (lf 134705745363024) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14161191059) (lf 10200875032) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091735) (lf 1117002666804314164) (lf 105015777091735) (lf 105015777091735)) (node (lf 2023575) (lf 1103489669972656136) (lf 2023575) (lf 2023575)) (node (lf 3195163) (lf 7010429357724455305228) (lf 3195163) (lf 3195163))) (node (node (lf 14698373275) (lf 8412724187497681911832) (lf 14698373275) (lf 14698373275)) (node (lf 175926223028256) (lf 116560447045686) (lf 175926223028256) (lf 175926223028256)) (node (lf 7181475939) (lf 137998776336406) (lf 7181475939) (lf 7181475939)) (node (lf 3162443) (lf 792724797103849504) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597579) (lf 123151745089543) (lf 114361558040656) (lf 1597579)) (node (lf 88858040197222780681601030) (lf 1026940568519524392) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128107132035209) (lf 1026926275271098432) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040902862) (lf 134705745051690) (lf 16040902862) (lf 16040902862))) (node (node (lf 112711552835717) (lf 918844280247222279) (lf 112711552835717) (lf 112711552835717)) (node (lf 3154468903) (lf 8486457131592242069548) (lf 3154468903) (lf 3154468903)) (node (lf 53331750395977) (lf 9150611997831264501844) (lf 53331750395977) (lf 53331750395977)) (node (lf 1153058959936815292) (lf 5534689829625983565832) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 14295408773) (lf 981868287690702872) (lf 14295408773) (lf 14295408773)) (node (lf 105565532897432) (lf 14227767348) (lf 105565532897432) (lf 105565532897432)) (node (lf 6107586635) (lf 137998104789004) (lf 6107586635) (lf 6107586635)) (node (lf 3457321) (lf 7453250294686092181516) (lf 3457321) (lf 3457321))) (node (node (lf 6375612447) (lf 1026915279751708712) (lf 6375612447) (lf 6375612447)) (node (lf 5570601027) (lf 12214681654) (lf 5570601027) (lf 5570601027)) (node (lf 195719848296484) (lf 1130525562596212762) (lf 195719848296484) (lf 195719848296484)) (node (lf 3277145) (lf 1044926384021225508) (lf 3277145) (lf 3277145)))) (node (node (node (lf 9463472261) (lf 94565113888779) (lf 9463472261) (lf 9463472261)) (node (lf 1333088032240467976) (lf 819749693805723692) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 8043708269824413548682) (lf 8412724213885960978504) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007219) (lf 1130534360165761072) (lf 2007219) (lf 2007219))) (node (node (lf 1302673) (lf 13690830855) (lf 1302673) (lf 1302673)) (node (lf 106114751766673) (lf 125355869110316) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008921229322190992) (lf 136354072559706) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3514795) (lf 6493992579054663139336) (lf 3514795) (lf 3514795))) (node (node (lf 819742003801809042) (lf 102264782405656) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 9224227824150619963546) (lf 16643981364) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 794701) (lf 1130534357749841932) (lf 794701) (lf 794701)) (node (lf 3309873) (lf 7453178241490100633620) (lf 3309873) (lf 3309873))) (node (node (lf 53330676293657) (lf 426024) (lf 53330676293657) (lf 53330676293657)) (node (lf 55531042021381) (lf 9150503897146556252218) (lf 55531042021381) (lf 55531042021381)) (node (lf 1612353545167495266) (lf 138002668584992) (lf 1612353545167495266) (lf 1612353545167495266)) (node (lf 3457383) (lf 127554355396644) (lf 3457383) (lf 3457383)))) (node (node (node (lf 79790579942186610048679940) (lf 900819990360948790) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1417261) (lf 819749697295401004) (lf 1417261) (lf 1417261)) (node (lf 130306155323595) (lf 116561923440716) (lf 130306155323595) (lf 130306155323595)) (node (lf 8121147495) (lf 138004280098878) (lf 8121147495) (lf 8121147495))) (node (node (lf 5436219409) (lf 123152416636939) (lf 5436219409) (lf 5436219409)) (node (lf 837769598262853778) (lf 1008908577555300404) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5704933397) (lf 16643981418) (lf 5704933397) (lf 5704933397)) (node (lf 3211535) (lf 127555697967112) (lf 3211535) (lf 3211535))) (node (node (lf 828746454143238280) (lf 8265060162915189489688) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 96111964126363120197550110) (lf 7822320307239519846454) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510338081) (lf 1130525562193559572) (lf 6510338081) (lf 6510338081)) (node (lf 3277119) (lf 855785094336987158) (lf 3277119) (lf 3277119))) (node (node (lf 11476983971) (lf 1035930175722176552) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311429) (lf 12483117114) (lf 125907840311429) (lf 125907840311429)) (node (lf 136904835916005) (lf 1130514568150859812) (lf 136904835916005) (lf 136904835916005)) (node (lf 3375481) (lf 1071947978161979430) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 155659) (lf 1008889888743620632) (lf 936845485422542896) (lf 155659)) (node (lf 94569074278532) (lf 1008918473160097832) (lf 94569074278532) (lf 94569074278532)) (node (lf 1477229061658452036) (lf 8486457142587358347328) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 7449960551) (lf 134705745018918) (lf 7449960551) (lf 7449960551))) (node (node (lf 1663115) (lf 900825483422728199) (lf 1663115) (lf 1663115)) (node (lf 103915460010125) (lf 8043681230626878980140) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448523) (lf 8412697198885266473044) (lf 14027448523) (lf 14027448523)) (node (lf 1153058410180968632) (lf 138003608223832) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 12013756563) (lf 7527046284777389129752) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841255) (lf 1008918473160097844) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287332377) (lf 1130517864806744072) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211553) (lf 666609716570521612) (lf 3211553) (lf 3211553))) (node (node (lf 10403094669) (lf 1116976278525526040) (lf 10403094669) (lf 10403094669)) (node (lf 141300197744825) (lf 9150566945342316298294) (lf 141300197744825) (lf 141300197744825)) (node (lf 15504023779) (lf 1130534358420930582) (lf 15504023779) (lf 15504023779)) (node (lf 3342667) (lf 101166881308704) (lf 3342667) (lf 3342667)))) (node (node (node (lf 873787397950750852) (lf 327687) (lf 130857454469230) (lf 873787397950750852)) (node (lf 88859811120685952352403462) (lf 1035951066443415592) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 50032947060803) (lf 7822338331533634011208) (lf 50032947060803) (lf 50032947060803)) (node (lf 202317522141232) (lf 1130507971886301232) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 253969) (lf 1008916274136809479) (lf 253969) (lf 253969)) (node (lf 7449468967) (lf 8265123224305089069100) (lf 7449468967) (lf 7449468967)) (node (lf 5436416017) (lf 14227947604) (lf 5436416017) (lf 5436416017)) (node (lf 141303889002688) (lf 6051207670890045292552) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 84022336846697872777953286) (lf 7379517368183718068248) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1116998273120780440) (lf 1117012562409111604) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 122610245066907) (lf 1130494775330652172) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244331) (lf 7453277316283856453644) (lf 3244331) (lf 3244331))) (node (node (lf 4228112407) (lf 11543085096) (lf 4228112407) (lf 4228112407)) (node (lf 15235326147) (lf 8043645209526441345082) (lf 15235326147) (lf 15235326147)) (node (lf 130307497681061) (lf 134701180551200) (lf 130307497681061) (lf 130307497681061)) (node (lf 3277151) (lf 1044928583044513828) (lf 3277151) (lf 3277151)))) (node (node (node (lf 10000375941) (lf 109960491499572) (lf 10000375941) (lf 10000375941)) (node (lf 58827026571307) (lf 954857684640104492) (lf 58827026571307) (lf 58827026571307)) (node (lf 981897982089117834) (lf 9150611991234194735176) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023603) (lf 138002669437008) (lf 2023603) (lf 2023603))) (node (node (lf 1695903) (lf 1026937272601968724) (lf 1695903) (lf 1695903)) (node (lf 105564995944592) (lf 136350985551916) (lf 105564995944592) (lf 105564995944592)) (node (lf 12470404363979179180050) (lf 125359358771296) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 3211529) (lf 828753600028393480) (lf 3211529) (lf 3211529))) (node (node (lf 48929945346069) (lf 8265006119719660945432) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685107373) (lf 8264979114614571089974) (lf 12685107373) (lf 12685107373)) (node (lf 12913153249393756454942) (lf 1130493676355878932) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3473717) (lf 792714904183635988) (lf 3473717) (lf 3473717))) (node (node (lf 10625756967207516225552) (lf 954863182198259752) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 117111478853827) (lf 8486457139288823463994) (lf 117111478853827) (lf 117111478853827)) (node (lf 15638257891) (lf 138003608223776) (lf 15638257891) (lf 15638257891)) (node (lf 3457387) (lf 792724799788285990) (lf 3457387) (lf 3457387)))) (node (node (node (lf 110510650499205) (lf 1008906378532012039) (lf 110510650499205) (lf 110510650499205)) (node (lf 26941055082509) (lf 8043618180232095678508) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323589) (lf 981896876067078220) (lf 130306155323589) (lf 130306155323589)) (node (lf 2040055) (lf 134705745264708) (lf 2040055) (lf 2040055))) (node (node (lf 11879456905) (lf 15301640203) (lf 11879456905) (lf 11879456905)) (node (lf 1387137825643986964) (lf 918839882200645684) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 48933972254741) (lf 1130488177992351752) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326223) (lf 936823495189987336) (lf 3326223) (lf 3326223))) (node (node (lf 101165338624136) (lf 112160387203096) (lf 101165338624136) (lf 101165338624136)) (node (lf 106115691405495) (lf 109963377180726) (lf 106115691405495) (lf 106115691405495)) (node (lf 6510288977) (lf 1130488178931875862) (lf 6510288977) (lf 6510288977)) (node (lf 3408193) (lf 127553415872534) (lf 3408193) (lf 3408193))) (node (node (lf 15235113123) (lf 918839882200645672) (lf 15235113123) (lf 15235113123)) (node (lf 8412634141899923931268) (lf 8043681241621995257920) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1117020816129425608) (lf 134705745002532) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3473785) (lf 101166478983210) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 548899) (lf 10200743947) (lf 936853188446388286) (lf 548899)) (node (lf 1026915284114751620) (lf 981901273039798312) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15638012101) (lf 8265123235300205346880) (lf 15638012101) (lf 15638012101)) (node (lf 7449927727) (lf 1103478677137915946) (lf 7449927727) (lf 7449927727))) (node (node (lf 81000834017446539126980612) (lf 954868683447631936) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707655931444491223180) (lf 7822338316140471222316) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1695947) (lf 119860995244116) (lf 1695947) (lf 1695947)) (node (lf 2056429) (lf 138004682096728) (lf 2056429) (lf 2056429))) (node (node (lf 46732801155093) (lf 8412490000317058220056) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651925158) (lf 1117004865827602484) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769417) (lf 134705744773128) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227941) (lf 7453178237092054122508) (lf 3227941) (lf 3227941))) (node (node (lf 12617728148) (lf 819749693805658152) (lf 12617728148) (lf 12617728148)) (node (lf 869299194305118384) (lf 1008906379203444790) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15504007331) (lf 1130496975293464602) (lf 15504007331) (lf 15504007331)) (node (lf 3260753) (lf 15570763808) (lf 3260753) (lf 3260753)))) (node (node (node (lf 2483101701) (lf 900814492802809900) (lf 127556502880324) (lf 2483101701)) (node (lf 126456052375714) (lf 1035953265466703912) (lf 126456052375714) (lf 126456052375714)) (node (lf 99739700883462732043010058) (lf 112163608428616) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 811091) (lf 1103496269726875696) (lf 811091) (lf 811091))) (node (node (lf 385035) (lf 13422362635) (lf 385035) (lf 385035)) (node (lf 35737416622121) (lf 119858310889516) (lf 35737416622121) (lf 35737416622121)) (node (lf 123709085573321) (lf 9150593986731289870426) (lf 123709085573321) (lf 123709085573321)) (node (lf 3227907) (lf 675614716802023432) (lf 3227907) (lf 3227907))) (node (node (lf 10256632915856606773254) (lf 8264961083723387158552) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1414164371814629418) (lf 1117015860944044084) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1126021967331868826) (lf 1130507969470382092) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3375405) (lf 127555697999884) (lf 3375405) (lf 3375405))) (node (node (lf 12819095707) (lf 109955995041832) (lf 12819095707) (lf 12819095707)) (node (lf 14161633475) (lf 7822320309438543102010) (lf 14161633475) (lf 14161633475)) (node (lf 128108474179749) (lf 138000520839200) (lf 128108474179749) (lf 128108474179749)) (node (lf 3375461) (lf 792723700276658212) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221666949) (lf 9329000500) (lf 13221666949) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 1035922479140732972) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921869) (lf 13422641224) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859795) (lf 16846225592) (lf 1859795) (lf 1859795))) (node (node (lf 2214731789) (lf 14227767307) (lf 2214731789) (lf 2214731789)) (node (lf 3959857203) (lf 981884780365135924) (lf 3959857203) (lf 3959857203)) (node (lf 14295916691) (lf 15033253984) (lf 14295916691) (lf 14295916691)) (node (lf 3326217) (lf 7453250292487068925960) (lf 3326217) (lf 3326217))) (node (node (lf 18143619751945) (lf 7527172385566955733016) (lf 18143619751945) (lf 18143619751945)) (node (lf 1548461) (lf 102266795671606) (lf 1548461) (lf 1548461)) (node (lf 123710025195727) (lf 1103478675661520916) (lf 123710025195727) (lf 123710025195727)) (node (lf 3424567) (lf 127553281654804) (lf 3424567) (lf 3424567))) (node (node (lf 2617548835) (lf 1116992771199516712) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182403) (lf 8265123232001670463546) (lf 125908377182403) (lf 125908377182403)) (node (lf 16577798375) (lf 1130494776941264932) (lf 16577798375) (lf 16577798375)) (node (lf 3408241) (lf 909828290939273254) (lf 3408241) (lf 3408241)))) (node (node (node (lf 900803498022609028) (lf 1116992772475125814) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1351106279510409228) (lf 102266124582956) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1062963875027697860) (lf 8486511192379956658252) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2023607) (lf 1130517869235929162) (lf 2023607) (lf 2023607))) (node (node (lf 1204243) (lf 136348770959466) (lf 1204243) (lf 1204243)) (node (lf 65425170161687) (lf 1026926274868150324) (lf 65425170161687) (lf 65425170161687)) (node (lf 134154714497220) (lf 1130493675550572552) (lf 134154714497220) (lf 134154714497220)) (node (lf 3277077) (lf 5534689831825006821388) (lf 3277077) (lf 3277077))) (node (node (lf 10404224882845061103626) (lf 8486457120597125791768) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 864796144299327646) (lf 918834386655871030) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 141302345490641) (lf 1130494776001740822) (lf 141302345490641) (lf 141302345490641)) (node (lf 3547567) (lf 7453250302382673575962) (lf 3547567) (lf 3547567))) (node (node (lf 55528894275619) (lf 1026926274868150312) (lf 55528894275619) (lf 55528894275619)) (node (lf 1646787) (lf 9150485886046581620800) (lf 1646787) (lf 1646787)) (node (lf 136355080093896) (lf 1103478676869480486) (lf 136355080093896) (lf 136355080093896)) (node (lf 3219847) (lf 909820589123387434) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 100059182333963) (lf 107764488273988) (lf 1335429)) (node (lf 30239724216359) (lf 116555346772008) (lf 30239724216359) (lf 30239724216359)) (node (lf 15638012041) (lf 8412724209487914467392) (lf 15638012041) (lf 15638012041)) (node (lf 1958118) (lf 1130514568553513002) (lf 1958118) (lf 1958118))) (node (node (lf 13758505101) (lf 1008911878976176192) (lf 13758505101) (lf 13758505101)) (node (lf 3288719403) (lf 112161729380396) (lf 3288719403) (lf 3288719403)) (node (lf 1958095) (lf 9150593983432754987092) (lf 1958095) (lf 1958095)) (node (lf 2105533) (lf 134706148212846) (lf 2105533) (lf 2105533))) (node (node (lf 14295408787) (lf 864774695634239512) (lf 14295408787) (lf 14295408787)) (node (lf 106115288719513) (lf 1026937269984591924) (lf 106115288719513) (lf 106115288719513)) (node (lf 12691792317210304249880) (lf 1103463281961631756) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3260711) (lf 738667310608580620) (lf 3260711) (lf 3260711))) (node (node (lf 1302559) (lf 918828887084204072) (lf 1302559) (lf 1302559)) (node (lf 1153027620231119024) (lf 1026920777712959542) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 195719848542276) (lf 1130511268944838682) (lf 195719848542276) (lf 195719848542276)) (node (lf 3490133) (lf 127558247759904) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630618117) (lf 981879286095626284) (lf 1044957173300052048) (lf 4630618117)) (node (lf 22542605918217) (lf 126450951569448) (lf 22542605918217) (lf 22542605918217)) (node (lf 113813212455107) (lf 116561655005256) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023669) (lf 1130525564072607792) (lf 2023669) (lf 2023669))) (node (node (lf 647199) (lf 1026932871938015243) (lf 647199) (lf 647199)) (node (lf 4362477613) (lf 123156845821996) (lf 4362477613) (lf 4362477613)) (node (lf 123709085524113) (lf 125358956118106) (lf 123709085524113) (lf 123709085524113)) (node (lf 3293443) (lf 747672307484590088) (lf 3293443) (lf 3293443))) (node (node (lf 100615985488019) (lf 7822257240352062128152) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015911211163) (lf 15301640244) (lf 105015911211163) (lf 105015911211163)) (node (lf 794715) (lf 134699570364428) (lf 794715) (lf 794715)) (node (lf 3522861) (lf 909804096448970764) (lf 3522861) (lf 3522861))) (node (node (lf 14966841503) (lf 123151745187880) (lf 14966841503) (lf 14966841503)) (node (lf 46734412161093) (lf 7822338323837052616762) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003056068993060733092) (lf 134703328296992) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3539301) (lf 127555698196516) (lf 3539301) (lf 3539301)))) (node (node (node (lf 319495) (lf 1138740) (lf 319495) (lf 319495)) (node (lf 94569476931722) (lf 7527091331768779194412) (lf 94569476931722) (lf 94569476931722)) (node (lf 44535388872717) (lf 8412670172889455689804) (lf 44535388872717) (lf 44535388872717)) (node (lf 2040053) (lf 1130517868430622782) (lf 2040053) (lf 2040053))) (node (node (lf 3288473609) (lf 119856096428122) (lf 3288473609) (lf 3288473609)) (node (lf 12282388643) (lf 12214255668) (lf 12282388643) (lf 12282388643)) (node (lf 14698569923) (lf 15301689444) (lf 14698569923) (lf 14698569923)) (node (lf 3260685) (lf 1044931879700398088) (lf 3260685) (lf 3260685))) (node (node (lf 84122774184073) (lf 900803495471939608) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738356244511) (lf 8412580088802280210486) (lf 35738356244511) (lf 35738356244511)) (node (lf 14967070927) (lf 1130507970007253012) (lf 14967070927) (lf 14967070927)) (node (lf 3440955) (lf 738672808166719510) (lf 3440955) (lf 3440955))) (node (node (lf 11208532131) (lf 954865381221548072) (lf 11208532131) (lf 11208532131)) (node (lf 117111478853765) (lf 1008908578226700346) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577847527) (lf 134702523777060) (lf 16577847527) (lf 16577847527)) (node (lf 3539313) (lf 127555698212902) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1138699) (lf 918836587893719098) (lf 1138699) (lf 1138699)) (node (lf 130304007577771) (lf 8265006130714777223212) (lf 130304007577771) (lf 130304007577771)) (node (lf 1062963875027648652) (lf 8486529206778466173004) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 206716307161176) (lf 138004280197194) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1812127763) (lf 83566373699608) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091763) (lf 954873077803057204) (lf 105015777091763) (lf 105015777091763)) (node (lf 1827027) (lf 1103478674856214536) (lf 1827027) (lf 1827027)) (node (lf 3277079) (lf 6124985642184786214924) (lf 3277079) (lf 3277079))) (node (node (lf 12550660251) (lf 8412697165899917639704) (lf 12550660251) (lf 12550660251)) (node (lf 105015844192414) (lf 8412670160794827784246) (lf 105015844192414) (lf 105015844192414)) (node (lf 140752589668560) (lf 1130507970141470742) (lf 140752589668560) (lf 140752589668560)) (node (lf 3342661) (lf 747687700647411744) (lf 3342661) (lf 3342661))) (node (node (lf 29139809902597) (lf 12885426216) (lf 29139809902597) (lf 29139809902597)) (node (lf 1892547) (lf 8265060184905422045248) (lf 1892547) (lf 1892547)) (node (lf 1630363545429098570) (lf 1130507971215212582) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 83565568262155) (lf 101166881636400) (lf 83565568262155) (lf 83565568262155)))))))
set_option maxRecDepth 524288 in
private def p40631 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22422682670d321a5c34982b3052a099401491351b5a020c899911b21c544ce8a980890142120488180d1037e3a72871c2a100be1a4c06187410dd20e0435c83790e3a0bcc11350e1a2a6028422682670d260a0414380511c56391c042829f2266067c0df81bb036e3a746c78dad1ba6440c02e80e301861ba435c871d21c638548708741221e45761c082f306f143861208d1d00ea05248a14719a1c21c62871c1df21c608ca8adc1a9025d44ce8998dd28d631ac437c8130a2b30b148528226a2af1fd438c5133a2a611341438e47050238ac02880a10d321a54349837f06f60e8418f913300ea34728a9c69922a645560db8198a2a711348a68693224e0dea8a8c7f70e0d453e0a481c8a29b1a6434b869305320a74889c08d2225028622686990d2e1a4c06280c706f60b1c0508299053a444e0f082648143113434980c706f60b1c723838121f2032406282670d321a5434880a101da03a42258e8b1ba60e8468e8e8122260c1402d80871c2a0a841209108a297030c383878d8fee1b9a006c1790e0e1c2c35a86bd0dce1e34061800d086d11362268e58a2931c2c3e9878ca28f1ac48a2c70d0395450e07f805d227543ce34c86950d2643ca8a0c69306f603441c08481226f07240618d47a2161c32226c693089a391c1c6837b018e0b22226d1251c5611341348df304d6351c6e991371a3a44ce02d80e322260a7c0429133037e06ec0db8e9d1b1e36b48818151227f03fc89ec0c322771ba489cc6b90dfa04c2899c29f010a1a4c1bf837b060e0c141c08d8f1c2a05440ed9132a26f014434c80e9041e01d40148165032e44d60db90e8a2670904071911300be072438687110d621ae437287190da2030c114806d00ce171425280391d1641c473a513182ca01d2897c6ff0fa61c7a896c699032d44ae097806722531be4870c7f50d9929be387883f8fee1bca226ca6f1cb20e34723883f135e113434982111be608f470a830506fd29be41f869306f520fe8708691107e20f488a91251c56031c0df81bb036e3a746c78dad01fe29bc8805127871a3962892c69322470234130512181ca3a2a88fc46908954236047908ca23b1b04390511b81c6374a88cc04700e91f2e3fc87caa22f1c8406186c10dd944363498691221944568898dd28423084400f8218a227067c34986910342068c6d68d8f2223022c88640b9817a02e4887c1db044d4436084818c8e830b14061874122171fd437251098d22039c16287410d621b9406184832201441e2b191058aca073a537cdad1ba6440c04186990d261a442968ab314de094c0bc8199032e1c1c385804f01561ad435e84510dce1e3421b80c3074a039473a84711d15440e34884892203429c740444d889a1a4c87fc37f21fb06fc0dd90fb8ca641da87cc69321ef031c1bf50f583be08ca3edc1df04691b1636287daa1e703bc876c3a106f5171e34b86510c82012c02685c0889b3a8487685c7089a3a5c34a86490c821a2c19185e7060e363c879890d02a6374a879ce9721e63a2c2038e750752439a879c6970ca2190483890e70b8243c6010802d041d43be026906ca1db171c5674acb81d201e2226c69121d611342f68aab0a822ad2226c6970d2a1a4432886490c8216ec34383db07a22b2c55a884b153a11342188e80a1d7194c32083dd09ed43a634986910d97022c0c645c79d422b348748a950bd22b242c686670cfa1f9c36587c10b8d43a674b851d0a2224748618aaca1cf194c32490e58806127428450e3860a3962870c1bf036e3a742928dac8eb3198c1ec84f68d931b243ac50df86721d6c36587e70cf94306860875aa1bb198c34541e983d207ac32e50db86aa132a86cc65f0bd61a1a363c6c70fe1027e04f847ea17742ec3ad50d78fd243563fc874a8d871fac36187710709434e08a82eaa1a319c432f86ab06421a2a867d091005d4336365876ca197151455250c9870e0bec863c76d0ea71fec3a94fe384463f8a862c123032d430e33184d1024613e2860c7fb0e9142fe16a82eaa17b015410950bb8ff61f9a85cc693068a0d1c171825ea16f1fb43a650b5805200ac2cc44cb813e0662161c2c3038a0e22260c4c10192132a859c01d00560fb279dcf3b04de402a858c1e303c2428a857d0a3215b02340f0825e8227141427f8112a15703bc03a50a9876241e2853c08f092e0ec4227468f8d521a3a852c7190fea1d021a4c693069e0d22851c69306914286337868c8ec71fd43b1509f86a61a9a84ec6730805426e3e986fea133125c84bc403212b173c2eb865ca1270334017509183c6079432e508f8ce6125c201508d8932113a845c66f0d0d422625080d0a10f192c32b85088f571fd43d55085884e01e2841c65f0d1d42063498be6a0ff03bc03c507d884a01e283dc7f50f2141e60478497088d41de3248508a0eb1a542c045778aee1a9a839cd0b0a5a3452833c08f0756419a838c491082a41be1d48402a0db03c42118078a0d7124420e8402a0d303c42118076a0cf11942478446a0cb19a428d867ea0c70d5c35350618ca6191482fc3550d4d417633e85a120b71fa43dcc7f90f71416630486a6a0af041c82ac111032d414e25b84bf01a14146334867ea09f135426b802ea09b184430980c2a0970afc318504985b60d6c19b423b83ce08ea823c2bf04e1411625484ad18f5) (q (ReplayFast.packedGroup 6 0x1a442408487091612342278e771cf603b48f1c1bf01a1474e12091e523c6122c8d791d31b0547a634891e7a14e387a8f2c0850ffe05446bc51e38482038c8b08d7923a70544483516183b6438c8b08a42a2bf1ae4226869123a646b4679824122be47868538dc2a2bf021c245915f1b6a477e046869304c2099413381d521c547763f2871ca3b703fc3a351d99af2355467e91d7829a04ba8eac23d048233da8e9d1cf00ea03c48e8c6291b8d473e34c801d008e44d40cc51cd8d2606ec183837ea397058c03a51c98e22471e3f286d0a34b1a448538d0aa2eb017c12091a48d731134152800d0d2646f48e191750d7206ec6ae83071b2a0de46d983810342471c0a3814902c633ec02d9136a38f357434c8101032d1ae60069175238635dc35c81a31b6547163148e08a2eb1a4c03f8083010a36546fa81b722e9470e0718db28d7300346bb805d089a46f415280c30dd21ae437e8db32386054c70551c3a366470602e8130a37f05440e451bd8d22122c8ddd0a71c091d1e02e8746a36703dc07f91b2a373039c06151b785d2430419c51b58ff61d6a744c6291d1146ce89a8d94a363033c1bf51af8d22429a8d6c0e301be33ca8d5c2e92353435c33e51a7834606a46c851a5806a019a3a5c74b05d1468e3fb86daa3430bcc887519f8a0a3a128cec60f1989466e20e9190a3331fdc3965179a2f21c728cbc05f23114656061809523271b943fa86d8a3231a648c7807702be065a8c7c699008e01240cd511f891e447a8c6c6e90185462e0ea8264a313076c114511f81121a4488f51878d321a5434986550c920c6c1d08378a2eb43a48b2c02904c94556348848b221b429c71a4d5d81164432006c00d229a44948aa8d5d1c3538b637e812e9abb113400691550d321a5434980851c5a0e841bc837b05e60c54063819f037e06dc6be8dbb22ca45d40a4814b00ea01246ae5185a14e36828c1c067000a04ba8c0c04b210945de3148e4e9c5b00348aa8e2ca2d3012403a5163811e123c06851558d321a4c182915506fd003600681df2292003422686990d2a1a4c8b19169033e06fc0dd81b707420de41799176a2ff45ec061516fa2de030a8bec7e50df945de04490e11a9e38b48bb805100ea05248b2c2a51afa36ec6cd805d01fe038c097916522f71bf48bcc7e50dd145de6a78d7d22eb340c02e82a501be36ec6cd916502a203fc8b7c6eb213604ba8b4c6990d2a1a4c876474781861ba435c86fd026d1b063608746a2cf18a46d151538bfa360a6a7c083010a365a41ec051041d003634c86950d2600348b443f99b3206a46bd42038fea1be2006c00d0d320224870844d018e067c0df81bb036e20f404282ab1a9e454c1198235060a459c023807500f2065c08d83f9005d07fe1008a5a83f707ec10181ff14a9353e6ee8d751b2636c46f680e3091a44fc0a4814b02a2353c67b804f00e9454e226808921c2003441e82ab010a06dc0dd81bf033e031c34c8697052a1a448a98db71b3235ec71f848d22da340402380ab22de44fc0728e3908d238d48b9c5fd0a5a28a289fc05d227d45be0a48074a2db017401b80dd02a245ae033910b8186442c3665153889a0224870800d107a07640db81bb037e067c06786990d2e0a54134914922a545966be8e5300ba1234061515381121a443148d7d1c9e01748b6911f1c9545261828232907b08cc1828e1a801b1a6434b808921c20a542268691003e00a40169135107a45ac06380cf033e06fc055844f032e114400681bb22a50036014913503aa007c34c869721c20a5404282ab22ca0174006916f1b3238fc71a80ff091a14b42fe843b229205e28b8c7d30e1545be121826922da392c8988d0aa2db0aac0428691091617f455982570e5a1ad437380c301c636442968dce801b37746c98db11bda379c07f80e3001945ae34c86950d2645a61bd837f060a0e828b3ce2d0486340a8b2c6990d2e438414a869322ca0dfc18283151af945960149135005a1a4406781bf0376113c6bd8d751ade360c6c482690bfa14b45595153a2a635e241ec6990d2e02248708295089a20f418289af1486458470d51638d321a5434980c721d94586349825113d520f60149135005a007c34c86970112438414a86930d220de487c837f070202ac067819f037e06ec228844f22c235ec6bc8d711b1235d46b78d83054a0214071848d0a5a09a441e8740a2c301748a9915f0556021471a8de71b8639ec13480e3091a1d028afc5fd1485454e6da8e191b2e389470f80e3054a020c07f800d891a14b400650e18d264582226c6990d2e1a4c226915301124384050915f052a45860f38264a2bf028435e8e58a24f0e040e446bd8d260e341828378814343846f991530142385435e823f1a3a3a840239115883e01e235ed1150d79446e179838122b1429685282c48d7b43846f98e1503ae017c8a9808901421134349911b1c8e09f47158085054e1af4893837f05e6089c38e87e50dd2034424080c2a24f11348a9827d1c560a9c042805f0d2606fc74e910301861ba435c871d221e0bcc89346bd9c2a11348a9911b1c8e09f471582a721c2374c6f981d70112028434980dd01ca34747458047226606ec0db8d8f1b5a03fc35e9127a24e0de235ec05f05e6089c38f80750d7a052437f812ea2671244068511ba1c237cc70a81d722a6) (ReplayFast.packedGroup 6 0x364c6d58d9500aa077c6d28215249216dc01c8d9ea45f05946cd52278eda352c17b86910caa192434a9233009203bc03c807502ca057c18c922f06e6489c6d383fb083a48b2919ccef24a2484492882f70caa19249198d6f06320c7c6c8925982a22642919d2510eda352c91989911b2205746d242efa1ae0bba92bc0eb2495495636687f50df204d2917c6490d26194c1bd81bb245d494692882d0a4a71ec437052519b4a1a540798da31b2216042ba8cd6a49f364c926c0eb050e0b22924c0df1b5601a4206840b1b46367c2ec9070a25b1fac3b8476d822a44b230dc1571b210bde34c82f7032e290c3b6908105ee186a923c49d0ac5186e30d8ba6a48b1ccc00c87b10d7d186e6ae808b0d220d9447c92452492033c0dc8d89248e35dc11c90e121ea08cc2e28d791aea00b40ea8b4503f2113c12b8d830e5a122431187f70c36363a923cd5d248a492406386990446338c0ce924d1aea491c11f804719d9493634a8699241e484c1ac839d24970a1c16652499aba491434a8699241e484c1ac839d21d20674014801d01d608cc6bb822319c648a4923cd75168a08fc1008ced19be36342f48078a48b1a5434c920f24260d641ce82f5248643a401482330d321a440ce8cc5168a48a46eb81f9159a02a42a18c88a48706e46ae90faa483072491fd1390e2148f63a787d18fba1c9a30dc7d10c3541de023819c85ef0bdc6ae90769b9748d46e5523b8fa61baa91ad2351ae20574676523582aa054c6794dcb9b0e372c0a88d1285ef1db41ac920f242648d49198d6f022a366c1928ba721021db416d82f7168a46a467352398d321a540b2839aa46b1db4907921306b21a6434a92351ade264491c8cef009201d4077839ca47305546d25237818e45a291ac101028e06f46d392351b22335c2b58da4a46b1a542be52338d321a540b0839a8f3f188c6c746c78d8e1e7a83bc653020643a40dc90768edb1db484050df8d32031c86f82c8a4631a4c1c68378a45f06fc284476d8eda2e9a916c5810ac548ae0b28196a453022c3488693031a1a64014801d0206083c86fc28703392b7635c8df88edb0b6c3b68ce70cd2437a3b6c2db0eda30ac34983390eb61fec3a48add1c92480c6cd4add8c82194c1928b4513220bac08a811709f232ba3b6ca4315ba0b6c3b652278c92194c2a58508a44b45f43974add94862b7416b876d86721d6c3fd876d24470b041c247eb8fda1faa910cd9d1aba35fa8d4d1a905d5487e8f2819ca43b35746cd521b82960baa90cc2d705d5485e16b8338a42b099470e520f8702483c84052138d26483c5d85211871a366a907cba706b630aa866c385219a1d6a906c5e52417127c3115189a312171430e520985ae0ba2903ce5d091639a2902c08b0d260982901c1b706fd35760da8d5ca3f300cc01a8d37031e357a8bbc151029a3532876c4950c451bce37987f70d9d02e605c89ae9caf365c2fe8da081730acc876800d089a02e46fe823d048237846818e5722ee43ce06390f2a2ef46048bb50ed81720acc34c86950d2647e48765073a0e633ba900c4ab086239da8ffc4a10c4547e605c82b3019e06ec31385e1230d384624a80d084330a7c1508df481730acc05c86b921fa26bc8fc912d23fe0c1440c8cfb0486375c7088055041e00a410c4819809220628ffc0b905661ae434991f306fd47ee24491baa3f30acc35c8693036e44d41bf8029003a0c1440c8cfb041e47b61218dd6a39f040c89a4e8983be083a05cc69901723a240b290e3036e065a871c69323f53a2605c91ed239e206603a80c90c4502e605c91ed224a1a648d68819003a44d46a78e8923ea47e487191d523fb01440cc50fd8d2643f240cc693103243f687e91fb86fe0c7c1bd4819903247ec8fac1bb23e947ee8928819226a353c8f691ad017247e4871824123aa346410cc6990c82194c0cb8129043216dc27b51f999fa36d46bc824102a223f2871c1db214a438a40cd1ed103247ce0678622903300a48f691ad01720a8402f869306f60e0410791d5103247c63a090a58902188a05cc2a1224a1a64349819f015e47bc1bf837b05e60c1c1c0831f234e43a4014801d0206067410791e523aa429405c51eda3da47c48f9819f21d2040c00e8699033a03a47448074a3ef370c0d18d82a3e7463c8f951f5860e051a8f9d1a702c60c1c87c8074a36f0b5c8db51f1a3da067c8f891a721d200a400e820f23aa26ba8d3d1a71ade06846b851f1a3da067c6ae91f3034247c467951f399de47c612089aea3df067c6da81a10346365c6ae8d78a3db0acc74485c6a3d7095c3c6c0c30f1a1cb2395c7f50e553a2634989af14ee08f47448a6906f20b6c1928acf14b619a48d54e89863e0b0454445c78d6a11342e3807500f603c420f8e888b8f11342e3841f083a3a222e3c5c70042003434986510c9201f406380c921f20dec20183210bf217928f2c0e900e9474e34890a71cee03c420e807ca39b122c24391af1a7239dc20e915f808e2b2a35ad15f089a1ae48e691d30d6a122c8d246b5889a1ae48e6915f23a6038c02f82a523ca33f404280c322c21b9c35a872d054a0af40ed808504ae17f48d251e58d260234130826504ce4534140802903aa475489a90e3010633ba8e9c0e30d2609048e9808d04c209948a68029005a44d48f291df01061ffc0a88d6ea3cb))) (q (ReplayFast.packedGroup 6 0x6e417988651c1a49e471281710e4e033c065869104663a6c0168d2b089e3a742fe8e7a86c3363443281b7033e033c065805b0d221a4c8c5927f1bfe36cc0a891fb255e4acc6fa920504ca099c01681e1089e375c702808706c21fdc36d80931a5e4a246fc83830546090c3a043618dce1c3c061836103914ace43281710e4e033c8d78e050bfa188c70a52af806600d4697818f1aa547ee34891faa55b12343119102a54b0ac471552a18bfa4aea92ad27921ea37628c5d18b05e6033c0658691046608e4016844f0bb239fa8c5d27905e605c4393918b0bfa08e42ec8e28a3170bcc11c85e10bb23a826c6c86502e21c9c6ae8d7724f235e48d78d830bfa363c6958d8ca1bf0e041684d2b819e1754313486582e21c9c0dc81b71aba067c02d86550c921a4c10d831d254a34ac6b88d7f1b12037415692ad10ca4abc86f80c31a461b9437480330fea1f9436c871d231608fc6ba92771af2024c1288b56a317032c349910f044e462c6bc48659aba06dc6958d7f055a35c406e92a50caa192410d831d02e21c9c02d86990d2a0e746bd8241070621949594d2b80c234ac92a925b81ba46b46db52559a564a940b887270372067c067805b24aa090411f8db725324a843e99296a4ab4a940dc8d5d033e016c92a82ad225648bc0a88d4d1b9e063c69380812306496c390518381961a4c8878227231636d2895c05b23061ec439082270026001c895518380b61b543809182a57b12348814d2b9a564a946ae81b70caa192410d831d13b145e68bc822ca4ab4a940db819f00b647e46de80dd02a249540334d2b818e34ac16852b78d222e4294bc6ff033e492e02d8151026934ae11f924b254a06e40cf80cf0196016c3498381256e0ab495e92c11bb237b494482651a560754040929706d54b060dc92771c4a49dc0cf80cf018e0b3431182871c5634c4246808101860dac37587d30ecd4afe6da92771b61492e06380dd01aa36c49258d26a57b0ab495281710e4e06e40cf80cf00b64a843e9876706d54aee3118dd2a573067c8df52b7a54a05c439381b9036e067c067805b1b7a378c06e815124ee387495092b18fa61c4c0e452a582e21c9c0db80cf0d224ac417a92a5048208fc7178de324ee38743118e69256b17f48538e5c9a8f030c6a381d0a56305c439381b71aba016c34c86951ae235fc06e82ad25620e74893824107062294959cd5d1ae206dc6bf838303723624956819f0d261d0413392051af209445d952b19aba06e46c492ad036e35fc1568d7101ba05c4393819f019e032c02d8691255e030c37287f50db2437c6918033012a024c2288267089648146c18d790bfa1e7a86fcd5d0372362495681b71afe0ab46b880dd033e016c95780c30dca1fd438686cd031e352401a815700ce08fc86f52af810a02046bc92891a454ab634884892557429c6c152a5836e016c17a91f91b7a03740a880670d9a1b3c3fa87f70dca1be436d92a5016e0a841538e2f1c3a48149448267012634da952c1b71b7a05440cf805b254a4aa66af80f902614a9e24480c2a54b06dc6de80dd0372398c0cf805b031e34dc04080c3091246bc72e51279c5e0bd46bd50df9aba067c6ba8d71224e437a951c19f018e1a6434b829b1b62449c16452a1854e076c04286eb0e3e030c11785c50c32189c8818e9ca53f1a4c901529d81fe06a4042833505ea05dc938929ba2fa1c22399c7b10e6539460ae8e50a5331a4c6ee91131c314a5e3b287690fca1ec438e86ed045e030c2e2848d0c4a440a949d2931b5949de0f09276a52b113c6f35293866a38aa948c44f1c691dee3f2877aa51f078414c528d820247d2945c38d05a14a26044869304fa0982943d19301854a1602882812507078410752818dce030a83dc0c3096241ec372527f81ba36ca93ec0fb01f236546ae8d76a4f7386419a8e2ea4f3023487052778d26023413c8262a45f0534917514983be4522744c0551d1148363288649241949d602d80d5012601a4939d1c70db949c607f812ea4df0cd412a526d8d2606dc1bd5263810a09523a5c7f90e95498634c82c9018e03ac92fd0e90206067292ec2bb0711489e34c875b80aa01440ce4727a44e1db40308d5d0d262f9c5a282d70e4e49823a6c7750d021ddc3f947278e4e290c17b876d00c2489c0b3869317ce0c7c6158b4505ae357434c86970e921d343fd87ed0eb61dc419d8389049a0acc15d8acd0532063c0b4472794860bdc3b68061244e059c3498be7063e30ac5a2925f1aba1954324925d063a086c16b838324c60ba43a787dd0e4e0912935c541195d498e52182f70eda018491381670d262f9c18f8b451aba0b5c34c869703e607e456692630ff61d6c19d824d24d30a54933c29b24cb03ac16852638e924986175811502d1497e16b91b70672090c866525d836e438a0b3cd5d0caa19240b391cf0631496e3d886ed018612248d78dc2a4b31784313475d8ff21d72928c05b01ba068c0e4812f249345f438852338fa61cc28bbd0e9020635748bb8d49245f055c6b852278eda26440308d5d1b95206606382d08edb0bdc52192271b3248bc6c8876d19de09046cd8d95061649646b7476da45e489c6cc876d1a96012403a80f11032368c3148daca45f290c17b876d1a96489c0a48d9905e604f46b791a700ba04d437c87f50d9a48bc67782430482) (q (ReplayFast.packedGroup 6 0x1a6434a87210f621bb4432839d242641343cf4865837a08741b08d6f1aee06fc6bf82ad033e1c843d8871d0fca1d9437086b91af20cd41b446b986c206f46b780831ae20374065869304c24a241338d8d1a45087632a86490256087435c914306b20c740cf82f5055a494c93e80ff00b621928f0c6910916478293ec3611b21494e1b08d91047e090417a86931b6e4afc928c33516ad450e10e91431b7948be2fe8e1ca2c30abc02d80df01861ba43f2871d0452183c6155143843a46cc6e786b906c23644917914306c23644041819f019e36ec1c68db701be4aec6db848d23be45846da522f818e09046dd928b1b6d46ce0df8dbca307100c202806a8fc71fe43f1863ca2871ae410e80cf0d260de41799143055e4aea8a1c05b01fe067c432d1830e421ec438081368da3024c92987208d7308746d943658d221a4c95b835b17b508ae3488c1c843b21941b2821d04561ae417992311bf91ae64328365043a46cc358c15124a108ae1b28865043a04ac0678df9230e188c35c421d837e054406e8361033e033c065805b0d2208ac35891430e221c4c3f287d30d6e1b4437e86eb245e019c120821f043a366471f808301fe030c00c848907464a42917c151033e016c0028130a287054406e819f03911ac611582f3037e054406e8361033e016c9188d9b1ca603fc8a18de10d62489a8a1c3611b36020c0a880dd033e016c93b8e1b22860a9c0618489235e392a115c361033e47e49278d991b360e34115522780b608fc01b806686cb21940a8836106ca48bc9138d9ca45f48bc0cf815106ca0374156912b047e47e44328361019e1a4492787271b32364c93b86231b5a496e8538e56a49f0544913523f8c222e32917c36506c221940a88d95244f03fc9284e5b866a0d9a1b2c8651cb60d946ff4dd7a38e1d0a1b2d2271a5e0d846ca886502a203740cf80cb00b61a4c0e491fb0e260d9419a87d31bea1d141328261251207841338df91bae090c162522786c23654041886502a203740cf80cb00b61a4c0e491fb0e260cd43e98df50dbe485613082671b1947ee07f80832271396e1b0815101ba067c02d82f51b3a03fc92048658702219472d91fa8d631ac436651bb81961a4c0ea81db2429396e1b0869305e60de417a8d9d01fe054406e819f00b6396c91f81ca9cb71a641b081990d260bcc1bc82f51b3a03fc0a8819f00b604c437c87f50d9a46ec73084050aca033c06385751cbe102c26184711cb546ee34c836103321a4c179837905ea367409581c10a96054406e805b00d201b401b82412376449a8fdc3810d262194179837902a20d840cf805b1b2a37fc04180ff06b644e60bb91390e113636019809284570d840cf80c723f208ac1688d988457067c8fc822b02a2037402d808324e21be437f87f50fa61b34375871f103234d46c68033047e019a8fcc15101ba0904150912aa31738ac93b8df28457054406e819f018e016c8c5808324e21be437f87f50fa61b34375871f0456090411f82d11b1b067c067929903b60a9c061822f22aa17143138e4690cb0e041b08699033221948c580830d320d840cc805b02a2067c8c592710df21fd436686ff0fa61c7c115823f04821bf43f2870901fe36340bc81770a5a46ec94c8e3f049a06fc93d51bba51249346f68dd9037e4a746f1422b82a203740cf80cf00b644ac03382a1054e0abc0038037253208ac94485c50c4e38aa8c5c15101ba0d840cf918b22560a841538d992512365a8c5c361048208fc8dd4d8d82a2067c02d8d8d0fa61bfc09a4d8d82a203743698d8d231546ee9278d989b1b1c7c34c836103321a448538037000e379c8dd82411b1946ee0a880dd033e033c02d912b04560ab415785c51cba189c050518b8d320d840cc805b00ce090411f91af1bce36369268e3490cb0d840a880dd0256067c02d86911b2a020c07f92710dfe1bf43e987e50dd61c240bb81792376020c0cf86550c9214b470681bf063a37fc907835d0866030a1b0c19f019e032c3488693036e21946c68361231649fc6ff8db3255e4acc6fa920504ca099c016844f1c0a021c8fc83831bf24a5c94487d31a5e1b7c04951f982a24abc93f81c924a21c4c93e87d31aa61b7c0c780931a5d462e06792792316479c95691f8a3cf1a44042808723cd47e693c81b7033e016c8fc8e1d1b6a037491391fb0185489e93c80cf0562496471551fb9b1a49e46da815123f547e66c681b71aba067c02d92a123f248bc0a88dbd25720aa401980c30dca1fd436c809304ce09b49138db0a3f34a841b08d8d036e067c02d925b000a47e409782a922fd4a8606a92a0a4b70184951925b036e4a8c961819f00b647ec06152c385520a7c71752a3836e067c067805b25464a848fd80c325830aa415592591cd147ee1b08d8d033e016c8fd86e8a573349c0c78d4ca54305c439380cf01ba03846e38d27223e4a846e152a3a4f205c4393819f00b6024406a92b904ce093c13680c30dca1fd438692a3244f077c913820ea57303541b08d8d033e016c04986dd23f71f9437e8134a31749e41b08d8d037206dc0cf80c700b6398c6e78e2501ba054404282a92316030c37286e90fea1f9436c870d0dfa4ae409783810706001407c8e3f1ace0b240c78267012635028c5c1b90d221b6e36d8e9ba14e39ea36dc0cf0916496474e436186c2) (ReplayFast.packedGroup 6 0x1a4429690a71b86360c0a8913ea54b0874067925886d3087436d9279258e0d846a7819f00b606ec96483350552030c37387f70e0e1cb40bb801304aa099c1b0821d24f2353c0cf805b01861bac3e9876704b2031c95283688db7033c3488623257a1b6a880c69122014b263488e63214e14b472e52c7a3d214b471252c59c3a0aac7345161a55a45828aec1510392457493852bfa55a35f295dc56d0a9d4ae613382cca567053409852ad80b6054409852ab818e0b32952c38105914a8e10e927906c24a86393929d9cae36b221ec5fd087947ee1b0821d24f2365c0cf805b037a35e40a8927123f60d6c0e4529785524a9294ac699033149568e3879484b3087412c92551c5e00346958e42a4ab0964067925522aa188c72352918bfa396221ac2a9066a005400b817d086a096a92ac361043a49e46a782591c320aa40cf805b01861bac3e9876706c209646cc821d24f2386419a819f019e032c02d8db724aa38fc0de8d7b24ff05448fd5255a4f2386415483350d221a4c5ed836d0a5a0bcc71a844f14d700b41194259819e188c535821d001a36f412c821d24f2003453583610d321a543498d911b6a0e748edc335176509665358dd300b60d8410e8a6b001a49e487d8dbd0d2209646da85fd23c2461419a8a6b06c2087493c8d4f033e016c06186eb0fa61d9c1b682f323b5484e07f8176a3b749e434c86970d2643d46d8829504d229da12ccd4f0eda09646da5103a3b635e212cc19f066a096439687f70dce478406142598d26096415d89e89cb314ac5ec4a6b843a49e406780cb0d321a4434a86970c4600341ce927d14d60e0c1608e691c3a399c72c802d03be113c14a8e5d0bfa26aa72cc21d1857176411a4a6b843a033c311800d0d2a1a641ce927d24f243ec1b086970d26440c6158dad1c5629ac14a81df043a49e41b092931b5a067c02d82331cb20bcc18583671b1e1d940a880ff1c5b1f947164c2b86c2087493c8d4f033e033c065805b0d2230ac3a0824324fe08cc92a9213005a077c2fe9294a4ff0d8410e92791a9e067c02d8c2b01861bac3e9876705e60daa881c361043a49e46a7819f00b636747348c2b0186440c3a04c2b8c2230aa93ec2bd057e27fa881c2430dd2378c88187e521ea35fc37e82f324b7054493851619cc606f46bf51438dca030a535c383066a29aa881cde31c920c2c87a50fba5860a8c70e421d819e188c10e48658d2212248c2421d90ca06ec10e8d399a720abc1588dfe9a7338541568e68843b43ec43281bb043a0d840cf80cb00b61a4c69c8e151b5a374c7348e9d2206020c06186e50fea1b348a18e2b04ca07846f9922702ba3a5a8a1c3611b5a020c0cf805b2206030c37387f70e0e1a4419a817b0a5a440269cd0fb10ca06ec10e83610d2234e47068e631b4e450c712833522c2460e2458e9aa2c3450c71281db06c2369c041819f00b61a4406186e70fee1cb412d85fd1d35450e1b08da70106067c06780cb00b61a443498265005a07540f0844f1bda39ec11f80370916460a69cd0fb10ca06ec34c86910d2a34e41ce914324b649f48b08db31bfe381493f8df8a5170e0c60e5161a5164584120823f25314a2e34a869903760e7406586910d2607540eb91bb04ca4a646da8e1f24ff0e0c2968c1ca2c312340cf805b0106030c37587d30f5e1ba43f2871d0d2a1a640dd839d044e0bcc93f928b22c2370c2968364a4ff12340cf927f1cb94a2e8b0838325160d928b0c083091a1a4460e9161251714b471a525b8d2a1a6443281bb073a12341b0819f01961a4c6ca8d9d1b2236646cb82410706099445281d522c1450e34a869910ca06ec69c839d091a0d840cf8085228636546ce8d911b32076c120838322c134e624690fb06c21a4469c87271b2a496c1b0819f019e032c02d869304ca4a2493b802d03aa34946c98081006608fc8c1c0c31b1b1e7c37285c50fea1b348c14d39891a43ec0cf805b0106030c8a1927d0dd61f4c3d786e50fea1b640658693251614b470f82612512099c6c68d38a517067c2a9527f8a5a154a93ec0cf01961a44929c6930856113c016826523d1450e24690fb033e016c04180c30dce1fdc3c4870710ca06ec34890a7010612340cf91431cba14b435cc5fd0d71450e3488693066a14945ed504d8d221a4c8268dbca22f17f45ec50fb90ca06ec10e83610d221a4c06e80df01aa03846c88dbd1b9e374c6db8d271b8e4a2488f8db5209b370c19a85fd0a5a2f62432c21d21f51e7e88b82288d7310f430cc01502f1087610e81bd1aee18641208d7b23e60d846b781bf1afe08fc6ba92771af20cd44328083055a35c406e819f00b61ae46c7869104b61cb43fb90a70dce360c24580c28d731a446c785fd2555186610e81bd1aee06fc6bf8d710caa192418e8619241e0d9443283611ade020c15680dd033e016c35c87210f621bb40618433235e360a35cc2ad0d26089c1ad89ea8c3308740de8d7710ca0d846b78083037e35fc1568d7101ba1954324831d033e033c02d86910f3e08a42e286190c4e35ec6c790a71b06122c06186e50dce1fd43fb86d90e5a1ae46bc83350bfa096a30cc86506c235bc0418d7f033e1a6434a82b3073a484c8f98d8f0c324582432c0cb0d2607540ed82651af11e7e02d821d037a06fc6bf83611ade35c406e80830caa192418e819f019e)))) (q (q (ReplayFast.packedGroup 6 0x99c22b80969d1f10f421b8e1d08ae4a2469b4d419cf6389421b928908ae35021b0c05b085a127c2408083035634e406186eb0fa61ebc1b0840d035612042a98e8e9a4f154c70643618c320d8256ec33502f50d8634890a70dd61f4c3d786e70fee1e24216869306c2462c19a83fb17710d860d58481019a10b4041855306c239ec21e8e248c331b9c3fb87070356149621680830c3110b60ba85251a4e10b235ac49301a110b6292842d26264c2c8ff800c885b1a44292817525f2158c2b2817100c21a4c987860d085a4c4c97a90a70a0a469c8c38dcb15ba1ad48f09155258203fc8fc92ad05e61be41bc87f50702438e38681d08d6b1834041805b01861b943fa870d02ea0184349837b21c60e0435a81d11b6d4c4e292817525f205c434c9309260b03cc0688089033110b6987860d085a1a449829311a14e481a987d2f9085a4c363118e68a617149421692f90d2205d42b1856500c239846de8505246a06846bf80ff255a451c37c53059a724c12984c691260f41d42b153058a4a10b4041805b0a0a35fc73080ff0352055489e530382e21a4c0d091a71b7a4c0618a837ea5ff03ac06852fd8d224bee047844ea5f3127429252f79b861ac46c152f5854a0abc6fc442d8a4a05d42168d2781a6037406a8d2701124bce24e80d0a5e30bd42fe8b52a5df36d49448d26a5cf34f49448e20a59f188c88051e9881212c289cc08f0d22113c1d5844b0d2e4b3496780d0885b46bc8f4833503561494041805b085a14146c18e7901fe055489c41778dfa1f943848176885b14948f492e70d2205d42408563066a1a4c2458483085a10cc5e288870c463a2c25e80d0a5db0e0c5d852eb80da4ba68e481d0a5cf47a415481ab0a4a020c02d80c30dd21f9437e852b0a0a360c07f813102aa39e2972c05b25c203fc09881551d2d4b862828d8ea5ab06ac04192d4a4a70324166520f8926128474551e98a4a47a43488499011e494a8f4c1ab0a4a05d48ff920f25c2122c8f48505011a438496091bd05ea370c8fc92db1c694b8690782b103561494041805b01861ba43f286fd25c249e4971c5051af203fc09881551c454b8690782b1010606ac02d80c30dd21f9437e852525be14ac28292d51b054b7e02d85051aee03fc09881551c15449e02d91271c7a35ec0aa8134a5b71a4434a849d0ac603440798580a41f14948ff83590caa19247158e81011a438470a92db0866141418e8d8f241e03fc17a92dd8d62374a96dce2b011a438470a83591a7206ac041850525aa363a8c5c6e90fca1c7437287f50d9a38ac04690e11c2a0d6469c817500b61a4c8c5823f03ae489c1328227029200a417982f5028e363a96cc2f522554b5e15182ad1bf14b5607f82f50e8d149634890a70a4a14ac73d51fb82ea1a4c8fd837aa5a72b746fe52cd811e4b32968c3ab259f03ac23f52cd891e03cc0684e69889a39a2965c033012d4b1606e8dc2a57f032416852a39cee1a54349857f1b8615b45f14d8d80b61a4c04690e104ca381401681d503c20abc6f380c3047e00dc6c65245a38e1cba8fdc38d1ca50d8602d869321c2099470681e1055a0d846f6421d843a030a217c6990d2e1a4c046826104ca03440f0842ea09b09a405c4dc1a512066241ec5c5093e189a36dc49b0c4510be076829c86c3030c11f8037043b1ba48e3806a82eb033c1b0817501aa038410e8d251b46447c31192a284b338946988e210a5a447c70f421d82ea037c06e821d1b6e096435e8dba84b305d406e80d51a4e03846e3911f1b86087493c8db523e6374c2fe86910d2636f412c8335074a2f646e0842f08e22f1212cc17501ba035469380e11b8e447c6e1821d24f236d48f98dd30bfa037c6db80b106c2353c6de904d066a373c0de8d7101fe09646d881df050e20f212cc05b006e0764922825a82eb0874067869102ea429c92c92a282eb05d41b0821d24f2353c0cf80cf00b61a443498259037e06f48a991f3214e1b6c8fd87070fee1b9c0619207254b0cd45ed51fb82f205ec07f83351afd1b6e067821d037e454c1b092791a9e067c02d91e923f6030a12cc21d24f21b6c8f980cf22a6113415582590d7a386a36dd1f3043a096436d817506c249e46a7819f00b6030c95286bd037611341b0821d24f2353c0cf805b01861b9c3fb878902ea1a4496290a7257e005407f843d1b054afe6dd8361043a49e46a7819f00b6030c37487e50dfa4afa962c21d24f2386a952c6e70fee1e243838d4f033e1a440bd8179002a49fc19a8e69214e10f472e527f8dd61f4c3d78db51c4a153c2b58e228ddf1bbc0615213a4260da66c4852d1b0505d610e819f019e1a441b481bf037a454c0ba9161214e49649038335258249fc95252c19b1e122c6c1527f80b649fa8b0d27924b247a28a9d2c124f2387492c929682eb0da40de8361043a49e46a7819f019e016c34880c30dce1fdc383872d214e49648fd817502ee004c07f825b22a6363a0bac36923f61ba43f286fd037e152c0cf8175066a45846de51fb8dd21f9437e86e50fea1c340df821d24f238748fd8db4a54b47846e951e9a3d2122c715515da52e4b121b4c361043a49e46a7819f00b61a4c96386db06d20704952844d0556030c37286e90fea1f9438686fd259636248ae8dcea597087493c92c706c20da40e092a5089a0aac36d8d4f033e) (q (ReplayFast.packedGroup 6 0x1ba43f286fd085a278496f8d2693c310bc21685258d22090451544359afe149421a8009258610bc216808300b6030c37387f70e0e278456e8dfe93c31ba43f2871d092a016c1209188886b10bc050842d0d221a4c70484351cbd149687685248c1b11442624525885e02843498e091c42397c156808d04ca09840d581d504ce3942217c0a1001210b40ba86911c72149472383f9092210bc70c85fd198914964f083590142002471c860d092a4c32050c5250141115619a82f5169910d6120845487f31a4488640a18012482c21a800d014218a41fc46bd84824b4a1fcc009241610d400680a10d7a020c0b8805b1bf238cc06181ad07f2141471f4e3382ea016c34986e70dd21fdc3f287890e3a38cc70c808d04ca0dfc94c81d505e608fc1134e338d22429c71a842d010617f421e843b074a12a47198e43082e310a21ac9e10c52482c74d927922ba020c02d842d13c244e40d580c30dce1fdc3c4872d0e0e1b943fa86cd02e210d274dce9b1aff06ac0d48d7f1c9d3a6e4f08629241634e4041805b01861b943fa86cd13c238541208e9b00d6103474b4e9b8106016c06186e70fee1c1c216800502f13946041805b01861ba43f2871d085a09043a0822705e60d9221ad1011c564a4c21a8e9b095210da4f0c009241610b4041805b1c5e391c4f081ab0562023487080c31bf21ba43f286fd224e394471f51278a0a449a728c1ab0106016c1588e509aff14146bf51398c5239a274dc42d0106016c0be8005002601ac15e825493c31a44349927b17b51af669c92f50141086610c82a71bf1115619a89e0801310b40ba8691001249e422a84810d7a458431191391cd2122c8c38e9aa2734af421681750d221a4c96791169d3744e473b46bd8902121c24192592201115600481750d7a11540049279010605c40ba805b0d321a4c917837b06fe0e0417983151d36188c22692150556030c37487e50dfa4c1492d52159b6a493c6bc4e9b8106016c74d92150556030c37487e50dfa124492dc05b1b8e496c6c2522f88aa002493c842d02ea438c311922f246a4b8a917ce5f1cd203cc966922ea5c71a448c38e20a1c73a6c87192358d221a4c9525215893e12447454e9b892238826ddc4a1092a3a1222ac00902ea115435ec1ab2605115622a800902ea1a4c1bf831505e61af41ac8e9b24f236ec98651538ada236222ace9b001210b4041817500b61a448a980c30dd21f9437e84550c4648d47348e63214e4b6c90a8e5ca46b49e421681750d221a4c88b9235259f0cd444092daa46b016c97151178d221a4c7128e9d214e0cd488b8e7a88ab020c02d8e9b0012454c06186e70fee1e2493c842d0d2248d422a86eb0fa61ebc0049279085a1a443498bdb0a9e0cd42b68db4a46b3a6c31151fb88ae22ea74dc00924f205d43498e9b06b20dfc35e930305e60c5424f844d1b77020c02d8e1b0556030c37487e50dfa35f493881511b75467e92481d09d373a6c24e8e4e9d37002493c849f22ba10b4041805b0d22030c37387f70f123a6c22ace1d1cd2429c22a8e5c9d37002493c849f22ba020c02d80c30dd61f4c3d7842d0d221a4c2a992a5093a3892728c0c30dd61f4c3d78e9a9c9f06ac0d68e629a83128c34a856d0afe1a4465c400982ea1954324869300120dec1bf838d0636393c2408d410c46113495e848b233e4b342828e7a9a83120425193091a81393e004842d1ca247ec311844d0d2605d41bd838d0d22393c85380f31c96034404688df0bfa386a8fdce51001205d42519309247e128c34a857f246a47ea91fc1750d260dec1c68dbaa46b10b434891838ada32e2728c00902ea1a4c1bd838d1ca206846dd4e51893e0024226869302ea0dec1c68dfd02ea0024349837b071a0e04041805b055e030c37287f51b761c3472881c8a2f345e40614e8f854e443a004c0091d1e397c079842d02ea1a448c186231cd2429c917ce5d01a24856348808d245e237a8c1c0091d1e438e2488e5e9d1f10b40ba86910caa19240d58e8f0902460c2b186230aca429c282831d25820d9487191bd05ea48fa871c06125ca3a5c37c92351ba61fd487151838d22429495e91831d393a3e0d5808300b63a3c24e86231a72030c37487e50dfa4b7c747849d0356020c02d8175085a188c69c80c30dca1fd438686910ac6159403086550c924b54282831d1ae2372c1b281d0a31705740e5518781e623940684e8f8356020c02d80091d1e188c69c80c30dd61f4c3d7842d0d221a4c9528175230e3a1471280f31b19461e0d58e9b885a154a747c1ab001210b4041805b0d221a4c066849f1a72030c37287f50db212445ed83351c4248549734e238fee1e22292c481090e120c96740098012128c0ba86910d2a14949164d8d811a034230cc08f0895149624e8009885a020c02d86910012350430c8e63035a429c72e86231a7239a406186e70fee1c1c3c485251d1d3506348848509063a6a30cc0090c4634e404181ab00b6030c37387f70e0e06ac21680830c322b7434890a70dd61f4c3d786e70fee1e240d5842d0106462c6a0854f0ad2388c6c684ab086d0d8602d80c30dca1fd4366806b000e1e7a004c42d0106016c34880cd09020d8473181ad214e127c72e8d391cd2030c37286e70fea1fdc36c87891d1e00248c38e1d08ab17f422a843aa30f1a4c94482611a6e) (ReplayFast.packedGroup 6 0x358470f814d010a10bc061839d23c20e0c0b48954885f016c89d43f9a4160d9493c8e510d221a4c0458175031a040c07b844b0a4a357400487271c8e4a5c02d80610d321a540438d8f07f2030c24584331ada05341ce8dd302d20e0c4a643f980121c9c93c8d8f00b61ba43f286fd07f217f46aa43f98dd21f9437e805b1b750d96905844b1a72186c6ae90fb0896482c69c861b0d221a4c0458175031a040c2928d5d06ca395c1fc4365a41634e4225861b0116357429286910d2605d40c6802901ee040c21786550c920c7400487271a9609341b28435091610cc3134365a40a099c04386910d26022c0ba818d020603dc2928d5d00b6030c37286e90fea1f9436c86cd0dfa390c69e8365255e35dc6a98093029a34bc033828123d90d96043805b01861ba43f2871d0dca1fd436c826700121c9c12087410c1e0d943cf822d0862001c0eb82f5012e35d41408d229a7b016c6bd8d591a7a37e26a5c6910d26022c0ba818d020603dc0158d5d220639d230dc0091b5a39446cc8da11b2a021c245861b035e018c2828d6e8c37090406f80090e4e016c06186e50dd21bac3fa87e50fa61b3438e87af0c3635bc17a860f22f1186e12080df001236940808d4b0c3645d26d2c08d0012016c6d2922700ce364c018803903c200bc1d48d9e9b4b00240ba85051b4e016c0a4814705e6089c2a88da5000e1464035510d870607226ddd2b31ad935569598d549b1f36ec6c74e479c6a38642fe8e46885f1a4c132842ea1f706bc0d28d709d370bd409b4e579c0a360c6b0824105ea05348954e33a58643ec70c444b80121c9c348920b089639a495a842d0897482c0ba86910d2e38cc74d92790d7a395c72884a3011e112c22792d101a13a6e34890a7241634e471981750d7a3a6a73ac05b1b1e35b47158e15035e0bd401a814d03b6390c74b86f90dfe1fd43e986f10e3e046411784ef0b8a39d420184171d41440e3488693011605d40c6810301ee3574004872700b6021c24585fd1bea35546bc814d05ea04bc37f87d30dd6030c06e8db49d370024393817500b636b46ca8da11ca2021c245808d24ee4a2496d8d931a4a018c0eb823f01aa183c3cf46bd8d321a4434986bc9ca300249504e33a41600247198e5100c63a6c93c9297241649e472b8d5d0d221a4c0668175031a00a407b848104660bcc88192cd13c2361471080850e8d440e06480090e4e0b441c090e1220617f497b5103a5ba363a870cd790d6236d272bc0090e4e05d46d18dad259a395a74dc0091c66394403180cd241605d434886931a723a6c6ae818d005203dc0818265214e10bc24889e09d3712446d14e51819a002439381750d221a4c249920f0932368c73b818d0bfa00a41328e209c670334905800902ea1a44349849d00c6394493c92971c6606340148235214e3a6a716c2330dd20bcc7164e9ba4f2002439385d91c523a842fe8e7e9ca3002424e8063241634e407080cd02ea1a443498e331aba063401480f702060994853842f89020024393805b085e021406186e90fca1bf472185fd1c0a360c69e8d609c87016c6c78d6d1a7a3852217c481019a016c030842f1bea35e404382f5018645ec8ec4e3381c2120406680090e4e016c34886931b5a429c72b8da124ee4a2413080871b26349413380c3006e115c8c980969c3706bc6c78d831b7717f46bc4d3d85ea475a621c6910d2e022c044808f1a4a11ec8fd8da094530ab46fa46bd8116063408186bd01a1278606e80e11b8d1bb69598d628d7b03ac0ce442d801205d434886931b3a3874045842c885f00240ba86910d26368470f842da2ca0632031c1af036636246ae8da68013002406e80df1b6e018c00480dd247d018e376842d0012037c06a80e1085e1af434889e11a6e39a488f8e5d0bfa28a4376842f1cd210b400480df01aa038435e8d37223e39742fe869100c6310c693c41b1ccd2b763ef87770eea0e224f0c9e10ddb002406f80dd1b6e002406a80dd25dd1af634886931c72397c95292e6885f43b4217452581be03746db442f8012038406a80d302ea34f404480a1893e0342004c42d0012028435e842f089a003421a852523791af621686910d261af495286ec8e430e0c5d746ed814210bc348931084570d9411546bd8142002421686990d221a5421784350c4e122c1ce91e1214e397435cc3830455189e34c86910d2a39a4715808d21c238541ce8dd304820e0c4f94435a2aa391a217d0a501430024216842f086a028400686bd0d2228aa050c435014205d4349837f085e189c14f86b921da0bcc0418e09062a361407f81a90e8d1ae62178627053e05d421a869306fe0bcc050808300b6090488787210f621bb406181ad1b76188a313c42f014210d487681750d260dfc179837b0702016c710808d21c244941328e0904ce075412082a122b110d62178009085a020c02d86911afe10d493c90fb01861b9c3fb87070f12189c6938add1cd2429c35c8e5c95bb35fc56e4d27886a49e470d843524f238746bf842f001243ec21686990d2a349c1b2839d0455349e93c808305e60c2c8814627814235fc041805b085e002421a927921f6030c37387f70e0e349c7198e5f092a189c2ea8e669c6710b456ec08315b9349e93c8e21092a189c2ea8e2893c310b491a44359afe020c02d84351a72030c37587d30f5e))) (q (ReplayFast.packedGroup 6 0x37d46bc848301ca4b524f0c6950afe1a447108db5258e460c712494d8d2a15fc00486910d2641cc68a8d0f19e6242e2b68bd68e4f0cd49484177801233f419a872680c700243498063011a09940bb8cef110e36aa0bbc69300c60234132800902ee341422ac8871ccd05de041920b0d26018c046826104ce4a2493b81ab0d6a11540bb488781de007c88a4177801205dc68546b581e644ca22ac063011a1a4c132801f01de03441fd807882ef002468e848b19f6017c0bb444b81de112a227c0f30d69112e00f91ca82ef002467d8d0f19ee33a4156803d08ae036c0b3d287012d018e0b380631afe189a031c1771b3a47fc0314177a3fe393a0b3cd4f00121a4434a81670896189c22a81771a0a397473480ef0bfa113c37b856310ea160237bc0091a0a4b2437b8875883a21868c78078889f127422741778caa192418e8693066a05dc7028d8305ea2d5a0bbc3350caa192418e86910d2605dc2958bd91b1e17f417a8e1486d314b41b482f51c1905de19a869310c22d4c6c780ff02ee04da393c0090d2633ec67692f11a39115622586270caa19240b3831d001a002467e8e1d1c3e37d46bc8e2b01de0bd4245845525aa1c9c20e8db501ae34c4431c04700f11c9e348849d260d115634892c71721112e32a864902ce0c74004869721da11543b68d9d1b4233bc6ca8d6f1b4603bc17a849f01a202242258c4288ab43b40b386910d2a1c9c24f922d21da1954324831d0d221a5c22a80ef01a2022423d88631cba4b2472f91fb1a6d218e3488693066a218c440888710fe0da421882f51c09115632a8649063a0024348869319f633b4682907308a91c9e87686550c920c7400486910d2e33f470e8e1f1bea35e407782f5093e0344044887510da112e23d843110d1059e0b3920b0896189a37bce631b7a1a4434a857f1cbe15b465a444b889603bc129c699231e094a376c52d2469189e94e876c8c3717f4840444f8922113c72e8e7b066a4a8a227c6950afe113c73185258a56445a227c6910a5a438c91a8dbd1cd215b42fe8cb48897002434886931a0a342c68e83350bfa2f642829072885b39dc0728dc286cb397c0728dbc8433002467980e51a1d059e70f81671c56122c6fa805f001233f40778d97001a353c34c8db50432030c06b8d31008e094e0cb824f82be01d210cc5051c56122c712852d24fd05d602391e482cf43b4710800919fa03bc6cb8e1f0d221a546da849f23fe03442bf8e250a5a454a006c00d05520a9c6ff400d94523872004c69302ea0d940b3821906f60dfc1c082f3062a002400691a7049e126435e400d80120864006836480130d9410c81750d260dfc182837b0d321a541d0825306ca08640ba869306fe0c54179837b070249e435e8009049e12842264253843249e422742198d22429c0ba86910d260864045818d0052099410c8d5d06ca094c004844c87f31f4c37b400982ce002439391ef0bfa47da129c36502ea1a4c1bd837f07020bcc8ff824f8d221a4c0458175031a03dc6ae8167049e1ac40d88dce849f35c40d38d8884330fe40b380af017a0d94004817500b61a4c6ca8d990482113c046912504ca099c1bd837f03aa446a006c6db0019059e8d7836500121c9c0ba86910d26086493c837b06fe0e04179831502ce2784962842d0116063407b90ed21c217f4226416786ca08640ba869306fe0c54182837b24f21a6434a844b07421a44349844f011605d40c680f706ca473c1bf82f306f60e04004872700c21a6434a86bd22ee059c870819d0556094c127844d1282242c87684a1015215fc49e92011285113e9058e5088970d9410c81750d260dfc182837b0d321a5422583a10d221a4c0458175031a03dc014836506fe0c54179837b070249e402d86bd22ee43840648481010a4504061861b1ae1112e1b2821902ea1a4c1bf83050012366a10cc3650caa192410c842d1aba1494217d26d253e0e3418d442d81ba00246c8421986ca05d434886550c921a4c216837b06fe0e04179842f011635740c6831b005203dc1c6826504324382217c69306ca05d41bd80091b2a0a849088d98885b10b41b280090e4e10bc308844c885f4294216c42d0d221a4c0458175031a03dc0148d5d06ca016c1bd837f04ca0e04179917721c2021406186e50dd21fd43f2870d0dfa07240978d70885b0fe41b28359001236646d08d95085a1204245930c885b09040048da1010e0d940ba805b0d26030c8ef86e91b2e1f9438e91a106fd0fe61b2800902ea1954324869306f60dfc1c6921d06350d96004817500b61a44349844b06ca36747179221011635740c68525005200ac07b8103085e397422784810936123c24c842d04ca45747348e63010a06c41fc80c2885f00241b292211b3a1a44349808b02ea06340818d5f029a03dc014844b0a4a1c9c043842f1bfe49e470e8e330bfa39a431386ed036247fc73146ed80b6186c06146278902496230dc05b1c5910be0048365244210bc0d18dbc885f112c1b28e2f001248846ce86910d26022c0ba818d0206357c0a6852522ea1b343fa86f901ee016c09843658d22429c1b243f980b61ba43f286fd0c521bb46c2436580121c9c905836524f239446ae8e1b24160d9493c8e510d221a4c0458175031a040c07b844b0a4a357400487271c8e4a5c02d80610d321a541fc91011b06) (q (ReplayFast.packedGroup 6 0x305c0e8843102922ffc0ba847a82ef013483440a18142018c72e80831b7a06840bb92071cce39247178dbd01c637fc02f82a101861b9c3fb872d1cd20024682825501e2109c21a80791c3a006c140443585420024682869903b617f412b826904d6378c69b804b24564792140c0f10d321a5c3498427230201e400f8047053a098a12ace691c5e18a472f41779bfe47fc0bb41c5809601e20bbd0ed1b7a06840418e2f01c6017c1508e630912030c37587d30f5e14b495d8e5e8143028403192d70d3219543248695073a05dc0e28e051c6a370c02f838301c6095473d81bd063a360c17a8b64838b05dc34a869900c60e7432a8649038a06f418e852b0455071634a869900c60e740508009089634046fc8db7086a38fc02f81c484c31a443498baf176214b42fe8e9c82ef018c05092d70356020c004869102ee342c7028e351d02370c02f838301c61c1c12a8e7b252a02441308563220a1c4c3e986eb239a030a130c48104c109566e181ab01064af406186e50fea1c340e7856b1cf105de34a806301420024348817704aa112c94a828119e6374c02380e910f6124c8e84281a5ae06ac04186910706038c1408e15237a1ae42b191050e261f4c37580c300ba14146bb46b99c2a124c8e2428181c60e0c0d580830d22017c35c848b01861b943fa870d220e098602f808d0d26124c1308267050218a43a0823d1bd51ae602f80e3070606ac04186910d72158c88287110fca1bf497080ff1d351ae602f808d0d26483c13082670502442411e8df288971a5434c8063073a02843489295129a1ae41c1844b1c2a46f4706852d1132071235cc0470d2a1a641ce86550c92218c6e7444b81d2011c34a8699073a1ae4390848b00be112a35cce9d0a5a1ae24a6c0090d2233cc839928a88971a5434c839d0afe112c8e88dd288970e0c22581c50c523a12225c6911d16112c74e42558d2a1a641ce92d700121a446808df91b6e10d402f81c51c7e095402380e9093a21ee2b187210b01095669a80d725aa14146bd41c5a5ae06ac04186910caa192429682550456307418e8163130a071c0e2817b8a9e030c91d87ae82ef1a5434c8063073a02840bb817b04b24a5404480e925e5096600486931a3a33f467985fd066a4bb20bdc0630d2a1a641ce887b03824a5412c929503824b5c0bd86ed1c1905de34886931c8e49ec72c40a182ee1a4c046826503c20984133806325ae06ac04180a11c0a38d46f38dc300be08f41c180e323e10286031817723e61a5c34c808d0d26098413281e1053a099c96b81ab0106002485280a1094203440748a291a01028696b81ab0106253451480e9014128a60048cfb19e646b48ea805f07061d024a6c0090d221a546808db71c7e03a429680d1092a15fc8c18e3882ef47cc0bb4721883a01e212cc2591c1a14b4390487b8d2a1a64031839d1bea096422a417780c605dc383ce1f066a38d434c8695073a370c1c18693176505de0bb849500c64b5c0d580830d321a4434a8693073a1c1c6fa8df91b660cd41c180e310f62ec45d784330a5a030c70686e50ac61fd42b2870d039d1c1e0bb91ff04b10da637580c284b3017c34a869900c60e7496b81ab01061a4c0e09295008e096419a894d0e4214b46e7838301c62ec421980c30dd61f4c3b38e5b06d21c1c7294721808e1a5434c839d0caa1924390494d808e19543248e3f10c714b4390c2550e4208aa12cc0910d2a1a641ce84a31c3236d412c86b88e430c74383c16323c9070600486910d2633f46808cf320e60cd43904177838237d419a80631bf21a6434886950d260e746d98383175e14b40bb8e0c8c37120c8dc42558d3219543248695062e0e6411541c180c6070496b86990d221a541ce929502ee05ee02f81ab0106115419a81db10c61b9c3fb87070e5a0954133861b242605ea431c0e71c72371c74280e3254d039e24180c301ce03946db461b808e03a4044869701564644292c41908ed115634a857f0d2238646da8e251c420e0c225c52d0ada305a0e0c00919fa0cd43488695129a05de250922c80c71a4c03180cb033e05dc6ce8da11b2a021c02f82ad23e6189c6d6927725120984132848b1b263494133801f007a07040b380d71b2107060048cef08b2115c6cf906d1b4505de03180cb00121a4c0bb8d050382387422a8264838305dc5a992071cd234e40318dff237639740048d05033e031c2fe844b038246cc292841d10c6017c0048d05010634dc06b80c30dce1fdc396807904ae012c1368de28a4b018c0bb8dff1cba2d4c73485fd0c92481c69c91bb00be00246828083033e033c06380cb0ca21a5c1b280c30dce1fdc396825704ce4a5402380ab222a11dc2f283a90832100a225c0c7037a1bda0bbc0630196002432a86490d2605dc6858e0508960c746c182f50a4a387c13288871cfd14963499250889705dc0048d0b00c6032c34981bd0a4a0cd470f82650896392a292ce7b0012342c95184a31c96058c8e941778d32370403186550c92149418e8b531a72031c0bb887502ee031c94a8047222a28a419a861b1d41149603180c7037a14948cd89e180121a6483992351b8233f2292c063037a2d4c06380cb0d321a543498b570a4a0994225839b05a114964f086ed0a492d5e34a857f00121a448398d151a1e460c6794b53a3e6018a514ce211b6a) (ReplayFast.packedGroup 6 0xbd4071838306d6358400b81490df213e473c87f516b61c3427781d11cd615d48368e768187018c6ae86550c920c7434a8699001a0e7411592d702e20bdc12c8087086609541b2836b029211540d78627018e034c35c80c28c4f018c0068d5d0caa192418e86950d320e74115817105ee10cc12a836506d6052422584310c8201e42028627084e1a1c19446279aba096496b808708aa06bc07386e50fea1e4435c81b90c4e03e46ac8d631aca359c2b484b101c6353235ccd5d04b2022c3488693031a03dc31340e7810e039c0618e3901c6371a313c1af0dca1ba43fa87e50e1a1bf409782f51bf236cc8e1910c88ab35746b88d7b034a038c1c1913686d7112c34c921e86cb040c0b2923721d10956115817105ee10cc04392d71aba09640048d01235a33b467981af0706030c37287f50e1a453c193401781f2052c097400d801a018c00b8e5d1c9205c40048d05089603bc03a92791c3a095417b82330bfa00a473491f321d1005e006927900c6357434c86550c921a5434b801707360c6493090f524cd005e00680631aba19243298017046600a422a90e8802f005c077844b00ea095618f82d0802f003493c80630012342c67e82551a3a005c07982d10bfa122c15480091aba33b402e8cf3034a021c18f83651322030c0a580d719d6063c6744219811606e42274017801249e467e85fd09160aa46ae8ced00ba33cc0d280871a1e086406186e70fee1cb43c4836524c2099c12b801703b210e467b8457249a33a21b2c6eb0fa61d9c154800919e60694179826187020daa0b3c69304c902860048d02801b018c0508e5d0012341422580ef0d3201d40069289033a0594724400d8012341422580ef00ea021c6de81712442068c6ae82590caa192418e82f7001a38742fe8e6921da397c1b2848301861ba43f286fd1c9205240d180091a0a059495440a180c6357432a8649063a028422580ef0d3201d40b39289033a48e4168416780c6357432a8649063a059c69c86990d2a09841cd80a10a4b03bc168444b80921492130c0a101de112c0b282610e42149634c907684c30284225816502e20bdc313844b029205946ae8047085a39fc6c781af1c5217f46b686b901f20982216c0ef2229098612c80871b1e098406186e90fca1bf409782f51bea17f470a4167a1da018c6ae86550c920c7405080ef02e20bdc04586990d2e1a4c0b3928904ca11ec00f8075033a48e40b2822b1c9610c46be852516f1059e0318d5d0caa192418e80a101de1a6434a869702ce10b41cd82c90536063c023816b23c9149617a8dfc885b028407782d10142112c0b2814921da357412c83810a4a38148fb8dc3085a360c73b8d611cf20bd407c8575233e04ba292c0a101de43b404586970dda011c03c86f70a4a02aa37bc0ef008e01e4225816521da05c417b8d5d0c3e483421280a90dee1c9c21892b705ea38242298e028e4f1a542c086410ca613e45bc82f51c12354c7058e0309de31742ba8db28e0f080482e46f78d2a1604320865309f236146b88d491b0e36042ba84ef08a63172376c0a108960594313c699033911560dc8508889703bc34c8075223201240ce416782ce018a12cc05d00be35da0b3d1f3245102860b882f71aba022c004869119f6342c6798ced00be0ab404381a505ea028468e848b0bfa33f490292772512099c67b8ce901ae00f40b3843117210286043805f00121a4c8768d0f0432120c06186e90fca1c7441e822f03aa076c1328cfc80c7018c93c80a10c4e187c2ea8daa84ab002468c81c18baa187a050c0090382341405080f11a4e2182050c1c100c6028421a825483831a5434c80a1073a018c93c8693038238d46e18e1f0706476a0e0c6950d3202841ce80630382096407888748503077c10a42618906122c745425980c6028434a8699073a070493c844b231e096432a864904c201e403a850507fa08e4915831884c31a4434a80c7019248b212cc4550dda0cd471f8dcf070609820e0d279001234040e091ff04b1028614080630012028468242818502002468580a100c51ae68908dd28503018c14086b9014303bc93c86990d2a1a5c16882cd0736028414d8047223201e418f83fd04711ae693c80090d221a4c68e872719f90a068ff82808c3b002468c428180c649e400482811a0a397470e8e6301de14b430e8e690bfa1bda30ece631b7a43b46a08e5e8503018c93c82811cf6387c19a92a30012342c34c861d03310a06031844b13c203bc16880ef1c9e49e46a786990d2a1a5c1cd80a10502187414d82cc8c3b03bc023872085031ae430e8dcf01ca120c14046b99d0a1bb471042818d2a15fc94b86930502187474e8e25066a17f40ec88830f1a096a30ec6950afe1a4429686ed230636d2225c063086b127c92c42818d221a4c6ec8ded1b620cd4296890a8143012c855831f21e9018e0508d9500be368404380631b3a4b5c6cc876d0d2636440d2838301c60a0421a86271b5a0234245861d08961d04133860f04c607543cf461d9b5a459c6cc4435894218742e98daa8503018c0508d9d0d2a1a641ce8d9525ae36646c880e31b42021c0d2805f1b4e219406186e50fea1c341c1800919de10d48768627011a0a046d5444b801233bc078823d1b2646046d544359b4e3644071800919de36843b686910d2a1a5c6d1857f0ada))))) (q (q (q (ReplayFast.packedGroup 6 0x35e60da8161028d35de26c85550a6935d606d803f08be025a6b8c0f3059935be05481989adb00dc03545df8bb6177c32e4d678b3219721dac3b51acb0ecc32e4d63871a35526b0c4910805357e26884f69ab3099c108471983ae489c38c82269aab03cc1684d53882e100a6a7c4850f0d35360dd80d09a9716dc2fc4d4987261a9a6a0d273012934f60de81469a73431c1c24d3781de349a69ac38d06ed34be0dd838d060e0dda693c049226134561bd837d06a23452692c0f30989348e155918c9a3b14840be4d1987221a9a68ac2dd2145344e1b880d09a1f06fc2274717837e4222104c1d904ae1c5c1044d0b89a21d62684c1bb1c2134160e580951a07468c3874d018942189267ec6f50db933ee07381788dc309b43704cf785ae0cda679c45f012933be078908499db080c4504ceb85d243543b7838499d315d40e542918922130a147c291051e1a9a621c02d07dd2f66206806c97af15ac0e5924923812ece2778118976342c41074baf8f0e45125abd1c1253605e25a9c3f90d751f8606f826b0fc129f6848821694531c643b449e1893e41ba4a6c1bb121704040a348a1835203fc8e042978076024a149c2970d4a0a4a44cc3a9082e0fc2441c33307020dda43dc5b7042121d60768471015521961d483f090c745f48e04861a48a01aa370c03d03b2095c39986e1012520f61d783ad0cb91fee028829108ea02aa3fcc06722521d9a38bc7170e5d1fde8d180928feb1c7c84d81368fdb05443b347e58cee0c723f0c0330125189e02d862680c70204031479f80be1e7a3eec1a322d91f4e84785088f9f0ec484c47c9810a49ba3e3c0e123d110f6043843c8aa712342a947c5810249d22e3c2b30b8d1f0632f90a0802f068c00b47bd83464ab23ddc1a323f11ed604092ca80d7016c035406780b6019a034c05b00d101b602d806c844f017c11340978102025a12bc08504ad05e6041817882fb020c0be40938102024a21cc087087108be02f822e8453017c114422d80be08b209bc05d026d04ce02e8132826b017409a412f80ba04ba21bc087086d10ee043843a812b020404a40998102026212dc08504b51ece32f908a8f631fb43e247818fda1e023abc7ed0ead1c963f687248f5f1fb43dd47398ff21ce235bc7e50d6d1e963f287a48e2f1f9438b46f58fca1bd23c3c7f522851dde3fa87868eeb1ddc3ba47518eee1d4239fc7770e7d1ca63bb87288f0b1ed43c247a98fba1f3a3d3c7dd0f8d1e0e3ee87828f371f743de463d8ff618f23ccc7fb0f911e3e3fd87c08ed71dac3d9478d8ed61ea23c4c76b0f311dfe3b5877e899f1f4c26747798fa61eba3b6c7d30f4d1c4e3e987128d671fdc35946bf8fee1de231ec7e10c79133e3cd84ce80331afc00c46bb8d76006235bc6b700311ace35980188ed3017c747476781fe01748ad47658cda43623a0c66f21b91a3e32f868e888f023c22340ab811202aa2dec6610b791126047844884cb0234132425f811a097a131c08d04c50d1634983448d0f197c34344f98cc613e229bc6910a6d14e634885388a771a4429d45358d2214d22ddc6610b75170e33085c28b7f19842df45c18cc2170227ec66309f913de33184f689f7198c27d46898cbe1a22346c65f0d191a2e32f868a86971a4c1a543478d260d1a1a1c693068514f6348853c826310ac0984167811a059a39ec00923491cb60b0928c8e4f012c83f471d81e24602385c0091a391c160048d128dff002468746fd8012342a37cc0091a111bde0048d008ddb002467e46eb801233ea374c00919ed1b9e0048cf28dcb002467646d1801233a235cc00919dd190630286a68c4f15d420692ea8c371abc35345238e9e11563ee873c88670a8c0718383058910be356835320b10e7e071910c872f06ac02f82f524e10d96041817d06ca096a1b5c56309b214ea1b2d2330e150bde3d8876884a71c743f28764831b0e7c34f83968263003432a8649026235742174131801a1a4c87f818d026203bc324865504a60c6a12cc76b0f1d095602590aa849f0124127418d814204c60068693071a20641bd40e78fea1c12031c2a101b2443c13586d0801b018c00680a101ce490c87440e79aba040c0b5836a8187020406c826f007a024a006c0630012030c0738d0506ca39840318171244236f46af814b001a38bc72e80091a0a112c0d1805d24f238cc12a40e7801a018c00480e71a1638d46e1836501c60e0c6ae8d831ac203e40048d0b06d6052402e8dc323ee4902073c00d018649e434a8699073a018c12c83652486018c00686950d320e7493c8e3304b20dac0a482f7035e0174225808b0d221a4c0c6819d01ee03a403c843301ce04c2219c48101a1039e37f87d3083a1bac07342f7810e003493c8e330d2a1a641ce80631aba35c46bd838305ee115421a92c085ef49e445084351b1d09666ae80091a0246b46768cf3035e0e0c12c8ceb01f2052c0048d5d19da01749204259801233f468086990d221a5c0c7810319d20a64874826b14fa06e42918d14818700340318d5d02e2002406192211a0a3974717844b06ca39846de8d5f029637fc15080091a0a068c12c82558d32067407480790456107472f422b81c6021c30d8575228e1b92061c0631aba096432a8649063a1a5434c800d073a002432086530186342c7028e3523ee370c6c1844b06ca) (q (ReplayFast.packedGroup 6 0x8fc38c50858cee4212908c3931aa9470e11e91c2a41f054c0d181d0a09b4134376520d82621bf2903c18705ba0d12887d10f2431480e31a82eaa4031fa486a90bea3a7163c2de47f1a3a63b4a3c2c7850fe147ee2fc85f70b1e17028fcc5850b3d47de15692d8a3e3435417851ef840604ba6f5c4d11bd547b617a82ad1c9d47a630480a908fd44fe0d4913ea3cb1d2c3f451e18402482288bd1170d01474610385a699fb025467e81188d130d448e843218ce20c843444ceb85aa33aa8efc2c10711476e11e823f1db9476688282e8a3af3d7c76581511f091fd63fa822e9b471a4c6d151d3847a3b7a719c3571c6547460c38196a39b435417551cb848208fc7d851c5a25204d28e1c2a10f3d46f632b865b03e146ee0878105032d46e61a78344a367075c1578228a35f13dc09451ab808e03a403b51a7a126100a8d2c49f080546862ec87daa337032431251938756111a297c52f0d9546460f48232a31f0d4435351898a5a05f28c3c4db077219728c1c53121514606153822ea2ff06bc09b4d838882360a8bdc1a901fe052c5ab517987d201542e05177838e0e1c3405175a0a615e28b6c3570332067408186ca9c6b0d3471a5167846a009406851658fd21ee42cf51618d260d34353515d8cce19ea8adc4d1213f19dc32e4e098d5a427a3d0c04900f51e7633885f30d0d18de1e1879d09e618dc31d85a5220a0baa3cec79d0f421e6c3a88e08a2b30f0c8aac5870b3d454e33b8508a29f1364706853485df453c3cd85a10c6618e4177867ca29f1d3c3f782ed228f18d433e51458c3e11328a1c7d70c614506352913d8332065c02780aaa243163c8904df98b7a16ec02c8df8a277183c2c685fea2730d5c30480a9053144de1e883e1005d44c67e58fd70bfa3f82896c7af0fb1449e35587b28d131aac34451218bd216ea792c26f1e49446e0fe85a6a233023c0458538a22f1fa486a9218a22b0bac887c7510fe619fa886c6610c0e1a9a884c089011a0a64149860710ed441e2d091058f361d3a881c0890116066a880c1f921ff0b548d550fba16e4822796c26d04d23cb2871c0cb011e0dfc00650dd886217fa7f6c5870b413dee04480230036022c094819a9e67023c04588a389a614ea44fc35521c1226e00d8025041d225e0198066912b0b4414945cd8b9a1972448c299018a0b42446c58f0cb921de00d802504291b2633482fb0cfe1b243f948738e4e0e82436c4c908f51d56047808b09b214ea1bbc03300d249cc3da412b911a008c06581470256022404588a310ee0ddc86e875486ef032c044808b06ee21ae1aa81988eab1d54434c3550735219e044808b0ee31a940cc47558eaa1d5e1ab90e08eab3dec861808f10ce1d5444b850d0a22227c4488d770b0212e444d854311291d5633482db01120234045835b1fda3ccc17d87550eae065486a8771022a0e14175826b1065219e861808f10d61434288887310ce35dc2c084b910da150c4344f7b811a022c7bd8fef066a4062864c66905b60d6c86448778046032c0a388a3111a438434f835706aa0ddc43b48a38112022c0b0819490ef023485588771146212c1ad8fed04a223da870c0890116066286ec69f0331431e044808b032942ae337868aa14b031416650a18cde1aac345509983ce08d2847d129025d422e02980aa9407286c50583c11405421609e84d109ee142424e8d52a1031a6c34a907f83da07bc32e507d8cba07bc851507786ae380a6a9c3a91aa541ce6d292faa0df021c2448786a0db055409a45518ad21542834c0eb04fa02aa80fd01f0812409a82cc49109893a8613c81e104c53a762d38e9ba0b619f2747c5870b493a2e6c680d10116428a742c45708a63c22740cd970c0139fe3168e7b8d8a1fba73ccf0f02aa3bda73bc6a90cde0c9c3454e758066115c04a4e6b80aa04a2734c5fd08712ece0218bb29ccf13bc28f46f3881613bc37980689cc70cf41bc4e5f81f203fc77c46f38de6046272ec10f0d951fde3fb86ce9cb7017489e4e5980b200ba72bc5950cea1972729c29f03b209a412b4e51819208d400f80789c1b125c7064e4f834645fc09a4e4b836e0cfc1bb4e47867e098a721c37b067a345271fc0eb015538e685b87709c6b0dbc16e83429c6702a40ce4e2f874238b668785809c5716142d04e298d561a9a712c3d909f9388635487b29c3b13dc32b85ba9c37134c3ac4e198aae112270ac4b90b0138361d884029c171ebc3e64e0985da0fd631c85a487d70fac01083f49c0b1b143184e0381da02aa6ffc05308da37e61d583ec9beb134c27d4df3810202146cf4ded89a613e26f5c3e309f50c6633b83189bcf0f7427e4de38d5a15e26ecc6570b7a16ec02c83ad07d9374e26884f88e6f1e6439b4dcf87c617026e3c5550a6d1d7e3af90b72431370e33b813d063137061dd84f69b7b19dc09e85089b77061c29b4db78b2600ba6dac7e90cfd36ce33086409b63134c27b4dad824e13ea6d5c5930b2200ba6d3c1871b4b136429b4da3869e1a9a1c3d12d070d368609184f89b3f0afc1394d9d87ba13da6cdc2d70675366604380851b29365e3f587cc9b2b161c3014d93867e480a6c8c08709161e1a6c7c01d041d340e0e48d030125362630c92fb075611fa6c3c0550429361633082149b07157c6c0c4d90a6935fe304847c9afb03bc6bdc04d20f9) (ReplayFast.packedGroup 6 0x1cec13b809103394fae10089aaa7d3081c74e84f105dd4f9e0fc9364a7cb151429f8c92a7c71a4c01782e325254f863559160a51338d41b79288a7bf0f8c27b53dd8a7e330a9edc3ab20f14f663348ba6a7af0f8c6af53d5a0ba1fa431c874a9d3b081c74e91d127a718d48ec530fa61e1a0265accb50a8e14fc6374cb5996a150c63c53d186b21b0a9e7c12309f94f368828e2aa7671a4c9d94c6b8a8e14fc63553cb840e08044d253c9840e4e8a9e3d3c70a8614fc63d53c7996e151c6384ccd8cea165c32e4cbd997a14fc66653c5840e08044d64b29961e150c59453c38a7e2ce29e0c25f21454efe595853f16654eee9dd853f0a8e31ca9decb930a7e2e2a9ddcc7d0a8632e263acc750a8632ca9dcc517275e16824d1c20713454ede33f84fb0fd204548e653b586b20d1a9d9c2dd19e54ec627b83bb1d354ebe82d867aa75b134c27b8ded07564eae02b83eea753045485f53a7877604549d153a583f228b29d1d36f1d1d4c5e31a9316a7430eec08a84faa20f441c17851c381c6470a9cfc1151bd94e76667854719054e6e269939980b2015427d4c919922150c6305397992e150c63353958cbe1a4c16e86710cb94bde97b825ea7270d34068825f06e20d0a5bdcb7b0a7e2df29c8caa10a7e2a8a9c7c1f904e11b0e361867ca71b325c29f8ca09d373a6c8aa538b857633aa533c20714cd266e103820113354e262a0854918d54d2608b9348a5ef164c97b53878a8215246394db585aa1f8c6da538583fa41729c1c5410a8a2ca2634c5410a92151463453818a82151465c537f83f2286a9bec201135d4dee1ba8d8ca6f31e3c3f353778b0a199c82e537585aa19ac31e53738a1a2cd26dbc5c30b7a0f9c6db5371840226829b7d10505e14db632c90ae911b19dc446536b840e4d469a89050a3cb081c16a91e50cfd4a2694492c0a6d3199c33e5367840e4d9616a82e8a5a30d449685363869a0b741b78344a6c34414176535f85660a529aec48f0afd4d6e1dc8598a6b308047155357891e11229aac69305ba395a9a9c3b1092e11229a8c2d523c94d3e2c7934d8ce619729a5c465091e13dc26a84d325f54c76064931ca6934c3c33f5347811e413c27b84f90756047c0175345a5f6123c23f4c47a686311c28e8986a687145c28d895ca6830f946d6533f86a638a2977c35b25dd4cf68fd85c2a677033c98e533981e201e299bc11524314cd60b88d9aa66700ac0108128a66345745a1532f86b20be2996c3db23d14cae25d80d0a653045c1755327a3d20acc25192aea64b197c35486a6a64705fc0cc532187724bea98fc3bb23d107be0f781e10b794c76132802d25f54c6e286851118914c661ed9120a62f479434053158a7e2cba989d18725f540062c392bc9ffb1d241744f8f9ffa3e3c2b69000a6230c941cd474d8e9a0e22987d1f10fd14c3601782e52617137432e53018b0e4c048ac4e399c720e22984d01f1dc94c1e0108214a60b18fc3535303858e0a72714c65f1c5143066cd90c124114c067058602a5f3183c65552f783c2170297ac05908fd4bc63a882eaa403480482850d7a1ae4142977c38720a14bb61f392eb841a1702973c3e708fd4b960f982f09c9f017472752e38ea248626e6c1e704c937266e485690aea3732970c66915bd3a368288ade9b9337242b68e8ca53f142c2868b06a31f1a4c8c751778a3645da5ebc1a717ad189e070862680c7017c031527781ae49da8c5c0dd231515462428550a313022494f4097807a025a8adc1ad231133ce331915a8f93036c679455385521f2221ec48b087906ce0d985528f8b00cc3e2529980b24a6293fc1b924fd490601d9240a5bf06ec98052dd837e0df26bcc1091af1005e02e80168f6b03543da518581061a4404391848a5f06e429752db8d5242aa96ac3252141438e34990e2a5934b2496a80aaa5af186422484d3075613ea96ac01f04bd4b4e0c38538a5a3061c29b865b21454b3e04180851b354b2e34e8578a593032412f802d08914b1e103827491d7211c30388eaa58b061c94a52c38bce1a1a960c2dd062d4af610085a0a57707f471552b78f721c8a95ac029003a0852959c1df046d4abe3188e7b0d014ab68948068a55309a421952a7837e158a8c0c1db23014096812902f0bfa3fc2952c0f30af54a8e629860f18ad28061e283c314014a1e0199286a54344b4316452f822214ba94fc0e921114a7689781349597011c2138acaa537075c1568226a53309e42db929783c2084a94ac4d30a6d4a4e32e883d2523165c017528d86fe0df41a690a2a517174c8d2528983ce097a943c0d50fee019a93fc4990a62158a93dc10923e949e60f48234a2cb199c2c291650cf949de01d8d04a387075c8e15275822a374a938c6c30d01499e0d19266a4df0bcc7254d0381ae340a936c6a90b01499e0718e5aa4c309f4166525b8346496607c91c0a4a306c48e0524f9bda0fb2926cdd307d9491615f8388a48706bc8fb524181ae025291fc03b023148ee37a8708a47300ec06b8cfc8f0b195c27d44118cf61e14208523585ea1eea04bc26f012d48ce3f78680a45f15343b587029a930e546a4522d83ae089a915c25120911b1e3638680a1af435c175522981be090415092218f0e396c366800500cd487e356857ca43b076c3cf5215840e0bc4909d1050b4d465e15391968e33))) (q (ReplayFast.packedGroup 6 0x18ac21584a308f52abe557854115454a869508feca7034e04650540b86a200a4a055489941e150c512547f814a0672a3bc693030e1d546d3855f0ac20daca449476a8df061c1a8844328de44ea652c54519494ca616a932890cf522c1c7947f0d564fcc43393baa6fb081c9be548ba8fe061c3aa8da709b2157c2b0853b29134d4c86d80d0a90f151459349a38402268a8c7c171032d219e32f918f0cde342c2688d5f26821a1c6e983d30be6047c43393e2a6fb4df452d5485840e4e9aa41c15905e151fea3f838f28ee520629f8cbea74f357c9d38dd2a8ff51dca3f90c327e551fea3f94770a7e5202a33c66f0cbe0d442688d5f024e519c83e5481998a2adc4c28587057e071c598820707121dbc3dc85a50a8a0eec6af8c96a8ff51dc29f8c1ca72315149c8547d8b0e1802a3dc20128c951c6a388feca8f3183c5a154778cbe0d440c3866f0eaa369c26c856120fa0b74a24507d8d2641f49e0547586461a2aa39c20723a209d4a38c73f0f7d51be09080a5033551b62a2853f191d51ae0fe88fea8d34d04a33c3d3227551969b291051fd9518e16a9461840e4fee8ec8fec95bb2b7431853ed857e412c9fd8384a25b44b43184b238a8a2c8a65dccbb1566169c3d793eca8bf1634335860f0b93088c2e4532b87b24f3a259c4b3265551761dd8d5e9147061c4515247a48e1422a2dc1970332515e0278128a89716ec02c820ea85f146461e53fb8d8a1dca9c6c51316054bde16092ae93e70afc15e89f2a173126430c50b1857a18b2802c4ab0e5f0af4957438f871e1cbc3558c8d2896401262ec05303351cbe1c793fb06a23174a2b81871b4e4fd485890b928b2196c327853b011e4bdc39750b9830e0d446d390b105ba42e49c6542d83f228aa97bc69d0d0d31761a8942d18ba061c6d392f7285e4fd4a2c865b0a761264224802107562ec485c85c098bb3174a16c38f0bda0d443308605191a21b43419457030e50bca2d8bb10b820f5426c942ca8b702940cc545986fa0d12a2bd00527f64fce2a293f2a8ab0b043165415857e18b297bc351030e50bc1c793fb05ba4e5497b93c109c20c8ca0a52f786a2061c9fd838f0bda0b7433892f70d3a1a2aa29c2c11ffd50fe2a28caea8730f842df5415803e5052802c38f27f640143558c8d1bf11f563c787d4a00b4fec8028df9a87e3282397d42f0e5e37e29b6c60f19a540161c78c8d2872335c85885e70d0a0b2c30f8abf19a6514c3079004a16318141a8936d07b60f9c43690b0a8a70afc15e89f4a873061c9c09438a8a3187c809544f8d3a0e82a26c545289942e61a893f50d2606648a08089019242e468a92c906d551362a38b0aa88f2c742a48b0ea88b511ca22544ba7f6510aa23c545288d51261be90b8a88f151c6325445993e152463d54418932112297bd2f721450e3e1c793fb2882510e2a28c678a8e319aa20d439287f152463e5439a7f632826fccdf91bb214eaa18c7ef0f4e1722397d38d26da0b8c17291368d6f076435b872f24c550ae34e85c2a81f163c2df47e5827a1f92960c36f25814bde97b825f18d3007c01683ec98bb4fec62dcc6918ba151c29f8c5aa71b50bc85785bc911b19844464c2f985e151c61c50b186a250bc30285bb0b7a0f54858940ea5cf50e44b04f8f8a1a144428a895a9d033a0433e4b898a8215145c4438f86a24e34a178605071e0f6c2e08bb1014a01540cd438fa8624e3486d8351285e18149fd838f09b2360c29d84c907222ec42e08dff03310e4630280a525cd0e3e9c0860506a24e34a17943b17621704a1883d5033211c42de85f7191a50eca158391071e19cc302886d27f6503ca0084ff1942288c55682bd1f1d50f6a118b26a877181401080a507ce4d12a11c541166132de65b9422a873143c2898c4a8d8f1b1c6508517187d4e3e15e938ea86f0af4138538d830e4fec9c08187271950d65cc850b16d94e0e9c18b268d8f14342888c4c89e71b1c279543385aa19a417c54318d5e3232a17c6590b264f0265bc5450a8232daa14d429181550b6349913b0cb950ae1a88345068e0b8c12f541582525052a11d423193d4a7e15d8384960f4a7c5838b370a162c9294fd42b253e145c57f542b9606144458e54298a2e2fb260bcb7d0a222da24c4c5450a82305a4b0c98912c2142c4bd53f581964fd2436c089011e0314066886ca84f022ca09463b8c764452820d03d1f3a15b48205425a2760d0aa11c53f1929508604580252781507e334866717492146428940ea83b12ac2568afca83716343078600a833151c58a5417895618aaa0ac351032d2c362a3853f1619504e1a28347011a44eaa08c08b011a0d1aa07c35122765036017940b83064f0289dc2e305ca00ba5b1c59303e12d865b1913b16c15026256904a96e3151c29f8b70a68b4d1423e5407857e0e129f7d3ef155d501608c8a6f03954fee9fd84d3258a061c29d849909ee0f8ca01c3ab08915006330869305c6164c32e53ff9a1613224afc51b0a2e430c4af52c18cee4b029fec1230339434e266863b21a54fee6af83e327754fe60fc82e8a6db16ec9b685c2a5cb045497253f78b1e4eca9fac1bf21714fce29f8c96a633181498c4c8d8cc218148c74c5d991a150c62e4deb822a37aa9dac24d2769434e86984fa96e72e242a18b72a7e3424410753ef8a862a629f6c2bf06a2) (q (ReplayFast.packedGroup 6 0x4c4c23d498fa8160d44a1083710d264c94354898f25aa15f42c0855b097a11cc0ce8129003e4e4a4c7cc1b131e0dc4108869306a20b2c3549325164612e4239846f033a04545c686378a82294454789a30c6d2e362a08b8d078631125c6cf3b1f812c8e2c08370956b233c60c498f86e21aa41a89421131e0d140bf8a278b0616024c7c3710d520d642c084a3155a4fb460a49838a82330a4afce030b0124361a8817f27e9236e9358cc4919f2acc65d82071659219e33686a921b1215e3548e1490a30d44a108371030e132c06884410aae4b4a420c8410a82150c6324841992a15246384815878630d22c1c4bd096a03421c7c65b28d10dc62c1838f199e160c1c7881506e2196c2a388410a36214486184f726860f644b448518a8e151432d946d119e317c4ba818728de14ea420c53f06e20b74169865b102a160c1c7885110ae31ac9df93bd11b64d04334884090af0b74169865b06a2061c6d3853b0abe260c08a8b3f21ae2e82428c5450b060e3c6544841908244ea1b8c8570b06219c1c7885106e214fc6358ab1277e13448618d0b268225fc1088a270bf201ec62081f900ca3b3242bc583071e215ca48948090af160c1c7853f10a23e0c65f48518b060e3c60d946c90830f4c9db48158b060e3c4338ce08b07205466b88150b060b9417182d30cb6257c4c7885709f213dc08a8123024e0eec4288e8f10822454017851d079e2a42428c95f0b06196c42b84f9024e048c27b898f102a0b8c49488510a3a0f3c581485790ae24344c7c867102a33624bcc3d309ed257e4bc895f21b620542c182dd05a6263c1038ab516fa13ac2768e8e956b161c334905c931f205455f49799b82436a4afc85721b6243640a858305ba2afc10393511735215e59c88158b060b94171865b10ce24344bc885709f213dc0918127131e257c28d83cf102a44ea4c7c8f7131e00bc28c83cf18a9215e4bc890d0b060b7442b8ab5164614fc5c6936b15652c8e16e82d30cb60d440c38dbb0a7612644c1811527b2445255ac90d10ce4f74486886711ee25e42c182e505c6196c1a881871b7614ec2af8983024e00bc2a38443190d215e4868ab50b06243442b897905ca0b8c32d8351030e36ec29d855f1306049c017844328312ad629f8b2c92f324342c1865b21b62ad428d850d12f2234c9f28547030e14eca378c62956b160c16e90db121a4f6455a8545170647945544ab5964624362c182dd05ca0b8c169865b156a319c98a931721863a2c28b851b09f213dc08a812707763a3c4018b8f12193a3e10393611d1d3a2e29f8e8aa62f319c9f95315956a37062c182dd14b62b7c3348981138d319e2c182e30cb60d440c38da70a76157c6338983024e4d1a633c1870b06196c29d8755156a521c6e0851b0a1a25f4a378c669b830b746e092d78a8a2ab26e0c2070a8a4d445c34b8f879e00ba55ad2d71b82160c16e8867156a081c29f9465171d4b5e43393151b83436c2c182e505c60b4c32d886706a24b140c3853b0abe260c08a8127168e3ccc6e0802f0886151c54e4dc1840e0bb43a7879b1b823a3a55ac53f1569260e27d819b08da4b5a2c1c58319ae160c4c18abea467147474d93a12229260e91985871306081c82e9291a7a61682919c58310ce33628ecc6730cba16562ca92909f07198c1a884d3030e41f433b8af293072ce42c1c53f0b0526062c393848b07260c2c18371291a430c2688f8323b2146c6e984f71226260408a83bb279147662c18371198a3e0c2c183711306161c4d19065a4661682745cab7172219a47454f83a91a160c86183711306294459689270a3626f40fe8cb29d17081ca3345a58a8a285a2c1c351291a13442d286770cc641f40c389831d161a4c679858321862adc4c282070a364eec6858c45262e4ee2745c35109a219dc331907d030e2cc260dc351030e13646d393c10a7615842af802d0892132c7454af386a2061c7c18da68b4b52345798c1b156e306c2688cc51722161c10382d505d21d3c3cd8dc10b492c368ec8e8e95e752344c190c3183629445798ad7124e419458687ef1a161b14a048b0098370d449c54b2f857e412c2b98388930714fc86d866310ce1a4c4c184d106e22cbc55a8cc3040e51945c78e350cee41fc12f49839306374c86d49839306436c331886706a2134433b907d030e331a4c1d0db10ce0d444c18c1b27174b140c38f838ac2516260dc9a3165d260e43390db02460cc41c7821106a2260c1a28359159e30b45d48b47271629124c1c1871f06306c0e3898294fb016453e548d8a8a52321b8c35128420dc2a46d48d27e5524e0fe8a22a91b32bc2c38aad291a436c0c39363170e19a49c28a22a91b4fcc2a28351030e428c1268c15155a32bc59382072915436e4338cd90a8a52321b8c18727820d440c3802d068a0dc46d384d90abe14ec06890db089152460c383510cb60b746dd87550ac25122a47c7390edd52364338cb0a91751c482352338f3648ca659ccb30d0136d63348db4a8ef13ac27693a2a8cf19ec659d05b1fd92ca62a08cb290cf2ca4433838f199d4fbe15e806504952ca64338cd728ce51dc4338c5b27de5214594546786a219bca3b858710ce197c1c79381218613446af8d0b21c24d0427c83bb07a6047ca33818f27c605fc9b69247028e1e7434e91550f6e1ee43cc87d70bfe) (ReplayFast.packedGroup 6 0x321dbc3b7088d2db660b851716d945b67728fff04823f6a883c49d08052ea65f4835b1751424e27081852126436ea20853aa12714d429b8449030a424a86cc1810a6d3fbe16d8aec96db2d9c5b4850d16d93f2633a8e190cb9276e4ed89b497cf0d6c5f34f83806a01a279dc0f90346396a76dc1c724b93b264ec89eb06b627fa60ccc191d92472c7d14e9d83f209125dbc517176d3a3e0fc92089d1b4fcc9c04e77818e0dea70dc67726152a36548850d1519386616f8e1890eb014c43a4a9395262af42858aaa9b8f430c1984c199b8e306270cc2e1005d130e24984c2987338644ac851b1871386628a850d12b5327e02f922892c34b9c4b0942f193d371e121823d1d9d36267739003198709047ef4cbb8cee1374170865c992b413c017811f09f131563638c5498cf36f426d8402982702a423d4bf79dca4a1c79a4b85a86a2e125f8cbf117ee304c2858c2097e350a4288850d17e1315662c8cb10a163362620c35b128d30667e691cb1db52cb6173883c962b015c0944a67830214ea4edd20913b5041608281070cb9294604e81989347034404e916c9307138429b48cf830a13846e3485186b633aa420c9850a263112401d387272d0e3e1c783710d5a15f44868581113e160a1c7c38f1006198c1a2835105ba50841b886931346374a401c38f068a200c5338217071e200c4208caf068a214465d4841871e0d1433b8803195e21044c182bf05ba502c10b83710d521a2c1918211059613ac2a088cf165a04a410380571f6521062a08c1890070e3c10b880310822ab41a28c9490830d14420942310a313ac74e48498a823072420c587164e081c82e863527f5200e1c783451092200c10b838f068a0b741b88a510d52150427591550f721f5c60e8833a096128c2c048038b0e0dc41a8869319624c94354858108e606745938115096b081c883434585ba0dc41a881871006132c8518345096a4dea401c1871006214221fc47b1b1210fc846438f842e0dc41c788330c6e210454a851d21862472420c217071e20cc1b886371082315c28e90c313212ad626893b090830dc431b948516121474861892c906720cc420884894cf330c5544849992a2ab2419c38f042e20cc42488da931f12e42bd48499092263c2888b0928c62dba419c37106a21a4c0c38199106611cc2348fc125a619142bb484986e212e4419898f0a822e44a318b30906f249428e8afe906b13ac74d438f871e0b9667382e5168d119e23386a690670d440c3880328b2196c6208fc090070dc41a893f50af50e3e1c7880306e10e3e1c7837110662aa460d8cc290670dc460d8c95149e298416a8c54871f0dc41c78803a18639da31bce1b1f910e3e1b8821718360e3c59183711836508c1039476871f263c65742e38ce6179210bc37106a21a4c31b8663042e1ab435382e30c150bbe90982e885c718dc171821685cb2b3ca318ba885c71a4c1b8866306a21ab474786a6842f18dc79d867914ce196c17182dd09f213dc09181270656085c4198fbd040e0e3c54d86371e76299c32d84f709f2048c419867905ba0cac1718127042e3ef4103838f05ca0f3c84984491f820bba1c7c2dd05a6196c1ec838f106a200c41b88490cd248ca54dc3a907dd20ce31b8f3b14ce196c27b867905ba13e4091832b05c6049c10b8fbd10660e3c1dd866306a21a4c30586a718ce1a043f487b922aa2c52419c08d011220cc7f7826d1e69299e79d86371d1a299c70c8f8309fa1a041dd87e90f7245548e88ab50a862a6a7c1ce1905df045486c82ef040e2ace54d85431565299e79d86371d1a299c27e83bb0d021fa43dc91550b4e47449f54a678c6e0dc47c18a6706a2508433186931347134433b907d02fe063c4d14a678c6e3cec746868121b21fa486a927514cd4366340905b8fd21ee4a2e91549d1b3cec31b905b1d192c5659685431629416e5a28dd30b0e502c1a894210cc61a4c09384d10cee13dc1dd92930b3e416c9984e8d968a18dc7468e191f893a3679d86790c6e0dc47c18fc91d1a1fa43dc9155077613f4091832b21af17e48164fc987b212e43ac84d50b021a7423b908d0af53f1658c85431661299e17582f105aa299a745c24d1d153f060c3853a9347160c4d14e1986e20d442698187278200b470c4f8386e20d440c392c52146132c48685571b193cee79d863719ce374c268811509ee2d1c1dd93c527453cee1b883510d264c9430586a90c6e3a3e6af846f0b0138669628e190a753a2e215860286fb031c1be4dc186620c6a643cfad1f8a17f47e445ff8b0e17fa638c01f02520672637c5410a9231ba5c7c543141518de4208637190e2e3c6384cc38a822aca65dc54116592e3e5c78c958a822ada5c7c587171e508a643ccaf155a161c5c78b2698e3150459693e915652e3e10390649083306c1b84815878a205231bc8410c6e2e3a633c3710d5a0b7432d8351030e36ec29d85591883023ca244b8f86e2306c5c7463786e20d4434993250c160dc460d88db06e21aa460d83510d264c9416988570b0211cc0ce8115287a3104a30863698ab2c9c620d3fb040e4dc2591c5411989263e5939463170d21061b8898f1646210460dc5551b4d2c8e1b883510d26182c992498f931e2c8a5c7ccb10a82331a5c6c6ad0b012c8e6588a518a82306c66349a38af616042ad869d0d36)))) (q (q (ReplayFast.packedGroup 6 0x78435186a1083e10b48af829899e31a6c2b2858119e253846e8871d1b5d5386078897b029253840e2915f00f2377c694803102c6035ca028d7299e31a6c2c0856512f6198432f804119e253848af85f9029239546a1816301ae50146c554e192f6052420284270a3e39543d181630406496c6c54cf18cc2197c6e884270bf125ee678897aa9bf19843318c991432080458e4db9830e4d8a678c15b02b2045432f8cf1066236e2678cc3302ea33c24bdd4df0cbe198c276897aa9bf198ca6f84ed1249537e33194df09da4edc48154df8cc2198c4bac4ed12e9537623480ed29b7123c26254d99cde0164a674e45855e0a8472254d783ae3a0e15082289b93468c9204dc59b9237142b585751d05535620a841b1cdd534e07093e4a9a315742be43878cd20e1aa67c6610cc621928bac55b22e9533625f8580a99719d418e54c985ae094419d54c785c653161fe85f88b9319ac2e44e818b1a183c74054c3a47a3a72a60c78f0e914d7e1ad9049070a09349af5471a8e24dc2a5fc66320c5522e128948aa97b081c55554bb84ba0d22621c01f18854ede1008aaaa25b181c2de4fd1895218c27d3d3b7005d3b3689685a6876f13641db47f19f4e1fc47664fa79f4e090411f8fb89f4f3e9c1218fd096831a6434b829525cd2bae52b8aeb04a22d020e7c56d039d52e60ef8d869baf3d8c1218dd6a96f1a44353540581f2068ca024c09808e3022a5ac0511c0552ce60b83ab001936f62688dbca2b3456428893aea963374c02b84f6a95f19a433e54ad8c0a170aa55c469009e380a083c103020e14da116c2ad045952a606a806aa94f069407286ee85f319ac11182f8a19b41241ad90cca9333efc801823d1fbd271651d89c5040e26b259ec1f903fa2cf273dce7b0c61291e5238adb03f22992523c20103fa291a476c8ed1096081c42c4f63806e52627afc03700d11d160e787130e893ace759815d02a23d8a759d4a71d653abe757815d1ebd529e0a98edc9d5f3b2c0a98eaea94b09049ee54a3a122361aa50c0ff02f1527e24c85312325527624c9192a937079c2ea82349baf375c16254998486019aa4bc6d30eda147aa4ac03300d1524606380cf0989500e247940286730b6c19c4b2d805a00ac596519f8346467c097548da1de16023bfc77f0dc552160258215041e181c2dd4ce981ca33a2a40c1e7046551de0809237028d51d602481288e4303cc390446188c209daa34d2bf0c4951961d59440a8c7017402f82fca7ab0d3429b853b09320eac6899412a52304f40b64aab955618cc9484aaba7aa19f21dcc6570a6e14ec1dc9440922b196c32785089223518c48a850d1221246e5558abd0a1e246aa31c51b0a2a2a8aa2cc54d02f245443d6544ba09e13daa24c3730319510e18f818ca86b01647a2542f8d521a1aa14c3a5008a1aea10ec05b0439206e04680890526206aa13c5d91aa5508e07d81a102f150862b581a723151bce01a86f2a83313bc1e44f5f82a23d7aa05c0df00d50d761ae8384a2430f743039120a8131b4c0344367855a0d9a73dce7b0cf90be616d835b05f14fd630387850b814fce1ee8db0a7db178411a53118d564c4292dc14b24b535fe0548d7ea5db18249764dcf8c0a373a8c4c1bf2311025e06c8096a7d71aa42be429781ae0a5a9cbc607272d472e34991caa7d319c4354947490c7053c43151ed80be47b28b7c05d22dd33f601d8cfca58719b496153e5881200e403453dd8e3e1b4c0338007045144fe041913e9c7338e490c53d9858e03429e9d0b316294f460248076a637015c1f64387870e19f261dd31b1876145c64e53c984ca0a6a981c09d26054efe026807aa77b0224047847ca773022c047853aa1cb050c87253b79c32386a9a0c13d1b7a196c18c4d1586a2022c04680cb1a2a509a604c0e901552ff62c883d70b7522ce9a08bfd0a923022407c5c30b7a16441f6480b901e145c28d880a901f203c28e88b2a76345443674c3386aa0672617c1bf06f52e1661785450a9230ca5b6cb6d17094e8e26984d70d954e8683c800ca72f164c10585bc83df07bc1325393833a06640818e6a8237061408d819aa7170b8436553858eaa30b6849802e97532ea46164bf79afa3b947de8bf7047e3f6a6b2c6771ac91f969e887e4a703048c2be81950a5e13e29bdc54713714dc61288270a6d715542be53438aaa36929a0c5410a862fea368c9b70a2e26fa05cc6f701721b42998c1231bd94c5e2a489b8a62b09a41c2531387ae135427d530b89a24d027f4c67326153ea6045808d21453c967f48f251f5137e6a218df8a4d71b2c0cc4f45811e3d127d6c54514453ca6348926a9e3f3c7c134826f1e513c7e78f826b1f594b9e37b800d209a1ba2969c9dd0a92277a53fca7b0a8a29fa962c3170fca0cc2943c35b15bd49ae70c909e930706144c1509f89b2427a92fc6a724be0662919c36b0a71449615d824a8173449405c826b0dd91f2601f87c8a45319640f1944aa42706d40848146a3cb06dc3654d8f8052363a7a4c199033a022c8e58103239e015c0068f45875600ba5dbcbb7177614445e54bb78a1a2eda75bd0790b220eac2e04eab9d6e3d2475581511e893d6e8e0800f0f0d250e4a1850d127d3ade7618eb702ae3d6a761c14b029a3b0a826d1232099095e2fe8256a39700b401486910d9644d40678c17a5fa) (q (ReplayFast.packedGroup 6 0x54f4aa3556182a63c3aaa3d53f046934ae751953d0fb608e477e95471dee3c141828d2b1df5557e2ea8234aabb3c3c77d81531dee06d40ca555b9e1e057477d555985e6555ea9e82389a573c4c69582f30bb208e2695cf131d4603747838d211a3e34ac78a82b10bb208d484c8f012a1e0214788848d1c9d1fb63f68ef8aaab52040428f00aaa709e416647dd85563c5414f8f030baa1f72aa8c2a305623c0c78a8e1181e63842aa7c4832a2b0e9421c54d9a516127c01380d0a41f06bc02e82f50fea46343a391dd002608ba3fac00f00221fd23eec0ef1d463bec0798f0d01a61f7477f920f29b208d2a89d1292495483e06980ef1d4603cc7868efb0fba3bfc11a80d301de3a8c0798f0d1df600b40a881a300b6032420184051e1e3d7c2ba86cd0da6471c10187132a9204d49078f0705e60e041be54d99a42347c242950f1e211f76042815103460a9c11f87190fba47dc17984851e0a3c1c788838d25b94c760a481511baf051c77b4883853e09a46eb888324c546ce0d38efa8bab1754789506b9e1a34d620d8f12861f0cfc29781bf093a36340698d211a3e41ac78180ef1d423a8c77e8151061e3bfc38c82f31a6a3c12187d481213219d418785dd0cb941ae19f849d037e36348358f0b0a624c72835cf0f00ba054c115471f81e21074248871f2366171483595131e251c7e38f909b026a470417a8e5f1e0e022ca6c51b3a366071477e524d809a493283dc01304513d6e7ad84271e253d6e0788079076f012c77e823d1e06545477b8f0501de01f477d81a302923c4c0eb805f009a3c24010928b1e2a0abc1db8f0d1ac6358478385c505ea4a7411743b79dee068c03e81491e1e039483d84070aea121c78584971c1a19cc89f8ef91eb612c42289183076e14227adc7950f2245f47ad507b8906021c072841f1af601f403c8f091d0a00849458f151ca23bfc02f82af1e0a058c7878ef70aea101c0d1907a9ca3107c2ec8e510805553607780d0aa9706941518786aa930214154918caa8f08fc782830b1dfd551641e8e58a1bf437c0e8549b853e0a841528f011dfe526c78a5543890e3c52a9fd53f003e550403c553f819254fcaa0c41f1e2554fe01684032a7b1764789553b8c523c32a9cc42700f954de070806aaa6b0c2c7825533a1ea3bf2a98c3051e0954be1d28f092a5b1064a7a521d810a4872a95c2f32a533c047258ef8aa4f08f41208f131dfa3a8c314871d1e19500e2329402aa47068ca9155259df603d40d287171e0d548e2828ef6a5b33bdc73c92d8aa430d440ce551f84863bf2a8ec3831e0d5466a8c8efaaa3718a478a5519834e545e2828f10aa2b03bc3a2c74500f9544e0108cee8e8b058c78245d188660e0c0d287448b9b17442e64f8f882e4a2a61cc357013a06724b0c96118723e3c28e851712e554465d08c2906b62f92a87c4ff0a0607a2620c93b18822552a86cacf157e14345564f4382aa056c0ae8f42a37f03748df491b9222246a18cce190631542e0a291529eab542c7aa84591e19542e22f84531e150a06330828086ef03541bb55098f26388c21c4d5b8cbe0cc46ad550789863a42a82c46926a5540e32f83291ca9533e02994ceaa033efc7ef823f1dcd53fe56c8a63040e2e4aa7ec56324660342a7dcb8717aa0d6c60a54f9936a266c4fb54f781de53d60268078a9e703bc03e534d89a24d32866c4150b7542ee15f90cc91b3181446c48c3a0a242ec824487f90fe094446148d987c64ef245ec7551177236445e853f117523662a1854711b153c61ee8d5ea4671a4406680cb011e022c91954ef8d3e4382a76c089011a1a7434f829a91ab15242a188d4a0c7182483154eb8cc2181c70454e98c0a21b41ed93bc9103220412888de91c30b747d44349811a022c16e834891ab238446a54e7811a022c1a7834691c33ccc4704db78c0a36daa72c02d00560b9aa71c6050b751e161f187851b9d4bc68aa8e9b0f7e18d497854e19b1a0a6a9d7d3af22a9537e1a7827d214653660db80d0a92f048c7195413869e504c12e9424a82700bc0c59412a79711042ab8534a5d7181c1f492eaa74b164c1058dcea6970f8c8f4934b1afd48fe1e29154a1ff09541d047b5a4e61ed23a5c40929b10fd61fa874a9d33038406f8e3683bb075c0ee82e89c9b19a487f4dc5937e2ccc0fe8a529b7f4f2c9d28ab8898713b42614daf8c720ba2694c0692392074a67ec6610cbe17c2261ccfd0cc6130c65086610cbe3714694897b1ba134a66e286610cbe15ac74c897b883617e2261c97b022a130c282816899fb25ec08a84c302d21a6c282857c99e3525c03444c392f6052426184ef19e233f472a8e6f02c643bc6c58e8724b6068c8be871119d133f620f8d7299e319843318dd11b7e013444c44c38cc2197c2618dd1083e17e2261ccf11a52537c4bd85750986058c72a8e4d084e35ca261d4df0aea25ec0a4863f0c8a14246d7915f1ae6350c7438d8b01ae03c426180f908a233f26d7c41f29c935ce330865f0bf134a64bd81491b5e53846f78ddf02c635cc07c925b0df61c0c41f878d29c6457c91f8d28a9c71014213851f0aea37a2a70c97b0292538c20294e11caa058c6c5925b0e061e3428f857529cb107474354e18cc25382a71c661009608540f082110d461a848af8727053136be3308dd11b5e5386108804b042a) (ReplayFast.packedGroup 6 0x3c041a581db066a05f42a982670e6248741098efd03fa2f92398c10b021212340898f1082fb020c31180f70e6246648b8928102fa122c29090a71e1546e613291b904bd489ea9a92268bc717742f1865ca44f00a411946238c4600a41198623244e3c541589568a44f188c014955e8c473bfc1578f150c463bfc157849f1e2948467068ea30ad212141d98f13082e3c249f291b30d9a1b5c3d587890a9a1f1c29084512151483e02d8569090a0ecc3c387910f8e30c422890a90a4205ea7aacd211a3e543c7888f0f0ad23c540f38f010556021424383b3005a007c9078403284e101420f8f091d46016c7aa90a709b207a42838ef71cf206c488593e49eab121c2518f0b1eaa30c42fe83a52a11483e78a80c907f6483c03c8ea2a41f103495151ed890e122c78692cd1e1517560d791c700ba0eccaa48f010d9a003c3c382ad1dfe175484c519f835e05448979513227f0ecc09fc13f00d144be0d7805d0766000c0028037025e3bf48be87db0bc23c547adc4870562463272fc241281534063b584050aea0ecc6808f11090a069c5ebc4b108a22f5c8544d019e26546c20285750766128c24f82b3083e174c6a98ea301ea3c240ae93e50da61b5c38987891862023ca9287172a3a0742618c3b309463c2c7aa8483096110b624f80b72a9a006c2168f1284573bec05b822b1e0603bca6c8f128457054c02f81a7054208aa5ebc5210a99229e77d87ed81ba057403442578556095a38fcd011e29098613080211e2633bc23cc021085a3c0ca4d8efb01c60ec4785808707523c2478684791eaa120c7878575080e12c445387912a461e1a130d10704c20c3ea9e8efe84c312742828ef709fe441c2e28efb016e348468f871f1e1a09841d98f130b9e174c84b8f15055e44fc907830f1df23c1c1db808b067a3f241bf430fa20e17142828ef703461fb478383b3243a44fc780830f1df1098638f8f0d090e09823f6c2f5253a08b238fc505033e098678a928b1e25067e77d8ef703463d6c38f40b7833e3a8c05b840504c23c340638f0f29ea101c784419f816e0984786813f881a3c3a09dd3e51e1102de787813f1dfe098478680b7090a3c440df8f07037a3bdc17a8efb0372397c1d9857502a630c48cf40b784c23c341d98efb016e3c1c0dd81b7037e3bdc72f8f112ac22f5c78740b784c23c341d9813b016e3bec09f8eff00be067c15683690e261fb477b81bd1e2215b4618955d03a130c6063838107060b4478147ed827e3bfc1308f0d07660ab490740b784c23c341d9813f1dfe020c05b8ef9036a06dc77b920f1e0d1d163c484b08767039477d413b8b8a1d1475195411df60984786813f1dfe033c06384031c1a00841d483b31e1611e403b80871d0a052409d8ef723da3c1c0db81bf1df214f4788852d18611d163a2813f1dfe0ab411282211e0e559cab587ec8e8b171406787450f1b3c246a98f128e8b556c1308f0d027e3bfc02f819f00724f94a9f86cd0446080c3c38083001e3be409781b51ded0bde38187890f1a12c42a4851e84c33c4c1308ea31df604fc77f8d211a3e10bc78182a101c60bda217c427019e031c1668d55099210bca4842f784c23a8c21380c705ee0e5e0a4807c85ef09847518427027e3bfc1cb8f112ada1d14041800f1df206d40db8ef71e0e0bdc17a912e872f0e5c0de8ef6872f06e477c81bf1e0e04fc77f82f5072e44be8978f07027e3bfc1308ea30e3a3bf40eb8427018e4a6c117823d0b8a3c1403e8f032422355498885f68e8b09847518427027e3bfc02f819f06d2426c3a292271ded1d160638744aadf058c03e52279df604fc77f82f71cbe06dc8f68f0685ef067c8e0426184c23c1c0dd81b71df63bdc72f82f720e7426c3de42f79e26098478381bf1e22559c0dd8ef7036e397c77d80dd05ee55b477c8083027e3bfc02f819f0da6489c77e907306d155b624684891e2a55c47855073827e3bfc15382a12ad90bde20284211e1200e4956925084c33c4c09f8eff033e0ab41308ef7036a06f477c8f111df6020c06e955b05ee3c0cab795730e1a41caab9c13f1dfe017c0cf906f0f0e3c2c2468f15083655c61d8928aaadf0e046aa42f7aab6098477b8efb01ba06f4788813f1dfe067c120838305ee41ce0e8856b1e1d0bde1308ef71df603740da8ef9010606f4788813f1dfe0ab402f819f0e1a41cc3c34261aab604fc77f82f5033e04d409f8eff05ea0ab40cf870105ee4474ab782411e0609846aa556f827e3bfc17a819f23ee4a6c3b480df1dfa55b67808f0304f235c2ab5d12900d9559e0dd8e78aa7f556c09f8eff00be067c8b580831df206d40db953eaab341fc132554788ca1312a9fd2d91e0d347613292fb06663472839c0b3018204fc77f819f019e152c2448f0b07624b640da9072a573038c77d4d2b81be3d8a3f6c1bb036e3bec3f68ef6827f551c09f8ea32a6a54fa09fd55b027e551c77d80dd036a3be40dd8f071a56031c03386cd0daa1cac3609559046652040ea81df1e023bf4954855325723c0aaacd5352a8d04feaa380cb1a42347c01b80391dfa3c240ef8235046619d4189813f2a89551eaa395592acd55a6a988f06aacf3bdc695819f1d46556c77d80dd1e1e41b484d86d300ce00dc78991a11df9559677b95611df554fea9f82329a57551c751955b1a55558eaad8ea2aa8f))) (q (ReplayFast.packedGroup 6 0x43c6c68f010bfa14f477f81db02760e5c150819f1d46090400391970e364664711825b06661314228843b0a4205cc10e410f892204ec1cb853d1dfe0a840cf8ea304824ae405b8113243a043a089c3970a7a3bfc15092b907663c2c043819f1d4604ec248824102263c4c2e283651e1d0ece05b916282770ecc09d8f0c8767175c78883970a7a3bfc15092b9033e3a8c120855307663c1c24384831e2a3c2c0478716827702dc09d8f150916173209dc5d71e220e5c29e8eff05424ae40cf8ea30482154c1d98f0702761c5a2ebc0b7090a122478685cda2c63c2a2a9c5051e22121424685511e1904b61798007016e05240968dd68aa30c3c78a453d8a7a3c3405b849101a2009c78985d90836358229ecf130bb214f42ec80b7093e459a1cbc3971e0511e6a4090f505350ede2408efa872f0e5c352819c872f0b446908d1f1a923c12130d31d1df508ae3078a42833f3c4c0cf8f0d0aa23bdc1308f15083e174c9458e0d005a11e478593ed1e223bfc1158f0e84c30984781819f2a7509866be8f0901de3bec0cf8f0d083e01e41cb80211e1e15d420382611ca215ec1db419f861e3c542a8842701e20e5c03c80211ca2067a1dbca05076e3bfa2a8c007016e348468f8f05083e058cab7814700f6032428083030042425a29ecf551855128611c8efb01e63c34240cf0505e60c2c1828ef7233e3c1a227c037114d0cd612082a12572001c05b91c723ba01b419a81491cf20bcc0a3442d87523c4c3148f8f1e290ece77b81af25b10d962058f090922354a0cfc19f1dfd0c3e18785d31e250d861d48f8e869703cc6aa8d490c120b32187c4950c4908763658ef88367069c837410d827602dc227810c8277001c012801b004e3c4c2e9841b234d043677d8ea31e06043477f81379a42347c2f0950f046904363dd923505e63c1c61992dc816754c41194007826e3bfc0868ef7000e0bd47838f130166175c2e7800705e600ac00e8023005202dc6908d1f261a0dfa09bd53d016504ce1198efe821f363478040b3805602cc201906b021a3bdc0be810e822318a438f410f805604340888ea31cf20ecc77b80f72382043c84d84870da63c549f28f091f1e3c4a088c02b016606ca087c02b0166100c202810d1dee188c07b810f2382396c84d80032811043e0868e788167043477b862301ee120424e849709223c447858f0d0362021c1d995651cb5001e0868ef70c4603dc0038481093a125c2488f111e163c340d8808707661d1a003c01d0166001c786810f26723a8a087c10f1e064ae401580b30806171408686231cf204cc84d94a5061d043e0038f0d004602dc35a4007805602cc20185c5021a3bdc31183b3021e3c44787813b1d4604dc0998e79081a3c0c380909b022244743698eff00d2001c117413b84c2054c77d41379e1e043431181330e02426c73c911d081a1b4c09d83351dfd043e1d9802b0166100c2e284dd021a3bdc31180f71a42347c0d884850e8e020c3fa8ef91dfe043c2f140b3821a04dc84d86d306963a8c0598eff02223c0c69a8f0d1cf204ee95c93e51e12509c7894111805202dc10e811081670d2c751813721361b4c380911d080a188c19a813b1e0602cc088434b826e1c0c3c48405083a106477d8f0d1e123c3c2ba8c311a023c0c088842d2a8504ee0868f130836105c73c813b1e190cd61208e5f000e089a09bc10d1dee04dc0bec1a31df504ce0868ef701ee39e40994137821a3bdc07b81368223043477b862301ee00ac01180b71a42347c068954d01a63a8c77d8151034604bc8b7909b0106000c3698ef900d2043c088817c843b47b49f68f1483675504201417d880a425c789411386c208742e280390f19043677d810d1e2a1cc40848ef90342044c0be8f0b066a008c05b81b301a2034c9138eff00be020c31180f7005600a41b49171243a347478041138366042477c80830216188c01585c508063c4c08984051aa6106c20f8f0f1e223c24786920f1d4505f60868f150916008c05b81b301a2034c0be8f07244e3bfc02f81091df2020c085862301ee050c089837f1e220ccc0d6914b22b50cd601180b7036603440be8f07244e3bfc0868f152a4e3c0c7828307071a0df2086c1b31e2604340858d211a3e17343124213860e3c120d9c335244e3bfc10981b31e02076c24080c902fa3c1c02f81091df2020c31180f7093a125c24f8f111e163c540d6852d0bfa1bbc1b28259066610f4a978ea304823c146978f02866b084c0d98f0102123be4086849d092e127c788853d1e1645cc78a42138766084a0d9d519092e042477c80830c4612049138eff00be0da48b880f700523c2c132833322b61274788417d82123be408580f700520d640be834b22e21544250849b1e223c2c8ad8335036515460be810d0216348468f85510b9a3c4a2a8c62502f90d2e0be834b02123be40d592271dfe017c041810d0216188c01583692a2e348468f84850bbe41ac8d2434b804602dc06983b301a21254786417d804602dc0be80d307660344109c4911e1906ce8dc8f0082fb3c540848ef90356489c77f805f0106188c0be873106d21de40848ef9035600ac01180b70a0a3c4478781b30aa214842968f0d1e16358425990a882fb19cc2e28f1502123be40d58359244e3bfc02f810d0216188c00e80291a42347c32e858f2372) (q (ReplayFast.packedGroup 6 0x4bc0028f0920e2171483994a4827704dca9981111dee067c751815102e63c0c09b810f01a602dc7b186cd0daa1cac360817d1e024aa409d8f0682fb04dca9e823a825b05cc781819f1d4604b4a8f4173800e043c06480b723da3c5478985d30c4904de00380bf02223bdc08780d3033e3a8c17981371dfe05cc24384831e2a3c2c1d88efb02a23c4c7c78f092a264f920b9c1111dee043c0cf8ea31e1a03cc77d87bb1e0504de17980bf02223bdc08780d3033e3a8c0968efd026e3c340798efb1e0605448e28f62826f12142438f11026e3c52086cf15021a3c42096d1a11e25001e003812d1dfe04fea98955682770764441412d8222067c7518e7902223bdc0cf8ea302760e0409686d30e263bec099c1a3237d04b6096810f01a6067c7518067027e000c099413b825a001c0888ef7027605f4099413f822205f477b413382663c0c0888ef7033e327c751413b82223bdc08780d3033e3a8c0428083016a3c0477c926f225504ce096800702223bdc08780d3033e3a8c77d81a322563c14179838d0266021404195288267044477b810f1df6068c069819f1d46016c910412d800e044477b810f01a6067c751805b048208fc7818f131dfa3c14079838d1e1a3bec0a881a302661e1c366812d000a396a099c1111dee3bec0d1819f1d46054404280832a5604ea096c10f01a6067c09f8ea2800f044477b810f01a603240cf8ea300b63c1c0d780071e0603cc7868efb02a204b477f82f50e323c4c0b98efc825b001c781812d1e0e00460cf8ea321ea3bf401b810f02223bdc77d815101e63c340d780d300b652047809549238e44fa003c12d033e3a8c0038243048204cc77e81df1dfd001e08780d3033e3a8c02d81111dee3c1c0d78011231a47748be80071dfe0bd410e801322fd001e096819f1d46001c01b9532800f04b40888ef71e0e06bc0cf8ea300b6043c0698011000e02dc130916a825f067c7518039036500460968f0702223bdc042800300223c040978efd03c204cc0d986cd22ae087487a8efe843b0bd41134133833e3a8c12081328367043c069819f1d46001c05b826100cd04be09681111dee3c1c0cf8ea3048604bc77f82f5103d04beaaa812d82223bdc78381af021e034c0cf8ea3000e0bcc0968eff043a0214043800f1e023c2c0f3821f1e1250d477e81b31e1a03cc77d8f0302a204bc8948f62843f0874007800305e6044477b81af021e034c0cf8ea3043e3c0c0798f0d1df610240a8908f00d1087e10e800f05e6044477b819f1d463bec1c186b0843b044477b81af021e034c0cf8ea300b61e1c38681b302223bdc0d7810f033e3a8c78680f31df63c0c1c191be8367067c1db8ea2825b0bcc0888ef71e0e06bc08780d30192067c751805b025a47dc38c82411dfa3c4c78180f31e1a05ce09d8787231a45bc36691dd00264f941178f090b8a354a09dc10f01e63c340888ef701a6067c7518085001e3c04097929921363c2436993e4825b067cab14111833e3a8c77d811102ba3c3a088c1b31dfe05cc2a9813b021e044477d80d3033e3a8c02d812d047e3bf478283071e0e06941568787010a3c04750821f0702087210fc1b31dfe067c751812d047e3bf4088821384f20b2a096c1b31dfe05cc09e82f30276455c08781111df603cc78680d3033e3a8c02d812d0ffe471c1098f07034a08b47ad85c523363c5210ec1b31dfe05cc179813b0ec63bec199836f1e0e06941b341b3aa6a05ce088810f033e3a8c0d98eff094219cc0b941b3821e044477d85051e22069c0798f0d090a3c3c2ba819f1d461034952813b01a6016c0d9821f07fa28145b488b10439087e5178b9511e6087610f87868367043c0888efb01e63c3478785750a0a4a94788813b01a6067c751805b0b8a484478581b3044208944e941739a42347c280919082773c3c087819f1d46044409d8eff094219cc3668efb01e63c3406980c5000e348468f840d02ba113c9f28efd1e1243d40ef83132a8904ee3d186cd021e044477d80f31e1a034c0cf8ea3025a08fc7898efd1e1e10340ae85750fda4f9428f80311e12138c2db8898825b043c0888efb01e63c34069819f1d463c3c206815d00d904467878f0302223bfc150819f1d46090408780d3027610347868f13025a3bec1b2871302ba17149ee413b833e3a8c78181111dfe0cd4388812d8a0a3c447878f03033e3a8c08780d31df605740d3856b03a23c141c083831e0e0c1c1be4111800e02dc0889535028d04466908d1f027a14042839190821f04b4087849d23663c42087c10f1e1a067c75183970a7a3bfc12092b9016e363478081110b8a465c8ab86cd1e1e556c5ec4111825a043c786839702763bdc0d881111e2104ee0878f0d027614f477f83972572067c75185051e1e3c44aad840d0ad2484419a8f0b0f2a12c42168e84825b04b4780808d016e03441cb810f1e1a127ca8d412d821e3c3409d83970a7a3bfc150819f1d46090495c805b010a48748c685c5238e044c78483a9025a4694a8d412d833e3a8c1cb853d1dfe101419a411380721024a9b410f861e12440cf8ea3072e14f477f8241257202dc0878d8d1e02044c2e290711e1200e40b9878b238e4774033812d0ed105ce69a84910226171420183a307663c2c78a80b71b1a3c042fe813b0c1a10e2089c3b31e163c5424880b71a6a) (ReplayFast.packedGroup 6 0x9847d390f306313c5e04080871e2d427e10f822d845a1b2a849c34f06853c9e0428081010e3c9a7d3cd651f4d423e348865d211b138426f802ea113012c10a858f2909421e72887db0832077c2ee9484a0f7182411249ad935a0afc4fe41b383660032740c6671d0141ce0288214a0df508c9d88066800f01ac6e18035000d41ae32b93530a69413624d84489ca339442ec802d046940760469088a02f031c06784c89ff70d341a14d97a2ba365ca0d4fafa20e421a548c5110a1a2a427cdcfaf1f3615a48204feb934a15144d04faf8ad641027c7d37d138e07fe0fe81fe8a73155c29c4067806a03740ab80669f0f03cc26449d793a6275c28689ce9f0348f41254f7f83721264874802b25f93d8e10093cd23c13d6e0f992089eab08041774f49a7be195c6e74f318b0a1caa795d2e30f7d34e669c8f2b271a2c7269cc9211252142c49242f986b634e417c4f2b8a32143c57f423b8d4a08ea6dec4d11b793c8633491a89b7b13dc6de83a9220d3c562688dd3023a3c4e1d484f69e2318d48e64f0fa0fe0a4a786c5e923a53c2e2ad857c9e131574a854ea782a63a9a783c37b26813c1620d90cc912f035444b4f0381e254e2780d28715d91b268bd86c89dff151460a4efd89b2142277dc54714693be65118ef78a8a28d219cc35b06713b0e32c871e9d83405c7fd862920393afe16b820127f53a8e16b93fa85530ab41548fca9d43163c2fb4209853e0822742c64f0c8e195432d9558823b0474092802e982706846094439807210e273fc1a3249539e6331934c96831a4c5a04d2180523482734c3552605347e3498d1e871f166c1c742178b36085a723c4532a9d1da6079876886270c8c18942c981e60b2205cd14d017138be04492fe9c370354a4a4dd782be51da6e1c0332951367618f94489a03009c6804d5389a252c26a7c1b52221218e07c88629a6b0d4c9e44d2f811e51ba690c01d2125347e34c8f489a3b1a7c9b5462782ba189a68cc14f1d85345634992e69a03006c68a4ccd8d22427a64fc693209931b616f8ccc986348bc92c4291882a0a42615c055219d304e06b81ca88ef160434e847697c3123caa34bd9836e36321c5c38b1a312f4e298908c96af049c08f85949537181425c8a6f87b611da503c427084a47a230bc2b90c2e18b2502c2b31407128c3184a018f1a0dc24b6c3e3279d22c622a8276914f0abc1174899895a409a227c355089d220e1ef84fa846308c40f84869894649b240fc6ad06aa38bc10947f99cfe19f23fac115231d1f769c9829c8f1b18246d1478b82e24d0a3bfcce50c1e339a3bcc60508860f5423e4769892a13222b0c56121b11d8e04291ea8e8f197c9f04731a6de38aa395c20126de4af238fd27906351c662d985f28e0713446e984f70e03015c54d46f386de0b746e146ef8a8e2a5a358c5652721091e39182468b931f643d885c88c4700fc1e4877f0129178e10387b921aa36bc2d045dfa43244148aa45d7864642aa2eac171299117365ea854517c5168e5e9854517c1154e0d181ca8a7b05645d942ef85ae0bba195c6ad0d520caa05bc48b016d1286250853d142115461e28afe8a7b280c25083bf140d12865008a0289031ab48b0444f863e0e6a226c35b17f110ee244856b0a9910e6205942123921fb2216c15919d229bc5d943b781f61bca1d9c199009e065a1d1c25128350e5e15f827686fb080417a82f086cf0d9c1be8ec1047e3e1a1bec243047a3afa1b3cf811d7a09047bf4365867e14ba19ac04b00f50cce6d585be862719c4346430f8b1e17a4a1c430186ae065a17ad1050b450a9e1008a2a84f712e48f4425b8cce33041fe8c451662096c28e8511130a09b68618c9684d7134464b4261860208c48a494b31c36551212dca2b0cce33043348b910c6a18cc34087e90f72435495e93f9197e2adc2c7825b24060454719880284b7374c9d9811524322f6a11dc47f08f60eac97d422d86a20d0a113c54918d9043e0878f311e4209a47954225897211fa110c1b90d95087e16e938a843b25944b3850d12d9084e356886883cf182426241b3a3fe11320cfc52305d105f630385c082e719346ce413f81fe2d5a09dc3510d2604de33186a6825f1824609412d88da4f6a088c3550739043e0878feb04da3ee2087c26f04d63eba086c4691c0600849ab40c181ca353a05bc3a51cd102ce0759260802311b48454007800e0bcc05b95571dfd001e0cf8007021e004478180f5054a1542008c0b71dfe001c0888ef7021e030478380111e021f7477e81df016500460608f07016e3bfc00881111dee067c7518efb02a2043c06981e7021a3be43fc8031006e3bf413c820e8183043c0798f0d016e3bfc00881111dee067c7518efb02a2001c06080bd01a60ac48978f1500ce1b342ea91ee821b30e472340b79e0a001c1568f0705423c0c1c682a71e020b2c13d819c8023001c0cf8ea300223bfc15082ad054e08fc7818f071e023bf4782838d0425004677d80070182043c062819f1d4602dc09f8f07054655447818f0d09020042003c00702e63c0c0cf8ea3048204b477f4007800e067c0b9810f01ea04347858efb02223bdc751813b1dfe04bc366820322ae34d470685c520f61ef2086c1111dee067c2458489021904be77d813b1dfe044477b819f1d4605440b9810f01ea3c0c09b80d300ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x163c7d74dbba23236ea528c35314a11d2e202874a839f03940e74db7a5ba36da907cf33241d34860158d20a5bb164496e4f1781063c5a9eac6990d2e059c14d516b80b645aa986c69326194ee69dc93d4a8170224a6f5409835a516221dc1a708750ede0ad83b681c7038caa540c1834e03022e8c0e30ba136869d18da0839f069c0e74a93810e50a24a5c94b15254c9ea7394129d175044a124cb5a27e3a2c6bf4bed95a64c9c8674a9186b629d2546c4a92095252e5468a910a2e2a8a4a4c94b0a2a14444a4494b929614745f64c758042029c02b934498d732d48aa8c6b18e950161e183c112c913d632e883d09ea4c6a31ec5110a3a25f2272c5871d36139431e414d829a3dba97fc6910eaa4bfa66bd43f19ad50066548545199d1e2e6548ac717ca337c2a0825105b632fc3c5833aa1972dfc2a28b9297cf432c55c4b89857e2f9c1c24b7b97122dea9fed46d19314fb6619810310d5415634b865d020a41529f2c81f21860cb29f0cb8315aa2984a648b4aa7bb273c2a489cca22b15145999115130d4f3e2a28a2ca79b4dec4df53cb941e28642a38a0aa76332bc5ea8c1524562ab24decb130a922c824dcc9b90a8626f29d4c103025138fe1438e3ea723268492289f0a7131ab470a4b7d96fa143428d89329ecf2b642868ad4991f3d9c0aa8ee0973b19a43338b9c98bf4e2462f8543191d2e2e5c58b7e97872f342a48bc2a54b195c9528daa96fb24dc28a8b7ca71b32ac28a898ca717303c28a8952a70332ac2868cd2a6e74dcc5904b95972a14345c0536fa4562f8a9abca9f0a8e2afa9a6cbe30a8e2f229a0d44d288d4cfe5bc93398a922e1a99bd4fb0a922de4603835b17914c76641854919513bfe5cb85451705308e77f8c22a4eb2e6c2868b86a403015401751f7869a47da547c3570c0e433c14e80a3101d2a2e5458543151d04de3048136a21f163c33984d11aa6357c1eb903e8cff49d490045d5a21e19fc08a87e9032e1d742ea53158b1e4b327c2c6631f094c462388d1f20bd4c0e2c0887518654bfe26c91d89187094446151158cd20b5408b851522292e2e2a08b8aa5f72bd42a38aeea5cf0f5c64a52e3843e0c72550c5490a862a82557c35722191ac63588aaea5bb0f54a714d65805e36ac6b252d9823e049c19952d189ba439295cc3d725714b361f194e2a16b198466685932709417e356905e99374d4c6bb4c77a16a31dc2a48c9a9c5b0e6c716857ca3a71a448864a2fa3a61a74a0784150b012876517854514394ae62c783e924954aa62688f08a54b047c27d50e58cee439294ece1919e5394632c8e50a453196491445c3866a4efc2e14e518c963942914d2290b793946728831a9f5f16447d74e519ca208d285ac5450a8e318265dd0b51975483e6f6920f1b614a6e99b8be4a5330f3c64a528786aa4ff22b0c4d90ac105b60b5816d024201e293cc5410a922832507c5450a92283a937c6630d22134c32e40b9a41a02e2930cb1924b3151c59c524b8cc6413c7e4437586ea034291ec175246b0d5c14d43e589aa413c08e83e509f948be32b8b5709f141ce14a90730531489e2a48a14a44314542888920a43b354c1f78d5ea423414c2c0520f879e04721ecc3d9079e36c2616c31f103d0f66331869109a60f646368127192911162ab85352796378c222935687b3198c34884d318da13ec1ef83d9079e30b25b4c37301a12d9e5b4854516cd481e26d91d8a4070cb481651f79a2650928f7c115217e2d128f6c14b280947ae86a91e1a752374a77ec5551df94736196881ea3930d5c6b751c598a22c245ddd3b714112ed65dd8547176947063568110a37f1ab41d051b98aaa487a40fc89f103e487a226d1b916b246e42268baaa3732ef41ad8b6ea36741fc13151a58cc6417a8d0c1c725dd467e3db879928f93e1626891d89eb311d46af4eaf9d5e3af47c281551eb13af67578ebc936f0b5ca30499d933a26da8c8c6cb10d5228e9d688a2940b28148f4518fa17e45fe08a8e32a1a7434c6da517b965a0fba4cec207133945ce83f913ea2df2c0c2a38afc996732cc5a2513f86ae44fa3fcc0ef00ed14be15f87f8832b4e046d0812309fa16042be805308e214bc0ca5161878a255a8aec78d071d456ea48857ea29f0e148a6c24d056644e27fec2010b0a0b549ba8ffca297182499f513f8c1202a414d512f81da1312627c7d7282930f62fb85bc902b30f440a8c4e9b774b446dd825d21193ace16a811523513ac63568355074133e61f191e894df08f467c41d38c0a29ba0e6c2bd1cf502be0e980af03990d9e1b38eb302ba054c757823d1d6144ae2f68e20a25305c419c511d8c1e5052888c351240d43d68ab86cd1cbd43a62aa914ea0ef0d6c98a9048832b065c83b8194a1b3199c86c4daf8f7243546d792bca1b3183c3fc4f2185aa3c82867c3570152182414e50cd86ae181c99250ab834e072a844c58528613b461218ed098bb015c62e4e1d8bda0f74343869d1c391f56a2f87d50c59421e2f6942b0bda1a1c32585be846f394411b503f8cc21a4ca00930c9f3f198c08284f5185539462c981df0b7937162868a4e9b7f36fc6e245dd9f3e15d481f428182ca0a0218cd5071ad10a06351819c84c3374c1f883ed0c0a474a119c04b03be0a04843807904660cd406280c90fb619d472885dd21120ea470c802f0272) (q (ReplayFast.packedGroup 6 0x1ee43a28ad915b6161c83291550a8e07cc1dd8bec8e8b1a043f9877505862e4c0e391de8e671a043f786c50fd21ee44ea858720ca45540f983bb140a27342a48543139e36c44e846c9a6de2e2c60d8b508b3b1a043f487cb0f72161c161906522aa2b540f983bb0a924462208c01916c90b0e2c3820120c9070e2c78e788033006433c832f03860b0c20882cb28a619a433d87f30eea1fbc36287ff23421ff447e8371248a0afca0a904b0aca0e1407286130c220d8e1b18bae882319a433d87ef0f4e1fa486a890728be4bdc4c6841112c612a44b7918f12591046890898112590b0e0e1895483eb19a49b286c3047a50ca0e1c6690cf61fa43ae90d50d9216743998411038607d416142fd916a30fca5385490e890b0e52d8b2724562bb42a08c1b166107d699493e71559070e20887330d9219a433d87f30eea1f9c3a987ef0d8a1fa486a89c705aa4d9499482c3104a4e444d081c3243650540fa911d05fa184c308879e88231ccc36486690cf61fbc3d387e921aa2514a2f92f71302128c334867b0fd243544a28b4307fa2c2403284a9163247a41dd841093030b04334867b0fd243548c790bf0d86200c99b81150d1125165119329138d1cce57d86c90cd219ec3f490d5265230522cec6c90b3a251400c873306e20b2c33c832f28a63b6a399c6790cd219ec3f787a70fa20cbc4c082c128be4bdc4d989ef0a8a2c0c03282490e66092a4f7cb1d095a2bfa4d9c4a3265a0ff459a84ab162526064df8545137525162ce86c90cd219ec3f490d515ea2bc2383c9f50a8a27c22cec6c9003219a433d87f30eea1fa43ae90d50e0e4ca42ce837113664f9c8ef81c71545167685f811526ca07cc1ab8607231e4d7c9e58c5b25ee1a242ce47078d9219a433d87e921aa1c1c57a8a7b27ce27c2383c6690cf61fa486a9329217e302c2a381151c662fea364c679065e1c1c40982c10d920b2c7ff46c98cf20cbc334867b0fd2435400c881323c21fbc3d3945f168644843648b08902719fc4e34811895245ba383c67f15f51b2603294348a5347ac3f444cf8bee40b200cc0191316133c00c87070cd219ec3f490d50a520b043648b3f26524f9c8c78aa48d93133c00c87070cd219ec3f987750d920e141ad8bc28d93133c00c835118be34840c3945a8a53286c99489c0899f006438384cf0aca19a433d87f30eea1fbc36286c90a52204440982c125ee477c3168385034a03943098611175d1b262678707003219a433d87f30eea1fa43ae90d50cf20cbc364863721ad1b264a286c9058254441c246c993ca270450882db06b60ce497792190a861b224a2c679065e0d4451e8b3f05aa42fc8ef81152436055c0ce819702ea484c75a40198cd219ec3f487b91fda1f2c00c93b7128a07fc9d78951964e152458c40198e0e19a433d87e90eba43544a2801912a2085c4d940198cd219ec3f487cb0f7245547f687e70ea61d7486a8019262d2516334905b0cf51c1e334867b0fde1e9c38389f728be309433c832f07fa435a383c6690cf61fa43dc915507763fb40f985870f9643545248cb50e0e080457785491abe2bc2383c6690cf61fa43dc91550776161c4da89ef099a36d22cecbbf09562f2a267c707099e1672481d1ab11ff1e840ce459d8cd219ec3f987750fd21f2c29488ff13024edc2ce890891ff261c97b857323bd16769db93af1252151c49145298cd219ec3f490d50f72241447f9155128a167448144cf8e0e19a433d87e90f724004a138c99099e3fb429485451b7d3266334867b0fe61dd41608389038e50e488a8c98a87319ec3f487cb276e4ebca2350018e0e19a433d87e90eba4354a1393cb12a20dc44d949518cd219ec3f487cb21aa463c9d789c08e0f19a433d87e921aa1ee433c832f14921c1c4a89439238a17e40328ee7187301f43d08c3892a32544800891ea87319e419783fd0be240b2383c6690cf61fa43dc90d514921f2c4fb93af0e0d50d66e987a11dc926ce8d089b32652268491589de9367265491589b2a8631e146e7942b824e047c6d551a19202230c47e4edb936623fc8d089be8e6708fc11e8ee529e63ffa267c6690cf61fcc3ba87e90eba0dc4267873314e6279476d8bdc9e8b47a47a2812ea853317c60d8bc2a62f4c5c4dd52fb8cd219ec3f487b91fda45543e587e70ea61d7486a8019a6ce251400c4707a2aa0eec2c386691abe27bc38392fa93df27c42a489ee949329244fb8a8127ce2bda524cfed1337266ca7c81fd1491281650290ce8fa715846bb855512161f4a9b7c117222d498e2a294fea2ef1a043f487b91abe0eec8aa8ba098c7318c2a38c9ca0a312b454c4c0f86e24dbc55f4bad94f6303c1d18bac95eb151457a9329129d2b8616d8ae097ff15145ff4945a0a21f9c33482d509c91cce461835b22ee2ae235dc60f282d14a6334867b0fce1d4c3f487cb0eba43543dc91551fda14a4527922b042e2b92294d3670031149e6068a7b26ce2bc2267c9172456251200cc0451b32161c33482d5217e07dc6da9463074e03f400c86bb0e66133c29385290bfe365419c82ab24c5509e334867b284b1fa486a87b91ba6357c08a83bb217e455459f541395aa2dfca5e8a60a75f519c2c393af282307cc8dec3bb1969133626684f6a29b413c12e91bca23332d456950d39d02453486c459da6a20eec2ce90d29f5f) (ReplayFast.packedGroup 6 0x19a433e87e921aa463c17d8b3e906b0234044829a8f4f457c767461b83e6393216dc54505b62f749158ab885b719a441a92fb05b50bee33e87e90f961ee448d40fd81fa19a433e87e921aa2bec54493e713fd03f645980fd05f602a41ab819d022a4f5c3348c151092306c3d391a915f50bee33c88b301fa4f5c17d861b13110bee3348af105aa45fc8d440fd9166006486180fd015219a460a8c2922b23a6c8e283bb20f503f600c90c3116619a40a4867d0fd21f2c07e8911106a4eba07ecaf105aa19a433e87e70ea6518c3f490d515e2303460591a926ca03f417d491b8b0e3a6ca088fec9223151460f490189b23f046978af2821b35dc2aa810d0af522ce45d86690032430c45989010cfa1fa43ae85491006306c9a1912917912406334867d0fd21d744018c1b268644a45ea48b39176230c64d88b29187430c00c48bb8032430c6fc48b58066340a30dc60706ae1984348861a8d6f4ff4a368b288bff36642ff8d9505561ada3fecf3311751b0e8698b4286c719a433e87e70ea60b54a3187f30eea1fbc36287e90e7237cc9229415057e412c07286130c220d8c36147e3a05a02a41ab8267219e281423c8bf68fa7293c2a28a528cf7457c6be829c8a53151c5df45278bee4e5a266c24d1b2d0b6e334867d0fd21f2c3f39341275e0e3c22682db11861394527444d95ca151457343e591b24e941f293de882318148fd94ac874f33ec37842fb8cd219ec3f487cb21aa4ebc2a28526829f134c86d9294803300640a782fb1272147428a8b6b1706357c1fe94f107762e8c8b28b9e85f7053c17d8990870f069c5d742fb803214540a78caf029e19a426884f9043b3acc5a2414f8032053c17d821d126614444978b7d0a82152449a89310aaa263a10ec14f05f6006410e93d7126213446e994f109ee24bc1eb85170a8624dc3e9893485f7006428a814f170e00640a7851d043a53c45b7421d829e374c08a8d5f07762e840fbd2f115bd053e0a7821d03ee19a400c84cd0cfa1fa43f990d50eba1dd417d897d123a48ac2768541217e0e1c620929f12010e1e60d892685f719a433e87e90eba19e448d83712456250a0a7c0190a2a147410e8c3f082200640fb821d0a2a146c17d83a7070e19a433e87e921aa006417d814f1836200c8538a9a870f00640fb821d0a2a146c20882fb074e0e1c22680190a2a0bec334867d0fd243540a7838f1951053e28a814e889b50a4a5e8b0b15ca150c60d8b1a874f0dc45e5438792222a94536838f18362a8454b421d870e08740fb866900320e9c294867d0fd21fbc86a86c5089a4f5c6e98115217e24244918a8d124111366f383dd0c6e04546d890bf124e150c49143a78cd2113448f4387843a19a433e87e90f7243542688dd309ee04541dd90bf1169087633480190a3a1ff433e87e921aa374c08a90bf29e22c220fbc387125a00642668387127a19a433e87f30eea1f9c3a987e90eba43541ab82d526ca42fca3181f301fa25d4303935f03ee13b449f41f7803213341c3893d0cd219f43f490d5217e463c10e8c1b09da25942a1897081fb010433e87e90f96161c6cc8e9b03ee1f8c07e83a716a62eca10ec21d124a1434494421d8cd219f43f490d50cf242fc8c7821d09da151c4b9493d8cd219f43f987750fce1d4c3f4875d21aa1ee4496835705aa4d9485f918f03e6045488184f909fa37b41dd9155128a181c1f4935f129224f42a189409293413c32d914d04ba086c9979092928b25a42a1897e8a5319a433e87e90f7214a4494851709a2248427b83dd077622d68aa892a8a5319a4226c5290cf90e1e33484cd0cfa1fa486a80190a2a113417d814f003211341c3851518362c9c334867d0fd243548c78802870f146c28a8ca0829f053c57242fb8cd219f43f3875305b60d6c17d8153070d053e28a90bf029e05648648bd4889b006428e8669099a19f43f387530fd243543fe88b529e211341c3815902a642fc17d82db15c522d628e8d010ffe374c08a90bf16111ffe1ee8de709ee049c32b944b041605f23fec669284a19f2266c9550823006428a8c150032147420894f117f1104626687a70cd210423d3c2d515c1133600c86690ffa13344a4867d0fde1e9c1fe945f271513363fe80190a3a19a4266867d0fde1e9c68094f128be443c5f944cd8cd213323fec0190a2a27c400c851d0cd227b44da82d529e21042266c41105aa2ad457b4411985219f43f485871d361f8c1dd84cc803300642088ba68f3f061c6b74411803210444c8474584ba3a2a399d3650e6607d49f38a908e6726ac83b89e88cff2e2453a459d94724f9c561441180322d14334867b0fd2435400c93290cfe32ba161c20126c9006600c893b082200641618adf13b229a434087f30eea1fbc3e882bb24ba07e41258157261d0b0e16189cb15a229740fc8681261e1fbc08a81170fa22d6c6f393ef16b10b0e16186810fd21fbc3f987b921aa1f443ba859d148e3fb45328adb057649741788157049516764ea8997297a26c2161c9cb15a20b0c5af44118b3a104400c873306ae4ce45bc80a913b24bdc25183911c664ea40cc47338b3a104400c87450e664bdc2518cf916f11d162ce84110032276416092f721b212a45d2912116dd1cce9a589cc8d93274c2a289ce8b3b104400c87330e8a45dc2ce8adb0d922dfa3a2c6810fd2))) (q (ReplayFast.packedGroup 6 0x26b24d9c0cb011a0314066916700ea26ca4e6cdab03e2423a4e5c4b308fd26ce04489b2936326c432e4895811a0224062889492cf259c3d049b3821e1fc440d4027804a009c2cc49b183e2413a4cbc27f238125fe160897e84e309c4a47929e931f467c7f6498987aa10424c0d0911acd1bbe3778aa280a3014471f497192e252224bfc2bd150d25d620b85f892e752bc9bc945e8d77278c4f489e70d7627724b8c53f0a8e28324b3d4cd00e924f60ce893d032d25962c1847a926b08cc4b280769123031403b4815926a2052437c86f1121259673b8316844f32442a0822692bb2eb46084957926e5054556495597fe2fea49ec053127925262a28bdc928b15245e5494392b245844ae494188421602480c9010af924f649e819c927f40b47cb81531ed524f605580c70d9524e649b854526da335a49bd2f9195d24d649a8ca7077e0f0c640493587820f0c63249319096094444444aba08a12aa497cc8f203124568838914925305747cb49278efe4512492c60f19b9248eaac82928c331a4434b800d29661862490c5f90c39247e95886de9187441c20188c30a11246e0d081a30d723574372491388e2405c93549118b0215f4487c0f31203124c262414d9eae053477948db9fd2481c01748b39166236c20584071de1236e775840d2069230e067890a91773e6477581511ed922ce81b903d08123bca255cc350956312a448c9570956256a438c4a90e5d21be25684a912cd21267ce8ef302a23dba3f1c7e323b63b2c1208fb68fc73f3c7688fa48f17015c1f8473381ae351a30cc47f0c3109e613c90ac8d8712447c3467f9db23bd42fe8eec8b934f64149459d87c61302272d043202218a481e44afa3fe43b42bd44a58e46092a1f2c3a107364aac1bf43a78b92505a1c2ce2106c7105c6af435f8cee04f477e43399b564a7219bc3e9024e37d217dc8d907c64a9210ec9130a86243a104c51d131508160c383511f820ecc846414f89a6053c1d5853a83ef395c2ca8fc88237199c9c04041aab244fa00cc041174e006408d8041118619e419482cb170e2dbc5b28a690a220afc7ff40198032046c0fb821d0c0a01044618679065208241028680841338cc08a81490fde1b143f490d515be2e1c5b782f10a2207cc3f1411b83ee0874302811b07b608940489319283e12e454d842b008208242bd810d0ab64c842e081f30cfa1fa439c87cb16c20e5c534421d8082230c99f420989724cb2102cb870a222dba0fbc0411742010408d820504120874a0985411722155468e810d0af6067425c8115238a0f0c0fb421d8c1202a47198115170e07dc1e183bb044a2dba104c041267e08166e98d5f022a0eec0fb411b843a22ec02080190cf2046c8618b6d04124c645ca90d321b20afc530854514c5046e10e88bb0082006434087e921aa0ce408d8371040a0bec2a2835e85f72b549048b4a840b010445d821d0672006408d837116f6148434087e90eba43540a482050a8a2b6453181f913a508165308b5b15aa2d2c9f0820505ae4864128833701f60bea08dcb7b02920d5c05494e90ef20d8c106820b023600ba1b1c6810fe61dd43f786c5219e281415983db255e18b45b384a5095e184c2568b5d10e221bc1c48385034a2eba19cc0410d021fa486a801907ca0f8c09183710f0a37d40f983390a7e0d7e56c9209169d0ce656b9209169908760208019043a0ce486190cb1ece504c9318aaa8673087402080192186432ca09858724c6419217dc11906be0e9a10ec8bb0082006433c821d2186432c7b393b713ad087686186810fd21f2c3dc90cb0b0e4194a08915484132d742868b5a81fb2dc45b940418412087407e8b4511660bec2cd804105aa19a48d481150cfa1fa486a936503e61e143f987750cfe1a2446d42fb81fa2d1416a86690cfa1fa486a821d150a4fe44fd40418cd219f43f490d526ca1fcc3ba875d20ee010216dcc630a920b6a104c209043a03f45a282fb05aa19a48d481150cfa1fa486a86890b3a52f41c78ab285f719a433e87e921aa1d743f387530fe61dd4399420981fa309c07e821d150a52f45a241f5811a022444840418cd219f43f987750fce1d4c3f4875d21aa393416a91a900820d6c824838503ea082210ec0fd0cd219f43f490d5043a463c5a2421d81fa322400c80fd043a19a433e87e921aa47bc18090c30cd219f43f4875d02e20ce42a1854917a2061c64942db8a8a31e210ec0fd0cd2087407e8019218630442a48c02843b087471940fd89ca22cc00c82db27ae0bec33480fd0cfa1fa43ae90d502920d8c68e810d12024d0c0ce8171022a0ce485f8aec86c715943618541156e0d8c59846c38aca2c9c1b18aac89cb22cc16d93d705f603f4334867d0fd21d743618545181d0b6e00c90c305f619a407e867d0fce1fa43ae82db109224443c584e505aa3fba488c0fd05f622cc42485410032052486182db0aca24041c78ab106c62caa424c019029203f417d88b321860b6c2b286690cfa1fa43ae8849071e4ec2424caa506c62c7a16dc6690cfa1fa43ae837105b61b0e1b886690cfa1fa43ae93b085f722cc334867d0fd243548c780a905f64f5c330860906ae212434885611b0613643aa87791222233c2aa8e330d8615ec33984bd18565382488c3570d22443433c86ae909319a433e87e921aa463ca1e42fb9166) (q (ReplayFast.packedGroup 6 0x2820b3c67900c603f417985ad0c0e0b1c99e94f518d242cc6fc860704ce0d5433086ad20be27541318da30dd2347c0b3812d0dda003437e920d03b244d40e092df28b61ae438586e50292095c91287668b5b37e4267c06307db35c45c643ad8c0e0d4c14d808d0b1e05f433a866125d60f5c2678e191b9a49bc75b920d0ea50bfe18f86f280c703f433080630b1e19d41aa82ff0c0e0a54734829d02fa4424051915f075a0f841eb8dcd1c3249bc9ed842109820ece2e28cf30dee1ba437e86e70dd61bfc043891b0906470a1d6cc6907da0eb49aa826485ff0d5433c82ff0766513c99e43b381fa018c2d6823106e20ecc3fe880e876708c41b883550246431c0ce8c090b7d0bfe07e80630b5a08c41b88679063e1ff4407933d0d2e1a7489183550cea163c330839d05fe0dcc18283b2901f4efc2dfc3e907ae19d42c78e1924de4f6c68a92b9224604e2118c3550cea163c3308eb1113e470417f836f06e60c14891926f102630241188697076726c444693a3076516b61aa86790b5a4cf434e83a10cf203f403185ad267a16fc34e93cb063e0d541ce83050fc6302447f45bf8d2e0d542c786611d6247043f382ff06de0dcc446905728b6333436545ad8b5a0d540ce83a9263516b602983a907d9133e349825d249508c635686610d4e275475b8d1482730b7c11840638cf2018c1aa81390c0e0a5418ac3e10bee4e5c13241398b5a19e407e806306120dc41aa86610bee133c34e8695267a16f44fa83e90cae196432591b30272258c08f8109032d04e61f483550cc2048ca2190c50272431c18a89cd1a9d133e33c806306aa17dc07e830904c61ff426785be8b5b19e407e806306120c7c2fb87fd0b7e0fa426785bd12c634849dd44cf8d2e0f5c1f485ad25390c261aa86ad1d62227c8e082ff06de0c2418291230bee098c26785bf8b7e195c96c84fa899f1a5c33083e90b5a26c2199c5f72259098e33085bd0ca21a9a0a6ceb70019018e33c80630bee2a3a031c679099e25c41b8835501fa19e418f84c10bee40f443785f720223f1c0318f7b0666098c7fc8269029a16fc81b8faf1c1a0c2c81c8fe508a608f44cf414d8cc242cc9e985ad277e05340cb830706060514666909e8667007c0148c690665018e33b85f71d260bcc330933d101e16f46ec85c327a63ebc8d9830b00c5203e2fb933d00a6203a506c36f04c927d672885bc92e343a44014813a7da46423f3c31f237d1d4e1c58d49062d1bbe4b086d1863e4a42086c6ad06aa0f9207ec6d1003219e408693e501fa043433c86d10032204c9f286ef07c248cc0e683dd0ea61f9c3f490d5273e48621f0c60706aa198434983e09027043436888130dde53c41b8801906aa1d4c3f387e921aa1d7490c8115032e05c44b8854716ee532452f4971972e532453148138cf21b449f280188fcf1a045cd851716dd1d4e5a48547169d1bbe569854715b11b46086933e87c352fca7681cd07ae0fa464a825d052a0e2c745410d821a204c4b889f51a4200641ab91d329da204c1f0897302fa1bbc97583d7005e0f74896810d09a619a41ab91d30c0e19e42fb87530fce1b423a9c3570ea6151c50a43e18c0e39a41ab818707c20ee40be8c5d029e0fb41d693b893eb204c08689710dde204c08686690cfa1fa486a89f51bea045485f93cc93eb19a41b8867d0fd21d740a78171138e4d346cd8a4304a226ba4f8ca190a8228924a8c54713b921c697592e69027006440f88130cf20cb486188029027204c0868019103e19a433c832d0cfa4cc43f490d512a2288c27690be9027043440986ef821a489c511410d821a1bbc9dd41cd82fa50ac9fa410d821a073433487e79d6637b23a9c67321020a5415989f1255d04360e686690cc20434303887100323adc73487530cf91086356905f243e2e34a468493098a108430e47538fce1d4c4fa905f18b527d6328800d02fa44b41ac8d7b286602848ea92310ded25ce30385931b56028c69a4871821a37e434886070cc2382400c410d821a316c377c019039a19a45c684a30cfa39ec3f487e7056643543a991c106b250cc11e9364821b07343349101021a1bbc2a48870821b0734334867d0fd2435400c90bf022a043461948718a8a2a62218caa90a8a2aea0e6cb19003207342189258839b25443348a4910e253c44fa8811039a2832438c95114922d144388a4d161e1cbc4b9941d1626291e1ee8a3890e325445248b4512e621c41ee8a39148e401452b48718a8e21c2524c0190cf24f921f0cd212466061c1dc817d07c20f4489b8dbb264e44ec12e81bf251910c63038e69168a0d54330905f13aa194475b8b3102fa44b46bd86fd08622c62438c8711605291e4b98b34947317a4a074a1181de0a72458c8b10e9d2836525851714a521c65298871161d0496077807d29ea01e409284fc940b3ef477282431ffd27ee58484a9163127d6587851715f927c662684a918f91ed63da889693df28542a18a2a8c5718aca0a905093db426493449d7858243624d9c9d70a2a26ca4ebd38d1d0226424d9d38d1d0232ba4aec5f70f42187427a49578d021fbc36287e90f96255c4ae49638b5626cc6d5463d8c7a30fc28a89628b7f17dc2df49d58d5a52da1a1c25f071a0d0a4e8c1b11861018e7a08ef31eae3fe47f290110076090403149ad9aaa14cc097497f92fe) (ReplayFast.packedGroup 6 0x1824719886b02060c3c286d333162a4d121d9c72103fe02a43048e3310d6040c0458267042e11441aa83810cf2166c45a81490766063423c843f298e17c47cb8f372036069406b891f013110fe8f98e110db604ba1d9c0a910d638cc30483551af223fc163839520c210fc28481b9093a53f2187c1491c6602a41338381061e17e450384050e0a0ecc28686091a9223fe89c90cf03c2361a45ad3930252007c9e4450d9dca1f1479a43b39a221f1469f430fa05a05240b28f9d20623d0477981a511690b366c9913883ff085c3a9867903fe0b343f483b32a190b362cd87b91fda36fc166850d144507fe2c3859b20ca07fc18747fd81e2027a3a9c753168910fe324930482430484a3f4217913e1c8410b80a90c1221ac90f81b90ffa160c21f47fd815221ac0dc8609113e14c44b242178e42166c10b8b8d097247142888b27297a2ab210bc7fd0d021fa486a85e3042e29dc9be92088ffb1c842cd92e1168a2c9c8ac87fc8e4323fc390845c91ff11740f992e1110341742c38b4490ff00b498347f5a4321fd490b46ef8dde2ce2437c28f27251cb6396927b032d20de0dc915a901f084422e480b973649d428b8d0b16dd1ff69c491c48ea752f4566472183e62aaa2ffc42b0bfd1c7e33184d318da483a379c52121511bbea5e8abe8da3488441b46bda80a250a2cbc02b25a104e62cb813889ab13544bc417382e6387235dc691214e003424e92a70d2a06fc2c086990d2630bc1c68e2d0caa1414324837f0636006c390861d08364b6c2ec85f68cf71ab4981462b8a963e6a2f4c0eb281516fe0ce810323c916b616a82d71391117622e80630bd24e742df85ac8bd31ab42f48a150a864dac51545e988ba4edc35680631906150c9b58cbe8b7f4edc77d45ada76e2852297c543142d133e6c9877088bb2c6492c806316321ab42a48b2729a20c24381413b8d5a04ec210c36f132e38d21f0ca9f0a922ab21e8d10523a10ece33e94bd25c10eb622e80e10c450c3e4d78a3d297a271a166cdbf03fa08046e241679bde383c11f8d1681eb12fc03980f482372d141008a3e81fb0d54a5b40638cf203f4031811b02ce0b342c792eb02fa0f5c30388951c323c3489681c306ae19ec6e380a0843b0d5c8e9416782360b34523806301fa046c166830f0cf20cc41d693f706660b2c2688167011a022410e8f251102150c43f421d9516147410e43ad80c619e408d80fd059a0c3c19882cb0b1e4ecc6af880f277e28147ff808d01123c7c40d43338cc21a4479984d31b6231b495c430fa1860b364018c9b1bf1046e08d82cd06ae0eb41ee90e103990b3608d94f100c60b34199830e875b0b346fc433385b631dc9e582bd21b10c3e16d8c772796275c53f412582861c7a08dc2cd27760b3407e811b1a421ff42698691043e13da08dc679059a018c357811b06ae474c62d411b86e2046c4ab86810fde24e42a48b850d8a18ac4aa411b8cf2252c5f88125023614ba166c2cd29e219e407e82cd2186357c6e98d5307ae047c1878315804a469a187c3d70cee198470c8dab12b90b3664d8802824b24dc28892a280c703f40318355024a163c51c85e9061e3c3433a912d059a0dc48918139113e0f443308e1920aa44da166c5e9145d049603194f1024907be32b942b09f5049618a8125071a207c6fc4125859a03f418a836f06b2181c73481ef06aa198414e8295024a05d41269099084226cc34087e30fd21fbc3ae86c50d7633dc4e34315859a181c6fc83550cc2417c4ea814c859b03f4166837300c637e4184c89f20a62e32166c2cd07da37e2180cd4f25c50b368e08df883df03f403182cd0c0e0c7c3308677027a1b440f781c0859b03f4031831f06aa198433b813d0da207bc03981c1059a513a131c3a3148504963038353024a0a520f7c6570ca23b0a0e0c5c1084a16f2092c17d0b260992031c06301fa19e409283550602070430382c7267a53d437783e107d20f5c0f7808904fa325401482628383018c0928679060203f4330837122461b1c0e0880b1abe19dc6e983e907ae047c70c8c951b5604e44ae4301971a243c90f423189a20f5c872821f87d20f5c19c412581fa198433c812506aa087c3038295053a0f840468dcd014607341eb8c951c32164c11891ab060213046668eb707660c52180c60706aa0a5404681cd1cd2198421042319b3a048c6d08300843f018c07e86790382087c4058d5f0cee374c1f483d7023e38646d5833924de1a5c75b93bf1a29087e118830883830c7c0919287181205ba0b3c80f09ed049603180fd0cf2059c3038353053a049473480a300f21bba0b3c06301fa19e40928c3b12c2252c1b88bb70dde0c7c1288c0922463c92092c3550fce18f2031c35500c603f433c8167024a181c16383e1267a53d41f483d7043e3adc0f7808904fa38641318143066607040e143338cc217dc30e8d4913e9098e4b9802f225a04e42fb41ef8c0e4cf416394f505360eb42fb81ee843f181c99e83d707d20f8433086911a423ccc26989731f920cca092c12502ce018c07e8263043e03ac84580ab024e13f210fd2ab24a60dc48918661099e21ac6a793a3043e1af444686770e3d133e1aa838d10d6067408f909e84c7429413184d307ae13da131c3371c3242d2092c06302ce1ab41aa8661024a133c3038e0923a63adc0e0c00d071a)))) (q (q (ReplayFast.packedGroup 6 0x47948e580cf0c32099450b41cd9c660d5c6b78103024207b489f9139041a07320f6c1ed0d2a38cc1ab8d6f0206022c054866108f629841ea87791afe461c1a0933b1cb911ee71983571ade040c0458121219e1434a1d8dab02fa0f54017825d08f5143686783571ade07b434a81210cc2061c4d6955883db1a5471983571ade040c04586610c9a193c32592ed03da36dc0be868307b647642fb4219825e086429a447b90321b2a0f6c1ed1c660d5c6b78103011602a453083d50ef235fc23d933b0d9511ee71983571ade040c0458a6125ba1a0c054877903da04840bf85830d5d07b632592ed1c660d5c6b78103024244fc89c81cd841606de6aa8f448243048444f8e3306ae35bc0818a61155216dc1d88d7e82432aa444f866101520d5c303913f039a38cc6b78103036e04846d585c107b60f5468f802f20be452c12e81ed0bee4bfc3658913267611ea0dbce3306ae35bc08180a90c0e06dc28689cd030e27d2554c89f25ba0d5c4f88e33020635ba552c25d071d2a8e719811524321d2486a91b50ede453c67b48b1857a4f9c0fc88b095431a446d94a9b8be240ba54cd0b9243d2a5e06e8d2892f319842e086970cb921be95a875b10de25e410a486f90de0842548c49323c529ae333908926d129660428d22938b14b4a04473d8e7a271251dc75b041d1d8e05980f308f51cf639e8b3d278a296239eca3b167a2b12016d20b14d60084547802d02621cf2016c021151e29ac375870b055e017c349802d0dee2a4437e826509161bb45a086e7235a076c2fe90f11236099c3b14a9188561cf2547c69322be01e406480f121ee18624c4c6791312018a546c6611ac9160e12e943b0b063d12545c1f31bd64c3a233c6911aee155468e84670af1244648891c0950f13443378a859abe13e41eb88c29503179c7104a7f857a088ca6193e694f70aec2914a758bc6313a50cc2bd0a4527de10094370e7642dc3d793f90c724af2291c1f926e2148c7474891943227dc15e8a808037006c4484a65a93a419c2bc4a63961248245de4a61841a082c0174a5f9e52051a52ec0dd00d908f6150823d2459295e0ce8199020651d231bc63729f22bdc0fc8a8094a71aac0884425884a4efa527c5e7225924f6552937f163d135e6f684f909fa135c49e499d955632ca4aec95d13392936044808f08f529260a981551d89291e27f9096916735844594a3f89a20f5c1f4903e94730de40064a2f8d5a36ca512d45f298242fa2e5c5850b95140e28184ff212128860828e6a8f8f120c22987c68fc73aac7a187e31a32056475647e39e863a9c754436786ce1f8a138c2bb04e124c6781926c91ef0f8ca564317926223da119c075046643cc18b4a1985820afc4d34a179aaa44e209cc25d0271283630f870a8fbb0d5c3ee4a0586ae1824054925e93eb181c9e449f1a72e00bc1068db6824b19dc70c8125005d275e1f4933c939b181c2c9820b0b81272632b92eb209d25564aa908493671a448a5411d87ee04720e6c3e3039926c68ba80d0933f134c4cf49ab92aa36f24cfc6910cc64e6c9f8499b8b5607ba4cbcaf7038e24aa4bcd1cb28b525d6302925e87670ecc3744195832a26ba4b9c5f11f7125c616585f91f712596656854519a9258e51985451441238699593c681974fa406680cb011e022c2eb86950d3e0dac4708f0692bb08040fe8a4a8b4b27c429f85a491fb2d1410088fc92af166c6df854529263fac10087d292ab13446368f149213196c16f830e91fb2d1410389aa8f171e2c47e82011211252e26090329287461c83c491f85320a740f08a0c87431a7435283a0861f220c187490f824e317427d4883824e220a47fccd90a8a32c21cdc35506e60e6a45ac4d526163252405cb370a8a2c9229cc55726ba14e23fec4a91d9904861aa81208feb322c1e28cb08f17081ca3547458cf22c1c1fe93728e434b5c55f46c7a90e2ce231bc59b133512ee0468089053107168af81c5096703c423f429b81160234044877105350fc613c9442861f4a64a25426387e21e2ca3f4217a1aa1d743fa41ff821a0062052c0a525e906de05483571c66085c0cc41959482098c4f5409f8976027a086c3550cf2166c39081b70cc60434a4b80a90c1207fc704830f0c6e347c0ca41ff8e4206dc08681ff0fd21ee41aa889f1c660c3c08a811f09660eec1e99155005e43545a291f1040248640f9913f04ba27a2259c1b70e4204340ff87e923d235fc247842b1c660454054886b113e1f2c259817f27b244e4867824d03e636548f88b44896747a46bf848f1a163e1c1e6d1392226433a1bfc46f2621065682f83cd1241043633c837f0d5a06dc331872122ba0654196810c879b1ff403b437f8e420dfc0ff83bb0fd21ee48aa87528767327c37b437f9abe06da187c12728fd085e0818b1483ff1a0433e8669101506de39081ff0c1202a443581b70ca2190c10b8d93071644e210bc1b70c96190c32886570e4207fc71980a910d6040c0458609042e0d5433c859b06fe44fc020825d02fe061c187850d0d8e04842598f4486ff21fc61541b78e4207fc054886b1c66182433c859b076606dc6c991cf227244fc1c6837f071621fc0c38e5512ea4d121d9c72103fe38cc054886b0206022c304821706aa19e42cd83b302fe061c187850d02421b1c4e584b3079a1d147a2430f8152) (q (ReplayFast.packedGroup 6 0x1bc7c4412587323f82037cfdd034e02040fb8fd9090a0e1c069806f00e71e1c0bd87910a4212c4228845705d901be1c381f7018a37ec6fe805b1d9e03bc1e6841f00e601bc7ed857b101a209c0ac949907fa0fdc28385011e9642440928dd6879b15ec457438783ee3f647ed840d080e3b3c7ea8fdf01de0d847e686291fc10bb68548fd683ef034c07980ed01e23c8c767803303ee3f84176838700d2225c8b683ad88163f541ccc3611fbd0e1e36791a301e23b3c0768f23006603cc7e680d30126030c3f082671f4642b47e542ed81e23b3c7c4827182ba3f6a0fbcfdb01a603cc07880ed1e463e240fb8fd51d9e00cc20587ed04e21b3c8d18fcd0fc2024c7e5826721590b6e19f8fca84e31b3c8d18fcd01863e8a10cd2411e9507de20a80f31f9a0a940788ecf01da3c8c01980811f1237ec6fe8fdb02ba07dc2828f610432122c7eb846520ce1554260421983460ea406980c522d6499c60c80f70a0639620fbc0f11d9e3e247ed815d01e63f34152805b01da3c8c04080d31fba15ac2468386832b1c3406f857505820742090cd6b1ad21a9a052c0a504ce0dc409080a519ae308c77c86c714f617320abc2bb03f21fa43f9873921aa055c13b418186a20b740c3911121460d641268270824337e477c818105b604820c0c1950302163c746866124660d54052826703ee43c43ad8f2883ef3a340c0858f263218143308195246604842e0898908f50656090810d03020294a009319032a2d1477f8c3b26a207e410c419583024c64052826706e2048433c86c718aa160c9a8819503f207da0cac1210cf2060498c8c550d8e0d5405286690ba906060c080a504ce0dc409080a504ce2874333867d0fd21f2c0ca42dba8024edc36341819272048405290b10fb21fac3409369270104860c0880b03024d041aa8e8d0d2238a430282db030202945a282ed0a8a26fc0908b3285db2c7c09089ba85b70604052826706e211320c0ce8d0d220d5405282670302198416d82ed0d5619041b8852885db029413383710b450b6e0c082db12ca02940c082db1432258a16dce8d0d2219841aa80a50d56190416d8a19279506060c082ed014a099c1b8850d14324f3c50d42ed994a332a10cca310a8a287a0fbc9e30a8a277a0c2d37121f61cea0c0c0a5040e099c0c083710b463a8c4b24181814a099c1b88207030a43440fb8fed0f7e1d440c093650d910606052820728f60af4a38818083ef029410381f71dfe08642a28cd114624f9c15e874f05de1f4436283bb0786092c3188c4900c2128c2f58428843307dc0528207193a287c9f382bd11621d3c177879b0fa21b142d0824b0c62162425683ac83ef0294133837117a215145ef4185814a099c1b882071c5616143db87bf0f321d4466b81f721a206120fbc799014a4f9c16a937505da139c1d189de830b02941d18181969615145a74121857a07f4a3840a58862029465b85331bf21c8409085a50d6d02962b785331b7237e43909233014a191434d8185063e0f34054860906aa0b1c6b793930302086422094e0830b02a43048355073606146c193d8830b247c1cc40a5a46615bc2998db90d2237e439080a902420d5405286570cb2192c020909104ca44e44358219030a1d6c0fb935a814b37e46c185330e4237e430480a90ade1a442b892331b7210fc090843109c2110c26c86770ac23ca402093d9014a44e46e694c712f624e48174571863e35243ee44e1a46615bc3908df90a6615c4326865b09c21864867856127b118666fc87211afe1a44299954503c215849ec91388ae348cc6dc8a6727b2333474291388adf14cc6fc8721024210c4a00810d11fd14364a48bcc886315bc6fc85330d56197c1aa86b10d2219045f38a010a1a10c43e982d712ae4fea2b7cdf90a6626cc74645338a6637e20cdc19b049a4cd2299c5330ade15c42a28721101618642d182d70c9e258c10093fb195915be2b887210c9e15bc0f98aab26ee1d144ce456f8c9e15142b78af1276e1c1a2b7d0cf056615ba2b8c53311fe1c842b883570f3e3a322d2d383276e16922b8c7210c9e15c422693b713c515c629987210c9e328435787e921aa1d342b88b388e9b13b4275921922ca1d12357c68126d21a0e62a83fd270115c68bf91168adf15c42b9856f0e9915c6957857115b9193e0e69400867748643a491b505ae0d5c89f824d067605c46b74619a88a193c65b435b86b62a8a299c7211d1a37e43278e8d1bf248cc0e683570a6621fc95a86831bf207349198533256a21fc0f986190cbe007c0f081e503c644e415986af12723ca486592a11dfd1abe32f92fe8a671a4432f860906ae14ca30ccdf90d22197c30483570c9e1864299d13f219e35bc95f88191b1a1d8c299866f0081186691981cd06ae21fc95a86190d071d6c01746198c9e18640f98be303c244e41598c2310a21b1a327c3570f3d18662a282f329f61b1c6118aa317a9160e5c38545173514a62948945178114a62a285288a6b028c14e443f887e0f32286ca6d0a8a29c223dc3e71e510d0610882cb1f71055e9fc82f105b20aec3ba8729253e49740ab824a83db07e415d87d70fb21f7c39c90d50e4a1dd413b93f905e2092c94f925d05b2055e0ab81a52472151493b40b9801a02e48a480a0839b19841ab80a9024238cc6b78103039a1e34831821d12ea) (ReplayFast.packedGroup 6 0x1c3c8a880010a42528406440c189064d4c7eb40bf800a01847ea80bd1fb200fc7918f89031e3dd40d080e30aca03940e587150f1211447ed8477080e12c424386db1fc102f60308fd5007e3c8c7c4818f1eea06840718565000a02f4767803901ba072c38891c700d2102c7ed40bd807e3c8c0c78f750326013c07180010922107403b815f1ec2131407f85651bf637f423484731fae15dc7ee852d09125022030c03f1e460004030809588e204fa039d0ef1d9d018600080612a5a3b3a030c03f1e463e240c78f750342038c2b280051fb203940e587150f121c448e38193000237f4030809514ba3d7c7d187fb264a01cc0288d89082e352a039c45108da01cc258409581823f6201fc0e30aca00fc7ea80bf1d9e3e2404a8fd9018203540028e1b017a1b4c7ee8713215502560858f7503223e2405f8ecf007e3f540718fdb0002025409fc41520b1025601980d51bf637f4228846f012a15dc36f8fdd0e265082085cf89017e3b3c01980d50122038c2b28005000205c460981990e221c3c34f91c72346386c04a840508a224042c040f59fb23b3c060c40d1fb502fe05f80e3007e3f5400080910af6160434f80c1033103261278f608183015c20c850501ea048c03b40bf81c600fc7ea80bf000215940028423019205dc7b081231f12154c388917d01ea030201fc03f017f035c7c4403f9fb6000409f8f61007e02fc7ba80e30aca00142058e1b0da61c4c6098f88817f093c767403f9f1204fc7b0803f01c6159400280bf08a2025436f87130396069c08540bf9f12022c01f80e30aca0014000817b012a1b6436f87770e26072c05f81a7034a3f747e9849d23062f6438b8fd7226254520bdc45f08b23f640ca8fd6827f00fc002817b0dbe1f2404a8fd908a211647eb90a90a4206547ba81a9027d0656248800123063f747c4843901de13120bdc0e30aca0014389816d8aa63e22092ce1b01aa3502085c5051fb902f607280050066386c36786d323461c4c04a8e751826114405e4105a4ae5402071c0e3014903d602b810302da04a2071c00501c63f647ed8105021603d4091895a81eb038c7ec80f51fb5042e0008407081a3f54767805700f104161b18fde81eb15d47c440e381c6357a077c41d1d9d038e07180010521038e000849127fd03260af8176818322847ba4005800a3e2204cc45107d500160a4800104e23b3c0028f61029645a47a5406f88be188a002c0051e9605647ed400584e23b3c127800182f600147ee8f89034e07dc7ec856d090a0e1c069808100de12c43c987910f2e468c38981cf039602540a48001007a00cc0608fa31d9e09547e682b5013101be0fb8fd908be3f5403781f71fb20324228845723263f5a062d2731ae901be2908f8903ee3f640028fdd090a01bc06980c70ada069c0718fd3018a3d842a6876b0e2a072c0a98fda81c700147ee81f71fb2038c0e783831f9a03bc76794211fb5038e0028fdd034e07dc7ec856d090a1c343d5854e818b042c0d38311028e15340a4876b0e2a072a002c1f71fb203147ea80e301ea3b3ca6986cd0da6080c38985051fb63d840028fd3035e3e242ba918a81eb038c0628fd503ee3f6406980e91e463e242828fdb1ec215d417686df0e26154a071cf890a0a3f6c0a98f60818b07dc7ec80c5090e0492062cfdb01c6031476780f502ba3e22062c06f018a01341d4913b1c3243da07ac0e31d9e06c40fb8fd91f1215d41c380d305ee00167c481a300de0e1c0fb8fd901a639fc3de88a105e600147ba8e6307020412071cf891fa6065476780ef031a3f6c0ca8ecf01de3f341c182a3034a038c791838703ee3f642ba821901021ccc44e888f01ea201a0cac1a501c63c8c1c381f71fb200cc7ed8575020f1fb436987132315038e1c381f71fb2034c07480eb1d9e3f347c48383034a3f6c31381050006038a082c57502ba4ba43f640e382ba016c0d280e3032901be0bd806f1f1101ce2418fd680df041c76780331fb601bc1c381f71fb215d43f6815d0d9e1b4c8d1871318263dd41cc8fd5020a114422b80728733041c7678fdb00660e1c3f686cf23460bb60fb87c91fb1041e0748f2303ee3f640838fd508be3f6c7c4857500de0e1c06987c90dbe1b8c3898789096202fc674821982a606c62828f60820f01bc0648dfb1bfa0ea420c8a471fbd04160698094817b3dd4039d49f1fad01be0fb8fd91fba01bc2b48fda80df05ec03786dd238e01cc7e680ef03623b3a037cfdd00de04147eb83b1018a02f476780ef1f9a3e24152829f1fc23f2c8268451214e025c9208fa31e96041c0f09200817b04147eb80bd03ee3f64242838701a606c436686d70f561e245eb41b19f1200cc1c38218820b07dc7ec8485070e06c43ca8793238e1dec71191a3020a3f3407580ef1e463e24767803304331fb47ed4105870e07dc7ec8dfb1bfa0a9414f8fe11f960bb47918457012e3e8c0f087c91faa0d8402c83991d9e041410c8f88820b032406283a9083200bc201909d0bb604121ccccc31b850bb60748ecf1fbe3f841c381f71fb20d847ea803908a6044c1d28e470796090c4c741b1870e07dc7ec80d30962115c2298f231faa03ac7e682a5024901be037817b9e4603ac7e6807383ee3f643148fe11fbe174c8cd406f83ee3f647ee8485070e034c040806f1ec201740d8807280df))) (q (ReplayFast.packedGroup 6 0xfc7a58fdd1fb6002c2458fe10076004c76780350fda1b34101850501c5004e7ee806f1fae002c2418fd9007e10740098fd50a0a011e01f8f4b1fb613bc0378fd7000a3d840b580f9235604b4791403b9fb600fc0008405075a3b3c7ef928b0a0a00840b580768027057c0bb400b80163f847ed8013075a3b3c7ee806f1fae049479185050215004e0058fe1016e3f4c0d28fdb1fba01bc7eb8087007e3d2c00080131d9e00d406e87ed01821b3c36982a30552468c3898fcd203a00ec05f81b91e4615d47ba827d1fb20edc43a8fd48027002c7f080b71fa63f740008dfb1bfa0424026804705460aa47e6901d002610bc7ef4013807e3d2c7ee800b1fc2000405b8fd30212013402382a9203a06e47ba80fb034a3f6c7ec8015085a3c8c0098fd4809b3f7402e81b0808f02dc7e98fdb034a01bc7eb80872502468c3c3870d00763c8c0028ce9008e3f6201dc1a5007e3d2c0028015052e0e7c0e482671f9a0e04164400b816e3f4c0d28fdb00de3f5c043803f1e960ac40058fd5012a3c8c01d80d7002a013403980c180b604fa026c03f1e96025479180d7016e3f4c15881a51fb63f740378fd7010e0134767805b231a218c0d8404d880a00fc0058fd51fba0004026815f00ed02560058fd51fb63f74060809501923b3a04ac001081a02547ec40c1816e3f4c15881a51fb601bc7eb8087007e3d2c0608ecf00b600d406e813fa2161fb2060c00b1faa3f7401f801388320302005c0b71fa60ac40d28fdb00de3f5c043803f1e9600141dd84ef01b63b3c009800b025a3c8c092813f08a63f6427e841d115504fe0378fd7074a00fc7a58043000a0f243be83f9023104b622c9238802701bc7eb80871fb602dc7e981a50562036c767803f1e96004c0928f2301ae11646e49280824b10148af401380de3f5c0438fdb016e3f4c0d282b101b63b3c009810981ca035c7ec80f59e46011e5658fde802701bc7eb8087034a0ac406d8ecf074a00fc7a584ef008600148c692811b221bd43bd91990e1a0f2422884591e46011c6048267073e2ecc7e6801320d2095c7e540db80b6102c06e910b00c102de7ed8fdd00de3f5c01f8f4b000206fc06d84931b1a3f2c07a8fd5008613bc1d280b71d9e05bc02d840b01ba018436686cf238e1ddc35f83c908b23c8c04487171fc2296421e81a1034614847ba8f611a9e04241ba8d3c816f00fc7a58fdb01ea3f542778fdd00de3f5c0028001016e3f848c487171e46022c22c923901f63dd205bc03f01ea3f740df800101b6124c6c680b7218e343a05bc06f1fae3f2c2fe8fd500023f347ef84270e3a3e8c729873504b2183405b40f581b601cc7ee81bf0002036c2498d8d1f963f6c0378fd7010e00fc7a5800501ba03d41d68fe10a0a0aac79d8f6081eb037401f8f4b006a3f740df800101b6124c6c68fcb1fb61fb436791a301ea3c8c04987e104ce35c47e640f58002022454840db802a3c8c7ee8001011206fc97940c9807e1014060c15f235501be01f80c91e4601bc02380c11faa11b420c816c81830ec424b80db1eea03047ee81ad007e3d2c07d80c91e463f6c0028bb30de2039c0bc8521088e11a47ec842d1f1101be0608fdd01923c8c215806f024a3f62060c0f51faa3e2401f8f4b1fb6036c7ba80fb034210b40608fd881eb03240968f2281b7036c7ee83b117a5036e09f8fd91fb600142b48f89034e03940e587110f4a05ec7ea80f501b505ee0728569000a069c0e587110f4a101c06d406f9d9e0384037413f8192541479140c99fb600fc7a5809100763e2406b817b002a3f740648f750a62419c7ea84ef027e3d848f6856524fd04fe298813e81933e240bd8fdd002a3f6c060c0c1037a03220bdc42b02f600fc7a5803b1fb6001400080d7034e15ac682801508a21074a6d417b9d9e03540374125a9ba106c7ef406f9fb63f5c01f8f4b1d9e00d4002806f1fb2103403486d30eda036e2b4803f1e960014276851e80df3f6c7678001091e01bc263803f1e9600d4002845108d211947918fd508160492037cecf000201bc20a8be080df15947ed803f1e9600d40028fd5081613bc6784015807e3d2c01d8005002a01bc07a80db1d9e0494228935281b7036c00a416d8756493c854406f802a001401f8f4b00763f647ed8fd708ae01bc76780db800254b2037c40d024900567ec8fd5002a101c7ed40159fb23f54002803f1e963f6c3e486dd0dea036c2778bb3002a01ba0afc50502d504b601f8dd3000200fc0af805308da0eac1f994031fb23f6c047908b02da3f742b48485025a3f74303803f1e9600146fd85210ac2260c4e88a611b563d840e0816f14bd05b6236946482bf374c6ff40f5880a0eac000815f01ea2f847ec40f58946101401f924d01e9057e202800108ca53d407a413faa42353a085cf6101ff00fc7a5925b0df6468c22d924081c7496c7b040c98002458a060c1a1007e3d2c07d8f6101823b3c06e8863076e1c247ea81790a42419a060c03f02d63d847a580fb000a05dc7ea8bb319da1bc205fc005037a05b47b040bda9a649543e3406180721fb201fcfdb01c600fc79180bf000a01847ea80bd1fb23e240c78f750342159407281cb0e2a1e2420380c9018242a425884531fad032600280611faa02f47ec803f1e463e240c78f750342038c2b280e503961c448e394d31d9e) (q (ReplayFast.packedGroup 6 0x8f20d0c0e505f9066e0e68062832b0d5c992418b8b1a43720c4c2111f7105ee20280650b863b4a0bcc4d1061d010e103858705ae094490490c1161a1d3c3a4804308aa1ea48da92c726e218043018cf701b21164158848b035646520b7d2bf1a4901f68d5807d277e12ca0b6c2bd02d707e47c093f882bf08049b085a682830b047e8413f84020b041258daf0e4504b610082bb0bc61292092d0d50585048ea3c862c81ab134c29d846b029d001e06a87f7000d04666e7806282172644307898c8213393449640ff965a4eaa07dc9870a8e25a207cc35509fa135c33d8370801717b400540f58d260d44992837081df1aa49b540e79a260dd400c404d86060cb2000c2f320563b9c8168f371fe20004206804c81c716442e040dd8cee4b1206dc661269d03267c78a3d158e07e459f405f8f16017a060c73d1f7d02fe6c98298817b157c6d340bba59a0f8c46c81ee808f03b402340a7a356295a010c69105ba4d8c71a818b03120974546860500420f9c05392ed13e2272c75040b18c0a1a4433081cd06e2417c1a28018812b0d5c054819b227d01ce06f8e53006e2182037cba50c1e2e9a034c40b081a3b3202ec60f05821f5200bc2cb0422017400b8073012a52f40588fb106620b2c1088073012a017400b94bd016225c47dc897300d252f4058806f0b1616843df87290e7e271c12281db286d01be0a48fb106520bcc7dc88810c6616843dc87d70c5a18c403780b7883e3b1a058c2bf057a26d204ac05d002e01cc5558a5a80e73e3c00b406f8b8a534c36685d922ae229c7d0405f922e24ac0fc8904802f005c2fc83fd0be1005e02f889100ba08441658fb920060cc419482f300de28f40398f65012a059400b8f50812b084480180731eca068c7dc81fb05e6052476f816901ba048c49e8511255a41b2039c30b02c61fc200bc1fb029203e400b86fb107e13b408c406f859622447c8405f91220b2c02f83311ffd017e448805d00de18dc0a486810fe61dd41c49271034a1fbc36287d10fd21ce4957862d0ae6121c15880951be601cc02f88531d3a20a204ac0e5108621145d7406f91220844033c2cb1f6d0176165821112fe1cf44b8897300ba3384567897f05963ec419482f30662052420285c500ce27f457c85e300de1c8c3eb9157049618c436680e129a63e0c90a406780ce2912039c0e5175d01be2f189f70e46460412240678aca052403785e313ee1c8c125808500b6019a037cfb71f72430c59284eb00d3105c7d940678bc629d44fb87230ede1f5c155824b248a4a7c82580e1034a121c5d7405d859608444bf873d1f620cc44b883291bba25cc052871f11c1014e2d682ea809b28a46e1403f8c561774820403b97523e4a00aca4121b2290a005c66f000b387471080a480033e2401d80151e460134000805b0f4d0006005803b1fb215b4072806f1fae12240d38087000a2ebc01d80151e4601747ea8053009a0224005854b007e00046fd8dfd00ce3d840398fe1054a01a47e64073875227841b0849f0ce6176c06885010cba542c0a082612276078c17340678076002c7ec856d01ca069c002800100ce3f34039917d0e22437a039c03f24b63d2a034c03b002a3c8c02e8fd500a600046fd8dfd05620aac7e98fcb20d209f423a838b059d019e01f8f4b01f2002c01d8fd90ada03940d3800505720744388917d24a10176026803b002a3c8c0058fd90ada01bc7eb8005017a1e9a026c00b00763f642b680e500de3f5c244803f1e9610140268fd500860e9422984b10f2a1deca0c8fda809b101401d800b1fb215b40d3803f1e9610647ed80131d9d011e23981e71c0500ee7ed803b1faa01bc7eb803f1e96002c02e8f7500d2021c24481a7009a036c767804700ce14846a78fdf06a22b2c0ce406980de3f5c043803b1faa002c24481a7009a036c077406780763f540058fdb007e3d2c277856b000a019c3d18069080a147a034cfdb00de3f5c005803b1faa12241d2800108761eb4711843709221832033c06f1fae002c3d5843a80bb03ec296853d2476508a026c0b100760134767805d1d9e3f5401f8f4b000a3f6c0b784ef081613f44ac405d807e3d2c01d8fd50086002c002840500d21b4c3b68fdb0ad6399a026c41d009a3d84005854b00de00fc7a5805d01f63dd40da80b71b02353a02ec04d1ec201747e687271f4602ec058803b1faa002c0d3806f1fae00140338fcb055607647f08a930ed21c4c2b281ca80cf01347b0805d1f9a02340338fe105623f4c0dd86b480cf01bc7eb800b091238443b481b50aca27147ba405d80020a8c14f82a51fa63f2c7f0808d1a1101360378fd7007e3d2c92d804d1d9e03fc07a404da1361b4c8be8711016200fc7a5803b1faa010c00581a7000a00040348067080a1244264856500ba074201dc00b034e00fc7a5800500e63d8492d917d21361c44369803b016207241c090ef1d9e0134033403b801601cc7b0803f1e9603e401d840500de3f5c24481a7010e001472d926701ba3f34a7b8ece80e743bc0398f75011606d404a40b78116000406884951fc20ac415582db1fa50256000913280e73b3c06e803f1e96016c0378fd7001612240d38087000a14b4837942322e2039c1b4870d039201761c0804d856e35547e6403b9fb6002c0d3803f1e9615ac0398013806a041a005c06f1fae) (ReplayFast.packedGroup 6 0x26e00e89c6805b1aac33786870bda179c016406f86c60292023c5b50be500ae9df829a803b011c85090d100de026c00e802b071a033c16691c8819f428419283550cbe19bc35586870bce1d94481838d0e5a033c10883b31c5203ec0b890e106b210042ec836700be46dc4a38a011a2612f45c640cf89ba4ad48dd90cf07664252015c6ab0cde1a1c00e818b214243441aa889f064a0ffc32f811105664aac929802b028e305c71480cf003e03ec0798d5f025238bc0ce40f38cde0ffc3b286870bce197c13184d11f0a4f8c28482d301e503eea2d8f590ee103ce110846705520eec4328dd3022a057c62882eb0e9e1b1431884ad199d033e929866f07fe305c955865f0d0e00ac0a387651206179c45a825f28b6033c84a84d90459033e10882e7036245744c5806501923af2015c02b09ba46ec60b9094803b1aac33786870eca0d54868865f21c2033c014801d0b9e03ec0d680f281f70074015802921420c941aa90e10cde197c35586870b9e4c3469090a70eca01ec2f392b5071a09945a080f3a376236a067c6ab0cde1a1c2f387650e060d5485083250cbe03cc0d780cf06e2182c07e91e528b5033e35587650cde1a1c2f380f3035e03ec850832506aa438438190d112060a4ca2b809d0fc6100468980ce85270e341aa8c331cd60ada0d7d0a1071a1aac3818355064a434432f921f171a156c8dc886f28b608842628d930e8e03b4149860a81e71aac07940fb8d560d5485083250e5a03ce08890a10d5619bc34385e70eca1c0c1c681af0149033e4a380fb0d7a3d5204dc04701e6434485083250d5619bc34385f3150e029407990d121420c94355866f0d0e17cc543809b019d03ce04d80f28593152463f42278a922dd2079c6ab0cde1a1c1b180a5019f46e4113409b813600b6355866f0d0e00b42f9409b8d5619bc343836310ae0292037d0a100de434419286ab0cde1a1c1aa809b06c62c8442a85451672487c5c6855d20a5026e496866f0d0e2c142f98a871642144c1678db3137901be355866f0d0e179c3b290a1064a24b41aa806f18a2019404d890301e6033c5c68eef095a2ce2079d0a1064a24b486885130a322c7c59c81bb1ba5033e8508355064a240c4968c5100ca1aac32f82cf20c6295415e834b1db9026e33786870bce1d94628892d0e062c441f58b1f0952144c1df8ee91e0640ca037c6ab0cde1a1c2f3876521420c941aa90d10cbe033c381809b00de487c5c6855b10de157426280f301da294c92f82b70c1501be33786870bce1d9438183eb098234e4408806f0aa240ca04dc6ab0cde1a1c2f38765019e1c0c1f590a1064a24b41aa8afd0136019428983c312063ba2067c6ab0eca4284192892d0cde1a1c1aa90d10cbe457448180cf243e2e3423382c30aba242c4098dcb08e638a2067cb39014a42845a286ab113e19bc3438765064a24b46af84d11ba648bc2e980cf0a322c22067c4d521421aac32f889f116a0d541928903059e418c7148f9f20fe11ac643867f00ca257204dc703161501be33786870bce1d9422883c10e0613041f59032808f01bc2e290a1064a1aac868866f0d0e17cc543809b005a011c99988c2805b0d543558db30d2200b2023d0a10b8a1aac33786870be60d5419290d10cbe011c2b094b70b6a16cc2d489791a42051c70689151f825392023c5c5005a011c85090d10b8a19bc19286ab0d0e0b242f9409b80de0b6c2e284db019e4284355866f0d0e17cc1aa86531b66136426e865b0cae43441928a870cbe026c51084f528ae17043b886cb06e213fc90f409ba1a21aac85085c50cde1a1c2f983550ca636cc1928a87014a011e90f855b06aa2e349928c33098a026c02340cf819e100a176c60709b613745308535005d0b6e2e286ab0cde1a1c2f9821d005a2aba15bc29d099e0a4a037d12706c617b415b806f05b64284192898b1952045c5128cde83171aac32f90631366429c006406fa1a22e842e290d10b0a4af43db8799014a487c2aa9389174e2e445bc806f03150b6e111866b0b0a4af43db878f0b9500b685090d1005a0d5419290a7001a1cb487342cf92061c1215bc2b716890b2654380a485870d54850832521a22e340cb8f0324261f8a15bc60f0b8a187c15b90d105860b3c7f342c38d564284192860f0b8a187c15b866f0d0e24b486882c3171a3c0c16482cf84462b7a164cf8b02ba3b52161c92d16721464287860f0b1a2c2456f8b27074e342c58c42b7a1a208e215ac6eb08962a3a154c4f701490a9690c8be285470bac5a2429f884a0a6e3d084fc853348245f142979fda2d12148c5d9256509c63b787d7165d0986160856715b9096637b81cd0595095e1e087fc84ab42dc3f5914705d103560c380d4847b159405242318f7208041fa421982e6357c0e78a8683f707cc08a878500c507de7a4806281ab03546d84073848601ca065c32301950186205806083cf163c52741db86ae0a6a0ecc3b1092e4bf43e741a1916e0682025c04b126907461ca9210839f0f7411841c987260d0a0e0c16510e504ee1b7813b07da47020dec325103d06ee1aa86ad0292198c6a98d5f29a2160440f896712160dfc1968dcb1c420e1499285b30e0506c61a8869322ba36cc62841af8d5624420d6c691005a4e820d5c6951355025690c81f3022a02520d3c3511f5250320d1c03721ea))))) (q (q (q (ReplayFast.packedGroup 6 0x13dc08f8357017e243c0748111113e009a088c4d11e2503a668083a9004d01de03b80e9033103ee05f90c3002a000426890e30d22192434990a7001a43e44a6837923624f4428486e50d721aec38b92a703521bdc2e3881e8113005400084d10cc6007404486930d2a19541bc87b303b20032044cd5f2186374c00084d10cde0ea408f8357017e243c00a8663011253bc07d8027185641fc89f80ff03ce086205fc4d10cc6022c6e98127023e063c05f866f1abe347c1d48089005e30ac34e81ae817f374c0c7811f024e022c8618015000213443318105022219cc2ca80bf0ff2028473c814505ce078c83f8041246a181c8bd8d5e817f0d5c0008dd3031e04140458127023e04442ca80bf003204dc0a38693175239220a3c08b1ba6049c08f85950ce6063c00084d10cc639e40a282e703c63c3a0a2c08b024e0ffc89d4137a39e0de419e8e78817f06341d080be8223357c6e98127002a044470683a920e204bc1f74111a1860004909808b002a3ebc2938870820b430c000832c81130d5c09b8015221a1c0a03acf691dc60554813403f865a40aa00ac3fd007e00040448015021a357c1ee90c30efe187c1968a9a802b374c30f8089007e357c1ef83dd21861014000826702220acc1638239065a17c403a902d205e3b9c3bf8015020a3cdc49487c48223044401f8d5f07ba051c0a28cbc828f022401f8d5f07be0f3c8618d0b00020d5c0a79385031e050c19683a0828b357c1ee8001173a044468583bb0cfa1fa43dc8c6a82874a3c14e4111811200fc00093e4811300fc8618001065e357c00c877f0c3e105c817403b86f200ea01fcd5f2186000400e80258cde105c193868c8047009401180fa804f00bc89d94ba800313440a3818b0002430c00d8d0b1abe0f3c013869120f200341fe86910cee1f6c01f8509063612740df90710ac62e34198403f80b219dc0a181bb060e08ca00dd0c30cc6134433b814701b6000400d818b011200fa025c69300960282044c5f500df0cd430e403f90fe260200dc01b004f198c33b800109a2424406d93990429006e26883ff080213dc60b84d100024e6434b90c301b60d5c1f780270036293425d8d630141009e26880012732036c1f78c170d22009c95384d10d26430c33b835709f214240a1806f0375009e26886951e12289a000d0c301b6051c33b84d10cc6088400080250112009c9ea865c800308840888d5f079e13444418dd3023e05140c586770cc600bc000909903d20cc434b923d0141000626881111106357c1e78dd3023e00bc11081451a16062c0a3867706ae198c0f585092a16105c1fd841508324d4c0bc907f06624b14a808625007e0dec2f48000807f0a54965803f204a28c20f5c1450316051c33b85051b8105e634981bb001a39dc12741459ba6088406d8147045a33cc01381111a1619dc268866302f241fc0a28561077241ac0c7855f0b91051626886630cee08b411080db028e33cc013811102f241fc71a81eb1abe32ec6858943028a0c748a9907106e647941fd8b8d06d50516331822d0cee04440a384d10442036c679802702f241fc71a81451a9e29441fd80d0845b0444685867706ae134434b86950d2220d427c84f727b6003408f8e6906e626c4923824f037508861fe81119ba6198c2688677028e036c08886970c120ed49d584f68223354c0888d5f06ae20d406d814709a2454c1d4849d220e0fbc11086950d22305c95381bf144d08865ab8cf282230d5c41a80db028e19dc26886630286357c02b8111037620f41f79173005d06ee34890a7014247d400641afa0fe48d206dc0db29e2194497581cd0d221a4c303835709a213dc1eb93db001a06bc03c83070802454c35d81bf0976268a03cc0a121e601e20d7c00d1b7a06c405090f300ed062e6af818b07c60f5c1ee81af0d2a1a443a092c327b606c6006830721cd06be0c580db8c0e357c0a3835709a233cc06d85b1106a073a0c5cd5f0cee062c34a8687035e02a468f41af882e1c0a0c5c14709a2198c33b8d5f2962374c41e801d2946225464a907f227e4eac0c5869d082e1a1a0c5c3570cc6134433b8dd32946357ca588147107a007444a8c9520fe44fc9929235031e053c9dd4147828e357a0b8c5f30f81051e6a982df05c21d5c1d4802e822346ac508807681f7438401740539092292402940f3a256181403e406f8f42033c0378758819f05d452b409b9cd6363c0e692b480df05d491b93a30331014e75c815d1eb9010e1e89366805b44148fc401d803a00b40218a0f237249e2021d0d10d5642841928043014a282c8dc852e808719bc34383630e06179c543402d8086026c35590a1064a007448390d10cbe00b4029806f1abe374c1dd8115037628b45008a310bbe2f8a037c6ab21a2197c05289cf1436287c90f82d528c2157450289a080a700b485083550d5619bc3438325120e434432f84e300a6487c42b82c310de029c2ae8a091216281428980c923ad014e27180a480871aac33786870aca01bc355866f0d0e4284192801d21a2151402180530bce2a1c11e4053a1420c944838a090a32159438183eb0942282c253894a80871514850832506aa00744838a090a320b3c2b2809b0d56434432f8a011b66418c2568053022a374c4118a1f143620944ef80431341014e029874f014a1e0c6af83bb081d) (q (ReplayFast.packedGroup 6 0x181c6398cc5156e12a430782bd0c5e1f5c3ec87cb0f021ec41d1841328be2f6c1df8b9104d64e52077c01d1662307451582c101122614032865f010a03bc65c86a901fe128c2548c7301e609643538edd05964afc145823a81ff02144c28c1d14560b040778cb900ca18c43ec87250f02092c20981f303f20eec55b817d0ca24332078c351264903be25681c715b902b65158089130a01940428405015a2e4419080ef0b863bca077ca2b183a0b046608607198a187c165860f202902b64c28cc1145602b43038ab714fe2cc2056c22305e608dc0bd4089945633040448cb927d200745c880ad183902265158085080a15942568089156e0af496a82cb201e13049eb80a4811312b42b28cc11456021420292d5183a0b04044900f10324afc2b18c67172208e47f140898aca10140e684c0810f018ca1d82fb023102160438085198e14441364085810e28ac0428b91011202d665f8081192e2cc416a8dd31abe04541dd815e811328ac00e8c1d010e02145c88089192e142c65c86a925863304056c05d198902268618086810b197c47293e90ce20c8c04240879456101447289851082019428e8519192e331c65c801d0d5219bc71092db1abe30740438cbf25864f5c2d583d71982299451f82c117b60be45c881b1039d021e96d8c1d14560c9c0008b31025a2ada042c31319721a2c285869512aa325a034cb3105aa0e042cd8ab7040e28ac165821113e605b40348fb6810302046638b3101074edc51540819662020451584e30402020c05284f110ce1cc4660408189c631141e1808103e6081c55b93870c12197c1ab913f219e09342a28cb90d524c948ae8cc51b9a04c498040818cbe0bbc04040838cbe3d54040cbdb014a200c354915c80930a0c94b40138d5a21ac41b8812801f02a461940038026000c0078381003223e46cc87cd0fd61ebc33e868122aa0eec6af80a511ae150428a825b06be205a009c8f90006004c3e687eb0cfa1a04477866711e60124464854311c6151c64d88e88093000c98c93d7116e144446b40138006003c0438081010a23bc30186330c7219f43f4873921aa367c426885d05d207cc0cd400f8006003c33e885d000619a443c80490006199c479800f114a1a04445869305ba0bfc009881711de14540e188d680ff000405240498222000c0078681022a13b46e988d6802720c447c82010025003e452800f00920d4c001810d11de01fc35688e90a8e0734464407f81de4432024c7e921aa213442e883127ce21e2010c34d145e0292007c0030fd21ce44528081010a008402494bd001e2072024c7e90f9622940108d99108e01246dc88dd0a8200ec46840498fd200843e58d990eba020c5a240218fd223bc02480210fd201245a240218fd223bc33080890d2602b447588470042417c4734021800619e403f85470a7e230401088dc815b1fa439c8081010a09cc15e882a81131d74041d2cf110901263e5875d21aa000c03f8087010a3a0430188f30c72217441892cf27f2222c426869305ba38d41b7825d111a272446b85412222238a009cfed1c163662007c2bd04e5000e47d80ff0006003c1b8800f01020214452884d111604dc42e400f81120292001c65f01fe02b400780b50106021c04285650d52000c1ab80ef20c64c940788285020e3ddc0c78f4d1f1a01247fb8581080a056400981cb1dae1c4421186f50a7a3fca078c65f0d5203bc83180f126a63c9a078c6a90afa020404381071e2e0d5c077932505063c7413f8f2f04ce1aa40a28f391e2e06e404080870aca3c6c78585810ba2363412180f11d49051632f83651c960cfc3388922820f197c35480ef20c64d4a077d18523961a4c13291e680071aa40438081010a000c8c292051a62387c88f8f7f0afd000e07f800280931aa49368f0b225d000e9368145028e03bc25f86a90aca15f48a0814f0206063c0018049084e108c841868702ca19348d74003880a460c00180b5010e020479f8f1b020e3a920a7c6a5033a21d4a5a90870c1505160a380ef264a0d44936814f032205a40a284271c4105a61a88d1d1a9d053e2028565029e064c60481691a3a42a20b4c0b50106021c7be8f471ee2004c75d414582d21f8c0a2892c829f020c040841b1e31051e3548e1501df21743548147264a38840a78db3258616cc07788f31abe062c2a485431195053e0408085029e11442a48703119a20ec45683c128e5053e0a787030319053e354865f11de45740a7884c831b020404288bf117220e445483c328e5062e04080851072224c4608d9f0e6e506a0a7c14f10fa37cc39f87df02f31aa4419414786a221340418081010a051c445414f810602040428147a59e43043b081f908aa367c4104145810202144048801100a04de967876108aa367a088c75f259d03fe00e88fa81f700ec05240e9814a03a4a5e8b3901f60eec29f8db1166103ee0ff94bd10be198c8b28b430a7e2cc434884d318da22d2074d4bd24c102fe33c801680ef0a9459c40418d2628e201dc4d109f203a41ab8015218602fc268890f00ee02240008041065e00644c9837917524064770815d0075010626884f707520004074889f017e134427b80fb023e022400a8663022230ac02080ff029e53ac03193c6822319cc2688357017e243c08f889f005e13dc00a80892392149c62140e989a2) (ReplayFast.packedGroup 6 0x1fa486a818d03e607e403181cd1529063635682f114c6045409d8c8d0d12200a03fc0fb00fe314462c818d000a1fa486a8193014a0dc40cd88d907c6065c0f7853f1b9e3d6c5f1419b80c63d6c5da419791b20f8c0f78dcf03e648246d88bb8832731640c680050fd21ce4052807f18a219844278b3914962d148b7853f06e20f8c5808ae303de0cdc1288dcf03e63ca413a80910ef1063603f8c51014a31645b78b09025b39340fd8f2080ff3164096807f03fd062e5dd8c5080a30734356821d155e4704028808482fb28645044171830e2944a7e40d981b209bc16240c1842203020b4c28708b9056695a845c829f0d542df886a810f021c9ec414d8cf2480a0a3c299167104e64e1920913cd04de2f1827082634c4c64a4125824a163c16e83490d2619840b88fa6824b082c09c411d822e000a074c147164d001633e8667026e00046af800511ea2b245a194bd19ba53c40fb81cf1b7a16dc0374005826e357c1dd8dd3022a000433e86350c6604740028ac70b3e1efc3a8800105d6296a002c11d026e1a040028d0b218603a4a5e820918a103a6496851d1611001609b80e9023a04940028fc5297a150c64141259aee0ff49d6411d826e4f5ca788333000a04742a18c36823b04dc340851d0a86430c4b740e9826e00040748131023a0492098c0e9026e00043408517029a0ff4098414d81d204dc08ed3d706664eea074c1370002134433186810cfa199c33288f51592334c07485170a363374629898d03ee43ac6f39091023904de33e86670d0204dc0a69380826f05641ab81370cfa199405283fd07fe10040a7860703ea05a4330858f02e23f2481f8c17039a39dc0bdc4c520e905a626e8a610335053e052814f000a15040b44171841a4bb4031416ba2fe0baa0b4cca902bf288c9db8b2682b31a0433e86670cf21a0c09b867d0c6a1a0433c814d029e001440185410a86305455682bf14462c9c00b816b03da4c64318840d187d053e340835f07fa18f20a6c67d0cce1a049c68cab06be051e2a08004826f04dc0524145a712203a09bcc2d0d0218f433e866707fa4e32098cc51025b03a454a41258dde333a088c663212229f485e84fa809719540258de0820f0d5482f8197239628ea07fc1f304aa1cec4f78069057a4e3c2a1824d191238d42918bc88007000c5d740f38006529a05ac0031c9d02b600186b2811349f454482c1135d020616a82bf19d64ed4040408790ee076a042c607039a0532041c741003a0c9a040c19f208d01a65158083198e01a4622808102e632fc598800517220b5410093fb198902060418cc700d2311464b8081010d00160418cc7000a007460e40059662020c6638069188a02146608005197e02042c28c9714564af4160872b0f7204543eb8e250c6221a49dd40058106331c3388069188a17b400240858106331c0348c45010a021e0058cbe810b01a46228083198e219c65c85eb062626140e38b310702166c51582c123be08043b7834115ba08c4251931f2775020e5988083010a50b455b408380d231140428ab7010632fc044825b0cfa1fa486a8087192e1ce472682f124122e4408a811717b626141a88c2d033a30740488396810f021c9728de68113020c65f8069188a32e42a294f1192d02160428cbf039a200c03480151889021615380811c9a325c0008b9080d328ac0348cc7010a32fc9db8b30810b01a466380850d021fa486a8089015a07cc9b28b30815b02245158069198e021434087e921aa018c59893e701e502260348cc70112018c0568cc11456021434087ef0d8a073455b919d2161022659880ad19822e440348cc7010a1a043f490d503e648245ed80891c6a13346624089945601a466380850d021fbc3e881f301122614032824b05823072044ca2b00d2331c04286810fd2435459881f324122f6c0568cc11722022460e82c1145601a466380850d021fbc3e8824504362e443f490d524122f6c16e86670fc902b65c880ad166228ac4c2806500d2331c04286810fde1f443f490d5016a07cc125920917b61a4c16e888d0566239416082bd183a2adc1a6820b05d902d62c78069198e021434087e9080a018c08c8411192e0eec08b84f31e2218ea056cb910cea17145158069198e021434087e921aa03fc18f80b51662018c0e68ab7251202b207fcc1d166228ac1608069198e021434087f30eea1fbc3e887e921aa477c91181a501de07cc0fc806301e7073455b40ef848a48240ee82ad06da094c11740b583e601a466380850d021fa486a8b3124122f6c044ce3506de0fc2034c08900d2179c71080a5011201a42f3866d262a50bc6398547197101a65158069130a019465f801d01e501a6044865f1456007460e82c1016a2e4407786a9258632fc59880690402214412b8bdb0f1a31ca077ca2b003a307405a8b9101120b0432f8085080a32e425680ef01fe38f4808900f0bce1a142608cbf20c601a207fccb9095a28ac00e8c1d010a206495f8d550ac6098481d40ef9ffe355481340b59456007460e82c1010a4fa41918fff1972355444c40899456101404480ef00ca261405a8b91064605c205aca2b011202d2077c089197e28ac66084050be603bc65f832101e7307409f8b3081df2e445988223024a080412340ad9d1e2f6a044ca2b19820214044898500ca02b407786050b52))) (q (ReplayFast.packedGroup 6 0x455c11485d31c89013e0228029009e018668686291a2e174c68d404f808a00e4014804f1c0e18a470785d31c25013e022865f0072014c02780370b8a00a433094d70e36455c8d186cd1cbe10142fc8e870212044ca678e6e809f00a46f48629009e37ba029c05300c233d41208dd480c3090c5374053813233fc6ed823f1bed013e2e98df0808b00a432f86610be23a1c04c8e410c52187c74f40398052026433086a30cbe1a8410d80390be2426468b8e411d0e01140278def052a090c39e89a9134e18a4535404f8132198435186a103be04f2022c66104ce084404c8e411bde09a47134039807200a42ec85e11d0e18a474f4039813217647204029892203ac014841b1d2100a6014810301d6101403080390132106c20a8e411bde011412180df00d61b34367820322ae468ca6b8e0f00a6389c0398435009e3a7c2fe8e7c80a737bc04c8e4100a603b40618d4280a702346a68bd91b16014c4508da8809f026420d8e4126a6541422880971a8500a60758405007210540228103083637bc04c8e410486037c03586d50d821b3c8d194d50b8a016c03086430c8e1a8c34d86a1019a0fdc2618121021203b402780d9005239f470783a50542068c0eb80ad05e603dca81802f0702344c0f882c504ce448a084cdef0132390433086a30cbe1a8414e8d43002e1cf44078451012d036604c8e4101be090c0148e0f0542068c179950307020b1406c82672956350a014c645046a08e40148305252246ba081c65f0cc2345c08185f081d7198432f85f91a2e03ac748406180c2040e08186610cbe25ea081cd171d220ff4075c6a30d361a8403f811b026a015c261812080c3026467e8e411a2e00e46f782431cca41c473786610d461a6c32f8dd1073a018436a86c10866099c00b406180c23a42022c0eb1a0e011467a4039826604dc202812f03e6026433086a30d36197c33186a10836535468b8e411d2200e40a181212972383c72f86cd0d9e1b5410191a30d82052c73581010206362c6d481550ece04244c9414b8132390433094b91c1e0a8412080df02960e046ac82c48297080c04c8e4102c2362c33094b91c1e37443dd82f30482037c0a492431cca22846d4818f1c96350c3f08e26828704dc20d9506827b41cc10841379ae601fc68b811b1d2104d63308663082a2192099c0590132198435186630d42084443f8d8507e611c40a1412f8cc2197c4bd8e548237102c73740eb807200dc6f24099813203ac330865f2989026608d8099027a03ac34d865f0cc60ff4282857d12c23a4204cc12f02360264075863f0c8e0c6c1c694ca825f03ac2ec811b04360bcc04c83810566197c72a838d063e0c2c7328dd11b1606940978993120e04d4002917d0fde1c443e88133049104be351869b0d4205440a58d171a6e048208dc0990cc204dc0868b3f1742186c04c889f023603ac09b810d0cc2059c9ec86430cbe117489f9481298e1ad424d812e82cf19843318ca90ac2150403441378cc2197c09b8e550bf20ff407541378cbe19846708b47148a080404c811b058e03ac323838d026e554c7fd8be91d7e339a09bc6610cbe53146f7411b8132197c08d82e50cc2197c670411b8cc2034e0868ba1019202d67268b3e813302d406992bf0d421a8c0fa881901d655346aa926508f20262069c65f0652198410880c91bbd02d617980eb0cbe355416892650a4a034c04c83fd1ae637447438e550bc20cc4182830b1d3e05247328d8b090e0ac405a409987fa197c330801704ce198c03f85f91caa3a1c6a18d17066210243a581491cde059c04c87b481d7198432f85f101d6197c30f877f1d3d03be33180a481d7198430f8e9f01d609e46f780ef01ea183c5a28201045503d63078cde81df187c74f866101de03c64928cda81df09e46f7824d0cc6187c74f89370d4207fc00287e90f721f2c08d9155247e36541dd8c85085602cc23e40eb8cc6187c74f8937019a389c0758ce30cc22494331893703fe00143f487b9247e32142fd81ff000a1fa43dc85a103e645541dd87cb196a0e3c56494bd15d503ae3078e270cc2337c0ff80050fd21ee42a480f101d632246c18b2281d7034407780eb1a8503c62b08b2281df0aac06880d30dc238aa066c663011a023c06687551c4e39f43108e9f0bfa234c2a088de810314fc034407f80fe0074077808100d2150401d8c3e8103020403f8691032a03ea077cbf901de2ef404080f500fd03be54a8b09141229ec62b40d58d2603c2040cb0901de1a9434e8697026e3144886808114f22fd406a817d1755035609b8c510c0a03bc0408beb0a8615245f780d5182902063528697026e314434e910d152a02040fc8a08810306043528697026e314434e910d152a0afc3028c3718ae06145de80810a86062e0c3806883031a9434b813718a21a748868a950c0a30dc5b78a0903f2062c0c0854300d104de0c68a9501de2fe403f81370bc631340bcc7d702f10636304859b18ae30dc0c68a091d7e2ef42a188a300d106362a48c3e8317315c5848bbd14322a52077c01d00ff2c2462c818b18b201fc584856518ae063400c8bf905e600143f487ef0fe6282486a87d10d8a1dd416091df244618b431890d9034a03bc30992a30c2207cc2c78119034106363568355031a04b47268c3f03e615040318aa100d106365b780051412) (q (ReplayFast.packedGroup 6 0x43400287e90f721d4c7c78fec807b4a54034403785720d72019cac11676286451b402f967e2b1c50c8a3c802702d45d0400f8d5a00bc007860729d6073410e81030066004c02891ab0dce246c01e8287006e3ac201ec01d001e53ac30381cd00c600cc01781030d5a087400991ab00a20d544c980a10e5a372a019c6ad001e08740e694eb0c0e00740198f0d00c6249c0424033801e227c3ff94eb005e041c0ba82870079003e01991c100e2003c00e802f1d62227c5c68493097e0122038c00f0066007401791c11d62227c6f184bf096e01265b4832c807b3ac48e0802f0dce246c01bc6f70b8e47fc90f4033801e227c40f921f0aba0742007c01d005e0d54481800f0066027444f86ad065a00dc8e08f0b16d100de007802f06aa240c1468921015900ce75880a1051a033a007c03b003a003c01783550d5a04bc22e83eb033220dc48189930bf2205445d902124260c34396830b01b20c048e084d9088a021a017c6ad06aa06f4861802f006e003c019881500da117418f87e7073605a414480ea806700dc01790c3001e0fac35681bd029215941338355070217e47cc8e71015e033c388870f238e468c0248c331e7a035c049803d00663f0c0e08eea809339c48af80c3051a3bac7e18d2b201900de01786ad0c0e53ac0e6821d0206004c028809d014600dc8d8817a806f0c7c03c402f971a00bc30394eb0ca23c12017c037243e2e349c48c2d096e12fc86181bd113e0d5403881ff02b2117443f875b288200bc0f281df009206cc32484af01ea25ec2f28cdc80930d543ad889f0d5a033c0618049051247dc8e091b9029d01c63fa8ce0806f05242b28381103e2e3425f84050d5a10540a180710836099c7cc8eeb0f8a2a5c79e803701863f0a038c1491a4e01c40b18cef1ea63db47cc925b249202ba0a1c6f91ce201c467740d98d5a108406c413d869e49a209dc607069e0b74105825d16c638d44f6413782ca1e82083c3572725025604a9208800f001c0834135800e06aa099c00703b104be003886e8253001c1bf40fd800e03f2090c0072129046e00391b28227001c8ae4109800e30aa081c007090103e600394a281ef001c83140ef800e3332076c0071e5103ae003925e81cf001c83e40df800e31b206cc0071b45034e0039292819f001c70440cd800e07a2062c00720fd030e003828e817f001c35340b3800e1972046cbe9168e338456789b719cd0086059814d011a19e40368097004201fc19680b3066a028400c85b50b6e02b480f86c3052245b2056c00720bd023633c8097065a02cc056402180fe008428e89068043006404c809703e601b44e380bf0d021fa486a9209011a00849a88b4a811b1a043f490d5011a1a043f490d524124d244a380218d26008205fc1f31c9a4cfa059c07f012e02640f9851d0a221b447268932815b0cd477240a7800e226c10785f703c6476204cc03b2186026403f80a7125a147452d89fb0e5e271a053c06d025a026403f8097003207cc053811501f1029e987851d127502669eb806c812f01b40318097023223dc46c899a812f01b405280070032018c302905f0ca61924328865512f20dfc5c6408d8c6a19a41748ade80db006403680d280e72e840648e4c80db01b4086867900e61174046832d188e0cd401d807f07d61304984408da18601b4052407380da01cca4b80a480e701b40868679188e17e40a6400f800e1ab41a98609006a003c83180a92392275463a91cb042a4f22036c6ad00da043403f8ba10cd219f43f490d500e6320c01a929b001d01ce0868ba10cd219f43f4889f0d5a0d4c2548e7b056647041ac821717ca150c034818714a214e4073406d821a2cfa035c0310582450a030c51900fd01661b7837104261ab48e0835105ba38d49b1844f039202cc0c1813b18e101561a8932280a745fc19d404f895201fa022c3c300fd00e62cd80be806b001c3c64031840236ba014c1fd2249007e0f785910b260fa40d34007800e1a8c33180cf0052001c20f8007003e059418c4029800e457c003801f0502001c3518663014d007e077812f0d361602003c03900520264330865f008a17140038053003e33fc70b8df71d32465c8ab86cd006210142fc8e408063026433086631ada01ac0368ddb006200d40a492b50252355a00fc65f00a6001c02285c5007200a404c86610d461a840278211256a099c839801f03aa018474c80591c0e0a8474191dd22ae1d0c36682c50702015420285f91d0d016602c83fd00fd0166330865f080a17e43a540558cc601ac0368035029204a46ad4053808a00e4330865f00a60154a628d1680ab198432f8241298a383a029c0990cc2011432f94c51c81001e01480990cc2014c10881e1250a099c6c2805900aa001c71b8cff1a6638c46ab845f08120ddc0ad8e3a800f001c02981e11b0a015402c86610422099c9428045007200a403082411c0e34b47008d511c1e117c204837702b618a42e98e9480c300a40308044800f014c942802903c2361402c8055006219841088267008a01cc03086a108fe1984331808d1a7639b42508405000d0236314808d1cde174c739408d82261b3c8d18d751a86174c6a24073813238dc67f8d331c62031408940538132013c7208099009e376c01c8df703ae33fc0148e990cbe014c02285c50cc217e42028d6d0d9a) (ReplayFast.packedGroup 6 0x3234670402f800a2b3a010c005168d006e30283d501c500664c18068802703d4078400d8d260b740594007857a0b045414005800e0064009800d0b1e04640f980370042036c33a80050fd243544cf8081028d003600c802f00d200dc009801903ee07cc003800d000a1fa486a801a801b006401b80070cf20dc4082800c806f004c03c8018804304941b84019800e0292006c00d000e004c1b8813b046a4b02006c0070032004c00680db0149006e29f8146801b0b2c00380190cf2004c00d8089001a181405294e91a160f8c20881c509fa19dc26890f11b1e1bdc084400d80c607cc00c93572776012401c4007801a001c010938900310086009800d0c0a001c1ed822501224ef404f84b903a64c6402a801b000a1fa43f787390d8a016401082b3011247046f1849916d1008602881f904ed001e006801300aa181400383912876128c34880ad003202240028e050fdd001e006801327ae0154302801b004200143f490d5000e262401b80690a822ab4593806d1d1e040c5ea40378eaa233c01b406d800a1144034854101d22ab40ab8c14800f00143f98775001a004c9eb80550c0a006c33c889b21e2363c1078dab1c32077c0768069000e03742a08359155a4a7c60a4007800e30b404d402180fe003400993d700aa181400c809700421ab40568355000e070494191b9243e1bb438290a70366144437e85fd195d016652d8b45057a048a02ac00d039a004a006cc9b0019014656690d91591012600287e90e721fbc36284610c6100e600287e921aa018c0f98a9f163201249fc858f05a603ba006c00d0072003c00c4049800a1fa43e590d519122c64642920921b2506c5e482c1049a38d460340398026003406d8802801b01a400680390a862a7a006c01300c619e400c86ad06aa1d6c54c8051009216d408180bf001a02e487b80aa80a30d543568c09186601440b2881e80a30cb487f40498026018c00c861d015a16bc2dc83550eb62e3490f8e03033230cc0dc8e8921e247fc18482e3116601fa01cc01b0026018c00280690a863f140ab80ff180d00de70c8dab01dd00be0178013006e342c04c8677133e07da01bcd0b006d00be00994f1002600bc01bc0db013100be009806327363ccc348802f0132363c8788338805f4fcc009c037007200bc0078ccf00260202017c039167e337c01b802f00e601645f240138072337c59f80370aca004c0028db90fd22f9486a875d005e02549ce40138aca00e459f8037174201cca5787e921aa1d7400980a9012a2f940c3805500923692009c039006e11740f98012809302f40b840378cf2005c01b8019000a1fa43ae90d50072006c0248069167e02542a08be5195238cc08f8609022a31d417881f3027a433c12e81b68093006400287f30eea1fa43ae90d5007230a459f9223012a0d648888be4806f006400287ef0d8a00e400d807119be320c6148141058201fc86c854319ba01a41ec931c803700dc02880150036026201bc0370aca0dc402480370aca0294a78808500c607cc0368037013200143f490d524122542042c06d006e19e43028d0b07c602ec03f91fb0a2e2a2a036c0370cf201440368085039a181468583e30176026499e85f70cea14fc4cf8068810b4dec01b406d80722702028c23d006d012601c8a3c806f00e451e8a3500da00143f490d5006e0d54356800f00b2271c02480690d2203f4517845d03e616e49048db125a501262a18541142a4f5c511403780da00dc1ab81cd00c6012416e8051030e428c942819880a301a401b81cd06ae181c031820d041607cc0fa806d000a1fa486a85430a8226e450582f1022a04c2024c037039a018c0f98087006e28d40e68c9a806f28d403680050fd2435401b806303e601442c78049010e03bc16982e9138d01262c78c1b27660122028c03700c60144042818713dd014603181f300da00143f490d5027201444ed408780da00143f490d500d2150c4dc920913b902161a891fd176100de01b93d7016201a42a08a22806f271c03680050fd2435401b81f3241227aa01bc06d000a26bc3f987750fde1b143f490d513fe20bc4f5904b248a5054a039219006e07dc24380e5034a0474511406d803201b40438a3506aa19e435683e5065a430c4e380851c2a11740f98e4d27b90216049809680db021c00c803900da2ce40428a2c80db271c057814500d902be3568c8d08ba024e0f98e4d13b1021e00c800f146902164e9812d014901e6a78809880a300143f786c5135e4474521404980d249e45c74039809200ec01c404983fe057c2a08069000a1fa43dc804900a201e42cf84f1007216841ab83bd078e15243e590d521c20d5c1338bc91912231c58c82dd030e0bac85182d904ba17fc10240798a92012400287e921aa18e42c38bc518de1a2408a82a280a301240af80510a923222028c049000a1fa43dc815f21aa455491f84f124322c62024c1ff0072000402881ff000a1fa486a87b9007201241dd859f0c7205aa024c039009201440ff8aab03e600143f786c500f2433c01c8609056609f4501847e80f3182405281030279012603c81ff000a1fa43e585870072014455581f30f72012203cc05103fe2aac00287e90eba435401c8095040227a2038c877112901460ff80050fd21ee414b81f30f962d1401c8587009346f48aa40398072)))) (q (q (ReplayFast.packedGroup 6 0x7c6af8701000219bc861801f001a007426884d52962008c193808300f602843e0869d01f217cc43681210bb244ec01d8379059630644838ec920323eec0308dbe8047000486186a90105007e861801d000200946af400d801a430c0b9866f00021344542400d8cde4b0c2f3858f07fe1a7434a869f1ba645e42dd85bd00463e7a000c033001a007c2f390851abe003400f803302e60a7c2f385970002007416583e907ae16dc7068d15062a0ce200fc033001a19dc00084d10d0e1a7434a869f24522ff46af94b1004622340e7400da18600cc00084d101ae007c6af83dd277e01240198d5f07c6007c00680011ba61ab44af811f113e347c10f404987c60f5c1ee811d01721bfc02480db0b1e037c891924b041e02a403c80bd010a07e47d54049817217dc77880650122151c024401f806613441f48dac801b00340938033001a0fa427e400d9ba6047c861804f00660004268800d11b250c405d81f30662012c053400d806600042688059001a340400f4059800200cc08a80591abe4aa41eb806300be0ce2031c6970d2a1a644af80ea80bf02c405540598072000486180d7009e00cc33b84d100b2130405c88bd021a151c071809f010201dc5f1811b043e1d3c1288ff508aa118c6cf404fa9e200ce03888f100e200040278a5500c6007457b80330d52270415d8d5f291a19dca178dd300ae134416586f7012e022a019c07100c600740278af70002295459c8d5f0126265c4e0925d0ee61b146e98371168a2ba4047911d16ae00ca027c0711ba6018c6af8093003a0454000808d06e2013c165889100be0622027cdd300c6357c0498001011a0dc4038801d022a013c108842500be1ba2027c08d009e19dc26880010222374c0318d5f0126015c1b88071003a0454165889100be3ec4342808b017e2d5c04a871880bf224431b8dbf00be071c71c8072809f19dc26880010222374c0318d5f00ae0234038801d0322022c5ab83af0be6342c02782cb112203f404c853f1b7d02667b9852b1f6902366e980631abe19dc354942f011a025e5ab89410be50256685860a811b000403186a90422357ca468dd300ae134404580c90dd1022e33b808c80e301c42c3808b1689024e0658092811b02cc1d48e18811701c431c8dd3022a0004175874f0f36161c6af83bb11fa169a038c001042201c46e980631abe0eec00e867709a20b2c0458093011a023c3288b57075e166406680950f4217cc3f889c6812b01c40468d0b24c1023e0318d5f09a219dc047890901661a5420b87b2811f018c6af8093125a2ce46e9867709a21e84030870501660b7c45a8702811b374c0318d5f09a2000400e83bb00e208440458093022a023c395808d031648542cf8f2b1331024e2eb8313082e04d2047c4d10002374c031801d1abe015c03882110596045433b872b120e0234071803d01fa4d1c1d5944101be0314685846d08ca187c2f9810f09ca01844d2408d9abe0eec00092150a7e2692045c2cb022a022c04780fd011a4f0a038c0631abe19dc354942f00e2250438140718002018c35482111ba64fa408f8d5f0cee50bc21280570776007408a84d11a161e74165807110be02361be84b5103501c61e98d0b1c32034c0998d1480d3020490a8b3880b3026404b8059012602540e382bf1c71018e000800f011901460028051015e0bbc054404f81fe51040344027809e18c2008c02700c61504008401f8cb2007a013c01100e24f5c0074019865a0302007c00f06e2009c01b80188137031c0bf9140804f1a4c05680268033003c00c860b002100662a18097003200142a18039040e15049d3809a806f1a740078036803743c400d4019801e00ba008c18b001e0d4400886570cb2192c0734011802203a407e4011813a006434980ad06a2003c0088069121a066409883512592132c6c64011813a006400783510cb603b485190af2782112455284cb000a066400885c0803303d400c409d801e0dc2013c017001f00ec007818b0a82018a007c03b2392003c2a1812e803303a4034400f86a2066407d800f1a02028c04e801901ea03c40684019803201a4076802682630d448518347037e390a092c4c101720494811412f8a82026a02ac05505d504b6077857c80e3150c0384125a05214b47bc4123a34a0cba08ec3dd0b39046634780d7023205dc77389292059046634780d70af6141449f410d8a7e150c049400d8cee003203fc40509610196032807e8213144c03f4107895a01fa082c40d00fd040e285807e81ff148483c40698a6e01a207ec53b00d103d62ab806881e3156403440ef8aaa01a2076c4df00d103a626c806881c71a44034404b8c92012a06ec699059d032e96a80ca81b7163c33a800c80e729cc0fc89e48087010c039405585ae0b5402a40d980e215240314005800a3382046c0050119030600280c081af00144c940cf800a3392061c0050e7902f600283168173001425540b5800a2ea2058c00511a902be00288ec8157001446240a9800a216204fc0051841026e0028c648133001454e4097800a2c5a04ac0051809024e0028c7a812300145194087800a2912042c005105902060028abc80f300144254073800a2e62038c005191501b60028be880c700146584059800a2f1a02ac00516a901460028888809300145094039800a339a01bc005071e) (q (ReplayFast.packedGroup 6 0x640148011006e018c0178ac7155a247400581170212005e7a7801700f500be000802d00c600dc0118051003200a42e2801103f200e4108898b195200d40158117005d00e60008011003200b4028806303f2008c01b800b00721d3c3b982f1007e045c0259245014a520c02f807a807f00040088063006e008c00e897c8073002c3e886c5049601940398990805b00540008019005200440318039007e29a401682f914ee32341f0403f800200640088063004600dc0fc8a7f003a2e1a01ccac714fe2e82017c2f11f6e435405b876f02ba0e22014c01100520064000804b0b8a4d643dc87d7126e5152014c011003200bc0148117002a01447b18947022615244b740298002008c02785c50b3600d401480a50a92160425c8b78805f004479880188053004400c8585040201e47fe8223040219ac27491f10f86172a008c0190052008c008803b168500a60118011005e00e4011803f0582171401485f328a200e40078b390b8a00a401b80571d2e016201cc60f168900d62f980228023004459f40298046004459f8001007e00bc01d8b2716860424496805115be01745a24011807e008c01a80290072296c5a18011001900a60268045007e00d403a859b0042032452d8ecd020a00a2026c001164d010e011804f01ed00d60008043004600d401c803f01022c9c42d8b4323f21efc3dc87750fae515430b86310c2a488c8ef80e501e61e242a4854500fd010e000803507762c9c1e28b19000209ec0524035800200d40228b26806b166c0408071125a00040288b27006a040c0268b38806b008c0278061006a03dc03780431cc1018600083eb13f640cc030900a80e300045938023009e166c0a48065021230e406e80711dd100a688d92b70051020e01c802281030b0401f407d800201f2026c541009901f62a0804d0149007600e82f109da13c47db887b2015007600080a50e9e1b1400e8630809315240244067800202940338227000202940338b8080f7019476e401d8946007203cc2f526c9005e09b801680ef43f400b405180a2005a03ac2bf05822652039c60f216101c607b83ea806700040254007800e26a415f803280df3c0401f401580020052026c04d0259013e027801680db01346b091070af101a600e800c802b01340524007802a001a002c0d50009019e540800480c700540444061802a05ba02fc93100090166866800480af0054a34405590ae0012029d3eb000901461918004809f1a14002404d8d520012025c0151829012600a8c00808700541bc4041802a253a01fc01515f500f600a89528077179c00240398bd6001201bc015059500ce00a89f8805f17b4002402d802a2a22015c0151851008e00080230149002e0058004804b0054193801680473884002401da4da001200cc019003a3bda010c015042203240448066803f1504077401d8032489c00280150d5200749618a410042008c00f807d120e187c115870b264a00045118357021202241659012803f00744b6801f1445007600e8a3c804700544ff86090c0a26bc0648a43147a522c01189ea8043001400e800b1479007600e89c6803f001400a801f138e4fa44ec86a913fe008c4f5835b01120b2c01040238226323451e4021802a0de4764900909d6401a00fc005002a4fa44ec89c70d5227fc936846f08ca11c406a804113d60de476480f7135e022416590bb1e5a214200ec0011446007c2a080e30039007e51a80011f59007600286a9022603dc4f58f8f05ae0ba43a7879b0002288c1778e2b008a1d9452040198002288a00bc00525b6003200ac01d0009004600292bb0f7205e2002c00101b2004401c80150042073416b800527f607cc02940158022021c017803914320082008c06d006e0042007c00104790036052800180760064108803b001a005400b80010032128c0078b8d004a008c00284d1003e0eec27d8115096a161c01c4025820e0202011c1071671003e861803b001e374a00fc1070045003ea2e8001001a0cbc6af8019001e014400b84a3000a005408a8057020e01a408c80b506f217bc80c83ff020a3254770888706c23b0200bc025003e003400c8015000200ec86180171abe04a42388177202e0d5406b819d1216030c7574017801a006401d8016804b0034010800d0032357c1dd8dd3022a005490e80050002003c1ff8055005a033a00fd0c3001a0004196801f2055008e59c80430101007e0068019002a17e200ccdd327ae357c00690c30032005400085b70b72007c01f811d02320cac0378122803f003400a8001094602e45c6832f023100667a4800d2186035c00a80190002007c011832f09823d2405c80248047003400a801f0002227ca1880b90982430c00c8022804b3da481381531f29008e06b802b065a01d200fd0c3001a00048e6800d002a0064861801f01ae00041bc832f016a1e84497401f80760dc400680111abe16cc8618001065a046200cc00d000200649eb803b2186004404d890a80330004095943100321a640068023003e070c01281610099009600c800102021a7c00a800d218606444858d3d22b600f43798124804700643528015001a275a00fc00d00020064352812b020200546d58c3c8033357c1f180010032430c4854019818e06d401d913c802b0ff4006801529e217c4006800121860062006cdd3001a) (ReplayFast.packedGroup 4 0xac00680230076001400d806c800b073401540018056008c01d80130002001400381cd12d5001e009802b004600ec0008549007d00160098011003200f4160803f004600dc48c81f90039000601580230076004c0008033005e001c00b40018056004400c8065001a008c01d80130582005c02f8001006e00e40b681f905ae3b1c01480470009000601580230076004c0e680150002150c07140178022006408b8109005e00dc00b402f82120034017802b80fa004400f8019005601ac2518068802b005455740018002318201fc00112ed00e60008aa6806b0004651402d800232aa015c001195100a60008bce803f00340298001003e012a012c0510069004e0098025005200aa012c015005a002c009802500a230e401f80010096042408180450081009600a802d039a002c0128aaf006b01dc0d64013802a00b400c801300a200d400585c506ae08e401c8223056a443201cc02d002600d400081cd00a24cfa01ac01300a200640148ba100ba337a009c039005a00a400085c5004600d430f8013263a005407b8a070e1500e6000802d00720294011805f008b171402c861f02161c2a01cc001007200b400580230b8a0424052805f00b224dc5064039807200b201fc0dd155d00e600080a5005f008c02f870500b100b6000802d00a2))) (q (ReplayFast.packedGroup 2 0x121c0014007800200140078019003e00440098083027e00d466482c900aa0002002c00b0003001401580230076004c000804900650006002802b000200940068059002a00ac011803b0026001c5644015800a0004028802b0026019a003c02b0022006400282c1004600ec00993e7190a1d3c3628026800b) (q (ReplayFast.packedGroup 1 0xc01680070012008402185491909000e0028cdd000e00640088201003e016c160803100d61c8c3b787d701c2091491191df28aa0abc0d2857502ba) (ReplayFast.packedGroup 0 0x40418013000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40631 : (runProg 6 (evenMask 217) (s40631,get4 s40631 0) p40631).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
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
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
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
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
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
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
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
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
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
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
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
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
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
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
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
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h56 h63 h64 h78 h80 h84 h87 h90 h99 h107 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s40631 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3983,(R Z7694 u28 28),(R u1 Z3 1)⟩,⟨Z879,(R Z5127 u84 84),Z879,Z879⟩,⟨(R u107 (R u99 Z1808 99) 107),Z5603,(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6418,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4392,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,Z5241,Z1108,Z1108⟩,⟨Z1977,Z5741,Z1977,Z1977⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6672,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4754 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1369,(R Z5355 u90 90),Z1369,Z1369⟩,⟨(R u107 (R u99 Z2230 99) 107),Z5988,(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,⟨Z3428,Z6889,Z3428,Z3428⟩⟩,⟨⟨(R u78 Z629 78),(R Z4879 u117 117),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1606,Z5468,Z1606,Z1606⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),Z6204,(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,⟨Z3654,(R Z7400 u80 80),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4139 u84 84),(R (R Z7746 u28 28) u52 52),(R u65 Z23 65)⟩,⟨Z924,(R Z5155 u84 84),Z924,Z924⟩,⟨Z1856,Z5636,Z1856,Z1856⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),Z6476,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩⟩,⟨⟨Z289,(R Z4453 u117 117),Z289,Z289⟩,⟨(R u7 Z1135 7),Z5269,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2023 71),(R (R Z5773 u63 63) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3204 126),(R Z6712 u52 52),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u78 Z477 78),(R Z4787 u90 90),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1427,(R Z5377 u90 90),Z1427,Z1427⟩,⟨Z2295,Z6032,Z2295,Z2295⟩,⟨Z3505,(R Z6957 u52 52),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z707 7),(R Z5063 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1658 u80 80),(R (R Z5498 u63 63) u127 127),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6272,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3715,Z7490,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4228,(R (R Z7849 u52 52) u108 108),(R u1 Z43 1)⟩,⟨Z976,(R (R (R Z5186 u63 63) u84 84) u127 127),Z976,Z976⟩,⟨Z1899,Z5681,Z1899,Z1899⟩,⟨(R u121 Z2950 121),(R Z6526 u52 52),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4539 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u56 Z1200 56),Z5298,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R Z2077 u120 120),(R (R Z5831 u63 63) u127 127),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3326,(R Z6782 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u107 Z532 107),Z4818,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1490,(R (R Z5408 u90 90) u117 117),Z1490,Z1490⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6092,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3545,(R (R Z7032 u52 52) u108 108),Z3545,Z3545⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z5082 u84 84) u90 90),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1724,Z5535,Z1724,Z1724⟩,⟨Z2611,(R Z6320 u80 80),Z2611,Z2611⟩,⟨Z3784,(R Z7542 u108 108),Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z141,Z4313,Z141,Z141⟩,⟨(R (R Z1073 u87 87) u117 117),Z5212,(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R u46 Z1939 46),Z5712,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6588 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4644,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1277 121),(R Z5327 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2128 121),(R (R Z5862 u63 63) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3378,(R Z6839 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z575,Z4847,Z575,Z575⟩,⟨Z1558,Z5438,Z1558,Z1558⟩,⟨(R u107 Z2440 107),Z6148,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3594,(R Z7217 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z843 65),(R Z5107 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1754,Z5570,Z1754,Z1754⟩,⟨(R u99 Z2658 99),(R Z6364 u28 28),(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3833,(R Z7596 u28 28),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3999,(R Z7701 u108 108),(R u1 Z7 1)⟩,⟨Z887,(R (R (R Z5137 u63 63) u84 84) u127 127),Z887,Z887⟩,⟨Z1831,Z5609,Z1831,Z1831⟩,⟨(R u126 Z2818 126),Z6432,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4416,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1115,(R (R Z5246 u63 63) u127 127),Z1115,Z1115⟩,⟨(R u7 Z1992 7),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3119,(R Z6684 u52 52),Z3119,Z3119⟩⟩,⟨⟨(R u65 Z424 65),(R Z4768 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1374,(R (R (R Z5362 u63 63) u90 90) u127 127),Z1374,Z1374⟩,⟨(R (R u107 Z2238 107) u108 108),Z6000,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3445,Z6893,Z3445,Z3445⟩⟩,⟨⟨Z641,Z4887,Z641,Z641⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5481,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2515 57),Z6224,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3663,(R (R Z7413 u28 28) u80 80),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4165 u84 84),(R Z7760 u28 28),(R u65 Z31 65)⟩,⟨Z940,(R (R Z5168 u84 84) u117 117),Z940,Z940⟩,⟨(R Z1870 u108 108),(R (R Z5642 u63 63) u127 127),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u56 Z2888 56),(R Z6488 u52 52),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u78 Z293 78),Z4471,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u7 Z1143 7),(R Z5273 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u56 Z2042 56),(R (R Z5778 u63 63) u127 127),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 Z3302 126),(R Z6733 u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4792 u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5390 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u46 Z2302 46),Z6046,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3515,(R Z6978 u108 108),Z3515,Z3515⟩⟩,⟨⟨(R u7 Z716 7),(R Z5068 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R Z5508 u63 63) u127 127),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2587,(R Z6286 u52 52),Z2587,Z2587⟩,⟨Z3732,(R Z7502 u28 28),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4240 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5195 u90 90),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R Z1920 u117 117),(R Z5689 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2954 121),(R Z6536 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4551 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5306 u63 63) u127 127),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R Z2081 u120 120),Z5838,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3339,(R Z6796 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z546,Z4826,Z546,Z546⟩,⟨Z1498,Z5420,Z1498,Z1498⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6104,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3563,(R (R Z7078 u80 80) u108 108),Z3563,Z3563⟩⟩,⟨⟨(R Z779 u14 14),(R Z5088 u84 84),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1734,(R (R Z5541 u63 63) u127 127),Z1734,Z1734⟩,⟨(R Z2635 u52 52),(R (R Z6334 u80 80) u108 108),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3801,(R Z7563 u108 108),Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z163,Z4328,Z163,Z163⟩,⟨Z1077,(R (R Z5221 u63 63) u127 127),Z1077,Z1077⟩,⟨Z1954,Z5725,Z1954,Z1954⟩,⟨(R u57 Z3022 57),Z6600,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4671 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5334 u90 90),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2145,Z5956,Z2145,Z2145⟩,⟨Z3385,(R Z6859 u108 108),Z3385,Z3385⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),Z4853,(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R Z1577 u63 63),Z5447,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2459,(R Z6162 u52 52),Z2459,Z2459⟩,⟨Z3611,(R Z7252 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5111 u84 84) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1758,(R (R Z5586 u63 63) u127 127),Z1758,Z1758⟩,⟨Z2695,Z6382,Z2695,Z2695⟩,⟨Z3859,(R Z7633 u28 28),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4025,(R (R Z7728 u52 52) u108 108),(R u1 Z13 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5142 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1842 u35 35) u52 52),(R Z5613 u117 117),(R (R Z1842 u35 35) u52 52),(R (R Z1842 u35 35) u52 52)⟩,⟨(R u56 Z2828 56),(R Z6444 u52 52),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨Z247,Z4424,Z247,Z247⟩,⟨Z1121,Z5251,Z1121,Z1121⟩,⟨(R u99 (R u71 Z2010 71) 99),Z5763,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6694 u52 52) u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4774,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1379,(R Z5367 u90 90),Z1379,Z1379⟩,⟨Z2256,(R Z6014 u108 108),Z2256,Z2256⟩,⟨Z3471,Z6898,Z3471,Z3471⟩⟩,⟨⟨(R u78 Z684 78),(R (R (R Z4900 u63 63) u117 117) u127 127),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1641,(R (R Z5487 u63 63) u127 127),Z1641,Z1641⟩,⟨(R u121 Z2541 121),(R Z6236 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3689,(R (R Z7442 u52 52) u80 80),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4187 u63 63) u84 84) u127 127),(R (R Z7792 u52 52) u108 108),Z35⟩,⟨Z958,(R (R Z5174 u84 84) u117 117),Z958,Z958⟩,⟨Z1879,Z5655,Z1879,Z1879⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),Z6502,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),Z4487,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1149 7),Z5286,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2052,(R (R Z5788 u63 63) u127 127),Z2052,Z2052⟩,⟨Z3318,Z6751,Z3318,Z3318⟩⟩,⟨⟨(R Z515 u43 43),Z4802,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R (R Z5396 u63 63) u90 90) u127 127),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2336,Z6056,Z2336,Z2336⟩,⟨Z3522,(R Z6990 u52 52),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5073 u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5517 u117 117),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2596,(R Z6296 u80 80),Z2596,Z2596⟩,⟨Z3756,(R Z7512 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4288 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1032,(R Z5200 u90 90),Z1032,Z1032⟩,⟨Z1924,(R (R Z5697 u63 63) u127 127),Z1924,Z1924⟩,⟨(R u121 Z2958 121),(R (R Z6556 u28 28) u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u87 87),(R Z4575 u117 117),(R (R u71 (R Z333 u67 67) 71) u87 87),(R (R u71 (R Z333 u67 67) 71) u87 87)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5314 u90 90),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5843 u117 117),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3353,(R Z6814 u108 108),Z3353,Z3353⟩⟩,⟨⟨Z551,Z4832,Z551,Z551⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5425,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R (R Z2426 u43 43) u63 63),Z6118,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3570,(R Z7126 u52 52),Z3570,Z3570⟩⟩,⟨⟨Z783,(R Z5094 u84 84),Z783,Z783⟩,⟨Z1741,(R Z5547 u117 117),Z1741,Z1741⟩,⟨Z2644,(R (R Z6342 u52 52) u80 80),Z2644,Z2644⟩,⟨Z3820,(R Z7586 u52 52),Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z182,Z4343,Z182,Z182⟩,⟨(R (R Z1098 u30 30) u54 54),Z5228,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1963,Z5730,Z1963,Z1963⟩,⟨(R u121 Z3048 121),(R Z6624 u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4692 u63 63) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5342 u90 90),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2154 46),(R Z5970 u80 80),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3412,(R Z6876 u52 52),Z3412,Z3412⟩⟩,⟨⟨Z599,Z4860,Z599,Z599⟩,⟨Z1582,Z5456,Z1582,Z1582⟩,⟨(R u46 Z2467 46),(R Z6176 u80 80),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3616,(R Z7301 u80 80),Z3616,Z3616⟩⟩,⟨⟨Z859,(R Z5117 u84 84),Z859,Z859⟩,⟨Z1762,Z5591,Z1762,Z1762⟩,⟨(R (R Z2714 u84 84) u120 120),Z6398,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3863,(R (R Z7650 u28 28) u52 52),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4123 u84 84),(R (R Z7737 u28 28) u108 108),(R u1 Z18 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5150 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u99 Z1848 99),(R Z5628 u117 117),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2837,Z6452,Z2837,Z2837⟩⟩,⟨⟨(R Z271 u14 14),Z4437,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1126,Z5261,Z1126,Z1126⟩,⟨(R u71 Z2018 71),Z5768,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3199 126),(R Z6702 u52 52),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z462 u14 14),Z4779,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1390,(R (R (R Z5372 u63 63) u90 90) u127 127),Z1390,Z1390⟩,⟨Z2260,(R Z6024 u52 52),Z2260,Z2260⟩,⟨Z3498,(R Z6930 u52 52),Z3498,Z3498⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),(R Z5059 u84 84),(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨Z1654,Z5492,Z1654,Z1654⟩,⟨(R Z2556 u117 117),Z6252,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3696,(R (R Z7466 u52 52) u80 80),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4211,(R (R Z7838 u52 52) u108 108),(R u1 Z39 1)⟩,⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R (R Z5179 u84 84) u117 117),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z1894,Z5665,Z1894,Z1894⟩,⟨(R u57 Z2946 57),Z6516,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z311 7),Z4515,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u56 Z1191 56),Z5292,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2067,(R (R Z5822 u63 63) u127 127),Z2067,Z2067⟩,⟨Z3322,(R Z6762 u52 52),Z3322,Z3322⟩⟩,⟨⟨Z522,(R Z4809 u117 117),Z522,Z522⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5402 u63 63) u90 90) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2345 u110 110),Z6080,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3528,Z7003,Z3528,Z3528⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5077 u84 84) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),Z5524,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2605,(R (R Z6310 u28 28) u80 80),Z2605,Z2605⟩,⟨Z3776,(R Z7520 u52 52),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4308 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1047,(R Z5206 u90 90),Z1047,Z1047⟩,⟨Z1931,(R (R Z5707 u63 63) u127 127),Z1931,Z1931⟩,⟨(R u121 Z2962 121),(R Z6568 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4624,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1245 57),(R Z5320 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z5852 u63 63) u127 127),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3372,(R Z6825 u108 108),Z3372,Z3372⟩⟩,⟨⟨Z559,Z4839,Z559,Z559⟩,⟨Z1553,Z5431,Z1553,Z1553⟩,⟨Z2431,Z6128,Z2431,Z2431⟩,⟨Z3579,(R Z7188 u80 80),Z3579,Z3579⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1749,(R Z5562 u117 117),Z1749,Z1749⟩,⟨(R u99 Z2649 99),Z6356,(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3828,(R Z7592 u28 28),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z4367 u63 63) u127 127),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1103,Z5235,Z1103,Z1103⟩,⟨(R Z1972 u110 110),(R Z5734 u117 117),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3071,(R Z6660 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1363 u28 28),(R Z5350 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2185 u108 108) u110 110),Z5978,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3422,Z6885,Z3422,Z3422⟩⟩,⟨⟨(R Z621 u14 14),(R Z4864 u117 117),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R (R Z1601 u87 87) u127 127),(R (R Z5463 u63 63) u127 127),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R (R Z2501 u108 108) u110 110),Z6188,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3633,(R Z7357 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z875,(R Z5122 u84 84),Z875,Z875⟩,⟨(R u99 Z1794 99),(R (R Z5597 u63 63) u127 127),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6408,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3875,(R (R Z7683 u52 52) u108 108),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3984,(R (R Z7695 u28 28) u52 52),(R u1 Z4 1)⟩,⟨Z880,(R Z5128 u84 84),Z880,Z880⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5604 u117 117),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6420,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4405 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1109,Z5242,Z1109,Z1109⟩,⟨(R u7 Z1981 7),(R (R Z5742 u63 63) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3102,Z6678,Z3102,Z3102⟩⟩,⟨⟨(R u65 Z418 65),(R Z4758 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1370,(R Z5356 u90 90),Z1370,Z1370⟩,⟨(R u107 (R u99 Z2232 99) 107),(R Z5992 u28 28),(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,⟨Z3430,Z6890,Z3430,Z3430⟩⟩,⟨⟨(R u78 Z631 78),Z4881,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1614,(R Z5469 u117 117),Z1614,Z1614⟩,⟨Z2507,Z6212,Z2507,Z2507⟩,⟨Z3656,(R (R Z7401 u28 28) u80 80),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4149 u84 84),(R Z7754 u28 28),(R u65 Z28 65)⟩,⟨Z926,(R (R (R Z5156 u63 63) u84 84) u127 127),Z926,Z926⟩,⟨Z1857,(R (R Z5637 u63 63) u127 127),Z1857,Z1857⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R Z6480 u108 108),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u78 Z290 78),Z4464,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u7 Z1137 7),Z5270,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2030,Z5774,Z2030,Z2030⟩,⟨(R u126 Z3206 126),Z6713,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u78 Z479 78),(R Z4788 u90 90),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1430,(R (R Z5378 u90 90) u117 117),Z1430,Z1430⟩,⟨(R u46 Z2297 46),Z6036,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3509,(R Z6961 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u7 Z710 7),(R Z5065 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1659,(R Z5499 u117 117),Z1659,Z1659⟩,⟨(R (R Z2584 u52 52) u58 58),Z6276,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3725,(R Z7491 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4229,(R (R Z7851 u52 52) u108 108),(R u1 Z44 1)⟩,⟨Z982,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),Z982,Z982⟩,⟨Z1902,(R Z5683 u117 117),Z1902,Z1902⟩,⟨(R u121 Z2951 121),(R Z6528 u52 52),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4540 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u56 Z1202 56),(R Z5299 u117 117),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2078,(R Z5833 u117 117),Z2078,Z2078⟩,⟨Z3333,(R (R Z6789 u80 80) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u107 Z535 107),Z4819,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1495,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1495,Z1495⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z6094 u52 52),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3547,(R Z7038 u80 80),Z3547,Z3547⟩⟩,⟨⟨Z764,(R (R Z5083 u84 84) u90 90),Z764,Z764⟩,⟨Z1726,Z5536,Z1726,Z1726⟩,⟨Z2612,(R Z6328 u80 80),Z2612,Z2612⟩,⟨Z3786,(R Z7544 u52 52),Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z160,Z4316,Z160,Z160⟩,⟨(R Z1074 u117 117),Z5215,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u46 Z1942 46),(R Z5713 u117 117),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6592,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4647 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1279 121),(R Z5328 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2136,(R (R (R Z5865 u63 63) u117 117) u127 127),Z2136,Z2136⟩,⟨Z3380,(R Z6843 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z580,(R (R Z4848 u63 63) u127 127),Z580,Z580⟩,⟨Z1559,(R Z5439 u117 117),Z1559,Z1559⟩,⟨(R Z2451 u127 127),Z6152,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3606,(R Z7244 u108 108),Z3606,Z3606⟩⟩,⟨⟨(R u65 Z845 65),(R Z5108 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1755,(R (R Z5571 u63 63) u127 127),Z1755,Z1755⟩,⟨(R u99 Z2659 99),Z6368,(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3835,(R Z7623 u108 108),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4004,(R Z7708 u108 108),(R u1 Z9 1)⟩,⟨Z897,(R Z5138 u84 84),Z897,Z897⟩,⟨Z1833,Z5610,Z1833,Z1833⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6436 u108 108),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4419 u63 63) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1116,Z5247,Z1116,Z1116⟩,⟨(R u7 Z1993 7),(R (R Z5752 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3120 u108 108),Z6688,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z427 65),Z4770,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1375,(R Z5363 u90 90),Z1375,Z1375⟩,⟨Z2253,Z6008,Z2253,Z2253⟩,⟨Z3446,Z6895,Z3446,Z3446⟩⟩,⟨⟨Z644,(R (R Z4893 u63 63) u127 127),Z644,Z644⟩,⟨Z1634,Z5482,Z1634,Z1634⟩,⟨(R u57 Z2516 57),(R Z6226 u52 52),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3665,(R Z7422 u80 80),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4175 u84 84) u117 117),(R (R Z7761 u28 28) u52 52),(R u65 Z32 65)⟩,⟨Z941,(R (R (R Z5171 u63 63) u84 84) u127 127),Z941,Z941⟩,⟨Z1871,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1871,Z1871⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z6492,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z296,Z4473,Z296,Z296⟩,⟨(R u7 Z1145 7),Z5275,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u56 Z2044 56),(R (R Z5782 u63 63) u127 127),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z3303 126),(R Z6744 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z493,(R Z4793 u90 90),Z493,Z493⟩,⟨(R Z1443 u90 90),(R Z5391 u90 90),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u46 Z2304 46),Z6048,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3517,(R Z6980 u52 52),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5069 u84 84) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1692 65),Z5509,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2589,(R Z6288 u52 52),Z2589,Z2589⟩,⟨Z3750,Z7507,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4248,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5196 u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z1921 u117 117),Z5691,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2955 121),(R Z6548 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4559,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5308 u117 117),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R Z2082 u120 120),(R Z5839 u117 117),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3341,(R Z6802 u108 108),Z3341,Z3341⟩⟩,⟨⟨Z547,Z4828,Z547,Z547⟩,⟨Z1499,Z5421,Z1499,Z1499⟩,⟨Z2401,Z6108,Z2401,Z2401⟩,⟨Z3564,(R Z7097 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R Z780 u14 14),(R Z5089 u84 84),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1735,Z5544,Z1735,Z1735⟩,⟨(R (R Z2637 u35 35) u52 52),(R (R Z6336 u80 80) u108 108),(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩,⟨Z3803,(R Z7568 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z164,Z4332,Z164,Z164⟩,⟨Z1079,Z5222,Z1079,Z1079⟩,⟨Z1956,Z5726,Z1956,Z1956⟩,⟨(R u57 Z3033 57),Z6608,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4679 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5335 u90 90),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2147 46),Z5960,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3386,(R Z6861 u52 52),Z3386,Z3386⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z4854,(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R Z1578 u63 63),(R Z5450 u117 117),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2461,(R Z6164 u52 52),Z2461,Z2461⟩,⟨Z3613,(R (R Z7255 u28 28) u52 52),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1759,Z5587,Z1759,Z1759⟩,⟨Z2700,Z6384,Z2700,Z2700⟩,⟨Z3860,(R Z7641 u52 52),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4027,(R Z7729 u108 108),(R u1 Z15 1)⟩,⟨(R Z913 u84 84),(R Z5146 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1844 u52 52),Z5615,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u56 Z2829 56),Z6446,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R Z268 u14 14),Z4427,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1123,Z5256,Z1123,Z1123⟩,⟨(R u71 Z2012 71),(R Z5764 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z6696 u52 52) u108 108),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z436,Z4776,Z436,Z436⟩,⟨Z1381,(R Z5368 u90 90),Z1381,Z1381⟩,⟨Z2257,(R Z6016 u108 108),Z2257,Z2257⟩,⟨Z3472,(R Z6899 u52 52),Z3472,Z3472⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4903 u63 63) u127 127),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1643,Z5488,Z1643,Z1643⟩,⟨(R u121 Z2542 121),Z6240,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3690,(R (R Z7444 u28 28) u80 80),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4192 u90 90),(R Z7808 u108 108),(R u1 Z36 1)⟩,⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z5176 u84 84),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z1885,Z5656,Z1885,Z1885⟩,⟨(R u57 Z2939 57),Z6504,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4488,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1182,(R Z5288 u117 117),Z1182,Z1182⟩,⟨Z2057,Z5817,Z2057,Z2057⟩,⟨Z3319,Z6753,Z3319,Z3319⟩⟩,⟨⟨(R Z517 u43 43),Z4803,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1447,(R Z5397 u90 90),Z1447,Z1447⟩,⟨Z2339,Z6058,Z2339,Z2339⟩,⟨Z3524,(R Z6992 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5074 u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R Z5520 u63 63) u127 127),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2598,(R Z6300 u80 80),Z2598,Z2598⟩,⟨Z3757,Z7514,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4289 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1038,(R Z5201 u90 90),Z1038,Z1038⟩,⟨Z1925,(R (R Z5701 u63 63) u127 127),Z1925,Z1925⟩,⟨(R u121 Z2959 121),(R Z6560 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z334,(R Z4576 u117 117),Z334,Z334⟩,⟨Z1235,(R Z5316 u90 90),Z1235,Z1235⟩,⟨(R u121 Z2115 121),(R (R Z5846 u63 63) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3355,(R Z6816 u52 52),Z3355,Z3355⟩⟩,⟨⟨Z553,Z4833,Z553,Z553⟩,⟨(R u126 Z1541 126),(R Z5427 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2427 u43 43) u63 63),Z6120,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3572,(R Z7150 u52 52),Z3572,Z3572⟩⟩,⟨⟨(R Z784 u14 14),(R Z5095 u84 84),(R Z784 u14 14),(R Z784 u14 14)⟩,⟨Z1743,Z5549,Z1743,Z1743⟩,⟨(R u99 Z2645 99),(R Z6348 u80 80),(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3823,(R Z7588 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z185,Z4344,Z185,Z185⟩,⟨(R (R Z1100 u30 30) u54 54),Z5229,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1966,(R (R Z5731 u63 63) u127 127),Z1966,Z1966⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6626,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4707 u63 63) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1341,(R Z5344 u90 90),Z1341,Z1341⟩,⟨(R Z2160 u58 58),(R Z5972 u80 80),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3413,(R (R Z6879 u52 52) u108 108),Z3413,Z3413⟩⟩,⟨⟨Z615,Z4861,Z615,Z615⟩,⟨Z1585,Z5457,Z1585,Z1585⟩,⟨(R u46 Z2469 46),Z6178,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3617,Z7309,Z3617,Z3617⟩⟩,⟨⟨Z864,(R Z5119 u84 84),Z864,Z864⟩,⟨Z1763,Z5593,Z1763,Z1763⟩,⟨(R (R Z2715 u84 84) u120 120),Z6400,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3864,Z7661,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4124 u84 84),(R (R Z7739 u28 28) u52 52),(R u65 Z20 65)⟩,⟨Z917,(R Z5151 u84 84),Z917,Z917⟩,⟨(R u99 Z1850 99),Z5630,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R Z2851 u63 63),(R Z6456 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u78 Z284 78),Z4440,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1127,(R Z5264 u117 117),Z1127,Z1127⟩,⟨(R u71 Z2019 71),Z5769,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3200 126),(R Z6704 u52 52),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u78 Z467 78),Z4782,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1391,(R Z5374 u90 90),Z1391,Z1391⟩,⟨Z2261,Z6026,Z2261,Z2261⟩,⟨Z3500,(R Z6940 u80 80),Z3500,Z3500⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z5060 u84 84),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R Z1655 u80 80),(R (R Z5493 u63 63) u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2560,(R Z6256 u28 28),Z2560,Z2560⟩,⟨Z3703,(R (R Z7481 u52 52) u80 80),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4215,(R Z7843 u108 108),(R u1 Z40 1)⟩,⟨(R (R Z969 u67 67) u87 87),(R Z5181 u84 84),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1895,(R Z5668 u117 117),Z1895,Z1895⟩,⟨(R u57 Z2947 57),(R Z6518 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z312 7),Z4524,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1193,(R Z5294 u117 117),Z1193,Z1193⟩,⟨Z2069,(R Z5824 u117 117),Z2069,Z2069⟩,⟨Z3323,Z6773,Z3323,Z3323⟩⟩,⟨⟨(R u107 Z526 107),(R (R Z4812 u63 63) u127 127),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5403 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2346 u110 110),Z6082,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3530,(R Z7012 u108 108),Z3530,Z3530⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5078 u84 84) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1712,Z5525,Z1712,Z1712⟩,⟨Z2607,(R (R Z6312 u28 28) u80 80),Z2607,Z2607⟩,⟨Z3778,(R Z7522 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4309 u63 63) u90 90) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1049,(R (R (R Z5207 u63 63) u90 90) u127 127),Z1049,Z1049⟩,⟨(R u46 Z1933 46),Z5709,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u121 Z2963 121),Z6572,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4628,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1248 57),(R Z5321 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5853 u117 117),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3373,(R Z6829 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z561,Z4842,Z561,Z561⟩,⟨Z1554,Z5433,Z1554,Z1554⟩,⟨(R u107 Z2432 107),(R Z6130 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3589,(R (R Z7198 u80 80) u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u1 Z823 1),(R Z5102 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1750,(R (R Z5565 u63 63) u127 127),Z1750,Z1750⟩,⟨(R u99 Z2651 99),Z6358,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3829,(R (R Z7593 u28 28) u108 108),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),Z4369,(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨Z1104,Z5237,Z1104,Z1104⟩,⟨(R Z1974 u110 110),Z5736,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6664,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4731 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1364 u28 28),(R (R (R Z5351 u63 63) u90 90) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2187 u110 110),Z5980,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3424,(R Z6886 u80 80),Z3424,Z3424⟩⟩,⟨⟨(R Z623 u14 14),Z4866,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R (R Z1603 u87 87) u127 127),Z5465,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),Z6192,(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,⟨Z3635,(R (R Z7358 u28 28) u108 108),Z3635,Z3635⟩⟩,⟨⟨Z876,(R (R Z5123 u84 84) u117 117),Z876,Z876⟩,⟨(R u107 (R u99 Z1796 99) 107),Z5598,(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,⟨Z2732,(R Z6410 u28 28),Z2732,Z2732⟩,⟨Z3881,(R Z7688 u28 28),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3995,(R Z7696 u28 28),(R u1 Z5 1)⟩,⟨Z881,(R Z5131 u84 84),Z881,Z881⟩,⟨Z1818,Z5606,Z1818,Z1818⟩,⟨(R u126 Z2815 126),Z6428,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4407 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1112,(R Z5243 u117 117),Z1112,Z1112⟩,⟨(R u7 Z1986 7),(R (R Z5746 u63 63) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3115,Z6680,Z3115,Z3115⟩⟩,⟨⟨(R u65 Z421 65),(R Z4762 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1372,(R Z5358 u90 90),Z1372,Z1372⟩,⟨(R u107 (R u99 Z2233 99) 107),Z5996,(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,⟨Z3441,(R Z6891 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4882 u63 63) u127 127),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5471,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),Z6216,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3658,(R (R Z7407 u80 80) u108 108),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4151 u84 84),(R (R Z7757 u28 28) u52 52),(R u65 Z29 65)⟩,⟨Z935,(R Z5165 u84 84),Z935,Z935⟩,⟨Z1860,Z5638,Z1860,Z1860⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),Z6484,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4467 u63 63) u127 127),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u7 Z1139 7),Z5271,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u56 Z2036 56),(R Z5775 u117 117),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u126 Z3208 126),Z6725,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z481,(R Z4789 u90 90),Z481,Z481⟩,⟨Z1439,(R Z5380 u90 90),Z1439,Z1439⟩,⟨(R u46 Z2299 46),Z6040,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3510,(R Z6972 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R u7 Z713 7),(R Z5066 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1666 1),(R (R Z5502 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6280 u108 108),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3727,(R Z7497 u108 108),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4231,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R Z5192 u63 63) u84 84) u127 127),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1908,(R (R Z5686 u63 63) u127 127),Z1908,Z1908⟩,⟨(R u121 Z2952 121),Z6530,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4548,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1203,Z5301,Z1203,Z1203⟩,⟨(R Z2079 u120 120),(R (R (R Z5834 u63 63) u117 117) u127 127),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3335,(R (R Z6791 u52 52) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R u107 Z538 107),Z4820,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1496,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),Z1496,Z1496⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6098,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3548,(R Z7049 u108 108),Z3548,Z3548⟩⟩,⟨⟨Z775,(R (R Z5086 u84 84) u90 90),Z775,Z775⟩,⟨Z1729,(R Z5538 u117 117),Z1729,Z1729⟩,⟨Z2613,(R Z6330 u80 80),Z2613,Z2613⟩,⟨Z3787,(R Z7553 u108 108),Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z161,Z4319,Z161,Z161⟩,⟨(R (R Z1075 u87 87) u117 117),Z5216,(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨Z1951,Z5715,Z1951,Z1951⟩,⟨Z3018,(R Z6594 u52 52),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4648 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1280 121),(R Z5330 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u46 Z2141 46),(R (R Z5868 u63 63) u127 127),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3382,(R (R Z6844 u28 28) u108 108),Z3382,Z3382⟩⟩,⟨⟨Z586,Z4849,Z586,Z586⟩,⟨Z1564,(R (R Z5442 u63 63) u127 127),Z1564,Z1564⟩,⟨Z2454,(R Z6156 u108 108),Z2454,Z2454⟩,⟨Z3609,(R Z7246 u52 52),Z3609,Z3609⟩⟩,⟨⟨(R u65 Z847 65),(R Z5109 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1756,(R (R Z5576 u63 63) u127 127),Z1756,Z1756⟩,⟨Z2661,Z6370,Z2661,Z2661⟩,⟨Z3854,(R (R Z7628 u52 52) u108 108),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4021,(R Z7710 u52 52),(R u1 Z11 1)⟩,⟨Z909,(R Z5140 u84 84),Z909,Z909⟩,⟨Z1836,Z5611,Z1836,Z1836⟩,⟨Z2825,Z6440,Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4420 u63 63) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1118,Z5248,Z1118,Z1118⟩,⟨(R u7 Z1997 7),Z5761,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3121 u108 108),(R Z6690 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u65 Z428 65),Z4772,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1377,(R Z5365 u90 90),Z1377,Z1377⟩,⟨Z2254,Z6010,Z2254,Z2254⟩,⟨Z3469,Z6896,Z3469,Z3469⟩⟩,⟨⟨Z651,(R (R Z4897 u63 63) u127 127),Z651,Z651⟩,⟨Z1637,(R Z5484 u117 117),Z1637,Z1637⟩,⟨(R u57 Z2518 57),(R Z6228 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3666,(R Z7428 u80 80),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4184 u84 84),(R (R (R Z7764 u28 28) u52 52) u108 108),(R u65 Z33 65)⟩,⟨Z942,(R Z5172 u84 84),Z942,Z942⟩,⟨Z1873,(R (R Z5652 u63 63) u127 127),Z1873,Z1873⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z6496 u28 28),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z302 7),Z4475,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1146 7),(R (R Z5276 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u56 Z2047 56),(R Z5784 u117 117),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3306 126),(R Z6749 u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z499,(R (R (R Z4798 u63 63) u90 90) u127 127),Z499,Z499⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5393 u90 90) u117 117),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2310,Z6050,Z2310,Z2310⟩,⟨Z3519,Z6983,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z720 7),(R Z5071 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1694 65),Z5511,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2592,Z6292,Z2592,Z2592⟩,⟨Z3752,(R Z7508 u108 108),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4251 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,(R Z5197 u90 90),Z1023,Z1023⟩,⟨(R Z1922 u117 117),(R (R Z5692 u63 63) u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2956 121),(R Z6550 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4567,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z5309 u63 63) u117 117) u127 127),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨Z2083,Z5841,Z2083,Z2083⟩,⟨Z3351,(R Z6804 u52 52),Z3351,Z3351⟩⟩,⟨⟨Z548,Z4830,Z548,Z548⟩,⟨(R u126 Z1530 126),Z5423,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2423 u43 43),(R Z6112 u80 80),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3566,Z7112,Z3566,Z3566⟩⟩,⟨⟨(R Z781 u14 14),(R Z5091 u84 84),(R Z781 u14 14),(R Z781 u14 14)⟩,⟨Z1739,Z5545,Z1739,Z1739⟩,⟨Z2640,(R Z6338 u80 80),Z2640,Z2640⟩,⟨Z3805,(R Z7578 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z166,Z4340,Z166,Z166⟩,⟨Z1082,Z5225,Z1082,Z1082⟩,⟨Z1957,Z5727,Z1957,Z1957⟩,⟨(R u121 Z3046 121),Z6610,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4688,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z5339 u63 63) u90 90) u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u46 Z2149 46),Z5964,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3388,(R Z6870 u108 108),Z3388,Z3388⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),Z4857,(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R Z1579 u63 63),Z5452,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2463,Z6168,Z2463,Z2463⟩,⟨Z3614,(R Z7270 u52 52),Z3614,Z3614⟩⟩,⟨⟨(R u65 Z854 65),(R Z5115 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1760,Z5588,Z1760,Z1760⟩,⟨Z2706,Z6392,Z2706,Z2706⟩,⟨Z3861,(R Z7643 u28 28),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4036 u117 117),(R Z7732 u52 52),(R u1 Z16 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5147 u63 63) u84 84) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u99 Z1845 99),(R (R Z5616 u63 63) u127 127),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u56 Z2831 56),Z6448,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R Z269 u14 14),Z4428,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1124,(R (R Z5257 u63 63) u127 127),Z1124,Z1124⟩,⟨(R u71 Z2013 71),Z5766,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3195 126),(R Z6698 u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z440,Z4777,Z440,Z440⟩,⟨Z1384,(R (R Z5369 u90 90) u117 117),Z1384,Z1384⟩,⟨Z2258,Z6020,Z2258,Z2258⟩,⟨Z3475,Z6900,Z3475,Z3475⟩⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),(R (R Z5057 u84 84) u90 90),(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨Z1650,Z5489,Z1650,Z1650⟩,⟨(R u121 Z2547 121),Z6244,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3691,(R (R Z7448 u28 28) u80 80),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4196,(R Z7810 u52 52),(R u1 Z37 1)⟩,⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z5177 u63 63) u84 84) u127 127),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1888,Z5661,Z1888,Z1888⟩,⟨(R u57 Z2941 57),Z6512,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4509 u63 63) u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1184,Z5290,Z1184,Z1184⟩,⟨Z2058,(R Z5819 u117 117),Z2058,Z2058⟩,⟨Z3320,(R Z6754 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R Z518 u43 43),Z4805,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1461,(R Z5398 u90 90),Z1461,Z1461⟩,⟨(R Z2342 u110 110),Z6060,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3525,(R (R Z6997 u28 28) u108 108),Z3525,Z3525⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5075 u84 84) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5521,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2599,(R Z6304 u80 80),Z2599,Z2599⟩,⟨Z3763,Z7516,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4296 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1044,(R Z5202 u90 90),Z1044,Z1044⟩,⟨(R u46 Z1926 46),(R Z5703 u117 117),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u121 Z2960 121),(R (R Z6562 u28 28) u52 52),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4584,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1239 57),(R Z5317 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2117 121),(R Z5848 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3357,Z6817,Z3357,Z3357⟩⟩,⟨⟨Z555,(R (R Z4837 u63 63) u127 127),Z555,Z555⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5429,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u107 Z2428 107),Z6124,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3574,Z7158,Z3574,Z3574⟩⟩,⟨⟨Z811,(R Z5096 u84 84),Z811,Z811⟩,⟨Z1744,(R (R Z5550 u63 63) u127 127),Z1744,Z1744⟩,⟨Z2646,Z6350,Z2646,Z2646⟩,⟨Z3826,(R Z7589 u28 28),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R Z4356 u117 117),(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5231 u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1969,Z5732,Z1969,Z1969⟩,⟨(R u121 Z3059 121),Z6628,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4708 u63 63) u127 127),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1358,(R Z5345 u90 90),Z1358,Z1358⟩,⟨Z2171,Z5974,Z2171,Z2171⟩,⟨Z3415,(R Z6880 u108 108),Z3415,Z3415⟩⟩,⟨⟨Z618,Z4862,Z618,Z618⟩,⟨Z1591,Z5459,Z1591,Z1591⟩,⟨Z2472,Z6180,Z2472,Z2472⟩,⟨Z3619,(R Z7322 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z869,(R Z5120 u84 84),Z869,Z869⟩,⟨Z1764,(R Z5594 u117 117),Z1764,Z1764⟩,⟨(R Z2716 u84 84),Z6404,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3866,Z7662,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4127 u84 84) u90 90),(R Z7740 u28 28),(R u65 Z21 65)⟩,⟨Z919,(R Z5152 u84 84),Z919,Z919⟩,⟨(R u99 Z1851 99),(R (R Z5631 u63 63) u127 127),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6460,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u78 Z287 78),Z4441,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1128,Z5266,Z1128,Z1128⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z5770 u117 117),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u126 Z3201 126),Z6708,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z470,(R (R Z4783 u63 63) u127 127),Z470,Z470⟩,⟨Z1393,(R Z5375 u90 90),Z1393,Z1393⟩,⟨Z2262,Z6028,Z2262,Z2262⟩,⟨Z3501,Z6953,Z3501,Z3501⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),(R Z5061 u84 84),(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨(R Z1656 u80 80),Z5494,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2570,Z6260,Z2570,Z2570⟩,⟨Z3712,(R (R (R Z7484 u52 52) u80 80) u108 108),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4221,(R (R Z7844 u52 52) u108 108),(R u1 Z41 1)⟩,⟨Z971,(R (R (R Z5182 u63 63) u84 84) u127 127),Z971,Z971⟩,⟨Z1897,Z5670,Z1897,Z1897⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6520 u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z314 7),Z4528,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u56 Z1195 56),Z5296,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2071,Z5826,Z2071,Z2071⟩,⟨Z3324,(R Z6779 u80 80),Z3324,Z3324⟩⟩,⟨⟨(R u107 Z529 107),Z4815,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1485,(R Z5406 u90 90),Z1485,Z1485⟩,⟨Z2347,Z6084,Z2347,Z2347⟩,⟨Z3531,(R Z7014 u52 52),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5080 u84 84) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1720,(R (R Z5531 u63 63) u127 127),Z1720,Z1720⟩,⟨Z2608,(R Z6316 u80 80),Z2608,Z2608⟩,⟨Z3780,(R (R Z7527 u28 28) u108 108),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4311 u63 63) u90 90) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1054,Z5209,Z1054,Z1054⟩,⟨(R u46 Z1935 46),Z5710,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u121 Z2964 121),Z6580,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4635 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1274 121),(R (R Z5323 u90 90) u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z5856 u63 63) u127 127),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3375,(R Z6835 u108 108),Z3375,Z3375⟩⟩,⟨⟨Z564,Z4843,Z564,Z564⟩,⟨Z1555,Z5436,Z1555,Z1555⟩,⟨(R u107 Z2434 107),(R Z6132 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3591,(R (R Z7200 u52 52) u80 80),Z3591,Z3591⟩⟩,⟨⟨(R u1 Z825 1),(R Z5104 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1752,Z5566,Z1752,Z1752⟩,⟨(R u99 Z2655 99),Z6360,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3830,(R Z7594 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),Z4371,(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨Z1105,Z5239,Z1105,Z1105⟩,⟨(R Z1975 u110 110),(R (R Z5737 u63 63) u127 127),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6666 u52 52),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4751 u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1365 u28 28),(R Z5352 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2188 u108 108) u110 110),Z5984,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3425,Z6887,Z3425,Z3425⟩⟩,⟨⟨Z625,(R (R Z4867 u63 63) u127 127),Z625,Z625⟩,⟨(R (R Z1604 u87 87) u127 127),Z5466,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),(R Z6196 u28 28),(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,⟨Z3637,(R Z7384 u108 108),Z3637,Z3637⟩⟩,⟨⟨Z877,(R Z5125 u84 84),Z877,Z877⟩,⟨(R u107 (R u99 Z1799 99) 107),Z5600,(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨Z2735,(R Z6412 u28 28),Z2735,Z2735⟩,⟨(R Z3977 u84 84),(R Z7692 u28 28),(R Z3977 u84 84),(R Z3977 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3997,Z7697,(R u1 Z6 1)⟩,⟨Z882,(R Z5132 u84 84),Z882,Z882⟩,⟨Z1829,(R (R Z5607 u63 63) u127 127),Z1829,Z1829⟩,⟨(R u126 Z2816 126),Z6430,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4408 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1114,Z5245,Z1114,Z1114⟩,⟨(R u7 Z1987 7),(R Z5748 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z3118 u108 108),(R Z6682 u52 52),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4767 u63 63) u84 84) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1373,(R Z5361 u90 90),Z1373,Z1373⟩,⟨(R u107 (R u99 Z2235 99) 107),Z5998,(R u107 (R u99 Z2235 99) 107),(R u107 (R u99 Z2235 99) 107)⟩,⟨Z3443,Z6892,Z3443,Z3443⟩⟩,⟨⟨(R u78 Z635 78),Z4883,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5472 u63 63) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),(R Z6220 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3661,(R Z7412 u80 80),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4161 u84 84),(R (R Z7759 u28 28) u108 108),(R u65 Z30 65)⟩,⟨Z938,(R Z5166 u84 84),Z938,Z938⟩,⟨Z1863,(R Z5639 u117 117),Z1863,Z1863⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z6486 u52 52),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z292,Z4469,Z292,Z292⟩,⟨(R u7 Z1141 7),Z5272,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2041,Z5777,Z2041,Z2041⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6731,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u78 Z484 78),(R Z4791 u90 90),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R (R Z5381 u63 63) u90 90) u127 127),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u46 Z2300 46),(R Z6044 u80 80),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3512,Z6976,Z3512,Z3512⟩⟩,⟨⟨(R u7 Z714 7),(R Z5067 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1668 1),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6284,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3729,(R Z7499 u52 52),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4239 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5193 u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1919,Z5687,Z1919,Z1919⟩,⟨(R u121 Z2953 121),Z6532,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4549 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1222,(R (R Z5302 u63 63) u127 127),Z1222,Z1222⟩,⟨(R Z2080 u120 120),(R (R Z5837 u63 63) u127 127),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3337,Z6795,Z3337,Z3337⟩⟩,⟨⟨(R Z540 u67 67),(R (R Z4825 u63 63) u127 127),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨Z1497,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1497,Z1497⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6100,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3550,Z7062,Z3550,Z3550⟩⟩,⟨⟨Z777,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z777,Z777⟩,⟨Z1732,Z5540,Z1732,Z1732⟩,⟨(R (R Z2634 u35 35) u52 52),(R Z6332 u80 80),(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩,⟨Z3789,(R (R Z7562 u52 52) u108 108),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z162,Z4324,Z162,Z162⟩,⟨Z1076,(R Z5218 u117 117),Z1076,Z1076⟩,⟨Z1953,(R (R Z5716 u63 63) u127 127),Z1953,Z1953⟩,⟨(R u57 Z3020 57),(R Z6596 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4659 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1282 u90 90),(R Z5333 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u46 Z2143 46),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3384,(R (R Z6846 u28 28) u52 52),Z3384,Z3384⟩⟩,⟨⟨(R Z593 u80 80),Z4852,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1574,Z5444,Z1574,Z1574⟩,⟨(R u46 Z2458 46),Z6160,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3610,(R Z7248 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z849 65),(R Z5110 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1757,(R (R (R Z5583 u63 63) u117 117) u127 127),Z1757,Z1757⟩,⟨Z2694,Z6380,Z2694,Z2694⟩,⟨Z3858,(R Z7629 u108 108),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4024,(R Z7723 u108 108),(R u1 Z12 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5141 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1839 u35 35) u52 52),Z5612,(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,⟨(R u56 Z2826 56),(R Z6442 u52 52),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4421,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1119,Z5250,Z1119,Z1119⟩,⟨(R u71 Z2007 71),Z5762,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3123 u108 108),(R Z6692 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u65 Z430 65),Z4773,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1378,(R Z5366 u90 90),Z1378,Z1378⟩,⟨Z2255,Z6012,Z2255,Z2255⟩,⟨Z3470,(R Z6897 u108 108),Z3470,Z3470⟩⟩,⟨⟨(R u78 Z683 78),(R Z4899 u117 117),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1639,Z5486,Z1639,Z1639⟩,⟨(R u121 Z2535 121),Z6232,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3670,(R (R Z7434 u28 28) u80 80),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R (R Z4185 u63 63) u84 84) u127 127),(R (R Z7768 u28 28) u52 52),(R (R u65 Z34 65) u67 67)⟩,⟨Z943,(R Z5173 u84 84),Z943,Z943⟩,⟨Z1876,Z5653,Z1876,Z1876⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),Z6500,(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z4485,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1148 7),Z5285,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u56 Z2049 56),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6750,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z514,Z4801,Z514,Z514⟩,⟨(R Z1445 u84 84),(R Z5395 u90 90),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2334,Z6052,Z2334,Z2334⟩,⟨Z3521,Z6986,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1695 65),Z5513,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2593,(R Z6294 u80 80),Z2593,Z2593⟩,⟨Z3754,(R Z7510 u52 52),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4268 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1027,(R Z5198 u90 90),Z1027,Z1027⟩,⟨(R Z1923 u117 117),Z5696,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2957 121),(R Z6552 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4568,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1232 u87 87) u120 120),(R (R Z5312 u63 63) u127 127),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R Z2105 u43 43),(R (R Z5842 u63 63) u127 127),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨Z3352,(R Z6808 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z550,Z4831,Z550,Z550⟩,⟨(R u126 Z1535 126),Z5424,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2425 u63 63),Z6116,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3568,(R Z7124 u108 108),Z3568,Z3568⟩⟩,⟨⟨(R Z782 u14 14),(R Z5092 u84 84),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1740,Z5546,Z1740,Z1740⟩,⟨(R u99 Z2642 99),(R Z6340 u80 80),(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3806,(R Z7584 u108 108),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z180,Z4341,Z180,Z180⟩,⟨Z1088,Z5227,Z1088,Z1088⟩,⟨Z1962,(R Z5728 u117 117),Z1962,Z1962⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6622 u52 52),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4691 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5341 u90 90),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2151,Z5968,Z2151,Z2151⟩,⟨Z3390,(R Z6874 u108 108),Z3390,Z3390⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R (R Z4858 u63 63) u127 127),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1580,(R (R Z5453 u63 63) u127 127),Z1580,Z1580⟩,⟨(R u46 Z2465 46),Z6172,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3615,(R (R Z7288 u52 52) u108 108),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z856 65),(R Z5116 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1761,Z5590,Z1761,Z1761⟩,⟨(R Z2713 u120 120),(R Z6394 u52 52),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3862,(R (R Z7648 u28 28) u108 108),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4047 u63 63) u127 127),(R Z7736 u28 28),(R u1 Z17 1)⟩,⟨(R Z915 u90 90),(R Z5149 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u99 Z1847 99),Z5625,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u56 Z2832 56),Z6450,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z270,Z4432,Z270,Z270⟩,⟨Z1125,Z5258,Z1125,Z1125⟩,⟨(R u99 (R u71 Z2016 71) 99),(R (R Z5767 u63 63) u127 127),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u126 Z3197 126),(R Z6700 u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z456,Z4778,Z456,Z456⟩,⟨Z1389,(R Z5371 u90 90),Z1389,Z1389⟩,⟨Z2259,(R Z6022 u52 52),Z2259,Z2259⟩,⟨Z3491,Z6926,Z3491,Z3491⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),(R Z5058 u84 84),(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨(R Z1653 u80 80),(R Z5490 u117 117),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u121 Z2548 121),Z6248,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3692,(R (R (R Z7451 u28 28) u52 52) u80 80),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4208,(R (R Z7813 u52 52) u108 108),(R u1 Z38 1)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z5178 u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1893,(R (R Z5662 u63 63) u127 127),Z1893,Z1893⟩,⟨(R u57 Z2945 57),Z6514,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4511 u63 63) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1187,(R (R Z5291 u63 63) u127 127),Z1187,Z1187⟩,⟨Z2061,Z5821,Z2061,Z2061⟩,⟨Z3321,(R Z6760 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R Z519 u43 43),Z4806,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5401 u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2344 u110 110),Z6068,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3527,(R (R Z6999 u28 28) u52 52),Z3527,Z3527⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5076 u84 84) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),Z5522,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2602,(R Z6308 u80 80),Z2602,Z2602⟩,⟨Z3775,(R Z7518 u108 108),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4300 u90 90) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1046,(R Z5203 u90 90),Z1046,Z1046⟩,⟨Z1928,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1928,Z1928⟩,⟨(R u121 Z2961 121),(R (R Z6564 u28 28) u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4587 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1242 57),(R Z5319 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2119 121),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3359,Z6823,Z3359,Z3359⟩⟩,⟨⟨Z557,Z4838,Z557,Z557⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R Z5430 u63 63) u127 127),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2429,Z6126,Z2429,Z2429⟩,⟨Z3575,(R (R Z7168 u52 52) u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u1 Z814 1),(R Z5100 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1746,Z5559,Z1746,Z1746⟩,⟨(R u99 Z2647 99),Z6352,(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z3827,(R Z7591 u28 28),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4364,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5234 u63 63) u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1971 u110 110),Z5733,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6656,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z387,(R Z4716 u117 117),Z387,Z387⟩,⟨Z1360,(R Z5346 u90 90),Z1360,Z1360⟩,⟨(R (R Z2183 u108 108) u110 110),Z5976,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3417,Z6884,Z3417,Z3417⟩⟩,⟨⟨(R Z620 u14 14),Z4863,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1600 u87 87),(R Z5460 u117 117),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨Z2488,Z6184,Z2488,Z2488⟩,⟨Z3620,Z7337,Z3620,Z3620⟩⟩,⟨⟨Z873,(R Z5121 u84 84),Z873,Z873⟩,⟨(R u107 (R u99 Z1793 99) 107),Z5596,(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6406,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3868,(R Z7674 u108 108),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4131 u84 84),(R (R Z7744 u28 28) u108 108),(R u65 Z22 65)⟩,⟨Z922,(R (R Z5153 u84 84) u117 117),Z922,Z922⟩,⟨(R u99 Z1854 99),Z5632,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),Z6472,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u78 Z288 78),Z4444,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u7 Z1132 7),(R (R Z5267 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5772,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u126 Z3203 126),(R Z6710 u52 52),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4786 u90 90),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1426,(R Z5376 u90 90),Z1426,Z1426⟩,⟨(R Z2264 u43 43),Z6030,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3503,(R Z6955 u108 108),Z3503,Z3503⟩⟩,⟨⟨Z705,(R Z5062 u84 84),Z705,Z705⟩,⟨(R Z1657 u80 80),(R Z5495 u117 117),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6264,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3713,(R (R Z7486 u52 52) u80 80),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4224,(R Z7846 u52 52),(R u1 Z42 1)⟩,⟨Z973,(R (R Z5183 u84 84) u117 117),Z973,Z973⟩,⟨Z1898,(R (R Z5671 u63 63) u127 127),Z1898,Z1898⟩,⟨(R u121 Z2949 121),Z6524,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4531,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u56 Z1197 56),(R (R Z5297 u63 63) u127 127),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2074,(R (R Z5827 u63 63) u127 127),Z2074,Z2074⟩,⟨Z3325,(R Z6780 u80 80),Z3325,Z3325⟩⟩,⟨⟨Z531,Z4816,Z531,Z531⟩,⟨Z1487,(R (R (R Z5407 u63 63) u90 90) u127 127),Z1487,Z1487⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6086 u108 108),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3534,(R Z7023 u108 108),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5081 u84 84) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1723,Z5532,Z1723,Z1723⟩,⟨Z2610,(R Z6318 u80 80),Z2610,Z2610⟩,⟨Z3783,(R (R Z7529 u28 28) u52 52),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4312 u63 63) u90 90) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1072 u87 87) u117 117),Z5211,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z1937,Z5711,Z1937,Z1937⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6584,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4636 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1276 121),(R (R (R Z5326 u63 63) u90 90) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2126 121),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3376,(R Z6837 u52 52),Z3376,Z3376⟩⟩,⟨⟨Z574,(R Z4845 u117 117),Z574,Z574⟩,⟨Z1556,Z5437,Z1556,Z1556⟩,⟨(R u107 Z2438 107),Z6136,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3593,(R Z7211 u108 108),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z840 65),(R Z5105 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1753,(R Z5568 u117 117),Z1753,Z1753⟩,⟨(R u99 Z2656 99),(R Z6362 u28 28),(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3832,(R (R Z7595 u28 28) u52 52),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z194,Z4380,Z194,Z194⟩,⟨Z1106,Z5240,Z1106,Z1106⟩,⟨(R Z1976 u110 110),Z5738,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6668 u52 52),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4752 u84 84) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1368,(R Z5353 u90 90),Z1368,Z1368⟩,⟨(R u107 (R u99 Z2226 99) 107),Z5986,(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,⟨Z3427,Z6888,Z3427,Z3427⟩⟩,⟨⟨(R u78 Z628 78),Z4877,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R (R Z1605 u87 87) u127 127),Z5467,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R (R Z2504 u80 80) u110 110),Z6200,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3641,(R Z7398 u80 80),Z3641,Z3641⟩⟩,⟨⟨Z878,(R (R (R Z5126 u63 63) u84 84) u127 127),Z878,Z878⟩,⟨(R u107 (R u99 Z1805 99) 107),Z5601,(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6416,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R Z3979 u84 84),(R (R Z7693 u28 28) u108 108),(R Z3979 u84 84),(R Z3979 u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40631 ok40631)
