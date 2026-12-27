import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s36976 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440987) (lf 828747002958528520) (lf 90117)) (node (lf 58827831894059) (lf 15301927012) (lf 972874282441244704) (lf 58827831894059)) (node (lf 113263389532298) (lf 954857686116761644) (lf 113263389532298) (lf 113263389532298)) (node (lf 16712081639) (lf 8265105231896812109908) (lf 16712081639) (lf 16712081639))) (node (node (lf 1663115) (lf 1105931) (lf 7969660049559096819724) (lf 1663115)) (node (lf 91882494649641645491159056) (lf 1116978477548388380) (lf 999903583229689918) (lf 91882494649641645491159056)) (node (lf 14430150867) (lf 8486457137089800208438) (lf 14430150867) (lf 14430150867)) (node (lf 958563) (lf 126458870415456) (lf 958563) (lf 958563))) (node (node (lf 117108525670547) (lf 11543830572) (lf 972858889278242836) (lf 117108525670547)) (node (lf 35738356244527) (lf 864785690750451752) (lf 35738356244527) (lf 35738356244527)) (node (lf 8120901719) (lf 136347495645242) (lf 8120901719) (lf 8120901719)) (node (lf 2056429) (lf 16844587030) (lf 2056429) (lf 2056429))) (node (node (lf 4228128799) (lf 13422878792) (lf 855775192826560534) (lf 4228128799)) (node (lf 117111747322053) (lf 1117015860944044072) (lf 117111747322053) (lf 117111747322053)) (node (lf 123160269340830) (lf 8486421118188385828936) (lf 123160269340830) (lf 123160269340830)) (node (lf 3195179) (lf 972874284790382640) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335443) (lf 3391845) (lf 7231871349203642138632) (lf 1335443)) (node (lf 90673421238059478307651596) (lf 16644104312) (lf 108857020432416) (lf 90673421238059478307651596)) (node (lf 112713566560397) (lf 8855446056262632734764) (lf 112713566560397) (lf 112713566560397)) (node (lf 109412288176133265261609002) (lf 125358553464916) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 7527046280383705464964) (lf 1026906486007955484) (lf 7453178237092054122508) (lf 7527046280383705464964)) (node (lf 1466531) (lf 900805693421453340) (lf 130854232637520) (lf 1466531)) (node (lf 119311307530389) (lf 8486511180285328752694) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056419) (lf 136354877866086) (lf 2056419) (lf 2056419))) (node (node (lf 2214780937) (lf 1026920779927552054) (lf 882786895388737556) (lf 2214780937)) (node (lf 1581121) (lf 123151745237032) (lf 1581121) (lf 1581121)) (node (lf 136903762043081) (lf 7896107289032050409536) (lf 136903762043081) (lf 136903762043081)) (node (lf 3219847) (lf 1130500273828397082) (lf 3219847) (lf 3219847))) (node (node (lf 53330676293661) (lf 1117004867103031372) (lf 111063023042582) (lf 53330676293661)) (node (lf 98530627489893313900199942) (lf 8412535047308448284716) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1153045214564942040) (lf 13422510152) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3506491) (lf 1130534361105285182) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221601413) (lf 3309935) (lf 909828288926007304) (lf 13221601413)) (node (lf 7449485359) (lf 6715389547731715719196) (lf 8781505954281794551846) (lf 7449485359)) (node (lf 6375989323) (lf 864791188308705334) (lf 6375989323) (lf 6375989323)) (node (lf 15906676941) (lf 1008923971389489238) (lf 15906676941) (lf 15906676941))) (node (node (lf 1695903) (lf 105562176487464) (lf 7453250294686092181516) (lf 1695903)) (node (lf 11437512780695877238806) (lf 8486457122796149047324) (lf 891820483728162884) (lf 11437512780695877238806)) (node (lf 48934106488855) (lf 105559156588602) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 138001058430984) (lf 7986667575) (lf 7986667575))) (node (node (lf 85232590957989897410068490) (lf 475147) (lf 101165002522644) (lf 85232590957989897410068490)) (node (lf 1597507) (lf 12885426216) (lf 1597507) (lf 1597507)) (node (lf 1810525) (lf 8855392024062220468288) (lf 1810525) (lf 1810525)) (node (lf 3211535) (lf 138002265882656) (lf 3211535) (lf 3211535))) (node (node (lf 12013887651) (lf 1008923970718318603) (lf 122052099571734) (lf 12013887651)) (node (lf 44535120453701) (lf 7527136367765052981292) (lf 44535120453701) (lf 44535120453701)) (node (lf 1035953273856082082) (lf 8265096220299510841420) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3227975) (lf 7231754255613330292744) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4899086345) (lf 3506553) (lf 8781532959386884407304) (lf 4899086345)) (node (lf 16040583343) (lf 7379517370382741323804) (lf 1071957878195994672) (lf 16040583343)) (node (lf 44535388905489) (lf 8855301946572114755638) (lf 44535388905489) (lf 44535388905489)) (node (lf 1080995317645164718) (lf 1117015860944044122) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 96766755176584) (lf 819749699509993516) (lf 7969849200743446724620) (lf 96766755176584)) (node (lf 136352328261814) (lf 1008892085552283676) (lf 136352328261814) (lf 136352328261814)) (node (lf 9076798002144061571270) (lf 112157300195386) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17249018041) (lf 792710508083281932) (lf 17249018041) (lf 17249018041))) (node (node (lf 51129505521677) (lf 918844284475113544) (lf 8781623037976501747732) (lf 51129505521677)) (node (lf 1613893) (lf 1008922871206674472) (lf 1613893) (lf 1613893)) (node (lf 14832738461) (lf 1008911876761583680) (lf 14832738461) (lf 14832738461)) (node (lf 3440925) (lf 1130534359494672422) (lf 3440925) (lf 3440925))) (node (node (lf 88858040197222780681601030) (lf 737291) (lf 8191120065332397817882) (lf 88858040197222780681601030)) (node (lf 14564270279) (lf 9150485875051465343020) (lf 14564270279) (lf 14564270279)) (node (lf 13208400238163494748198) (lf 9150593979034708475980) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3211601) (lf 8191020976244990836744) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244383) (lf 765686706262507528) (lf 77978150488493595035746308)) (node (lf 783720904639398026) (lf 1080990363466727526) (lf 111063023042592) (lf 783720904639398026)) (node (lf 44535388921925) (lf 963864884297777196) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175112393) (lf 117661971955796) (lf 16175112393) (lf 16175112393))) (node (node (lf 80999653353768227677749252) (lf 85771235573788) (lf 101164465176588) (lf 80999653353768227677749252)) (node (lf 106114751766673) (lf 7896071240443822080028) (lf 107764488208452) (lf 106114751766673)) (node (lf 14430134419) (lf 116560447045686) (lf 14430134419) (lf 14430134419)) (node (lf 974931) (lf 131956428636256) (lf 974931) (lf 974931))) (node (node (lf 14295474325) (lf 100064886734902) (lf 6125012668180596998164) (lf 14295474325)) (node (lf 34638576148527) (lf 94565113888808) (lf 34638576148527) (lf 34638576148527)) (node (lf 66526426865737) (lf 1080987063388209210) (lf 66526426865737) (lf 66526426865737)) (node (lf 1941725) (lf 16845832214) (lf 1941725) (lf 1941725))) (node (node (lf 6375596059) (lf 954875280517398604) (lf 101166478606358) (lf 6375596059)) (node (lf 117111478853765) (lf 15301640232) (lf 117111478853765) (lf 117111478853765)) (node (lf 1843297) (lf 7896161336625625464904) (lf 1843297) (lf 1843297)) (node (lf 3457325) (lf 104465953628222) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1089541) (lf 3539301) (lf 6494019600652427411464) (lf 1089541)) (node (lf 97318390292621) (lf 819740897712603164) (lf 999917870841004064) (lf 97318390292621)) (node (lf 1062970472097464516) (lf 8855464070661142249516) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7315742821) (lf 1080980466318524500) (lf 7315742821) (lf 7315742821))) (node (node (lf 1187979) (lf 1080949681536499740) (lf 101164465258508) (lf 1187979)) (node (lf 1515699) (lf 9150485866255372320796) (lf 7305793463174249873470) (lf 1515699)) (node (lf 121510599237829) (lf 123157516910646) (lf 121510599237829) (lf 121510599237829)) (node (lf 1859763) (lf 138001460928574) (lf 1859763) (lf 1859763))) (node (node (lf 5972959253) (lf 1080963975187660854) (lf 999880487445200916) (lf 5972959253)) (node (lf 1441187619047702560) (lf 131948912001064) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 136904298930377) (lf 8855337980866691924032) (lf 136904298930377) (lf 136904298930377)) (node (lf 3350935) (lf 1130514567479771162) (lf 3350935) (lf 3350935))) (node (node (lf 87046201075363972919820304) (lf 116557561413716) (lf 130854232637462) (lf 87046201075363972919820304)) (node (lf 118210990497987) (lf 9150404810258172526636) (lf 118210990497987) (lf 118210990497987)) (node (lf 140752589668568) (lf 1026930673317609544) (lf 140752589668568) (lf 140752589668568)) (node (lf 3350935) (lf 1130534361642156102) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3441009) (lf 1071957875511640072) (lf 1105927)) (node (lf 4228243495) (lf 7527046286976412385308) (lf 972868784883367974) (lf 4228243495)) (node (lf 7449862223) (lf 100061598400566) (lf 7449862223) (lf 7449862223)) (node (lf 1957999) (lf 8855464093750886432854) (lf 1957999) (lf 1957999))) (node (node (lf 1140957193) (lf 116557292929064) (lf 7305703363693911605260) (lf 1140957193)) (node (lf 135802505339063) (lf 116558702215196) (lf 8191327254005001420868) (lf 135802505339063)) (node (lf 52232641372183) (lf 1080969471201902650) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577781975) (lf 1130514566271811592) (lf 16577781975) (lf 16577781975))) (node (node (lf 85772310036618) (lf 900825487919087680) (lf 8191210134026410508308) (lf 85772310036618)) (node (lf 5570617411) (lf 1008916274136809512) (lf 5570617411) (lf 5570617411)) (node (lf 6241869853) (lf 8265105220901695832128) (lf 6241869853) (lf 6241869853)) (node (lf 3326223) (lf 138003205521440) (lf 3326223) (lf 3326223))) (node (node (lf 1876131) (lf 1080981567373705302) (lf 765696601867157530) (lf 1876131)) (node (lf 44535120453641) (lf 8265006130714777223212) (lf 44535120453641) (lf 44535120453641)) (node (lf 1603345245797105732) (lf 9150539935839179931724) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3424585) (lf 666607513118081032) (lf 3424585) (lf 3424585)))) (node (node (node (lf 900799099506311300) (lf 3375485) (lf 8191264170624869285896) (lf 900799099506311300)) (node (lf 35737416605737) (lf 8264961085922410414108) (lf 8781505959779352690736) (lf 35737416605737)) (node (lf 62127843385361) (lf 900819987072614454) (lf 62127843385361) (lf 62127843385361)) (node (lf 1974385) (lf 126450951569498) (lf 1974385) (lf 1974385))) (node (node (lf 5570224147) (lf 864785695783780396) (lf 8191264172823892541452) (lf 5570224147)) (node (lf 94905178124558541550665770) (lf 1026906484061798428) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1108007568621101254) (lf 1008922871206674490) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 2056315) (lf 1130512367516958732) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663781805736230924) (lf 963880280480464968) (lf 101165404733462) (lf 85837127663781805736230924)) (node (lf 55530505183301) (lf 14227767336) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332690034767) (lf 1026926275271098432) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211553) (lf 1130512369530224682) (lf 3211553) (lf 3211553))) (node (node (lf 127005875364007) (lf 123154631311456) (lf 7453340374375221149722) (lf 127005875364007)) (node (lf 13490495625) (lf 918828888023990316) (lf 13490495625) (lf 13490495625)) (node (lf 16577847527) (lf 8855464088253328293964) (lf 16577847527) (lf 16577847527)) (node (lf 3375445) (lf 747672307484508168) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1335429) (lf 3375457) (lf 882780298318970888) (lf 1335429)) (node (lf 1417261) (lf 131950724382826) (lf 130854232637472) (lf 1417261)) (node (lf 44535388872717) (lf 8855401020266358947884) (lf 44535388872717) (lf 44535388872717)) (node (lf 131956832239816) (lf 14227816532) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 95118293082253) (lf 900805696709787676) (lf 693631310576697356) (lf 95118293082253)) (node (lf 864788446912544912) (lf 8486367050803601473564) (lf 108863999836230) (lf 864788446912544912)) (node (lf 46734814781461) (lf 963870382929657910) (lf 46734814781461) (lf 46734814781461)) (node (lf 811091) (lf 1117018059967381604) (lf 811091) (lf 811091))) (node (node (lf 5838659603) (lf 954863185621057590) (lf 7231817312605183361044) (lf 5838659603)) (node (lf 106115691372719) (lf 954863182198259752) (lf 106115691372719) (lf 106115691372719)) (node (lf 6510288969) (lf 126450951569466) (lf 6510288969) (lf 6510288969)) (node (lf 17249018049) (lf 16844980246) (lf 17249018049) (lf 17249018049))) (node (node (lf 12819095707) (lf 1008918476045942860) (lf 882802288551657494) (lf 12819095707)) (node (lf 8412670172896167502018) (lf 868392) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 53332689952801) (lf 9150539933640156676168) (lf 53332689952801) (lf 53332689952801)) (node (lf 3359031) (lf 16845832272) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630618117) (lf 3457383) (lf 828759097586614280) (lf 4630618117)) (node (lf 11879686285) (lf 918820090991149084) (lf 828759099599880230) (lf 11879686285)) (node (lf 8707854107422429315212) (lf 8855473077860397006892) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194637) (lf 136353669906516) (lf 7584194637) (lf 7584194637))) (node (node (lf 1695889) (lf 10469212167) (lf 909804095509102604) (lf 1695889)) (node (lf 12349489300) (lf 8412634117704157593628) (lf 891817185193279550) (lf 12349489300)) (node (lf 990910679573217476) (lf 8855473083357955145782) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 958565) (lf 1130484879457419272) (lf 958565) (lf 958565))) (node (node (lf 1261056275651919880) (lf 12214255627) (lf 828755799856988180) (lf 1261056275651919880)) (node (lf 141300197744825) (lf 954868679756480552) (lf 141300197744825) (lf 141300197744825)) (node (lf 1117012018962530504) (lf 8412634137495366893632) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3547567) (lf 137999849668640) (lf 3547567) (lf 3547567))) (node (node (lf 6644097059) (lf 1035944471588290644) (lf 891820483057057814) (lf 6644097059)) (node (lf 127008023044291) (lf 94564040261676) (lf 127008023044291) (lf 127008023044291)) (node (lf 7181475939) (lf 1080973869248757832) (lf 7181475939) (lf 7181475939)) (node (lf 3473729) (lf 138003608223824) (lf 3473729) (lf 3473729)))) (node (node (node (lf 581639) (lf 3391859) (lf 7969849198544423469064) (lf 581639)) (node (lf 11879702695) (lf 8264916049926136627228) (lf 891813892698193962) (lf 11879702695)) (node (lf 14966972615) (lf 100062672142390) (lf 14966972615) (lf 14966972615)) (node (lf 61030076833839) (lf 1080981565830152278) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 3288473609) (lf 126452897726504) (lf 882806691430170636) (lf 3288473609)) (node (lf 1107989974287311026) (lf 9150548916650155622428) (lf 8191327255104513048646) (lf 1107989974287311026)) (node (lf 103367511405016791359471638) (lf 963880277192015930) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2039929) (lf 1130534357481406472) (lf 2039929) (lf 2039929))) (node (node (lf 18143888236557) (lf 1026926274868150283) (lf 891794095449096212) (lf 18143888236557)) (node (lf 14161584323) (lf 954875276826345512) (lf 14161584323) (lf 14161584323)) (node (lf 6241820749) (lf 9150548936441364922432) (lf 6241820749) (lf 6241820749)) (node (lf 3424537) (lf 1130500274633703462) (lf 3424537) (lf 3424537))) (node (node (lf 125355869618308) (lf 14362435670) (lf 891797393312579610) (lf 125355869618308)) (node (lf 48933166948361) (lf 8855301941074556616748) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676933) (lf 9150548943038434689100) (lf 15906676933) (lf 15906676933)) (node (lf 3195211) (lf 6493920521460625080328) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1138699) (lf 3473789) (lf 8781650052977196253192) (lf 1138699)) (node (lf 62125695672337) (lf 100066027552796) (lf 7969885249331675054128) (lf 62125695672337)) (node (lf 101553901283135817486237712) (lf 109963377180726) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1657386792661942320) (lf 16107044954) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 12013756563) (lf 954857688062918700) (lf 765693303332192276) (lf 12013756563)) (node (lf 4362575931) (lf 1080949679992946716) (lf 4362575931) (lf 4362575931)) (node (lf 48934106603593) (lf 14227767354) (lf 48934106603593) (lf 48934106603593)) (node (lf 1007725) (lf 81372115025940) (lf 1007725) (lf 1007725))) (node (node (lf 86321998758028) (lf 1026930675263766600) (lf 12348293142) (lf 86321998758028)) (node (lf 55531042021381) (lf 1080981565829988392) (lf 55531042021381) (lf 55531042021381)) (node (lf 105784551419033653416149022) (lf 126456722931776) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211559) (lf 1130534359763107882) (lf 3211559) (lf 3211559))) (node (node (lf 1035927981531652230) (lf 15033491552) (lf 999890383049900064) (lf 1035927981531652230)) (node (lf 58829979623499) (lf 918828889097732140) (lf 58829979623499) (lf 58829979623499)) (node (lf 16577781927) (lf 126457528238156) (lf 16577781927) (lf 16577781927)) (node (lf 3490133) (lf 882780298318888968) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1597575) (lf 3490145) (lf 972852292208558088) (lf 1597575)) (node (lf 33538393350157) (lf 1138794) (lf 891820483057057824) (lf 33538393350157)) (node (lf 100344827939109294114947084) (lf 94565114265644) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 59930564976683) (lf 123159530176596) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 112711552835717) (lf 963856091493089308) (lf 828747003226963980) (lf 112711552835717)) (node (lf 1080969475564863632) (lf 105563585773596) (lf 111063023091786) (lf 1080969475564863632)) (node (lf 102762974708232082422267924) (lf 1035927976699183158) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2056439) (lf 136354743648356) (lf 2056439) (lf 2056439))) (node (node (lf 84023517546408279781031942) (lf 100064886997046) (lf 765693303332274196) (lf 84023517546408279781031942)) (node (lf 105565935550622) (lf 1080963973643681832) (lf 105565935550622) (lf 105565935550622)) (node (lf 119311441764553) (lf 868410) (lf 119311441764553) (lf 119311441764553)) (node (lf 1157561459784024256) (lf 137999044313114) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 35736342749213) (lf 112157300195339) (lf 999895880608120854) (lf 35736342749213)) (node (lf 8412670172895966150788) (lf 819749694074175532) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 12986944728738332016672) (lf 9150548940839411433544) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3359035) (lf 1130512370872401982) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122437) (lf 3457387) (lf 7969786148149640167432) (lf 1122437)) (node (lf 1062946280693907596) (lf 1026906483658653724) (lf 972878685722574886) (lf 1062946280693907596)) (node (lf 5436465223) (lf 11543593004) (lf 5436465223) (lf 5436465223)) (node (lf 7315497005) (lf 1080981565830021206) (lf 7315497005) (lf 7315497005))) (node (node (lf 1302663) (lf 100064618266664) (lf 7969741114352389636108) (lf 1302663)) (node (lf 65424633159703) (lf 112160655638556) (lf 972881979022901310) (lf 65424633159703)) (node (lf 990910679573102740) (lf 9150666024534118629430) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 8121147479) (lf 137997836353544) (lf 8121147479) (lf 8121147479))) (node (node (lf 50031738724379) (lf 123151745236999) (lf 792714903646765076) (lf 50031738724379)) (node (lf 1153027620231119024) (lf 1026926274868150312) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 104576584825608357357961290) (lf 112163071557696) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3195149) (lf 138000520839200) (lf 3195149) (lf 3195149))) (node (node (lf 1859747) (lf 14227767307) (lf 972886377069330454) (lf 1859747)) (node (lf 8486466154191170060422) (lf 1080958476085575724) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15369789635) (lf 131954818023496) (lf 15369789635) (lf 15369789635)) (node (lf 3178821) (lf 5682227753418909384712) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1122313) (lf 3408249) (lf 7453367386077380771848) (lf 1122313)) (node (lf 12819226795) (lf 9150359765465805717532) (lf 855785096081817648) (lf 12819226795)) (node (lf 62127843434569) (lf 7379562420672666271798) (lf 62127843434569) (lf 62127843434569)) (node (lf 13503516619794991923246) (lf 136353804124246) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5436219409) (lf 1105960) (lf 972878683977744396) (lf 5436219409)) (node (lf 12953526455) (lf 85769021243420) (lf 12953526455) (lf 12953526455)) (node (lf 135804653084887) (lf 1117002666804314170) (lf 135804653084887) (lf 135804653084887)) (node (lf 206716307144792) (lf 137998104789004) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 18143888187405) (lf 12886007872) (lf 7969903248337021779988) (lf 18143888187405)) (node (lf 15235342531) (lf 112157300195368) (lf 15235342531) (lf 15235342531)) (node (lf 15101305037) (lf 1116998268757950528) (lf 15101305037) (lf 15101305037)) (node (lf 3195163) (lf 1130514568285077542) (lf 3195163) (lf 3195163))) (node (node (lf 30239724216359) (lf 136348502523994) (lf 7305658335394219212826) (lf 30239724216359)) (node (lf 12101460473106039095304) (lf 8412616112101741101100) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1892455) (lf 1117004865827717196) (lf 1892455) (lf 1892455)) (node (lf 3440973) (lf 7305577260705321746440) (lf 3440973) (lf 3440973)))) (node (node (node (lf 614411) (lf 9060024331) (lf 828743704692031500) (lf 614411)) (node (lf 62126769446929) (lf 85767947239452) (lf 882809992917844030) (lf 62126769446929)) (node (lf 5839167571) (lf 8486421108292781178934) (lf 5839167571) (lf 5839167571)) (node (lf 16175194289) (lf 8855464099248444571744) (lf 16175194289) (lf 16175194289))) (node (node (lf 5704425491) (lf 94567328989228) (lf 882786895388655636) (lf 5704425491)) (node (lf 4362575901) (lf 131951865233436) (lf 4362575901) (lf 4362575901)) (node (lf 66526963769431) (lf 14362001466) (lf 66526963769431) (lf 66526963769431)) (node (lf 892989) (lf 1130494775867523092) (lf 892989) (lf 892989))) (node (node (lf 120956816359564) (lf 109960491778120) (lf 5368971286) (lf 120956816359564)) (node (lf 117111478853827) (lf 7114276904) (lf 117111478853827) (lf 117111478853827)) (node (lf 123710025162959) (lf 9150666030031676768320) (lf 123710025162959) (lf 123710025162959)) (node (lf 3408169) (lf 1130507971886301232) (lf 3408169) (lf 3408169))) (node (node (lf 162730472685576) (lf 125353654567012) (lf 101166881308704) (lf 162730472685576)) (node (lf 99740291179273090748661770) (lf 7896161321232462676012) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9076870067985174806694) (lf 9150666036628746534988) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424599) (lf 972852292208476168) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 286739) (lf 3473755) (lf 7969687068957837836296) (lf 286739)) (node (lf 90067113590792198824411146) (lf 15301640203) (lf 104465953177632) (lf 90067113590792198824411146)) (node (lf 112163810721930) (lf 8855392013067104190508) (lf 112163810721930) (lf 112163810721930)) (node (lf 16175128777) (lf 8412679184486756958292) (lf 16175128777) (lf 16175128777))) (node (node (lf 1155085) (lf 85770966990876) (lf 693631310174011404) (lf 1155085)) (node (lf 106114751783085) (lf 10469457948) (lf 1071961177267748926) (lf 106114751783085)) (node (lf 14295916739) (lf 954863183674900534) (lf 14295916739) (lf 14295916739)) (node (lf 958547) (lf 1080987063388291168) (lf 958547) (lf 958547))) (node (node (lf 14295408787) (lf 11543085067) (lf 999880487445118996) (lf 14295408787)) (node (lf 35738356244511) (lf 963864884028997672) (lf 35738356244511) (lf 35738356244511)) (node (lf 53332287332425) (lf 737338) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056413) (lf 137999849668630) (lf 2056413) (lf 2056413))) (node (node (lf 6375612447) (lf 13422362635) (lf 91264834125846) (lf 6375612447)) (node (lf 125907840344261) (lf 15033172008) (lf 125907840344261) (lf 125907840344261)) (node (lf 123160269275294) (lf 918844282260521032) (lf 123160269275294) (lf 123160269275294)) (node (lf 3260715) (lf 1130525564072607792) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597587) (lf 3424613) (lf 747672310303211528) (lf 1597587)) (node (lf 11068532865973856059404) (lf 16643981323) (lf 972886377069330464) (lf 11068532865973856059404)) (node (lf 130305886871693) (lf 9150593961442522431532) (lf 130305886871693) (lf 130305886871693)) (node (lf 109412288167125515646877738) (lf 1035944469642133588) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 7527046286980976582794) (lf 1026906486276390940) (lf 693631313797922828) (lf 7527046286980976582794)) (node (lf 1466515) (lf 8265042150715703230492) (lf 999917876880851032) (lf 1466515)) (node (lf 121510330785989) (lf 1008906379203444790) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056403) (lf 16107044970) (lf 2056403) (lf 2056403))) (node (node (lf 5972959255) (lf 1035927978913873974) (lf 891794094777696276) (lf 5972959255)) (node (lf 35738356162593) (lf 125351036928040) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709622493385) (lf 900825484630753344) (lf 123709622493385) (lf 123709622493385)) (node (lf 3252619) (lf 138001058578458) (lf 3252619) (lf 3252619))) (node (node (lf 4362346513) (lf 13691314252) (lf 12348686358) (lf 4362346513)) (node (lf 98531217785703672605851654) (lf 8486322023603420708908) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123709958095064) (lf 1008916274808094792) (lf 123709958095064) (lf 123709958095064)) (node (lf 3522875) (lf 1130514570432561222) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1220741) (lf 3342703) (lf 101164197216264) (lf 1220741)) (node (lf 3154468903) (lf 774704901707366428) (lf 882796791798988838) (lf 3154468903)) (node (lf 7449731147) (lf 900819985864540214) (lf 7449731147) (lf 7449731147)) (node (lf 15906676909) (lf 8855446079352376918102) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695919) (lf 109960223064104) (lf 765688907835981836) (lf 1695919)) (node (lf 11437512784544503480342) (lf 954848890023739420) (lf 7969885260326791331908) (lf 11437512784544503480342)) (node (lf 52232641470535) (lf 1026926274868150330) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712130791) (lf 1130507969201946632) (lf 16712130791) (lf 16712130791))) (node (node (lf 87421711769747) (lf 1138746) (lf 972878684514615316) (lf 87421711769747)) (node (lf 4765294659) (lf 918844280247222312) (lf 4765294659) (lf 4765294659)) (node (lf 6510321755) (lf 9150539929242110165056) (lf 6510321755) (lf 6510321755)) (node (lf 3244303) (lf 7852392480) (lf 3244303) (lf 3244303))) (node (node (lf 15235113123) (lf 1035945571099918422) (lf 999917870841004054) (lf 15235113123)) (node (lf 48933166964805) (lf 7822284272944942678060) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876069) (lf 8412670172889455689804) (lf 1876069) (lf 1876069)) (node (lf 3260743) (lf 7305541231908302716936) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4899282953) (lf 3539321) (lf 891787498379329544) (lf 4899282953)) (node (lf 8781505959783715651750) (lf 7527091322972686172188) (lf 7453340386469849055280) (lf 8781505959783715651750)) (node (lf 62128917192781) (lf 105565330604086) (lf 62128917192781) (lf 62128917192781)) (node (lf 131957436039342) (lf 15033172058) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1543675923) (lf 94567328596012) (lf 7453376395475658784780) (lf 1543675923)) (node (lf 33539064422427) (lf 8855446047466539712540) (lf 33539064422427) (lf 33539064422427)) (node (lf 999917878962176198) (lf 1117004865827602490) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 141303956054201) (lf 1130500272888872972) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 85837127663781805736280084) (lf 954873081225707592) (lf 84664543035414) (lf 85837127663781805736280084)) (node (lf 42336097181763) (lf 1026937269984591912) (lf 42336097181763) (lf 42336097181763)) (node (lf 1008927826794610844) (lf 8855446067257749012544) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3490077) (lf 1130500274902138922) (lf 3490077) (lf 3490077))) (node (node (lf 88859811084653856798556166) (lf 1138778) (lf 828759098794573850) (lf 88859811084653856798556166)) (node (lf 13490512009) (lf 109962706092076) (lf 13490512009) (lf 13490512009)) (node (lf 16040911075) (lf 123158993305676) (lf 16040911075) (lf 16040911075)) (node (lf 3244369) (lf 8781316786604770230280) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1106053) (lf 3277151) (lf 792708304429383688) (lf 1106053)) (node (lf 95669055742090) (lf 15436144742) (lf 12348686368) (lf 95669055742090)) (node (lf 51132727140427) (lf 8265105209906579554348) (lf 51132727140427) (lf 51132727140427)) (node (lf 16711983305) (lf 1008922871206723668) (lf 16711983305) (lf 16711983305))) (node (node (lf 81000833945388945089052676) (lf 864776894657298439) (lf 882782497342144524) (lf 81000833945388945089052676)) (node (lf 132504104607917) (lf 864776896402423836) (lf 972885284000301124) (lf 132504104607917)) (node (lf 963886882651390098) (lf 963870381855916086) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 974899) (lf 136354475212896) (lf 974899) (lf 974899))) (node (node (lf 14295408773) (lf 864791193073483830) (lf 6272586620770541846548) (lf 14295408773)) (node (lf 96111964126363120197550110) (lf 1116987273641295912) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 5973385289) (lf 15033172026) (lf 5973385289) (lf 5973385289)) (node (lf 140754267504860) (lf 138001460477974) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 4228112407) (lf 963882479503720524) (lf 972870983906312214) (lf 4228112407)) (node (lf 125908377247941) (lf 126450951569448) (lf 125908377247941) (lf 125908377247941)) (node (lf 53332690051105) (lf 954873078205808712) (lf 53332690051105) (lf 53332690051105)) (node (lf 3522861) (lf 138001461477438) (lf 3522861) (lf 3522861)))) (node (node (node (lf 872488965) (lf 3359079) (lf 7231889363602151653384) (lf 872488965)) (node (lf 11611234445) (lf 85765799608348) (lf 1071975465952673824) (lf 11611234445)) (node (lf 990904631520952460) (lf 9150611975841031946284) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7315742797) (lf 14227947604) (lf 7315742797) (lf 7315742797))) (node (node (lf 1187975) (lf 1080949681804935196) (lf 855760899175350284) (lf 1187975)) (node (lf 12416606357) (lf 109961632350236) (lf 882809985938522174) (lf 12416606357)) (node (lf 121510599237781) (lf 1026920777712959542) (lf 121510599237781) (lf 121510599237781)) (node (lf 1728691) (lf 1130480481410842632) (lf 1728691) (lf 1728691))) (node (node (lf 5972860937) (lf 1080963975456096310) (lf 7305658332095684329492) (lf 5972860937)) (node (lf 1441187619047604256) (lf 136347495383080) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9150593986187843240136) (lf 9150485886046581620800) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3449251) (lf 137999044706330) (lf 3449251) (lf 3449251))) (node (node (lf 1335331) (lf 1008922873824018516) (lf 891817184522125334) (lf 1335331)) (node (lf 127007083520195) (lf 100067101294636) (lf 127007083520195) (lf 127007083520195)) (node (lf 140752589652184) (lf 8855464086054305038408) (lf 140752589652184) (lf 140752589652184)) (node (lf 3375425) (lf 138002265931850) (lf 3375425) (lf 3375425)))) (node (node (node (lf 73735) (lf 3457393) (lf 7231979435594699227144) (lf 73735)) (node (lf 7449468967) (lf 7822194192156302082076) (lf 8191327237512327004198) (lf 7449468967)) (node (lf 13893198023) (lf 1008906378532044854) (lf 13893198023) (lf 13893198023)) (node (lf 62129856929895) (lf 9150611998930776129622) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 2214731789) (lf 117656804573224) (lf 7453277316283856453644) (lf 2214731789)) (node (lf 105015642841255) (lf 8265105201110486532124) (lf 8781560015069509140550) (lf 105015642841255)) (node (lf 65426780905495) (lf 1116998268757737530) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577781943) (lf 137997836746760) (lf 16577781943) (lf 16577781943))) (node (node (lf 86871821664394) (lf 963875882433953856) (lf 7305793440084505690132) (lf 86871821664394)) (node (lf 6644359235) (lf 1026930672914726952) (lf 6644359235) (lf 6644359235)) (node (lf 6510321749) (lf 8412679173491640680512) (lf 6510321749) (lf 6510321749)) (node (lf 3227927) (lf 138003608223776) (lf 3227927) (lf 3227927))) (node (node (lf 1417349) (lf 1117010364392734806) (lf 101165404782618) (lf 1417349)) (node (lf 48933166964745) (lf 8412580083304722071596) (lf 48933166964745) (lf 48933166964745)) (node (lf 1603345246266892356) (lf 116561923440716) (lf 1603345246266892356) (lf 1603345246266892356)) (node (lf 3457353) (lf 5682263782215928414216) (lf 3457353) (lf 3457353)))) (node (node (node (lf 900799099506311300) (lf 3391869) (lf 972852292208951304) (lf 900799099506311300)) (node (lf 26941055115281) (lf 8412535038512355262492) (lf 882802289357127728) (lf 26941055115281)) (node (lf 62128917192721) (lf 8265042165009354391606) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856716849) (lf 15435874394) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10403094675) (lf 900814492534374444) (lf 8781559983183671934988) (lf 10403094675)) (node (lf 94905178124558541550665754) (lf 125354795368476) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1108007568553951430) (lf 1026937269984591930) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1007723) (lf 1130514566540247052) (lf 1007723) (lf 1007723))) (node (node (lf 86322065875085) (lf 109960491647048) (lf 972862187813158934) (lf 86322065875085)) (node (lf 42336097181701) (lf 117653784674344) (lf 42336097181701) (lf 42336097181701)) (node (lf 53332690034719) (lf 8855464081656258527296) (lf 53332690034719) (lf 53332690034719)) (node (lf 3277089) (lf 1130514568553513002) (lf 3277089) (lf 3277089))) (node (node (lf 819750800901554310) (lf 1080987063388209163) (lf 891797393983979546) (lf 819750800901554310)) (node (lf 14564270217) (lf 8265060173910305767468) (lf 14564270217) (lf 14564270217)) (node (lf 16040911047) (lf 9150611993433217990732) (lf 16040911047) (lf 16040911047)) (node (lf 3391829) (lf 792708304429301768) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1597573) (lf 3408225) (lf 891787497707929608) (lf 1597573)) (node (lf 26941055131661) (lf 136348770959466) (lf 104458973855776) (lf 26941055131661)) (node (lf 51132727140365) (lf 9150548925446248644652) (lf 51132727140365) (lf 51132727140365)) (node (lf 136354878750920) (lf 8412724220483030745172) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 112710479126669) (lf 918820094950866972) (lf 6125012663782550487052) (lf 112710479126669)) (node (lf 1080969475564880044) (lf 864776897476165660) (lf 972886383511928902) (lf 1080969475564880044)) (node (lf 51133264076869) (lf 8855401025763917086774) (lf 51133264076869) (lf 51133264076869)) (node (lf 811059) (lf 15301689444) (lf 811059) (lf 811059))) (node (node (lf 3691241495) (lf 954863185889493046) (lf 7305604288900155785236) (lf 3691241495)) (node (lf 106115691372703) (lf 1008906378532012072) (lf 106115691372703) (lf 106115691372703)) (node (lf 8120967257) (lf 1080990361923141690) (lf 8120967257) (lf 8120967257)) (node (lf 17248952545) (lf 138003205521430) (lf 17248952545) (lf 17248952545))) (node (node (lf 14966579355) (lf 1026932874555457612) (lf 891809487940616214) (lf 14966579355)) (node (lf 7822338331541218279556) (lf 1117024657037197352) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 53332287299617) (lf 116561655005256) (lf 53332287299617) (lf 53332287299617)) (node (lf 3408183) (lf 138003206307928) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630683653) (lf 3359083) (lf 7010555456314998652936) (lf 4630683653)) (node (lf 15906250925) (lf 954848888546983964) (lf 855785095410728998) (lf 15906250925)) (node (lf 1062970472097415308) (lf 126455380754476) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7584194605) (lf 1008923970718351446) (lf 7584194605) (lf 7584194605))) (node (node (lf 1302667) (lf 10470088732) (lf 76971182915596) (lf 1302667)) (node (lf 1499191) (lf 8486421093999130017820) (lf 7969885257028256448574) (lf 1499191)) (node (lf 990910679573217428) (lf 126456051843126) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 958549) (lf 137997836271624) (lf 958549) (lf 958549))) (node (node (lf 1261056276323024904) (lf 12214951990) (lf 7969759133148945661972) (lf 1261056276323024904)) (node (lf 141300197744817) (lf 963875879145439272) (lf 141300197744817) (lf 141300197744817)) (node (lf 1117015867454570696) (lf 918839884214009920) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3178761) (lf 138000118136864) (lf 3178761) (lf 3178761))) (node (node (lf 1368227) (lf 116557561544788) (lf 909834881834975254) (lf 1368227)) (node (lf 127008023109831) (lf 1026915279751823404) (lf 127008023109831) (lf 127008023109831)) (node (lf 7181492323) (lf 1117002666804592712) (lf 7181492323) (lf 7181492323)) (node (lf 3506497) (lf 138004682096720) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1122439) (lf 3424627) (lf 8191210127429340741640) (lf 1122439)) (node (lf 12819243183) (lf 8412490002516081475612) (lf 909828291207708714) (lf 12819243183)) (node (lf 16040714439) (lf 1080963973643714614) (lf 16040714439) (lf 16040714439)) (node (lf 110620845065368920025317422) (lf 14362165334) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5435957257) (lf 9329000488) (lf 891813890684928012) (lf 5435957257)) (node (lf 1107986675685277862) (lf 117658213859356) (lf 999917870841004112) (lf 1107986675685277862)) (node (lf 122610110882003) (lf 109957203165242) (lf 122610110882003) (lf 122610110882003)) (node (lf 1693419988264583256) (lf 1130484879725854732) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 33537319477275) (lf 1026926277485690944) (lf 7969885233938512265236) (lf 33537319477275)) (node (lf 15235326147) (lf 112156226453544) (lf 15235326147) (lf 15235326147)) (node (lf 6241820701) (lf 117660629778496) (lf 6241820701) (lf 6241820701)) (node (lf 3490073) (lf 138001058676774) (lf 3490073) (lf 3490073))) (node (node (lf 1368103) (lf 123154631229530) (lf 84667764310042) (lf 1368103)) (node (lf 48933703852041) (lf 9150449846254446313516) (lf 48933703852041) (lf 48933703852041)) (node (lf 1941733) (lf 117661435084876) (lf 1941733) (lf 1941733)) (node (lf 3293515) (lf 828743704423596040) (lf 3293515) (lf 3293515)))) (node (node (node (lf 106507) (lf 3506557) (lf 666609712141336588) (lf 106507)) (node (lf 35737416572945) (lf 864776894657544220) (lf 8191246178216592326704) (lf 35737416572945)) (node (lf 101553901350691461298487312) (lf 7822338321638029361206) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1657386792527724592) (lf 16643981402) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 14161240211) (lf 94564040146951) (lf 792714901499068436) (lf 14161240211)) (node (lf 4094124077) (lf 1116978477548781596) (lf 4094124077) (lf 4094124077)) (node (lf 66526426882133) (lf 1008923970718318650) (lf 66526426882133) (lf 66526426882133)) (node (lf 1007709) (lf 137998641578004) (lf 1007709) (lf 1007709))) (node (node (lf 120956816408724) (lf 1026930672914726923) (lf 104457765650454) (lf 120956816408724)) (node (lf 97926090784102505085681668) (lf 1117010363385823272) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 12913153249393756454942) (lf 1080969471202246720) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3227943) (lf 101166881923120) (lf 3227943) (lf 3227943))) (node (node (lf 8486322024707295297670) (lf 15033171979) (lf 972870983906312224) (lf 8486322024707295297670)) (node (lf 58829979639883) (lf 8855355984270085161004) (lf 58829979639883) (lf 58829979639883)) (node (lf 15503777959) (lf 1080976068272013388) (lf 15503777959) (lf 15503777959)) (node (lf 3539285) (lf 891787497707847688) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 999873890375434248) (lf 1204363)) (node (lf 11068316686594672508940) (lf 16107233392) (lf 107757508788256) (lf 11068316686594672508940)) (node (lf 100344827939107644646129676) (lf 11543461932) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 61030076604459) (lf 8486529211176512684116) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112711552966797) (lf 85770967400476) (lf 7010456379322219577356) (lf 112711552966797)) (node (lf 1466419) (lf 7527172387765978988572) (lf 999910180299456586) (lf 1466419)) (node (lf 102762974726246480931749908) (lf 100062672404534) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023651) (lf 1080990361923174502) (lf 2023651) (lf 2023651))) (node (node (lf 2214780949) (lf 1008906381149601846) (lf 792714901499150356) (lf 2214780949)) (node (lf 105565935485086) (lf 12214255656) (lf 105565935485086) (lf 105565935485086)) (node (lf 136903762043093) (lf 16107044922) (lf 136903762043093) (lf 136903762043093)) (node (lf 3162371) (lf 1130494776270176282) (lf 3162371) (lf 3162371))) (node (node (lf 4362346527) (lf 112159515033676) (lf 104465953177622) (lf 4362346527)) (node (lf 8412670172896167501956) (lf 7084369473998944649260) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 12986944727638820388896) (lf 117661166649416) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3391803) (lf 1130514569895690302) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221568645) (lf 3506539) (lf 855785093397463048) (lf 13221568645)) (node (lf 3288719403) (lf 85769020833820) (lf 1071957877524906022) (lf 3288719403)) (node (lf 6376005711) (lf 9150666019036560490540) (lf 6376005711) (lf 6376005711)) (node (lf 16175177957) (lf 1117010363385856086) (lf 16175177957) (lf 16175177957))) (node (node (lf 1433735) (lf 100064886702120) (lf 828755799320117260) (lf 1433735)) (node (lf 11437260579116744491030) (lf 7896161312436369653788) (lf 999903577189777470) (lf 11437260579116744491030)) (node (lf 1761367) (lf 131953610063926) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 1130494775062216712) (lf 8121147447) (lf 8121147447))) (node (node (lf 85231410240267290920763402) (lf 125353654517818) (lf 7969786154746709934100) (lf 85231410240267290920763402)) (node (lf 140750441922744) (lf 1035933474257109032) (lf 140750441922744) (lf 140750441922744)) (node (lf 104576584825608357357961242) (lf 7896161332227578953792) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3244301) (lf 16845832224) (lf 3244301) (lf 3244301))) (node (node (lf 11476983971) (lf 14228217940) (lf 111056043720726) (lf 11476983971)) (node (lf 8486466157489772093574) (lf 1116987273641410604) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15369789603) (lf 136352864600136) (lf 15369789603) (lf 15369789603)) (node (lf 3195205) (lf 630578716770140168) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2751537157) (lf 3424633) (lf 882780299124572168) (lf 2751537157)) (node (lf 16040452267) (lf 94568469331996) (lf 882806693846089776) (lf 16040452267)) (node (lf 62128917192783) (lf 7896071254737473241142) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192058063) (lf 1026943867054456922) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 9731940489) (lf 327691) (lf 999900281742016524) (lf 9731940489)) (node (lf 16711622839) (lf 1116978477548650524) (lf 16711622839) (lf 16711622839)) (node (lf 135804250415303) (lf 13422362682) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130777) (lf 1130494775330652172) (lf 16712130777) (lf 16712130777))) (node (node (lf 33537319477269) (lf 12885426187) (lf 972858889278717972) (lf 33537319477269)) (node (lf 14161633475) (lf 1117004865827602472) (lf 14161633475) (lf 14161633475)) (node (lf 15101304989) (lf 12885639232) (lf 15101304989) (lf 15101304989)) (node (lf 3244315) (lf 137999850012710) (lf 3244315) (lf 3244315))) (node (node (lf 56628003282983) (lf 136348770959450) (lf 828755800259641370) (lf 56628003282983)) (node (lf 12101460473106039078920) (lf 8486403088396713525292) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 61029808136231) (lf 13690945612) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457357) (lf 7453151213295266594824) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1155211) (lf 100064618266635) (lf 7010429357724455305228) (lf 1155211)) (node (lf 91880723694654925561987088) (lf 1026906483658801180) (lf 891817192172601406) (lf 91880723694654925561987088)) (node (lf 6107603027) (lf 9150503894947532996662) (lf 6107603027) (lf 6107603027)) (node (lf 16175177905) (lf 125359358771296) (lf 16175177905) (lf 16175177905))) (node (node (lf 5704491029) (lf 1080958477897957420) (lf 891794094777614356) (lf 5704491029)) (node (lf 4094009373) (lf 136349911810076) (lf 4094009373) (lf 4094009373)) (node (lf 6510288983) (lf 123151745499194) (lf 6510288983) (lf 6510288983)) (node (lf 761917) (lf 1130507970007253012) (lf 761917) (lf 761917))) (node (node (lf 1302559) (lf 1080973870792310856) (lf 118753161642006) (lf 1302559)) (node (lf 117111747289283) (lf 737320) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025162911) (lf 131954281152576) (lf 123710025162911) (lf 123710025162911)) (node (lf 3424553) (lf 1130512369932877872) (lf 3424553) (lf 3424553))) (node (node (lf 1333091880732508168) (lf 1080989264223535204) (lf 882802288551657504) (lf 1333091880732508168)) (node (lf 113813212455107) (lf 954857685043019820) (lf 113813212455107) (lf 113813212455107)) (node (lf 16175128805) (lf 131955086458956) (lf 16175128805) (lf 16175128805)) (node (lf 3490135) (lf 999873890375352328) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 548883) (lf 3490139) (lf 8191047997842755108872) (lf 548883)) (node (lf 90068884478223274941366282) (lf 15301959780) (lf 107764488110112) (lf 90068884478223274941366282)) (node (lf 113263322349706) (lf 9150539918246993887276) (lf 113263322349706) (lf 113263322349706)) (node (lf 16711999689) (lf 963886875604074580) (lf 16711999689) (lf 16711999689))) (node (node (lf 24740152582149) (lf 819740903148535836) (lf 76967961608204) (lf 24740152582149)) (node (lf 132503030849709) (lf 7379562406379015110684) (lf 891820490707484740) (lf 132503030849709)) (node (lf 14295916691) (lf 8855392018564662329398) (lf 14295916691) (lf 14295916691)) (node (lf 1007735) (lf 15033253984) (lf 1007735) (lf 1007735))) (node (node (lf 10537312389) (lf 11543863340) (lf 1071938082556788756) (lf 10537312389)) (node (lf 35738356211759) (lf 1026915279751708712) (lf 35738356211759) (lf 35738356211759)) (node (lf 66526963769429) (lf 1026943867054456890) (lf 66526963769429) (lf 66526963769429)) (node (lf 2105581) (lf 138000118136854) (lf 2105581) (lf 2105581))) (node (node (lf 2080595991) (lf 13422911560) (lf 972868784883023894) (lf 2080595991)) (node (lf 112713432342661) (lf 125351439925288) (lf 112713432342661) (lf 112713432342661)) (node (lf 1008928926440472734) (lf 9150503904843137646664) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3326251) (lf 1071953476190060592) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1597603) (lf 3457381) (lf 7969741112153366380552) (lf 1597603)) (node (lf 11068532865974057410572) (lf 16644137080) (lf 111056043720736) (lf 11068532865974057410572)) (node (lf 121509793800333) (lf 123156845821996) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941613) (lf 8855473099850629562452) (lf 1941613) (lf 1941613))) (node (node (lf 7527046286980775231620) (lf 1035913685262712860) (lf 765688905285763084) (lf 7527046286980775231620)) (node (lf 12282388643) (lf 8486403079600620503068) (lf 1071975470918910040) (lf 12282388643)) (node (lf 121510330785941) (lf 8855446061760190873654) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056371) (lf 16643981418) (lf 2056371) (lf 2056371))) (node (node (lf 5972877321) (lf 1035927979182309430) (lf 81369229426708) (lf 5972877321)) (node (lf 35738221944865) (lf 126450682773544) (lf 35738221944865) (lf 35738221944865)) (node (lf 136904298930389) (lf 8265042170506912530496) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260675) (lf 1130507970409906202) (lf 3260675) (lf 3260675))) (node (node (lf 6509830161) (lf 13690830859) (lf 118759604551702) (lf 6509830161)) (node (lf 98531217821735768226848774) (lf 819749697295401004) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1153045214564942040) (lf 9150593976835685220424) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3244351) (lf 138001997496390) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13221666949) (lf 3375473) (lf 972878683709308936) (lf 13221666949)) (node (lf 4228243499) (lf 7084324429206577840156) (lf 7969876236634862157862) (lf 4228243499)) (node (lf 6375989319) (lf 918834384642457654) (lf 6375989319) (lf 6375989319)) (node (lf 15906480301) (lf 9150593984532266614870) (lf 15906480301) (lf 15906480301))) (node (node (lf 7600842271574581133446) (lf 112155286634503) (lf 8191120057635816423436) (lf 7600842271574581133446)) (node (lf 101717107957927) (lf 8855392004271011168284) (lf 972885277557784644) (lf 101717107957927)) (node (lf 47834326425623) (lf 1035933474257109050) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130775) (lf 1130511267736879112) (lf 16712130775) (lf 16712130775))) (node (node (lf 711654513434574986) (lf 900825487650652224) (lf 7305766418486741418004) (lf 711654513434574986)) (node (lf 6644342851) (lf 954873077803057192) (lf 6644342851) (lf 6644342851)) (node (lf 6241869909) (lf 116561118134336) (lf 6241869909) (lf 6241869909)) (node (lf 3260687) (lf 16844980256) (lf 3260687) (lf 3260687))) (node (node (lf 1417379) (lf 1035945571368353878) (lf 1071975465952673814) (lf 1417379)) (node (lf 40136939708425) (lf 7896071249239915102252) (lf 40136939708425) (lf 40136939708425)) (node (lf 13134604257418382426180) (lf 8486457149184428113996) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3342663) (lf 7453115184498247565320) (lf 3342663) (lf 3342663)))) (node (node (node (lf 79791760605864921497911300) (lf 3187075) (lf 7969885227341442498568) (lf 79791760605864921497911300)) (node (lf 1450033) (lf 7822239228152575868956) (lf 7969849220534656024624) (lf 1450033)) (node (lf 62128917192777) (lf 7527172402059630149686) (lf 62128917192777) (lf 62128917192777)) (node (lf 1080995317645164718) (lf 125351439925338) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1812111379) (lf 864785690750451719) (lf 909804095912099852) (lf 1812111379)) (node (lf 34638576050203) (lf 9150593952646429409308) (lf 34638576050203) (lf 34638576050203)) (node (lf 1108007568621101266) (lf 13690830906) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 16711884985) (lf 138001058463756) (lf 16711884985) (lf 16711884985))) (node (node (lf 85837127663781805736280076) (lf 954873077803057163) (lf 747682203089190934) (lf 85837127663781805736280076)) (node (lf 55531042021443) (lf 116555346772008) (lf 55531042021443) (lf 55531042021443)) (node (lf 1826911) (lf 9150593972437638709312) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 138001058709546) (lf 3522845) (lf 3522845))) (node (node (lf 88859811120685952352403462) (lf 1026943869403299936) (lf 7010555466210603302938) (lf 88859811120685952352403462)) (node (lf 14564270277) (lf 7822338316140471222316) (lf 14564270277) (lf 14564270277)) (node (lf 15504007367) (lf 8486529206778466173004) (lf 15504007367) (lf 15504007367)) (node (lf 3293521) (lf 693629111150755848) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 101164196823048) (lf 1138821)) (node (lf 94569476931722) (lf 15435874315) (lf 118759604551712) (lf 94569476931722)) (node (lf 44535388921869) (lf 8412679162496524402732) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712081609) (lf 116555346821204) (lf 16712081609) (lf 16712081609))) (node (node (lf 81000834017446539126980612) (lf 864776899690758172) (lf 909804095509020684) (lf 81000834017446539126980612)) (node (lf 132503030833297) (lf 8265006121918684200988) (lf 999906881764573252) (lf 132503030833297)) (node (lf 1744981) (lf 8265105215404137693238) (lf 1744981) (lf 1744981)) (node (lf 1007715) (lf 126459138850916) (lf 1007715) (lf 1007715))) (node (node (lf 954848892909928580) (lf 900819990092513334) (lf 828747003763834900) (lf 954848892909928580)) (node (lf 11732417495893667069982) (lf 11543085096) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 8120901717) (lf 125351439925306) (lf 8120901717) (lf 8120901717)) (node (lf 17249018097) (lf 138001997414422) (lf 17249018097) (lf 17249018097))) (node (node (lf 6375596055) (lf 112159246467148) (lf 1071950177184858134) (lf 6375596055)) (node (lf 117111747289221) (lf 15435874344) (lf 117111747289221) (lf 117111747289221)) (node (lf 53332690018385) (lf 8265096218100487585864) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178801) (lf 138001998348358) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630585349) (lf 3408231) (lf 7969759126551875895304) (lf 4630585349)) (node (lf 15906218155) (lf 864776894657396764) (lf 828755801064947750) (lf 15906218155)) (node (lf 1062962225558880396) (lf 125355869110316) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7315742765) (lf 9150666041026793046100) (lf 7315742765) (lf 7315742765))) (node (node (lf 1302673) (lf 1116978478555529244) (lf 882782497342226444) (lf 1302673)) (node (lf 1466517) (lf 7822338307344378200092) (lf 7969876249829001691198) (lf 1466517)) (node (lf 119311307415701) (lf 125356540198966) (lf 119311307415701) (lf 119311307415701)) (node (lf 1126035161941164210) (lf 666607519493423112) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 5972959241) (lf 1116992772206690358) (lf 747678907372978196) (lf 5972959241)) (node (lf 1441187618913386528) (lf 475176) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1008925627905638600) (lf 109964048269376) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3482023) (lf 1130525562596212762) (lf 3482023) (lf 3482023))) (node (node (lf 2886000675) (lf 1008922874092453972) (lf 972881979022753814) (lf 2886000675)) (node (lf 118211393167559) (lf 864785690750566444) (lf 118211393167559) (lf 118211393167559)) (node (lf 1859683) (lf 125357748158536) (lf 1859683) (lf 1859683)) (node (lf 3408193) (lf 1130525565817438282) (lf 3408193) (lf 3408193)))) (node (node (node (lf 188423) (lf 3482023) (lf 7305766411889671651336) (lf 188423)) (node (lf 7449600047) (lf 7895981168451274506268) (lf 828759099868315690) (lf 7449600047)) (node (lf 14966972619) (lf 1026920777309962294) (lf 14966972619) (lf 14966972619)) (node (lf 62129856929871) (lf 125358687682646) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 3288473613) (lf 123154362794024) (lf 7969786150348663422988) (lf 3288473613)) (node (lf 855785096552530086) (lf 8412679153700431380508) (lf 972886377069412422) (lf 855785096552530086)) (node (lf 103367511432038939215151174) (lf 12885426234) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577650871) (lf 1130522262853320712) (lf 16577650871) (lf 16577650871))) (node (node (lf 1286173) (lf 1008911878707740736) (lf 882786896194338836) (lf 1286173)) (node (lf 13356277955) (lf 1117002666804314152) (lf 13356277955) (lf 13356277955)) (node (lf 6510321741) (lf 8486466149786613104704) (lf 6510321741) (lf 6510321741)) (node (lf 3277079) (lf 138004682096672) (lf 3277079) (lf 3277079))) (node (node (lf 1876141) (lf 14362402902) (lf 855768595756744730) (lf 1876141)) (node (lf 48933703852101) (lf 8486367059599694495788) (lf 48933703852101) (lf 48933703852101)) (node (lf 1876195) (lf 8265105227498765598796) (lf 1876195) (lf 1876195)) (node (lf 3490121) (lf 666607513789169672) (lf 3490121) (lf 3490121)))) (node (node (node (lf 109960357789828) (lf 3416479) (lf 8191327221019652587528) (lf 109960357789828)) (node (lf 62125695672361) (lf 8855256896282189807644) (lf 7969876242132420296752) (lf 62125695672361)) (node (lf 101553901350691461298487368) (lf 900819988146356278) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1657386792662171728) (lf 136347495776346) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 12013707411) (lf 900814488306286603) (lf 693635708220522516) (lf 12013707411)) (node (lf 94905178124558541550600218) (lf 1035913683316555804) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1777753) (lf 116555346772026) (lf 1777753) (lf 1777753)) (node (lf 1007707) (lf 1130525561656688652) (lf 1007707) (lf 1007707))) (node (node (lf 121506572230797) (lf 1008916276754251848) (lf 91262015504406) (lf 121506572230797)) (node (lf 55531042054213) (lf 1008923970718318632) (lf 55531042054213) (lf 55531042054213)) (node (lf 52232909938767) (lf 9150611986836148224064) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326241) (lf 138000118448170) (lf 3326241) (lf 3326241))) (node (node (lf 1035923583015338118) (lf 1117015861950873696) (lf 101166210138144) (lf 1035923583015338118)) (node (lf 972888033719779464) (lf 8412634126500250615852) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040911015) (lf 125358016593996) (lf 16040911015) (lf 16040911015)) (node (lf 3424597) (lf 101164196741128) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204359) (lf 3440993) (lf 909801896485847048) (lf 1204359)) (node (lf 33538124898317) (lf 1106026) (lf 972881979022753824) (lf 33538124898317)) (node (lf 51132458639373) (lf 117659287601196) (lf 51132458639373) (lf 51132458639373)) (node (lf 136355549855944) (lf 1008922871877861460) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 112711552868493) (lf 954848891969896476) (lf 6272586616372495335436) (lf 112711552868493)) (node (lf 1080961229026328720) (lf 8855301932278463594524) (lf 999907981276201030) (lf 1080961229026328720)) (node (lf 102762974726248130400632900) (lf 117659958689846) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 679987) (lf 9150666049822886068324) (lf 679987) (lf 679987))) (node (node (lf 5838725143) (lf 963870384875814966) (lf 693635711844433940) (lf 5838725143)) (node (lf 864796144030826654) (lf 1026920777309929512) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 8120901705) (lf 15435874362) (lf 8120901705) (lf 8120901705)) (node (lf 17248952513) (lf 138003608223766) (lf 17248952513) (lf 17248952513))) (node (node (lf 14966841503) (lf 1035940073541779532) (lf 96762392346646) (lf 14966841503)) (node (lf 8412634141899923931268) (lf 16107044904) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 12986944728738600517712) (lf 8265105225299742343240) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3424567) (lf 138003608961118) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9463472261) (lf 3391851) (lf 7231916385199915925512) (lf 9463472261)) (node (lf 130304007577741) (lf 85767947091996) (lf 891813892429758502) (lf 130304007577741)) (node (lf 1695823) (lf 1080958476085968940) (lf 1695823) (lf 1695823)) (node (lf 7315693645) (lf 1026938369496268886) (lf 7315693645) (lf 7315693645))) (node (node (lf 1433739) (lf 10469212171) (lf 972854491231813644) (lf 1433739)) (node (lf 30239992635415) (lf 918820093004709916) (lf 8191246185913173721150) (lf 30239992635415)) (node (lf 972894631594852500) (lf 1080963973644107830) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2023543) (lf 1130488177992351752) (lf 2023543) (lf 2023543))) (node (node (lf 1261056276323008520) (lf 105562444922938) (lf 828759098391920660) (lf 1261056276323008520)) (node (lf 141300197695665) (lf 105559156588584) (lf 141300197695665) (lf 141300197695665)) (node (lf 1117015867454554312) (lf 8855355995265201438784) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3227913) (lf 96764875374624) (lf 3227913) (lf 3227913))) (node (node (lf 1400995) (lf 1117009264881107028) (lf 107757508788246) (lf 1400995)) (node (lf 7896134315035445444742) (lf 1035922479140782124) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7181459491) (lf 13422641224) (lf 7181459491) (lf 7181459491)) (node (lf 3522881) (lf 1130534363252768862) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1368199) (lf 3252619) (lf 8781505937789120135176) (lf 1368199)) (node (lf 16040468655) (lf 774704904928591900) (lf 972878685991010346) (lf 16040468655)) (node (lf 16040845519) (lf 1116992771199549494) (lf 16040845519) (lf 16040845519)) (node (lf 13503521126143666798638) (lf 9150666042126304673878) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 3288604689) (lf 131950455947304) (lf 909828289194442764) (lf 3288604689)) (node (lf 1107989974287311014) (lf 1008892084881145884) (lf 8781650096957661364312) (lf 1107989974287311014)) (node (lf 119311441748167) (lf 1008916274136809530) (lf 119311441748167) (lf 119311441748167)) (node (lf 206716307161204) (lf 137998104707084) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 15944730714125) (lf 1035933476472012864) (lf 8781541973183208931348) (lf 15944730714125)) (node (lf 13624729795) (lf 1008918473160097832) (lf 13624729795) (lf 13624729795)) (node (lf 6241755165) (lf 1008911876090445888) (lf 6241755165) (lf 6241755165)) (node (lf 3522841) (lf 1130507971215212582) (lf 3522841) (lf 3522841))) (node (node (lf 30239321546787) (lf 126452897726554) (lf 999883785980084250) (lf 30239321546787)) (node (lf 12101460473106039095364) (lf 105564659515436) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1876165) (lf 1026932871938129996) (lf 1876165) (lf 1876165)) (node (lf 3375437) (lf 7010429355525432049672) (lf 3375437) (lf 3375437)))) (node (node (node (lf 221195) (lf 3539325) (lf 666609712812425228) (lf 221195)) (node (lf 62126769446953) (lf 900805692213379100) (lf 972874282441506864) (lf 62126769446953)) (node (lf 101553901350691461164236816) (lf 8265060179407863906358) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175194349) (lf 8486529217773582450784) (lf 16175194349) (lf 16175194349))) (node (node (lf 945853788618653843) (lf 94567328858156) (lf 101165002047508) (lf 945853788618653843)) (node (lf 4094124061) (lf 10469851164) (lf 4094124061) (lf 4094124061)) (node (lf 5973401685) (lf 1026938369496236090) (lf 5973401685) (lf 5973401685)) (node (lf 1007677) (lf 1130488178797658132) (lf 1007677) (lf 1007677))) (node (node (lf 120956816408716) (lf 1026930675532202056) (lf 108856349032470) (lf 120956816408716)) (node (lf 97926681079912863791333380) (lf 14362001448) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12913153249393488019486) (lf 1116998268758081600) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3309863) (lf 138001058758704) (lf 3309863) (lf 3309863))) (node (node (lf 26940786663433) (lf 15033524320) (lf 999892582073188384) (lf 26940786663433)) (node (lf 58829979607107) (lf 9150503889449974857772) (lf 58829979607107) (lf 58829979607107)) (node (lf 127008828350631) (lf 1117004865827848268) (lf 127008828350631) (lf 127008828350631)) (node (lf 3359063) (lf 909801896485765128) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335435) (lf 3539297) (lf 1071931485487104008) (lf 1335435)) (node (lf 11068532865974057410602) (lf 16107044875) (lf 972885277557686304) (lf 11068532865974057410602)) (node (lf 100344827939109294114897932) (lf 8412724198492798189612) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 58830516477995) (lf 1026937270387376212) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 6346382602072256233604) (lf 85771235835932) (lf 7231817308207136849932) (lf 6346382602072256233604)) (node (lf 3959873587) (lf 7822320292945868685340) (lf 118759604551760) (lf 3959873587)) (node (lf 102762974726248130400518164) (lf 12214550582) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023635) (lf 15435907174) (lf 2023635) (lf 2023635))) (node (node (lf 1543675913) (lf 1008906381418037302) (lf 101165002129428) (lf 1543675913)) (node (lf 864796144030826654) (lf 105557411708968) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123709622509769) (lf 16643981370) (lf 123709622509769) (lf 123709622509769)) (node (lf 3187075) (lf 765696606900404250) (lf 3187075) (lf 3187075))) (node (node (lf 4362346525) (lf 1117004865827602439) (lf 107764488110102) (lf 4362346525)) (node (lf 1630279) (lf 7379517379178834346028) (lf 1630279) (lf 1630279)) (node (lf 123710025212121) (lf 1035937872303833160) (lf 123710025212121) (lf 123710025212121)) (node (lf 3440955) (lf 138001460625470) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10000375941) (lf 3162479) (lf 882806691161735176) (lf 10000375941)) (node (lf 3288719399) (lf 1080949679992406044) (lf 7305766428382346068006) (lf 3288719399)) (node (lf 7449747535) (lf 131952938975276) (lf 7449747535) (lf 7449747535)) (node (lf 16175177933) (lf 14362034262) (lf 16175177933) (lf 16175177933))) (node (node (lf 1695879) (lf 3892641803) (lf 7231889365801174908940) (lf 1695879)) (node (lf 11437512784544503578662) (lf 954848888949997596) (lf 8191327250706466537534) (lf 11437512784544503578662)) (node (lf 52232775721031) (lf 136351656640566) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986798679) (lf 1130496974085505032) (lf 7986798679) (lf 7986798679))) (node (node (lf 85232590831888008332066826) (lf 9329000506) (lf 855785094202769428) (lf 85232590831888008332066826)) (node (lf 140750441922736) (lf 1080969471201902632) (lf 140750441922736) (lf 140750441922736)) (node (lf 104576584825608357357895706) (lf 8412670166292385923136) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326221) (lf 138001460477984) (lf 3326221) (lf 3326221))) (node (node (lf 12013854883) (lf 117656804606038) (lf 972888576092618774) (lf 12013854883)) (node (lf 8486466157489704943750) (lf 11543199788) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15504007363) (lf 7896161338824648720460) (lf 15504007363) (lf 15504007363)) (node (lf 3162439) (lf 6493884492663606050824) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4899020805) (lf 3449251) (lf 7969876220142187741192) (lf 4899020805)) (node (lf 12819226791) (lf 819740897981153308) (lf 891813893100847152) (lf 12819226791)) (node (lf 53331750395977) (lf 8265006136212335362102) (lf 53331750395977) (lf 53331750395977)) (node (lf 131957436235982) (lf 123152416637018) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 11879456909) (lf 1138728) (lf 7453340366678639755276) (lf 11879456909)) (node (lf 136902151184567) (lf 10469720092) (lf 136902151184567) (lf 136902151184567)) (node (lf 122609976631495) (lf 954875276826345530) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712130745) (lf 765688910721662988) (lf 16712130745) (lf 16712130745))) (node (node (lf 51129505521685) (lf 12886040640) (lf 1071938082557263892) (lf 51129505521685)) (node (lf 15235375299) (lf 13690830888) (lf 15235375299) (lf 15235375299)) (node (lf 14832804045) (lf 8412724209487914467392) (lf 14832804045) (lf 14832804045)) (node (lf 3375389) (lf 1130522264866586662) (lf 3375389) (lf 3375389))) (node (node (lf 56628540153895) (lf 737287) (lf 7010528444612839030810) (lf 56628540153895)) (node (lf 119310502125765) (lf 900814490588217388) (lf 119310502125765) (lf 119310502125765)) (node (lf 13208400242012121219142) (lf 8412724216084984234060) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3490125) (lf 666607517010395144) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1269899) (lf 109960223064075) (lf 7305577262904345001996) (lf 1269899)) (node (lf 91882494582086001678942224) (lf 85769020981276) (lf 104465953325118) (lf 91882494582086001678942224)) (node (lf 5704933443) (lf 112162400469046) (lf 5704933443) (lf 5704933443)) (node (lf 17248952497) (lf 1035951066711900256) (lf 17248952497) (lf 17248952497))) (node (node (lf 5704425477) (lf 1116987274916986924) (lf 909808493555531796) (lf 5704425477)) (node (lf 1564735) (lf 819749693805658152) (lf 1564735) (lf 1564735)) (node (lf 66526426882121) (lf 125351037190202) (lf 66526426882121) (lf 66526426882121)) (node (lf 14020074998952721350716) (lf 1130534358286712852) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 2214846491) (lf 1117002667811340360) (lf 122052099178518) (lf 2214846491)) (node (lf 125907840311491) (lf 1026943867054456872) (lf 125907840311491) (lf 125907840311491)) (node (lf 123160269340878) (lf 136352327729216) (lf 123160269340878) (lf 123160269340878)) (node (lf 3457321) (lf 1130514568956166192) (lf 3457321) (lf 3457321))) (node (node (lf 162730942472200) (lf 1117018060974129252) (lf 891809487940616224) (lf 162730942472200)) (node (lf 927853687049044106) (lf 8265096202707324796972) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16711999717) (lf 136353133035596) (lf 16711999717) (lf 16711999717)) (node (lf 3359067) (lf 1071931485487022088) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 548899) (lf 3162463) (lf 747672307484590088) (lf 548899)) (node (lf 90068884532267569981440010) (lf 126453166194790) (lf 108863999754272) (lf 90068884532267569981440010)) (node (lf 1679437) (lf 116559775957036) (lf 1679437) (lf 1679437)) (node (lf 16712081637) (lf 9150548947436481200212) (lf 16712081637) (lf 16712081637))) (node (node (lf 42334217805837) (lf 819740903416971292) (lf 792710503452557324) (lf 42334217805837)) (node (lf 132504104607919) (lf 7527136358968959959068) (lf 909834889216999492) (lf 132504104607919)) (node (lf 14430134467) (lf 9150539923744552026166) (lf 14430134467) (lf 14430134467)) (node (lf 974947) (lf 9150666047623862812768) (lf 974947) (lf 974947))) (node (node (lf 117108525670533) (lf 100059450884103) (lf 693635708623208468) (lf 117108525670533)) (node (lf 35738356211743) (lf 1035922479140667432) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510288981) (lf 123152416636986) (lf 6510288981) (lf 6510288981)) (node (lf 2105565) (lf 138000520839190) (lf 2105565) (lf 2105565))) (node (node (lf 4228112411) (lf 954875280248963148) (lf 999890383049900054) (lf 4228112411)) (node (lf 125908377215173) (lf 1080989262411497512) (lf 125908377215173) (lf 125908377215173)) (node (lf 122609909481630) (lf 112163608428616) (lf 122609909481630) (lf 122609909481630)) (node (lf 3391789) (lf 1130534360165761072) (lf 3391789) (lf 3391789)))) (node (node (node (lf 7158066364012550996100) (lf 3506533) (lf 8191102041038283653128) (lf 7158066364012550996100)) (node (lf 11879686315) (lf 774704900767809564) (lf 118753162035232) (lf 11879686315)) (node (lf 130305886822541) (lf 1026915280154820652) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584194667) (lf 126458065109076) (lf 7584194667) (lf 7584194667))) (node (node (lf 81605370723245044590002182) (lf 85771235967004) (lf 792710503452639244) (lf 81605370723245044590002182)) (node (lf 12282388627) (lf 900805694495195164) (lf 1071978769453793374) (lf 12282388627)) (node (lf 117112149942421) (lf 9150593966940080570422) (lf 117112149942421) (lf 117112149942421)) (node (lf 1859795) (lf 136355548954736) (lf 1859795) (lf 1859795))) (node (node (lf 2214764553) (lf 100064887128118) (lf 972858889278324756) (lf 2214764553)) (node (lf 1441187619047702576) (lf 7114014760) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 136903762026697) (lf 900825485704495168) (lf 136903762026697) (lf 136903762026697)) (node (lf 3318163) (lf 1130512368456482842) (lf 3318163) (lf 3318163))) (node (node (lf 6510092321) (lf 963886877550231636) (lf 122058139484182) (lf 6510092321)) (node (lf 98531217821735768159698950) (lf 8855256905078282829868) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140752589668572) (lf 123158724870216) (lf 140752589668572) (lf 140752589668572)) (node (lf 3277119) (lf 1130525565549002822) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1613957) (lf 3408241) (lf 999900281473581064) (lf 1613957)) (node (lf 7449468971) (lf 7379472334386467536924) (lf 7969885243834116915238) (lf 7449468971)) (node (lf 7449731143) (lf 954863182198292534) (lf 7449731143) (lf 7449731143)) (node (lf 1080994217999302828) (lf 123159664394326) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1187857) (lf 112159246352424) (lf 7231916387398939181068) (lf 1187857)) (node (lf 105015777091751) (lf 9150539909450900865052) (lf 999906875724660804) (lf 105015777091751)) (node (lf 65427317907527) (lf 105560230330426) (lf 65427317907527) (lf 65427317907527)) (node (lf 16712130743) (lf 1130512367248523272) (lf 16712130743) (lf 16712130743))) (node (node (lf 86871888846986) (lf 900825483422728203) (lf 7969849205141493235732) (lf 86871888846986)) (node (lf 5033746499) (lf 963880277192015912) (lf 5033746499) (lf 5033746499)) (node (lf 6241869901) (lf 963875879414054976) (lf 6241869901) (lf 6241869901)) (node (lf 3293455) (lf 118755510911008) (lf 3293455) (lf 3293455))) (node (node (lf 15369347235) (lf 117657073172566) (lf 747682203089240090) (lf 15369347235)) (node (lf 48933703852103) (lf 864785692495446060) (lf 48933703852103) (lf 48933703852103)) (node (lf 1603345246266892386) (lf 954875278302806092) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3408201) (lf 630578719991365640) (lf 3408201) (lf 3408201)))) (node (node (node (lf 79174032212100) (lf 3219847) (lf 8191246156226359771144) (lf 79174032212100)) (node (lf 35737416622121) (lf 7896026204447548293148) (lf 8191210149419573297200) (lf 35737416622121)) (node (lf 53331750363153) (lf 7896107283534492270646) (lf 53331750363153) (lf 53331750363153)) (node (lf 131407076245678) (lf 15301640282) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1812127763) (lf 864785690750451723) (lf 7969903243938975268876) (lf 1812127763)) (node (lf 32439015923739) (lf 123155772080156) (lf 32439015923739) (lf 32439015923739)) (node (lf 1108004270019068102) (lf 963886874261880890) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1153058410315055288) (lf 1130507969470382092) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 85837127663780156267462668) (lf 954873081494143048) (lf 765696601867108374) (lf 85837127663780156267462668)) (node (lf 46734412161093) (lf 1117009263874179112) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332690034775) (lf 123158187999296) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178785) (lf 1130507971483648042) (lf 3178785) (lf 3178785))) (node (node (lf 127005875298467) (lf 1035951068658057312) (lf 909828290133966874) (lf 127005875298467)) (node (lf 119310502109321) (lf 7896125292435443646508) (lf 119310502109321) (lf 119310502109321)) (node (lf 15504007335) (lf 1026932872340865100) (lf 15504007335) (lf 15504007335)) (node (lf 3342673) (lf 74768938352648) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1204357) (lf 3342687) (lf 855758700152094728) (lf 1204357)) (node (lf 95668988559498) (lf 15436177510) (lf 122058139484192) (lf 95668988559498)) (node (lf 42336231399437) (lf 963864885371519020) (lf 42336231399437) (lf 42336231399437)) (node (lf 136355549855972) (lf 1117009263874228308) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 81000834017453136398098442) (lf 900805696441352220) (lf 76971182833676) (lf 81000834017453136398098442)) (node (lf 132504104607889) (lf 8412580074508629049372) (lf 909835988728627270) (lf 132504104607889)) (node (lf 51132995625029) (lf 8412679167994082541622) (lf 51132995625029) (lf 51132995625029)) (node (lf 1007699) (lf 1080989262411546724) (lf 1007699) (lf 1007699))) (node (node (lf 3691175955) (lf 918834388870463542) (lf 7010456383720266088468) (lf 3691175955)) (node (lf 11732412989545260630046) (lf 900819985864507432) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 66526963769417) (lf 15301640250) (lf 66526963769417) (lf 66526963769417)) (node (lf 17249018081) (lf 138002265882646) (lf 17249018081) (lf 17249018081))) (node (node (lf 6375858207) (lf 112159514902604) (lf 101166881308694) (lf 6375858207)) (node (lf 125908377182341) (lf 131948912394280) (lf 125908377182341) (lf 125908377182341)) (node (lf 53332690018337) (lf 954873079279550536) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309873) (lf 12348989520) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1409392645) (lf 3424615) (lf 8781415865796572561416) (lf 1409392645)) (node (lf 130303739125901) (lf 900805692213231644) (lf 8781415882289246978086) (lf 130303739125901)) (node (lf 1062970472097464460) (lf 1035922479409578028) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7584194661) (lf 131955623329876) (lf 7584194661) (lf 7584194661))) (node (node (lf 1433745) (lf 1116978478823964700) (lf 891789696731185164) (lf 1433745)) (node (lf 1515669) (lf 918820091930968092) (lf 8781532989073698357310) (lf 1515669)) (node (lf 121510330671253) (lf 1035927976967716918) (lf 121510330671253) (lf 121510330671253)) (node (lf 991349) (lf 666607519896076296) (lf 991349) (lf 991349))) (node (node (lf 1261056276323024916) (lf 12214919222) (lf 8191102047635353419796) (lf 1261056276323024916)) (node (lf 106115691389105) (lf 900825483422728232) (lf 106115691389105) (lf 106115691389105)) (node (lf 1117015867454570708) (lf 8265060184905422045248) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3514795) (lf 1130534358689366042) (lf 3514795) (lf 3514795))) (node (node (lf 3422871587) (lf 1026937272333533268) (lf 999903577189629974) (lf 3422871587)) (node (lf 127008023060679) (lf 900814488306401324) (lf 127008023060679) (lf 127008023060679)) (node (lf 6913040483) (lf 126457259802696) (lf 6913040483) (lf 6913040483)) (node (lf 3440961) (lf 1130534361910591562) (lf 3440961) (lf 3440961)))) (node (node (node (lf 319495) (lf 3359091) (lf 855758701360300040) (lf 319495)) (node (lf 11879702699) (lf 774704903854850076) (lf 882806693443436586) (lf 11879702699)) (node (lf 16040714443) (lf 1035927976698921014) (lf 16040714443) (lf 16040714443)) (node (lf 62129856929839) (lf 126458199326806) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 5435957261) (lf 125353386082344) (lf 855785093665898508) (lf 5435957261)) (node (lf 9076653869361651925158) (lf 8855401011470265925660) (lf 999907975236288582) (lf 9076653869361651925158)) (node (lf 103367511432038939215151126) (lf 918844280247222330) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1117028512710705334) (lf 1130525561388253192) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 18143888236565) (lf 1026926274868150279) (lf 7453376399873705295892) (lf 18143888236565)) (node (lf 13624713411) (lf 13422362664) (lf 13624713411) (lf 13624713411)) (node (lf 6510321693) (lf 8855401031261475225664) (lf 6510321693) (lf 6510321693)) (node (lf 3408153) (lf 1130496976098770982) (lf 3408153) (lf 3408153))) (node (node (lf 1876101) (lf 14362001419) (lf 882790193923620890) (lf 1876101)) (node (lf 44535120437257) (lf 864785693569187884) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369789637) (lf 963882477557563468) (lf 15369789637) (lf 15369789637)) (node (lf 3162443) (lf 6124985639985762959368) (lf 3162443) (lf 3162443)))) (node (node (node (lf 109960827576454) (lf 3441021) (lf 8781623031379431981064) (lf 109960827576454)) (node (lf 62126769446957) (lf 9150404801462079504412) (lf 891809488611885104) (lf 62126769446957)) (node (lf 101553310987325458780586000) (lf 9150485880549023481910) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1657386792662171696) (lf 868442) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 14161191059) (lf 900814492802809900) (lf 81366008119316) (lf 14161191059)) (node (lf 94905178115550791936065562) (lf 126454307012636) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332287348821) (lf 1080980466318344250) (lf 53332287348821) (lf 53332287348821)) (node (lf 1007675) (lf 1130534357749841932) (lf 1007675) (lf 1007675))) (node (node (lf 121506572181645) (lf 1008916277022687304) (lf 96760244731926) (lf 121506572181645)) (node (lf 55531042086981) (lf 117654858416168) (lf 55531042086981) (lf 55531042086981)) (node (lf 52232909938719) (lf 125357211287616) (lf 52232909938719) (lf 52232909938719)) (node (lf 3162407) (lf 1130525563669954602) (lf 3162407) (lf 3162407))) (node (node (lf 1035927981061849222) (lf 15033171975) (lf 972868784883023904) (lf 1035927981061849222)) (node (lf 1663051) (lf 8486421102795223040044) (lf 1663051) (lf 1663051)) (node (lf 16577781959) (lf 1035940071595622476) (lf 16577781959) (lf 16577781959)) (node (lf 3473749) (lf 855758700152012808) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1335431) (lf 3473761) (lf 74772159660040) (lf 1335431)) (node (lf 59926403964941) (lf 868363) (lf 999903577189629984) (lf 59926403964941)) (node (lf 100344827939109294114947140) (lf 1008900880974168108) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136355549839560) (lf 9150593983432754987092) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 112710479093893) (lf 963856091224653852) (lf 6493947545257412608012) (lf 112710479093893)) (node (lf 1080969475564880016) (lf 9150449837458353291292) (lf 1071965575314260038) (lf 1080969475564880016)) (node (lf 102762974726248130400632852) (lf 1026920777310224438) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 111830139851395718072385586) (lf 131956697071716) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5838921751) (lf 100064618561590) (lf 747678904554356756) (lf 5838921751)) (node (lf 105565935550638) (lf 1035927976698888232) (lf 105565935550638) (lf 105565935550638)) (node (lf 123709622509781) (lf 136347495776314) (lf 123709622509781) (lf 123709622509781)) (node (lf 17248821441) (lf 138004682096662) (lf 17248821441) (lf 17248821441))) (node (node (lf 2214846493) (lf 112157300195335) (lf 972874282441244694) (lf 2214846493)) (node (lf 8412670170696942895236) (lf 16643981352) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 12986944728738600517664) (lf 963880278534307912) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3522871) (lf 138004682702958) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10000343173) (lf 3441003) (lf 792708306576998408) (lf 10000343173)) (node (lf 15906218125) (lf 1008892084880736284) (lf 909828290939273254) (lf 15906218125)) (node (lf 5436465227) (lf 1116987273641803820) (lf 5436465227) (lf 5436465227)) (node (lf 7315693613) (lf 117654858448982) (lf 7315693613) (lf 7315693613))) (node (node (lf 1695883) (lf 10470121500) (lf 7453232280287582666764) (lf 1695883)) (node (lf 34638307581975) (lf 9150503880653881835548) (lf 909831583702794302) (lf 34638307581975)) (node (lf 990909030104334484) (lf 12214681654) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8121147495) (lf 74774642688008) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269787) (lf 109960491499578) (lf 7305703368091958116372) (lf 1269787)) (node (lf 106115624272048) (lf 1008911876090232872) (lf 106115624272048) (lf 106115624272048)) (node (lf 52232909840411) (lf 9150503900445091135552) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178765) (lf 96765278027808) (lf 3178765) (lf 3178765))) (node (node (lf 1466531) (lf 14228185172) (lf 108857020432406) (lf 1466531)) (node (lf 8486430125394151096454) (lf 94565114003500) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15504023779) (lf 9150666034429723279432) (lf 15504023779) (lf 15504023779)) (node (lf 3547567) (lf 5460866824533992112136) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1630343) (lf 3375481) (lf 7305793433487435923464) (lf 1630343)) (node (lf 11745452199) (lf 8855211860285916020764) (lf 999900283755282474) (lf 11745452199)) (node (lf 53331750412361) (lf 12214288438) (lf 53331750412361) (lf 53331750412361)) (node (lf 13503521126143398363182) (lf 131955757547606) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 5436088337) (lf 327687) (lf 101164465651724) (lf 5436088337)) (node (lf 1107989974220161190) (lf 1026906483659063324) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 122610110881991) (lf 1035937872303685690) (lf 122610110881991) (lf 122610110881991)) (node (lf 1693419988264583256) (lf 1130488178260787212) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 33537051025421) (lf 12885426183) (lf 909808493958610964) (lf 33537051025421)) (node (lf 14161600707) (lf 1026932871938015272) (lf 14161600707) (lf 14161600707)) (node (lf 15101305045) (lf 1026926274868363328) (lf 15101305045) (lf 15101305045)) (node (lf 3162395) (lf 1130512369261789222) (lf 3162395) (lf 3162395))) (node (node (lf 56627600613411) (lf 9329000538) (lf 828753601236353050) (lf 56627600613411)) (node (lf 12101460469257547055112) (lf 7527172396562072010796) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15906676933) (lf 112157300310092) (lf 15906676933) (lf 15906676933)) (node (lf 3391821) (lf 7231790284410349322248) (lf 3391821) (lf 3391821)))) (node (node (node (lf 352267) (lf 3383707) (lf 6272559594774731063308) (lf 352267)) (node (lf 62125695639569) (lf 918820090991296540) (lf 8191327243009885143088) (lf 62125695639569)) (node (lf 1728595) (lf 8412634131997808754742) (lf 1728595) (lf 1728595)) (node (lf 17248952559) (lf 1026943867457142880) (lf 17248952559) (lf 17248952559))) (node (node (lf 1220629) (lf 94565113888779) (lf 855765297221779476) (lf 1220629)) (node (lf 4362575917) (lf 9150666010240467468316) (lf 4362575917) (lf 4362575917)) (node (lf 53332287348809) (lf 1117010363385823290) (lf 53332287348809) (lf 53332287348809)) (node (lf 893021) (lf 137998641659924) (lf 893021) (lf 893021))) (node (node (lf 990878240020267148) (lf 1035937874518523976) (lf 111055640723478) (lf 990878240020267148)) (node (lf 112713432342723) (lf 123151745499176) (lf 112713432342723) (lf 112713432342723)) (node (lf 12913148743045081579550) (lf 12885770304) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3326247) (lf 855780694075883568) (lf 3326247) (lf 3326247))) (node (node (lf 162730942472230) (lf 1035953267681312868) (lf 1071950177184858144) (lf 162730942472230)) (node (lf 99739700883462732043010058) (lf 112161729380396) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407143297191) (lf 13691076684) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408215) (lf 74772159578120) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1597579) (lf 3375461) (lf 828753600028393480) (lf 1597579)) (node (lf 11068532859376786292748) (lf 16107266160) (lf 999906875724562464) (lf 11068532859376786292748)) (node (lf 130305886871749) (lf 1008900881645305900) (lf 130305886871749) (lf 130305886871749)) (node (lf 109412288176133265261609034) (lf 9150611997831264501844) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 7526974222789667537028) (lf 1008892087498440732) (lf 7305604284502109274124) (lf 7526974222789667537028)) (node (lf 1499315) (lf 7896107269240841109532) (lf 122058139484240) (lf 1499315)) (node (lf 119311307530437) (lf 8412724203990356328502) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023603) (lf 131956831289446) (lf 2023603) (lf 2023603))) (node (node (lf 5972877333) (lf 1026920779659116598) (lf 855765297221861396) (lf 5972877333)) (node (lf 105015575691422) (lf 109955995090984) (lf 105015575691422) (lf 105015575691422)) (node (lf 136904298930391) (lf 7822320312737077985344) (lf 136904298930391) (lf 136904298930391)) (node (lf 3195139) (lf 1130496975293464602) (lf 3195139) (lf 3195139))) (node (node (lf 6509830173) (lf 1117004866834595916) (lf 108863999754262) (lf 6509830173)) (node (lf 56630687899719) (lf 7822239236948668891180) (lf 56630687899719) (lf 56630687899719)) (node (lf 141302345490649) (lf 1117002666804461640) (lf 141302345490649) (lf 141302345490649)) (node (lf 3473723) (lf 1130525565012131902) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1155205) (lf 3285391) (lf 891813890416492552) (lf 1155205)) (node (lf 4228259887) (lf 10469310492) (lf 7969849215037097885734) (lf 4228259887)) (node (lf 5302214727) (lf 136350985551916) (lf 5302214727) (lf 5302214727)) (node (lf 16175177901) (lf 8412724221582542372950) (lf 16175177901) (lf 16175177901))) (node (node (lf 1433759) (lf 9328607272) (lf 7305676342096147333132) (lf 1433759)) (node (lf 11437512784544503578646) (lf 8265096193911231774748) (lf 8781623061066245931070) (lf 11437512784544503578646)) (node (lf 52232775720983) (lf 900825483422728250) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986798647) (lf 1130500272620437512) (lf 7986798647) (lf 7986798647))) (node (node (lf 85232590957989897477251082) (lf 136348770959418) (lf 891813891221798932) (lf 85232590957989897477251082)) (node (lf 140750441873584) (lf 1116998268757737512) (lf 140750441873584) (lf 140750441873584)) (node (lf 104576584816600607743361050) (lf 954868681233039424) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3162383) (lf 138001997414432) (lf 3162383) (lf 3162383))) (node (node (lf 15235080355) (lf 1008923973335646294) (lf 118753162035222) (lf 15235080355)) (node (lf 1646665) (lf 7379562415175108132908) (lf 1646665) (lf 1646665)) (node (lf 15504007331) (lf 954875277229064268) (lf 15504007331) (lf 15504007331)) (node (lf 3211591) (lf 828739306377019400) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2751602697) (lf 3473785) (lf 8191237149027105013768) (lf 2751602697)) (node (lf 16040452263) (lf 7084369465202851627036) (lf 972878686393663536) (lf 16040452263)) (node (lf 62127843418185) (lf 8412580088802280210486) (lf 62127843418185) (lf 62127843418185)) (node (lf 131957436235950) (lf 1080987063388209242) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 11879456905) (lf 819749693805658123) (lf 855760900383555596) (lf 11879456905)) (node (lf 16711688377) (lf 8412724189696705167388) (lf 16711688377) (lf 16711688377)) (node (lf 135804653068487) (lf 1026932871938015290) (lf 135804653068487) (lf 135804653068487)) (node (lf 17249018073) (lf 1130496974353940492) (lf 17249018073) (lf 17249018073))) (node (node (lf 33537319477261) (lf 918844280247222283) (lf 8191327227616722354196) (lf 33537319477261)) (node (lf 8338874188302428700867) (lf 963886874261880872) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14832803997) (lf 8486511185782886891584) (lf 14832803997) (lf 14832803997)) (node (lf 3391773) (lf 1130525563401519142) (lf 3391773) (lf 3391773))) (node (node (lf 56628540137507) (lf 1106010) (lf 765696604417376282) (lf 56628540137507)) (node (lf 13490512069) (lf 8855337969871575646252) (lf 13490512069) (lf 13490512069)) (node (lf 13208400242012121219110) (lf 1008918473831350348) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3178833) (lf 7969660047360073564168) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1400971) (lf 123154362793995) (lf 666609716033650700) (lf 1400971)) (node (lf 91882494649641645491191824) (lf 1080949679992553500) (lf 972881985465417790) (lf 91882494649641645491191824)) (node (lf 6107619411) (lf 8412670160794827784246) (lf 6107619411) (lf 6107619411)) (node (lf 1153054011731837104) (lf 9150621011627589025888) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10537312403) (lf 11543085063) (lf 81369229344788) (lf 10537312403)) (node (lf 35738356244535) (lf 94561892663336) (lf 35738356244535) (lf 35738356244535)) (node (lf 5973401673) (lf 7114276922) (lf 5973401673) (lf 5973401673)) (node (lf 2105595) (lf 137999044263958) (lf 2105595) (lf 2105595))) (node (node (lf 2214846487) (lf 13422362631) (lf 101166210138134) (lf 2214846487)) (node (lf 125908377182403) (lf 123152416636968) (lf 125908377182403) (lf 125908377182403)) (node (lf 1008928926440472734) (lf 918844281186779208) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3522857) (lf 138000521101360) (lf 3522857) (lf 3522857))) (node (node (lf 58827831877675) (lf 15301640199) (lf 96762392346656) (lf 58827831877675)) (node (lf 927853687049044106) (lf 8412670155297269645356) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15504023753) (lf 963886874530332756) (lf 15504023753) (lf 15504023753)) (node (lf 3391835) (lf 693629111553441800) (lf 3391835) (lf 3391835)))))))
set_option maxRecDepth 524288 in
private def p36976 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f9c102877127ff219c3c053fd9a263a6a9fdc73f10ca1cda9fcc07b006a02729fbc703006a00dc0bb53f58886111c7d153f38f8a1ca605387290e914fc63a180a6a7df029c1d1874327db21543e053eb8456082a7abc04f00a23d5a9f4c44d0b0d4f9e0d681e2a7c70d1c1d34d1383fe344a9cec6ff0d4a1a64169833f062d3dee1a384c9074d3dd622184471efa4d0c7bd4ee5a73a4edc9a593cf1eca3dd404a939d279e4edc9f18ee4a7af036421e93d68f1f1e3c05353d9a7b24f9621e8ecaa7c7084c9f0c7010dfe19fc7c8866b18793dd69e78f74a7bf00dc03353cf84ba015416393a4a73b097402a81b3279e09749ce93db007e015403353dd8e9621543a153db9e123b040908f3aa7b309049e88ecb27af029c335878f8e8e09fc393878ea7ab4f54796818d1dfd4f560c281891e294f4e03a80771e3d4f4606c80d11d954f3e16381eaa73b1bfc056939c9dfb07fc59648f38c362e4213dc23d009e029c13d874306421c8c18b877305660782100c32105660c5a04acf4d040200fc04a88f326423b42100c201276e3d3478b812102363bf4768804326914f364338758a76f1c0411c807f04b21c7204ac2010e0202a405680af06360a2404a82390e3b06d41074095840202b4057831b05123e1c19093a9016202a410886ff012a036c2008fb31e9a0cfc7688faf276e0b1c02580791ec208f40fa871c8f7b21943de53cb90ce1d02100c2011f2d4e7e37f939ea763029c9d88766a79301f40a353c78dfe0c5c9e1c31f04a60cfa9dec6a50d32015416993aea75b02b414848f583224e62479c1211e2d080610080bb11e9080647982d904024d2c7b88703063602b4059819105223e1c1098eef055e00fc0b9809c91eb3c5c100934b1ee202bc1298f8704263bbc157803f1dfa019c08e8ed091e708049a58f71062e4ea49d7832f1e9a3e1c1098eef055e00fc77e8067024e3b42100c20111ea3e5c16c93af063e2c3405788f291eb080447a831a84034f0c10048f5961a02bc05d88f384ba094c7b093ad1f0d080647a88f3277a4d2c7b886a30d3202b40ca81911f6a3c5c79780e704023ebc9a18fa909d6132460453c590ee213a9e1c6a30d3206540c88fb51e2e3cbc29b8faf26863ea427584c918294cb6040932c8eeb1c9c3ba53c1806a019a41ac86d10694efe3ba80a70e4e1d1a9ded3b71e994eee03e814b2773003c01081d087cf0f9c9d153b782fe3c5a13dc27b276b029c3c693b190ca1cfa38ec0d904f61e3438e873f014e10dc21c93b084033cbc7a693b5276601d429b8c191762080409e87590e421d0405380d71f654ed60a6814f02a23bf4777803d01394ece222844127633ea49a18faea75f02e405d831ea75b07d476893ab8072019a9d4c0ad015e0c7a9d3c05504ba4e960d981eaa747014c03653a180aa0974425c1b303d91cb6396884aa73f02bc06f939d867e0c6a9cdc7030d460e1c258539980fa052a18cc6a30d320edc1dc845109c90c5e18c80bf062d4e5e1308667272b030418d539387021e5e2ae84b08e631cc43cb41bf8a361b9a0dec1bd037e1ab236bc4970fe21b5c397c72f10c14e462a7819f0b2d4e3e0498432a71b1adc369538b8272058a9b4d3690f311cae42d872b0f5e0c9a9c4c6bd073e13329c3c29f05614e1636382db0dcd4e0e363871105ba1b9a9c0c7b306514dfe37d8328a6fb06dc013537b84ea30a29bcc4810a364dd29bbc4810abe4dd608484b28f571eac3c8c8770f214dce0ca831ca6e3045c15f485390a61a5a3b0c7610fdb21743f647fd8ffa21dc3ae47538e5e1d4a9b7c06309fe3fe29b6c7e926d721dc3fe536990ee215a9b3c7e90feb21dc3fa5365851e0a1c06253638cea1c2a9b0c021004617029afc561012605d29aec6c109f64d6e08b84cea6b31bf4437872b1046171a13cc27903460cb29abc25704114d562ae8641071610a29a9c6d30b2a4d4642d885d10294d3e35984f108f212529a6c00f00460e4a9a5c07f036a0964104534980a6037c033534780a64d161f5806c87fb0d541fe53438102112c1aa8404a6831794356533f8e1e1c4c30b476f84fa1dbc432878ca67b02b40588582a6771f0c41f874ca6730edc99bc5e50bde1ab299ac0b7017a009a999c6b10b964cc637e882310ba21ba0dbc1b703721ab2997c05708960ed2996c44d08094cae362857ca6531b9429a532788aa0312992c559085d4c8e34d86a709c94c860298066900f2194403531f8ab210ca98ec6450e154c6e30b86110d861b9c37f86aca633014c06f806aa62f014c98ac3e900d513a612a866487fb020422583fc89c713a434e84e2a6271bfc38185aa8b033b2429b8ece8afb1604060857ca623121c244930ca61f1bf4193886b10da1eb2986c1cf0392009a985c6bb0a261b5a984c6a3260f158438553058dfa1ff4981c87710d14c0612d820aa5ff1abc36a85c725fb2164410c86d10414bee10e92f98dfa1e244268870a5ef191497ac5590e154bce355869d03220b42978c6ed0a8e0fc429f52ef8a8614ea976c0ef01e605ca975c6af0d72140436b52e98d5e143c36c52e78d5e1aec36b52e585f20bec5e852e3952a0bdc52b52e18906121401352df8c6609bc33942e98dde0a7417f82f105d14b762a186ed0ace11fc29c52db8c62153420b52d983ba07da369c6af0da54b5e22f84651bc1) (ReplayFast.packedGroup 6 0x50b62b38e7a9f2301547c8542b832250a6129831aa84f07dc3be885ea84b3d240535421a73203ac0bc541985ee09a41964d7384d209b46b95401849e083a3cdc86d0f353d4e7a982d09def097418d4ef39de63c0408e82af1ded3bce0938121055e3bca791c2d905a13c4e3f387a90e793bd606e82310521052e0a58f231de91ca603d80dd046250020a5c0f70e523ad4029814b007250347698af49df3216c3d74729824e3c6212bc7290fcd052e029870302ee4fdca0641478376095c10741438e061bfc0a582fd2826504450a8f1328320cf40a18ef502e62bd476980dd024e4eac75a414382963c4ca0c8cb71df2051c0568ef300fa1bfca09941105fa0cf43818143029205e401f8a152841050e0568ef300fa003c0a18af502b23b54118809c828f3be4779807d0dfe504ca0882fd067a28543818147273205e400780dd2843019ca10542384a207aaa0fc6d5283b1bf442c886d10d53be615b8ef90dfe504ca0882fd067a28547c8477d909a1df2a0cc14b142a504ca0882fd0dfe32dc19e8f01056e3e4479853b1801e00d40bc81489e27052c68c8a1517223c8c03e939d01d605249cc814d017e05ec0c994171e264ec40908063196e285434c86a3022e0adc7298db51e6213ac1d781f0a7631bfca09941105fa0cf465b82b71f223aea789cf131d9a3b547808f151d6601cc065804b00c64ec47298db50a3a3a142c88f10a763504c65b83091cde159c2b693b103513d2641f87449e273c4c780812d1d653c4e09281231d713b367898f4902423b32791c2af1e45505e05680b927bd4e961d784ea8daf1abc23d850d0a8a1b5a397c72f0fe13e4612893a49df74d442cb47ff865e0c5a0a5c14b196d080643687fe8297052c6bb8a151432505ca0e941f04023bec7854201865e064447a93a9063e003c13080672832044c7c882011d7d506678094192843049c759541f9dea3c6408d8efea83b03dca0e8f252752506478c812127be3ad2a0ec0eb1dfa05249cc8f0b020a02b479e806702423b0aa0bc6a5282e3e2aa0dc275064d052e65b8321062e3e2c7858f250d321a8c170814b0aca045c72986e509c9052e03e8f9f0326052c0758efb9df6046c79e485b90ba216a3a3c747014d506677f8efd1de51fae43687eaa82f0ac477e8f22a8270c84a07d40f1a315046663940f996e0bfc6bb54078dfe1c0433f54059f36110c7d0539f80fa4e7a9f0c191063d4e7e106820b004202fc9cc539d80fa03ac0b581489f23048408e8ef69ea73bf41584ec19e3e186c794427b9d82025413d8f529f1b02b49cf4f5384ca4f82760c27b04c23e345868f5303ea4d1c76045818b023ad27c6c2611f1a09ec9de934b0bda197c33381ed0cd210d422a802111ea4f4c9ea831b06423c240268f651f2208ec06c878e9f1b098413d934b04ca1bfc060817b0322065433393d3067e4e742fb831705662f547c68f95161a111413382731e123c8c26480e727b94ff611d823d1e9d1c9e22a858284f7099413d8f5d0e4e0abc130870302e64ff402a82c727520c7c0f580b3002202747698a5aa7fb3c0c7988ef982363be2393c2651eba09840c887269dfb03ac47a4ed39dfa4ff4769814f1dad4ff60ac81511de93bf677b8f1902aa3b6213dc27b1dfa09849a3c03900a6019c03680b10cce180c331427ba6964ff447a93d31dfa4f449a3876f04f607d49f3ceb91d66046c1578eb0a7af0abc0b9476f9d7a4f5c799427b84c208f402781ad04f610d433386630bb219a43b793e6a7fb1a9435193fd03220abc07a53fd9dfa098439353479dfa09840bd87269dfb23cc77e93e502f64e64075800f00fa051c0298703281a05e277ecc3911e605ec04a934b268e4f9403e8efd01861c9e393831ea7cb501477f817d1e014d1e799817f1e093bf630d8efd03ea2c3277ec17b1d663b240c284051d6a008c9cc48f384ca080610080390402014c03380ad015e4ea4393c2d906351c8e01c93468e43014c05893aa840323cc04a8f5d280e4f9404a8f5d11e6501c75980d5009e0904772940f1d7a01dc0538efd0e821d0c3a387210e461c9c3c087731082080412087010dfe5044134826d27fa3b2430d86530bb207742ed8ec70cfe35ec65b82dd024618541f08ecca7fb1c0437f86a10d320fbc9a193450bf219fc2ed93fca82306b403b86a10d32081430d8ec9268a4d0c2ed85f9186508060d68077009e090410882050c364d142ed93d904020792a07c07f04b2082c11593b6a80f03540fa940700fe09641078021004a23d4a08940f00ea048477f5411886a10f422184051f55501ea099411087a110c223940702423c3aa0acf6b26863da2a09c07727ad50460fa80d51dfa4f5e0908f049dfb06b413d8efd172123ce7ae80951dca1a8434c93d727a23ae40fa88f31e824d0c2fc8f3f0bb62e32479c079088623cc799940f80fe0964105820f042206ac13d53d780a6013c120803900ce02b405780db06364edc76c8f4506424d2c03993d704263cca39ac8550e694d1676493431d8d3d767728f031e62048408d81231d763be47ae8053006e4d12a06c0db00cd4f7602680a727ba0462a05c0d9014d1e6643b8798a813030418f5407a6863e92a02c17f030a3c62a01cf590bb63e8a39cc8670e714c0e34b86fd2606213a9e2c697278a207aa00c03f01391dc603b804f035a)) (q (ReplayFast.packedGroup 6 0x32620a0c5db1f4a3ba42068c7c810b32bc1f88c7880535004014406fa7f60232014c02900de52dc760406f80de3c94a448f1480df5224a5a4029a7a61c0c37f898f1d82312c03780291f363e8430d808529220e74a3794da810b1144a3540298d4a1a6416b82e500523d64a4d8f0e80531a9434c82d729860e741728eff01be00a498a82b728e63c5a014c2e5120e24246248c5107e614dca63861b07ea039c7b08fb5292e06b42c384bb290e04643a6874b107e215439287830eb60024101813b00520214108814d013a3bba037cc4b131e3b0434c8ef30d4217e40378ec31f363d547cc8fa100a6037c2ed861b29725302037c699131e1a842fc8c4b1d821a9416b82e500de3d647878faf28060adc627406f9896263c76082e50d4a1a6416b94c327a6050477f8cff01be014c34c86a30b06161c273851d00dd093e15b8f0d1e2e531c1274cff85ca3c2c67f8c490c363e8c7b04f0b85ca3bfc7858fa3262b51cc7b04fa39eae06b415b8f0d1e023c4478b94c70bb6035ca214f0b816202f4381870118a20fc4622842f085200d498a4eff9de63aec75994a11da1312e4c78ec10d4a1a6416b8f671e9e3c1415b8b6b073a524ca0a8c9c96d71a8434c8f690bf25314659498f8d4a1a6416b8ef30e061c0412a8b6b02963c947948eb51e363bfc795805301be0adc6258453018a01eca6f898e98973c6c77f82b70d321a8ca448f2709d653347964b6b84aa53745b5845329152dae352869905ae530c9e986a31eae50e4a44843509d6312c7cd8f551f323e7c7858f9d068e132429b8c8b16d607741d394d72951312ea44943905ca10d47ab87030dfe169c68194711896039c7ac8fa31f5a5364a334c4b886a14dca388f5f1e9652ec07382b701ae312c053874110ce1d640cf813aa9bb0954352869905ae3bcc38187011d7a3d9c7b58f4f1e0a014c06f82b729ba114c062807b124e2464a6fc42f07e2243aa6ecf050d321a8ca448f6909d63dbc26485371915536e7cf8f3d0e061bfc2d38f9d0b223972a5ccd1102722bb49fb806682830b940a094d51f693b06760814aa8d752e47cd946b1f5952e637f87030b4e52e47cf94731f6952e629b94b928ea3cf47d085910c363972a6ccfab01ae3d02a6bcf9d01ae3cf2a6ac53728e9534e7798eb901ae3b2aa68c0352819530ea61824504863d52a61d4c31ecd3e5629b8f94a94f50aca538f08a99f10d421f85f71f3153362648c94a98f531c78b54cb9efa3d8c30d8f86a8bf17b40f6423b8476517c7b154c98c962e52a63c61b1e09131e2638f0ea98b3dc42ed8f4e898f0adc65944c3898e130c981498f8e061c0403e807b01023b5c217898f1e51530e1248f4ea8cf0adca334f158316063c78a54c19eaa3e8435086990bf23e642ed8e68a97f0c8c6605453a8a6356a7bacf751f0d52f63018da0a97711547d854b99f3a51d47b6498f881a263aa59c565296552de0c381851e1552d60c381891f3d52ce38186ff295b1644a564f658c363d92a58cf310e061bfc2d38f5f0b22398aa57c151288d10060408400851b0a3406254ad8b4e398aa55cf4f04523b6aa54c7bf0f82219c42a87d10e860fdc053840d04863b9c1148f66a8831764a2054a7865e0b4aa52c51d0b55527606e949c880b020420254a3a8023daaa50c2b7293f186c628549d80aa094406254859f563ecc30d839d0d421a64a428f5a8bef097c2fb549b856e315aa4cc323198d521e0c38075290d525e22884551f51525622a9444a9271c0c37f84512923161c2c184d70b554fae06193eaa88b097ca22548f886e3e92a46c23f04923d42a45c5eb0ccd522622a9438a90f039c15b93dca90b17e4127c5db1a2108a61278228a90702c414b547ba8f610127d0c0951f4152062e181d0a8d70b947d587030dfe169ca358f40a8ff1f7c238547d9dd608e4a30c21328c151ee00c80c4a8f301fc12d820f004a113c202547780fe096c38e547585ca340a3a4c749014d51ce1728140a8e33c5429b8f0ea8df3e647cf93430a6e3e6aa0ad4150a6e3dbaa36c4ad0a6951ae2c88d0a9d833b0479754478a6e2b72103c245288d050630d8d18800f09141728005000e05041fa8206a8d30b94666546789924f72a32c26d04de2d029fad3f51f5210fc7d754638e7e029aa30c32305ca2eb2a2fc23b047e3d9aa2ed45d049609347aa545d9ec209247d0545b8646356a9dfd3bf03c5510e78b86a10d32081c68887810bf2219c9a187411e1e110c05347a58886111ca21430d8ee621543d2830ca8b30b9462b5457818202fca1b5455821212da428c86d10a21a5aa29cc9d05fe340aa28c2e50615513e06080bf0cce1804331544d8b1215f2a25d4011ee1270638186990dfe1a8c03b80791e663daca0a9343099213ac2d38f6d0b22270211dc24504763de2a24c2af067517de2fb8666a88f09347b8428186460a02a22c5ed0ccd4ece22493b2a8873d049a18f3ea82720fc3d353e18882029a784c25327c13bce7798f089e77504c6634f099e123cea9e5c009014e4f2c38f4f0982423c22a20c6790cbd50fe03f871ca87b50f47975401836a5002a1ec2e51ee11f163d487c4a8770cbc33c8296845301ec114820aa8730954a1bc6790cc550d62088ab8a7f74fec05354338e82029aa18cf6305ca3de20a3c07f028d500603f9400a85f150c23f85670a75) (q (ReplayFast.packedGroup 6 0xa40428f250dfe0cf47908f1906463cb478c8ef31d6a014c794814b0e061bfc3808f2b0b4e16446aa83f11a5e53442174085810a00a47cd80751e7a05f42b994050eb63e2c7bc8f3d1eaa3e8437f833d0e0219fc7ce866b0ece01fc38e80bf0186098a3b3c0d5009e08f4053874110ce1e047b381ad0c3608146b98b8e8eb73e6c7cf85371f3e3e8479e8f790e061bfc380867f1f3a169c2c8866b1cbd15ce7c5857304151d2e029803900d515ce22a86ff067a3bcc761805304c602fc05686670cc600e464c42638e061a9434c86ff0b06161c2d5851f05ae0b82127c4bb27c5082e79e8f9f0a6e1bfc38194ad1f390506737864b1cd5021601486a50d321bfc19e80851eb23df47a0832305ae098c7874085828202fc0148085287e1a9434c82d70dfe0cf4a46820b049e3cc47998f4d1e020adc3a5424fa8a6061c03a832301aa50441f994c7009a029c3a2883f0f4e093c30d8f4f04c70adc631424f830e3d847b882b728a1082ea6594311e75080e6608cc70a6e186c7da41418dfe00a419e8085291a3bcc38181411d923d647be8f41009e0c8c06a8c7904063eb42b98f410e063bac0ba8cfe84073d040c380752766029c6ad8ccd0e7e04e44328767035216447d541418dfe00a419e80850282093c101826304163bcc6218eb884175234191820b1ec21bfc380867f1dce3d6a105c7030dfe1d6c2b9818700ea0354027844306463bcc10585870976521c759420b80fe3bcc061820b04224f623adcef30e061bfc7688573806a036c2b985830b0e2bb42d5457380fe4faa131d48d0e0605d4a1f80c30b06161c2c484bb04c63cc47a687a51db20334a438f0084c7061c03a832301aa098c76d815111161daa131c18700ea013c3b581511dde110ca438ed484071bfc014833d010a080c6218ef31d721604a2d42038dfe0cf43818175287e02ec05782630646255c10142638e0605d41318f4b288e4f7c7694203864615cc221820319fe3bb22b9cfb51dde14dc0a88a8a84c73bcc75c875b1d9d093e37f833d291a3d4479c8f75009e080c7c18c4b1dc6032ca1f80c30b0e12eca438f06840752340c380750a6e356c0d381a30ae6029c7a4880a82831bfc014833d010a52340c380750e02098c1278bb1189e014c0a0807b01b60314228867f1eae3ba41728d11188a1d044338781040606b498a420381b600d403d87030e02080c10880a1262e10a2774cf711e663db41918ee78cd635ea688d4851f4933fe0a88a98989f3bcc7688ebd1d72186c1729498849f532ca188d18810b51dc0148085049e3bcc76480c1017e198c33380ad01721bfc19e8f41195e313a127c085018202fc3318667015a02e401486a50d321bfc19e82d70282093c1728caf1de63aec75f8eb91d660c8c15b8c40995f00d464cc60300d50216014808518f33dac1728f7d0dfe0cf47a0832319992bb60298aec989f3dac7be870128f9312e7798c431d7d1dae0d48a9315161dac1f9942498931d140534bb18dfe00a419e813f18862dae3818701047205d45b582e518922ec429b8f4b28c23bb25d8ccc117620c8c1098ed898933ce47718f8302a214dc53c4b6b9ec63b7c7998f6f02a20c8c29b8a8a827f3bcc75e8ebf1d72160417294be810b04fc7a782e500523d4404280530e061bfc19e81411e62036c01a8323198214dc5b58f5e988b10dca054069877e01a2621c03500a6503209fc029010a014ca4687030dfe0cf40a080db006a04fc5b5c4550b06161c2d58aed8a3a01a209fc0db009e061c03a874d05ca06b44c7874110ce1d643c0820304224fe40a6813f0276039ca38498f931e3dfc7a28fb101aa4f824c7c437014e036406b8f388e9b1bfc38185a71ec63ccc7b78f6d064614dc2c88d5482831a9434c82d702810216a46818700ea3bcc75d8ecb1d7a3afc02780d9086e029c3a2883f0f4e061c7798eb90646514415b8eb2805300a477983f51d6900a601480850e99241e7ce8f9b0e061c04773842f02ea10340a88ab48e9b3bcc76184c7815a02e49d543f580724d22042c6a50d3202142638f58810b500401486a50d320b5c3a683f501091e0ea0b8ed287eb0fd405680b9028200d439242299de61c0c2c08ecf1d7251d475e822902ea1d6ea578eaa8e9b515c01444c785ae3c3ca5182b728b1093e05680b91de64f0475e41418e061c042178175098e0b940a0874d056e3d6c798824f1db51d367808f11049e3b52263cf6d1e663d3c76f8f05081a054415b8a62849f05442068a768283314462483f11889021601480c1287202147cd8fa10282186ca008f6682831a647aa80c128723e847cc85db1de63b0c35085f90e065304688813915da505c0b940858d3200a406094390d4217e435280851eb23ebca0182d7098d021601480c12872517434c86a10bf205ec35282d7010a020c11481410e9a093ca3994aa849f0adc12782e51e091d365b5874b85ca527a1facef31d7a0b9477f41418d321a842fc93f500ea3bcc38187011da23d8478b8fb31f523d34a1e82b701ce035c6288c49189e4f741f8839f188a310c1f48428810b1a6435085f90e061c0421781750e9602147ad8edb1e6210340a88ab8810b1c04381842f07ea0504042474b9ec23c5c7d98eef28960adc20682e518891c961f1806a87eb1c04381842f056e3c4476a8f0d081a176c6f84085810a) (ReplayFast.packedGroup 6 0x1ed4194435186a60d44356483d84c20c7241cc03726410b5623d836709290b36166869f05a901be039806e9067013c9df483180ae4ce2417c565138120ae1249486904b11047bd431980ae0c623b8c2430ee11606779858080cb012c03246238dd6188a310c6eb0c41187e375861e8a7b1bb429e45398dda14e22e4c6b10b91078602781e0811b01cc046420580ee081209ec07502790e8e02883a2811301cc04443f980f20fe21d0c05107410e9e02883a6874b01441d241e5809e07920f1c04f03c50466026811887ef01e41fb408b80e6022a047c073011d208e23192da89331acc24c449d8d66127224dc6b30935125e35984968dab1abc36a453f8dda14fa29dc6ed0a75206e37692ee85df1bbc17742ed8dde0bb2175c6ef05d51b6635786d8892b1acc24a4819a5ca4b8a2e5c6b10b95171635885c48b8f1ac42e3480f90ba214a406c85d105d1fe642e87f88f9321743e4479590ba1e523bdc85d0ef51d4642e875090172174411475990da1d623ebc86d0fad1e1e43687868ebf21b43af480590ca518a38dc8650e351f3e432883c8f6f21943e747b58f6e1ed23d1c7b70f451e2e3db878a8eff1edc3bf47658f6e1d923aac7b70ea91fee40d88188fe3206c40247e790361fea3eec81b0fe11f6e40d87dc8f9b206c3e6476390361d8a3e8c84d10711f2e42688308f8321343ed47bb909a1f2a3d4c84d10491a5e43b86968f4f21dc41947a590ee20aa3c4c7a910851e0e3d4880e8f031ea43f34773901a21023b5c83f1015002643380088ecf219c3dd46fd90ea1bf23adc8730df91d6643586fc8eaf21a437e474d90e21bf238fc86f0df91a5e427869680131c7c004471b8e36002209dc17d02751d1602a94228e871bb4a1747418abe4de20dfc6c5037d1cfe03f9356814b01ec05240a180f602820f5c05503d50ffe04083fe8807020420141f380aa07ca0f7c05503dd07b602a81ec83e301540f8420f80fe083a104c07f0411083603f820c876f015c1db409f80f6027a04ec07b0139028e03d80a280d7014c035414580fa05120a4c07d02910ee602b83b88777015c1dd43b580ae0ed2014c3ef00511c9677993448e3b0d5499746e980724c6230ecef31da118667798ece8bef3bcc76545739de63b22261cef31d8d102e7798ec487e73bcc75f43bd9de63aea173cef31d710b8e7798eb285033bcc75842639de63aaa127cef31d6908ee7798ec2827701d4072814f027508a6426878884171c5c97a41878e2e4bda0a5c645085104fe2ea8394814f015c1de4029800e1a9434c94a7280200a40c3813f014e001c3ff8253063e326c9ed8035032a4ebc9d48b790416052c73481dd29623d6a0a5c6a10d321c942fc40a7830e052c00382530052029a09fc1870296001c1298029063e06543ff870302ea04fc114878315b108a6003831f032a3e5209fcef30b0204fa0c3c00700521ffc0c3820b800e094ca2b831e830f3d9404a40a7863e06543ff8f948053029c0038029277a037c35293df0561029e9ed8029a8020fd41598029000e094c197831b032a02b49f2808500f23bcc75d8ecf1d7a110412181ad05220844102878110ce1d04a6980a6827f3bcc75c814b0e0605d4755815115b100a6a00802880cf1cdc43287568053001c129832f06364f9405983f51de63aec75e82430c3600a47684007800e04fc03393da827f001c10180678416061c029870300ce5034056813e841703aca0b939884073bcc9f34187806e01f438193b0827f05e49e44085809a013c781402980f2013c77982551d96534c21b80a70e8621543b9802903ca06ac0d6820f1d7900a612a9440800f00a40a380071d82097c77993471d6901b60d9825f00aa517a003c0071f3600a40a38f6727a6082c0368fa10c363cf47798ec300aa5344483406da99e3cf40be8f7901aa051c11d80851f3201440538745107e202c3a088670fa20d1c7b38ea90dfe1c0c3748f9d288a11542d38f9f0a6e1644a6d83f719f615c430c861d08160b8c17384c2800f1bfc105833d0052051c0038f7d1e823dac191946880d306cc0e840078052082c37f833d027e051c003820305ca01a40c3805500ce1c0c37f80ad0162161c2c185ab0a3a01b2101c6ff0e0219fc7748f62830f1d34a6a82e51f063d2c191820280d31c0c3808037006a4fdc01d8ed3086229e453e83f114ed001e014808504be082c37f833d027e061c0a3823b27a60154a2280b108aa2dac3a6824f006a263c3a0874310ce21543ac87810f82001c4258147010a093c02a85d900d208a41d18fa71f4a3cfc29b94b2827f051c7798ebf027e5254627420b84163bcc1fa8ec28417098c014820b07ea0a02185c3af09cd0a060a38ef31da251cc75e420b841600a41288455286d08a621f948e841708a41058f9a845308a4131cef307ea3b22114c3f50451093e37f87030b4e01447b48fa71f4a3cfc17285911271021622985f68053021479480291e4a523479086ff067a3c641918263049e3cbc79086ff0e0219fc7738f2a849f3c9478d814b049e0fcca2d424f81aa06040278079014e1d0c42a87c1049e03540c0804f014e1d1441f87a70e7e21943c6832305021e3c108830b1e3e01fc980430b9de63ad4029814b03fe084c1858cc91dae077406d8caf1989093e22a86690cc6197405f85d90bd6161c1278f2684c7)))) (q (q (ReplayFast.packedGroup 6 0x15744cd8639010e1bf43b28166a12701ec03e909320f542968558707016a02cc85251078aaa4462855c2df144a2624855910722ce4f661579077116d459e0ff88faa217045c4e351078152003403e910b03fe0abc99088a713d2067c8b19107023a3ffa885c07f00fa459c03f807d23920abc08d910aa767020403d842ea2331abca0f50ab85be28944c493b3116e41dc0ff8a18a14b0c7c19e507780fe42ac83b815102aa446283bd0ab00f601fc83b814f21494f0605a80b301020c7c00353b38e2e4d7c05b80b30b56169c28b858691f723ec453498980f601f44c48eed8ab605d24c4ceed131215849a34f038a963c0a776c2f30dde01ec03e863927663bb42af93bf02e21bbc07b8f03123a274c35d86d69ddb4ecc31c82f30dde1abc03d807d02ee03dc08493bf1e0624742868eed0e3d3c0e35785050eb61c7c3ee8f02a77f1abc48989ad277b507498553b380f601f42a085510a9a05dc08489ac93130bcc37786af00f601f448789912616216c9d8871f0a82152c0bb810913114ec6316899aa75f0fc429c53ab8a0e4de623d8496a1db43b4839815121dd4dc63609370a6eb11e427a8496a6cf154c360811709ea03ec2679367092d4d7e00d800d02194d1e03d807d055e05da8e3c70902e9424e84982b721da458c0ac9082a213178c356509380f601f48e3910902b2424a78ec74d0e5a19b2445c6ef00fe01f41778f1d1115447e31f8238a15701ec03f807d212a47240ac910a94234d1c49949d7847202d44eb49fb8b62171a4ebc0a9052d23ee09c89d691f323ec508863311f123ee313862d11f527e64fc862f0c5228424fcc9f90c4e27ea83dc07b00fa2d8e5b1907a8e631aec3984b6396c6447c0aa90aaa6af1e6c3c9534785fe257283dd07b23994d1611982948e630afc369873110c54cee3168926a6731b1437350a382b2053c851532f816a02a414a53278e5a1d32787cf0f0e3d4c667aa8494a62f1abc3698859262b20843ac868d0b8d443e43186d4a0f7443c0ac909a96c7053c0a8907a968b094497141c396c62d441b48b44838307040e186aca6034b7427c856725df0804972c8130b2d4b8e0d981ec99ff0d3467f52db88860d1c2ed83a6a38b176c1d251bd80f21104402518b8812104486e51598ab2107c3855133a5160f3c94e510588a60eea87ec7b90e6e104475c837504225202878c0231f324b8408650eb8c5e3de2871c5cb1f6b4bf436a44df890e137c1ac86ac9f67156c28b848126e93ec62d885c49f5f011c6224fad8d5e3eae97382f728393ea617b826f261d3e9e3378eb18e5a217a345ceb10d16047409591c50c36462a345c68b024a43c430d91048d1744cc30d91608587015c27142bb85761a2c1614fa584a60a427d1c25306393e863fd875a9f3f09740f54f9d81e24e627cdc047004d3e662de830d8d961ab2122c245035a0adc18681e49f2b030c05881ed002201aa7c1c45107753d6e2258f5a9eff440488184d721f508d611a829981ba0282149c299015e0a4a7bec561013605e27bdc253063d3de62d785c69eeb11e427784969ee31c443854f6d8e1e3da62ab870a9ecf155c7674f658aae12c27b1c0eb02893d861c084b89ebf1a643854f5b86aa0eda7acc80b106d0e6e386870a87230e44009839a9eaf1d3439686729eab1f743ad4f518e1e1c2a7a7c5430b2d3b463148ed09e9b1fac41085c50d2212527a5c6f70df601cc03b8ee89e930e2c25b4f458d9a13aa7a0c6cd05a13cfe1c38f3d890212d279dc38709713ce638b85a09e671c4c2d54f318e9a1f443114f2b890212ca788cf11092d3c96389870a9e431c5c19d4f198ec61d6a78bc8130b293c463ee88610da53c3e3f684969e1b096418d47e18ece1f82785c7150e153c1e40988150fd63c0e42d84970d121b4a780c1a70b353bfe23186310831041e08384b69dab153c76a428d8a0a12541b08432850b0a141464ecb8a8a3b2a777cef906513bb642d92e69dd309bc1104ee78f321d72771c5410e153b6ea0e86d29db31f044014ed180f201dc7684ed790b620da76ac07500e60be40d081649da316c43114ecf8e2e1c2a765c47b0a7d3b262b0935f018a3b1e03d817487bb0d341ee83b49d8b1004202834f263d209639c87be82330134264882526760462761c55b02f13b0687585db21c53afe01a809e9d7b191421845a9816202bc33145a38b521c1c2d1433384a60a4414a833319313aee0e882a105613ae606780310822023275ac03907d601aa759c1950b0917062e086ac9d633ac408e812b23793ac687e812522b13aae2af870a9d5315840504e6986b20d5c3564e5f8ab210a26b9c55f02e9344619a870a99ff0f7c1db4cfb8cfa1c2a660c7ab064d32be0069320993709541484c998c7a1c2a63cc55d0e152de60ca8b78989f1464240939298970d0c1d04c4586a20e5a5d8c5510df92de6130932696d706542c34aed8822022a53bc3e9274527062ae84b2931f1b9417049578bd6029a49cc0af015a0c6a483c2370e15222e3cc875690ef0b6418f4875804a0e52439c5cd03a121c60db81d090df2014a3f486d84c21992435c34d014d21a615993dc8e6b1cd4032486788a60d341db486580724c8242ec343074521563da86fc90a718bc3ac484f84c20c6a426c34d07be0e5a425d3310b89210e2ea839690830d341cb483f8dfa) (ReplayFast.packedGroup 6 0x4efc16e88cb122a018c0ee89690c0a270a9dfd23d00ae138c4df894b277e069c8be53bfa47a015c271894b137e069c0929228a4970154029924b204e04948c3529fa7624a7a9dec9c3122a077446553b1817a02e42c15253a4a64ec4092812d22e14ec692991a526eb04849065253a4a6014c9a3d04502463fb2981d11d26063f4c029933b82363fb2981d11d24a7014c806511da23a048409390f4a23b447408e9170a4833fdc08d8fdca47b1b94886523b80a6410a91bc121241d48c60298ffb2036046c7f0522fa52a176c953522d9236069c485494592da069c4a252098242049c87f51d9937e069c4a551d780ae014c8d0d19f207e048490351819196045c45c5165921a07744bb513180aa0a7c169510d80a6468c82181212415442e02b8053207e1eae0fa925c81cb1eac1944067819e06240aa853715da019c07250a586860f0c1d047d38abe12c239ac46f0e6a1f8a135c03504d50f9e01d83e68f0b4cd41db477788a60eda3b8c0b1015e199a329c421027b0d3c1ff40e581ca055409e43f9837a07aa13bc3f90ca61dcc3e9427186ba1ab2135c0db00d5081602885db03c701e430d81ad040a20cc0f187710eee09c43c48652840b09ac102878527fe1e24a1982770ca509ae136826b214a194a883c1a721273bbc36c508f82ea3b0c0759398a1171d343e8861ea0f71f44401507990b220842e250778ffa05927b3c4811e071b3435649d38c6a274a50fc0372745281e241839493eb0db47d849e98ab6169a4e9c3690b89271e1b68f4c89231a4424885c4938b1c244cdc17502e600f40504943882e1f6c413441d8e9a1f0420e49278c9616cc30f49258c8a026c11c49218c6e0bdc13482248cc3237410b89e90cc224944a1892121d6085c4e989e90cc2250c490862f124a249c3888821108e228c05a80b3063e0ce4132866e9287073410b4661842e07344e98711042e447c4518661121e1842330c8a30cc202d44a180b300fe01f44e28117231245a4172831f2335198610b81cd03ba228c10b89d3016a00740f5899b042e447c05b80b50cc2228c4a189d313d200740f580b3003e01fc36280a7063e1b6c4e38a1913ea192c91749c7a302490491e923f0c9613044e349f580fa0b9491c89d122ca13048ec499ba23e02dc05a866103ba1c44040807f0dce184429083eb133648b48bf923b0c36442a4f4d11f143d274e10b911f1367073430749ad83ba48b491b861b247526a64058848924f192c493499ba342410409092089323463c91882b724b1085e10b894293131fd4267492b8aa603ec9ba4217913a085c512491d86da018c81e491981ee125a489c5af0d624c0a487c521267123ee47d908f0812422a47dc40d081e46d247cc9f50ace278a45bc295067d22ae35582b0913b1c4445180b501660c7c19d488b8a3e4ce210bc9332782228c482889d1156222c45b88f9042e3d9c4e942178d5e02d403d807f003a01f42a48139053a0bcc37791db213245a410b86fd0f460bac15b81eb23ad23e6482889d114622ac45b829d05e61abc37786250e0a278c2a481390dfa1e8c17582fd0675222e482889d114622ac45b8a19137607fc316829d05e601ec00d800d00fe154c44590bb02aa043489848ab9ae63bb4040807f115615844c889d313d207fc1f8925291771f7424a48ab9dda26b448e86bb00f601f40bb80f70dae274a453c63b0e15227648288ab117623e417986af0dde35cc44e8543261621643ac862d114d23e645d88b711f2152c2a189a891f3162417986ef11f6141447c48fba77e18b44d948f985e61abc377808100f64b9c42c87590c4a18e49d888d38ac210ba45dc2f30d5e1bbc99d88871ae6244c2a5875b0fba152c03d807d02e203dc9d589189157228c45d8919027201f445548bb920a22ec2a788d30d5e241417986ef0c6e4ef2469c54f05e61abc37793bd010201ec31286390c5a4ec450289b30aba0e2c21848bb8a9e241417986af0dde228c28288bb11a61aec36988590eb218dc50248d3a67603ec78148bb8a0a153c0a688bb126602d400e81eb05e61abc377807d25ce21643ac862d11f217ec50388fb03ba475a45dc54f0a0a0bcc35786ef11a61d6442c92e71175234e31688d2917f4474886815120f122ae0cf91ca91470b7c5128989117e2414499890f115602d400e81eb065e07349f086bb055e1b5442c88211336228c31789fb114d22ae05a801d03d6447c495911f065e0abc03d807d02e222ac4cdd07720f60b94849490f80f601fc11c86250e121914321890e9327148c258490f8dde1abc9a389930d0e1aec4878921110e171c17a85552661264e37786d510b220844cd89fb1326441c451499b8dde229c4cd910785ea441a49dc5b10d764bfa45fc2df144a242435d88bf11c7216436a48bf9312238c15782df144a24249f088890d7602d403d807f003a01f441081eb117e1b5442f877d127608e4132832f03ee41ec84982b721da053c0aa9084a23f01ec03f828b223d24ee3128643127a27ec49d53e1855e4f7e03d807d02e14f663848238931326244a14d7380f601f46b94eed80f601f4776430b8d920c2a8b3c5570a2e3caa855c657214b1dcc3a3498985be28944c490a527b132be0548caea14b42ac16f8a25131202d400e81eb03fe4294197854105e61bbc3578927114e23ec84980f726be)) (q (ReplayFast.packedGroup 6 0x9f41578922919f015c8a8427d88ae015c13e915090f31574795427d88ae0efc467810f00aa012400c800b002e0f141e590ff225a45348ad8929095217541ca81d10c2e084432286690e1619f433b913922ba449406881f5047a09f4223817f10f24ed2494c3bf078a210c8a6492388ae450422b892308ae4a7402b845707964a42491c3bf021e015c29a84ad1235247e8ce81212409246e948890d878a4a22421c0190016210a460c8c123a2055485748c182b2053c84f445788ae23041e983bf021e02f405c85330b0a48f222bc8c1079e0f4c22b83bf021e015c48691c128da46c40909218921b23041e984571216049c0908f7e9217015c8ba811d22452356240855d1e91230622b805300ae4ec483344678c8a026c219445788ca286c2338457078e0f244608677077e043c05e80b900aa014c02480190b0641b48138ffb20e2092c46a900500ea06143a487c5080a41a496d84bb0a65235600a80b9273123061e083c9017a02e402988c10b06417a468c55f28a90b7605e801905b923061df88c111a2043c29a48d1878e4f9a460c3c7119e23049f348cf817a02e402988c78b061862460c3bf107a230245cc89f1f9a3edc0a88fca913f227c7dd81551ffd227e0ac814f1f7120f600c800b0c7a17441ca42dd8c7a0ffa087c05305ba231c08786e5107a227c45c88cf07920f0481e84ad03ad233e37291d6918312a438548b9877e02ec055805700aa014c00c800b117240fc91a9165072e181c7f48297221522e61df80530032002c1e483c1108640f244fc6e500a64f6c1df86df0032002c4a681d723ae0f241e0900d207a0674256839327f6227a43ed165207d20f6967810f0156231c37280bb107a14843068605052e21f491688b9121647e243ec05510fa252c4608955119b045c464c1dd22fd21f602a887d23b2069c08b924b22fd21f602a91ed22e2045c9de483d8172043c46386e505ba015c02a8053009221f44a2890d240e47b4806917108720adc0698113022e480c41e921104964fcc8e248c38a96165a399c6370b951336145833e821f4b3c087446b80ae11ac1e483cf229511ae02b805308b73f641e08fd683af014c981410f918e1b9416e810f03ae116c1e483cf00ae467c942811d095a44fa22dc1d7118e043c293851b0dca24344b4811708b6042488e445b92da223c0edc19f22e1075e46386e500aa014c80f88c7021e149c28d81d7121a076c4b441d7918e043c28d86e505ba015c02981d708ca116c0ed89290c02248c1cf903e83b7045c0ed445b939218049de41db918e1b940298fec83af246c46889be821f231c37282dd00a6006400593f5119a13340eb8397021e25b44d581db13c9043e46381d70a5a12ec00c800b05ba23341cb86e5021e230c02988c903b6233a087c8cd08b61764300810f121a1194494410f8032002c1cb805700a601240ea8fed207a40fc087843906860f041d2887d12c625c43df83710011116e00c800b072e015c02990fd277e116c0ee903d207e0f044bb445b80a624340edc36d2079075e16e88cd118e1b94290860d0c0a0f949de90fd11aa492c235845b0e664efc468887b1246076c0eb805300923fb481e811502220dc41b293ca91a3014c08b8fec8e67014c8c08fec899b0b749fa88cd118e1b9438884ed0092034c4bd852d077e183430293bd21fa11e446a924b0a96247c231802d099a21e445c88cf11a201949ae836503be1ccc3fb871b0fd603e47ba44cd91aa11e477993bf03ea18bc4ca89230d7a43ac40f88210fea211c26685db0cdd265623c80bb0156045c9b381dd231e22944ca829504664c1a46aca0911a943f694f88c8923f11e42a584950fde1fa43d487f526ba248c875891e92f70b749fa88cd118e1b942768019001612ec290839727fe25b44b18971121a21f406980bb0156015c024800b002e230c0ee81d903aa016c0fa89770c0225ec22d862f25ca0d94a01919f231e0e9414a87bd046243f484454038226043c9e552e58a9646747a6812125c94ffe02b916587920f3c94248cda2ca3fa446653fba7ee4c1a9fcc7330f7a0e829fbc019001617441cb53f5918e1b9402a8053203e231c02a86e522fe015409091eca7d7190c38548c7a7624fac46391c3024248a29f5c8c700a64ec483653e7a76248f602b805320da0f2496851c180ae0f248dc812124453fa630586071186119446a48cb88f21252463c2dd00ae014c7f488cd2762138c46584ef09ee232446183ed0c1a0e0446a8463118d3fa67f482df24a53fa67f4923d03ea04b409291c0a59f1b1c16d9130a38302ac05d917d22de470414b860d259d48f67f482dd00ae014c9f582db27ce3fcc7f383c70b262514302923ca7d7014c9d89046a7cf014c929811f02460abc7e64fe980aa014c9f38fe90246401a9f3c055024a04b48b653e384ea0cb28b2c5fd0c0e459491e8465141324a40ee8a08a2cb17f430591649217242c13a8928a77f247c0ee89f6a59f4f8c9df92ce85bb4ec416e53e3a7c626fc2888968a7c713ec27f896ca77f015c969c48109cd4b3e967850b0a0e25b2967c9ab0a22258a94fc9b103ba244291ec91b03ba279a8e0c0bd01721b142c242dda47a4b4c16e91c0a497246c4f381dd11990b7602b82dd09824b3a16ed23d00a60b7483680531ff6048c80d42dda47a4a7c925805709c6) (q (ReplayFast.packedGroup 6 0x6c63728616835f12a437281af01060efc9aa842f107a06c24f2c019017a1012395c72b0db127267d0859a835b06b4a1949bf8fd61252485c003023a242a494c58309c5242e485811f0005246e32093069217014c001811b2031233e34e86ab05ad1e0e001842581ee075a1c9c019001610941c94747a54e4a6c30d92568ca709bc17b832c80cf000c033865301ee242a329c003024e019a22bc58908ad0e4e254839288af164422b458182b216020d6c077035a00222c0c0cb011515d636682d688d7006400585570e8d019e029805700063fcc08d9012806700cc03341a5834a4fc2234c5350a66157424084b6840b015c02980cda022405c1e09012805701cc11e80cd0e91000e015800300ae014c102903f207a0f0482141e1847a078215cc0531fe209f61e08ff6840b000c01582af00a611ac7ee41e58aca02f405c805700a6006400a86a30d320b8c202939909d613242c089bc83c3090c81440c9a612158425b402b83c20f3c01580c9055e233a064c1e1079e03220f0c02b0006015c94282af2295077e42f86d88193000c02b891a80570f241e28003229a0f241e28003055e4a22001c3bf0032002c09f8783055e000a002c053030606347f3400383ca014c7ee82050f061b9400289bf03ca00ac87f84c9031a156422283bf00aa03240ef907f084244b489c915700f20d1c00141df877e1114203855921fe063437280c908d244e2064c0530502017649480c8805707944df80050056132487f402b83ca014c1408005137e11143c1820500aa0ae487f912d031a00ac83f84250842109c8ab8347019244e403c8003847a07d4068804927e201749f681e1074e000c0ef93dc8193344467d827c8057014c14083bf0dca101c01580c908d244e449485751a22015489680bb0156012413e82910cf208448ae824b00dd15d6254932888d303240158055225a01240058017047a01bc10885d503a10ae60298fdc83cb00144df84450f0608141df805307923f242648653071607942c4932883cb014c4e481e51f920634203804908d20ae412bc25708e511a62348574939301cc03c8fb708423f6a2bac05303ca3f240c680490aea1d22329c9bf07921e0c10286e5000a101c22283bf1392279c02981e51f92063405e80491f9a035c23987df237a20147ed80730ca63eda4e4c9bf00a60f2400285911f9926fe3c18205000a015c4df91511392164489149c980ae014c7ec89e50dca43ec0c6843b01a60efc0248019001627243a487810baa0e54203847313cf19a430b49e580aa015c895823d0492092c89b914522aa0cbc33c827c939302f402b807300f241f4329914e937f0abc3c1499583fe0ba24bdc0570d4e1a6c275496d8ace27323c1c20500ae014c42184ad1fa644fc1e491408aeb1e0c2ba49638d561a7c275487f878a4a2a2cfc6b90da5081610282af00ae167c43f915307a6454243fc3cb0792456a2cfc05700a625b47ec420580ae167c10283cb07924a72102d29307a64a42002c87f12c60014102897a906706b4419497b87960f24157929c92c70014102887f00ae258c1e982af2521258e02b82af252521fe1028005055e167a3a3c5590725167e02b8053207e41141e39042899718fc385434b80a625ec1f94205899600140298205055e411a13ec0bb01560a5a102c00504fa132c43f83bf0b3a167c4b183c100a60064005834b040a4f6c3a3903c86970154029801900160ef43a3902085bb174c30b420580a60d2c4ca8ff1202205fc372843900a626fc81582430ba6185c33a82dd0cf6418482c8205206926fe05d80170412190c4d5c63f0c2d265625693f68697014c385834b081525ee05e805500a600644bbc40512d300a42b949638996014c00282af208521fe265887f0009252e2a2937890ff014c02b82af207d132e02b84cb079e0f148db81212441210e1df8842899709f400284cb0b3e3bcc1df80570032002c43f874722ca4a2243fc2af00091dd690c83c924351d1e2568397072619044a544cb80ae132c157929489970efc1e492c7069712b4421427d84fa27c20d8c3bf0c2d0016002805300ae3f6487d8121224506be1df810f8032002c09f4005800a0f249049124800b014c0d78005021e147c4b64005835e014c7f0827d00a625a425d805305020efc7ef84d309b200148b3859d0b3e258a002c053077e27b47ee846b087206c41a580050bb213162ea8612800b21fc00289e68697014c15cc0d71f9906c60298fc902fe3f32002c0531fa6079475780551f9e3f247568281009225dc0028fe3053644220d7c05300aa3f3c7e48fd3017a01247e681231fba11ac21c83c101ae27341cf84c5099606bc0f281b100e601e47db86531fb5079602980551f9e02ec055824b049208f47f18fd528763f420d8c17f0e8e1dd40f241af80a63f7c7e986e51d5e01547e78ead036206bc40f88570baa172436989fc83cb045c0f241af836206bc34b4005a7e24fb41d3800506960d249ee82b912e125de2ed824b27e24fb41d3800506960d249ee82b9056a25c6369869710ad25b67ef8969878e3f724b1cfdd08d64fdc385427d80a6162422b827d1fba1624157845704fa48ea4aac5b10c52171a4a6c6a70d36139a4a5c01500164c1c0864929817602ac33d86170c860a520f0c23d00921d1c3ba940303c1248e2d785c484fb) (ReplayFast.packedGroup 6 0x50be314942ea7031d8c9c0545fa8be15342a78ab0a8c3155451b545f9bba155456f545da8ba378c2aa8ae6a8bb15342a78ab8a8b739ec2a68deca8b3011c02184b6a8af38442a38dcaa1ff18ac3148dc28d0718b43414e0b8c7e43fa55fce0b0a86152455f4e0b9c16153c55e4fb58c523ed47d854558c6e1d62a28cfb1117722ec4134ad58aa62b529c7c561271d4c2698486d2a8970dbc1b68d82a88f4fd420054438a8a152c72e54418c6a0dbc98c4ad58a8a152c56a543f8a8a15446ed543d90161ebaa1dc6b71db550e623d9318a86f0dbc7a654319756045c60a542f8c5a2f2aa12c5590b414eae9d58826a84715443a6541f8f4a215aa0ac5af0d6e4bfaa08c1a71391503636582d2a8171ed4a0c53198d664c62a02c7f30eaa04d2a01c1170fe61d5409753ff807e0292138c35b04e14fde31493f6a7eb030c05893f4a7f74fec31b863517e14fee61386391bcd4fde316862b17d94fd6148938aa7e7021c3ad87db08354fc601f809ea7cf068441f53d38c5618a46ee53bf8c5618a46f553b58c5618a455853ab8fba12729c5c44f0cfd4db61b793678c6a043a7aacf5509394d4623d88e2a6531bac2d8862926b14c2e130867ea1171bac2d8862921154c2642c820125b94c1636185f8a6071b242fc52e5833e2a3a96dc0c106394b1e2cb929fa6a21b4a083c55d071a041a94ac2ff220d4a1600189809e5f1ae479752578042008c10780c3080948d605f80c124693c5e1008f16851b141414686d8a49704dc0ba507f890e009a146c56110b21fac14648e38dd616cc35b885111c541ee24d8f318fba209a341cf310d021a0c311907b0a7d3cc63ab8f3126d641fa91ed3051d9548ee017806ea46b083c01284049daf1adc76b8868a45b1fec2cd5219889e198a8ecc75910b21b628e8c4651391471641a88470cd9470627c850f1b1146f624486aca30311ec765936d092945767398ea11b7639641cf856725a1455e2448f44a2ab3d3442c5133a26641128a8c6291ab9453e2cc8811a6d620428a6c0fb0dad452e38985a6a28b166c89fd3510db144e63258e268bbb0e7c2ee480f901e20dc31151378a521682895c50309de365a885c3850865441e77792e6a1ff0a2c3bb4f318dd63cc287ec1a1139142be31786fca14b2164369488f8006223a847c4f71c0941c6281850509de36627bad12722b616448af4f2f89f23b6a39ac0d30e693ca62ad908e9e4f144c88342458316091208cc18d02313ad63148eb490870bd4421402b809e00aa78fc545275527d631489f495db033c57649938aae264a78dc1930ee91606017858088cf158423344cd8e2a1332493c6291f6121a63138926887f152c7ba434b80ea01e479493431e4e01dc78f81471e3651e479786a10d3241c211ec14900464f2406084050322001a0f2c0170176083c00a80b927324f4c02982e3049e039c02b84c3003202f42028573087e0d2c02a83bd047a079430c85870976061400393d110d20c7a84fc6af261541e60c9878291171c3c445422f884608bc83c80a10022004c10480c307fd41fe348853ea0f302bc0588209004a0ffa838c5db0bf22832834c45109ae0f72833c4630b291cbe39792eaa0c3148c2d0505f90b61b5282cc1b303d525ce294852512e60dbc4b2502b8a3212c280ec927106a211c33750158c6e3de2808c25103e1402631b900583f23de47ffc8210ef13fee0d981ee9fd318bc2e24ed79dae1b4a7ebc69509293f3e3398eb10db13e8635582d29eff11547a4c1950b053afe56982f519f12abe2a28aae9d6b0dbc7d84ead9d5a3ad4318862f1bcd3ad67568e8f0c6a37ca756c6270c5618a46f44ea9980218cc7144aaf8aa615445574cfb8aae12ca5a1c6cd0d960ee2504cdaf0c9636d24fec36f06da2d0a4f6cdaf06d237c24f3c62f0b9626a433749e581b63afa4dfc1b503a1242e0318b96908715249c5483d8d5a0d443f0c5bf004d1dde38a867e8e7f17ac3bb41bb83761cfa3c1c0f327311dd622685828cbf156c38984ca8cbb1974061865e88d7010404e4457879a104401880cf08720d0c22b90a50f7e4fb43b387e306e6141c2374457879a104401880cf09ea13ec1b987e108dd0e4e27a84fb0a02385a08ac343087210440188eb900de1cec08a93ed0741037e06f8eb4868f1d2c9d180b100260ed215cc6350b89043e35b85af20f21b52033c63525fd0176055800b1d520272001c06700ba000c08783cb079246fa087c0531ff20f1c7fb400380a6017403380031fce0f248bc40038006049c08741af8ac205e2087c05300ba043c7fb845713e1043e02e878300ce0efc08786e5107a019c02e810f00a60efc23582e30e16175499f410f85720f141e491b480bb019c02b805d035e0f140878774840b157425b41af80ba000c08d820480bb000c08d800300ba06ba13bc54508f612520d7c053023a405a09fc8590a8a11ec4df410f8236000a02ec0030236019c21c83c9077e242c001878301ee0154029800b002e06bc09f900705ce3eec372839300ba14cc29a900b047a043c2038421084e235480a834703a2184c30b870b0456176433486772012407430d8276827f06bc033890b027e1e0a41ec83d0ba2185a09fc3bf0032002c09f805307923eec2108427077e11ac37289e526aa210a4f2c05305ce3c9430b41af92161e0c42189e5035d))))) (q (q (q (ReplayFast.packedGroup 6 0x4e5c00341e38496078aad6c689092910767528dbb1cda38c420e8d1ca46f411c91b91a6ab5749f42c99202ab5311742cd55a79bc60fc4731441d8c561acc178845d083952ee2a594baa98318aca60496d93e225b44ef55a58d9a122415386ac9e4b156c79254b7ab3e1434a5b558fab1e342a2bacf7f0aea15f28aed15d1d15568e6dd83671c6156866968d3906ce3512acfcdbb1c62140c745413f9afa35c46a28d5b027e4e32acdd59b2359567693f925f06464832acdc11d20a154966c495251ee936262838d8891a7026c469559985e20bbaacbc55b1ea103b607680ef0d593af62b08ebcab1f336c672958f19e1565665d82ff1a35564e3729288ab1f1174ac74e7f9702077473f55918d721adc727558f86ce140c962558d8ab63b3a69dc50b1b41347e68f850b2b19347e69d84ff1a3d515ea1f94569bff14346ff558d89ea3482ac5c03f014156262ad84ed2b0f1c5c2d555798a1a55e26ffc5011bfd3b167629324ab0b10bc762cec507f64cb2ac1c50d180d560628685151b1d55fe2d892feaafb14542868d92aaf31404702548b88f61514a4551b5aaf246d2abdd57b0a1613d46cb557b9c0a13fc6c75577aaee55e628584f51b3555de6c984ff1c1146d670384ff1b2146c68da8ff1079246c2abac6bb19754e4e2ad83812726120ca66870508524cb42d148eb800623aaab9c0af015a0c72ab8c34d077155be2d8861ea8f7113ca3d556d8212548aab5d4b50da555a635d953caacf045c8d255658dd638aaab1c56526b711e49ad556186c2043aaafce090d7254fa2eec64b0bb95576387851f0b55546ea8d8276a99b156c2d5548ba99a1d5a3fbc54508f21b0408b948b099e04dc3fb817312331fac48c555b85be0ceaaacc55b2aaf1c3c29485aaaaab02c42c355538abe12caaa8c5011c7d3cbe3578f2ea94f5384a53554f8e2a4d9419f54a38dd6151ca51554d8d921ab43f0c5bd0fc1552e31e83810851552635d953eaa8f0dec25b5545808e0e54aa1c02503a155063c0876caa7f16c431492fe83bf077c2e349899312215aa9ec6292a5154ee49383f1103e4dac29e55398a323caaa9bc04710e154d635d9528aa6718f421955318f0e1eb2a97c36f27563ad2a96c4871f313c4e789846e8f6f3cc413b47378f6e1cda0efc7a903bd549ea9386d8aa5718dc3148c00aa531b4ca93c85913f720844fd5525834e406408e917aaa470b84158548b8d82522aa90c6c11c8d522e08b948aaa3f149c6d0551d8fba09daa45d48b0a754b66414877f25b1546e7988926aa33018c0fe54518c520db42859450aa2f398c2a28e188ef71dec0fe41af812e06baa8ac2af02f151ee040947aa1d7202c87555138a96150c70855118f9a209aa87c51b1e55543620482b8aa171584a81550986da372a977c54309f64bbc96e5507808601a2a82c2f729853a3e74786270c5a18a461455038c7a0e6aa80c11700c604cc2cd881d8eaa2072a7fcfff03f926a64d48672986b09d461a54fd8b661afc32594fb83ba177aa45d48b099d53e6227827108093ec624d8f311f6153de1f88416a7f74dac3a153f7a7ee4feaa7acc7f022e380a994c6b1265153ce1b7827729e33cc42e554ef86de5142a76c4e509ce11442c14d898a2213ec6c44d958a1613d46ca54eb890e4c32a74c2751f9d539e13a8bbea9cb522c96e54d78a26535aa71c26f04da2cd278bc5431e2e14e2a05c2f7034e502c37e54e1889a1002a6fc26d0cdd53761e781fca9b7121c35654d9a5ce32a2a6bc46329ab09b47e754d187de10a2a67c2db270d53369b5853aa99711fc2b3935ca8231174a08543986ce50e2422c26f0cdd1e963d28844a69f0d9c9a754c78dd61d62a62c13702e51c6e38d87b906e9530e0d3832ca98311ec1f8850306ce117424a84170f821fbaa5fc47b25e152ee2a685431b7d0c362db830ca9271baca494beba97618ac3168beaa977377c31c8c1e9d533aa4313862d180552e69a184e0a96f38642878d92a383144c70c507184d20c9a27ec4fd20e24704a5b51818a8a460227ec4fd297652e227ece011c2e13f46c654bb89e614246ca54b99b4a13c47225375a34a4dd482254b79c0e13dc6c854b58d761adc65954b388ba527a310c5b30c961882a58c5d30e1552be06e82949c7713ec71d54ad8a0214546ca52bba95a4aec2c99216a95b163c2c69212a957485495c8591257952a606180b10529529e9a184ea9cdb1bb43758e6ca9471d5c9b592f0a9435284315862d17ed528661c86391bed5246a48862d0c4e30f2a4fc5671e2e4b726f9cdf30c5618b43138bf2a8231444a084c37986e18ac3168bf4986f30dc31c8df4a93718b43138ba6a51b4a6c946840f21b51e1631d839a8b7716ec2db8784a933189c3168c20a92f120428d84b0a92b04dc29f54938dda39baa48cea30c6630e2a46c54b0a8638326f9d48d1be618e461a548f869e100aa46c6310c662fc2a45c7f910013a3e74786330c5e309aa44c6bb196d3a3e74786371869521e01e809ca90b153c2a18ad8a90311fc29c547f8ace3252a3ec6cb0b7e1ab2a3cc03d01ba0272730d4791cc2152457254798a86153c56d547780c604d2a3ac50f25fa171aa39c54314692a2e5458543151951c63578edaa8df0d8425b546d86c23ed297ed2fd0da551ae0228394a8d31aec03354678d6e37c2a31c6c90d59) (ReplayFast.packedGroup 6 0x176c81f55eb853a0bfc15e55e98d9644c289bc559226d4c062a193009d7b026c75e55578ab2555aab7c6292add552e2ae954aa1e31c5c4f44abf95aa2afa216c02521e104560268114885710b4384842aabcf00e49be54558d62515298ac6b12629579614482830189578e2a3871ea69b01149a6810cabc306743b055df806e01aaaeec8210b954d3e2a8934e9ddf3bbc36a47618a9211ec07d84970ec2210aaedd143208a04748d255d9817e03043314ec780fa3b1a218c07b010210c2ae9c4e704361392ae4d5b12b75567e7298e850ace39baac2c2ff064d036e06d80a09fd7049c08d8feaa9b71aa434d82d0893711ec24d405d839a0172797c54d1e5d51262429398a88f100c00353f5854e4e628aed15d1af94a2e243835ea1b31b34a6d50298ee219fa7d2c1cf2b9101762fd805c84f705e40ba80ff21b104fe14f8f9880bb574c94584ed027e017431d827b27ea1c4cac285a084f74a2ca24805d0c7640a4acf87131e4a073ca2393a3000e098c7d2827b07e540a6945944900ba18ec9fa87131e4a3bcc0e794472b024e8c12580070ae6098caaa861d1f4a186c13d9028a7eb52dc945421d83fe087299dd11d201a4cec7e9528b8c764a2c389944900ba576498f932506fa4fd420255d98c764a2c389944900ba3c94a23800712723e943a595d787e609ec13155d5871610ca945d28b2ba704fc084805d02f15746242930cab7b0dfc24184b6a37b1b248de50d980fa009a109d25524be084c86c528b827e017431d85d50a6a10cc0bc82af143e4a2aa60c0812981553e2a5859a852302a405a8290a84350840ba543b8186553a16ac03b274504fe2ad855f296e15842ad855f0a8250ec2fd94490db221643f586af292615842af8541027e528416a82f123b156d613481fcab4717ec5a253ad817e4eb2ad0c2f117793e9649c8fa499371dc464d559d82424692aa7c0b10521512602e87152a9e156ca24554f80ba553c38a855f289109ee9a5827b04261dba576c03115d9553e02e954f0e2a5122aaac1b5041951260ba81791dfa5122aa7d4b70ac201740e793a32a9e5552ac7c06320b9555629a81cf27461754945d0d9253a4a2c89984111b0d553e29a9525855e024aa75c1e502ea05e403e937501d63bf4022800729830d3c013543b9c6250ec745512786460984a044093a982449c7ef81212201017631d807b01261c54a75805d1e4a07944f493130a6215ec2bc93652a9e0cf43bb82d904c20c7aa75c63b0abe042438586a30baa12da02ec09304d6073401f87150c76017438582e70a6a3b349ed87150c761c2c15781290501017638a807b0ac2017405080af015a02c406e954f10ee0cf2a6ecdaf03ba2d3aa60d4bb1ff2049c8bd54bb8236047480c543b9d4a36ec6fe94c11ce54e5e12c820e85ab33c46818cdb05aa33929bac02500424e6447a80c126a3101400352ed86b60ffa049c63b0baa024c2af8109096e12e435184811e4a14ca937c6832b7653aa838c2f720e13336822925f03ea48e2049c26b0c76024c7928ccd23030abc9ed4ccd85020b9c08d82e28a5702b4aaa441d84ba07b2191c2610ccd086e22883b6812701ec2959285261a10740e685d50bf618ec2e6807b007e4a14adb94932a2e52dc66680930ac210a41f78f5b080a4cb406180c1089e0a4418d821b0cfe1bfc76d92ed0d5a1ad41914edbab7a30fa191d4b72ba204dca8b83230d063b6c9a8515d9a3a0bfc65e441d807e14ac0e685d50bf609ac03d80830c76100c05080ab015a02c406e89390ee219fc00387070b9a4c3407f92ed296e107409f4fab8d5e476210dc0ff296e545ca62826b0106086c3bc88590db230fc7398b971c6236ec8c0826929ba49ba10dc201043633c47658d02843708043cd878705e20bbc34a853f1836086c5bd4f0381620ffa341c29f1e0510768ae95b50d063a2c6fe94bb2b461072341c2f7296a1a0c7d5515d853e1ab435a86cd0b0a14d4ac782f10d06549474546838dde528436c947110b252ec3c38c251d0a07fc111452ba96e18ec13581cd0baa16e42fd95a10ac21a0c214835b0a551a0e33e870b0a6a3b32295d4932a2e333413586830a5533365ea8d771a8a35f46668d7105e618b4359943a8d070c5c9cb829f0a6a1ab416493748a573d6c1f7856104d6574c341852b1d9a4574191c52b2a2e5744ace813705521ab435a83232b663b6e17b8eda864748a495e832324ed1a0ea8b85612ba2524c09b8f4509d64d4435a82f71db639cc75295bd0d053b6ea4986af0daa3b6c42c862d040239bc7658e2aaba73c6cae8c173055e14d4ace55a18026008c13580a1015a03743b893990cfe1c1c0b982af0a6a4dd209fd5a1027d49be81b926b078a49ba8aec57d22b9573e9c58400ab37566c8a355cd85e60bdc66655c9a61a56dcae455cb8d9656c435655c981fe0ac2ae3c2ff1a31571631c8224ab870d34adb55c1834e50627d5c6af0422528468c8c571a161baca5d8faaab7f2c6c59682ff168152b628994ac843709a410d5517aa26545a9cbc6ff272e19faadecea503fe3472addc6cd23794d465de8c3f1872301c60d8c3317560a743579350ab7303fc01355b785420a8c01355b5977a309461f8bd529421bbc17894bb0d5e52d476d55b1854a56c2471c6af11c556ce6128c1b0ace3052ad8c2a7004d56be12f81ec8497)) (q (ReplayFast.packedGroup 6 0x19606980648fcb01dc41947738ee61f922f4c5e922114b16b4e905d07924b12b4ec3c1078a41aab4dd3872d33010c08655e1956237546e18d312bc2337a709c6370c6a2fda45fc50d0a26384a0acc159117d5a5e6b88d1505fe32cab4accad1ade0bfc687569389b61354356569197aa5a3e5d582ff17795a36906900d024a45c2b45d2e7195958762d785e0a1df0494095812d21dd586eb0d961c923f247c81e56898bf2184ab43c013076d43f6023839888e310242384f4385f23d0c87e4abb9576069c0cf8a2c95772cdc0ce8a3681e303c40a24a9fad0e2aec2858a9ead0f13fc27a8a9cad0b322467882ff1a895a0e67c8c9505fe354ab40cd2d05f20bc453a567f82c22482b3ec2f705f2291a6e2c5530aaa3712b3dc62b2945439e1f8808721cd59e6477862d12f1518e2409462acef08a4110567588c6166a279c47909e6125ab35c6412cd559ce3ad876302c559c623d936981f6125a174d2e726d20ba2b37c00d003a074284ac1ff127b020403d807f00fa021c860909507e204e449e4f698e263da2b36c5231e6559ae2ae838b086159a61c38cd29e77155c2918f3aaccf148c67d490994222422845c6b12115599632293069f5318cc7d45663a40604848cd5661823a44f2b2fc0b501660c6ab2ec47f0a753f960e68290918323047f250fd8a9e43f2b2dc4ad072d3d862938f60873718fc1cd56598dd618ac2aa8758acaf45ec3729170a5fb4bf44935485958e152c5724d5595ba153c7314a8b9516153c2a48d549cbb521457085491cb95956375862728e1594e17d854f0eb15946317866eac9f0fd419f564da23e085a871c62f21c51ef63de87b89ddf1aec777564b8d960b5ab24c1ff05dd591e98183af0c2d53ee35f94faac8b09d4b21c2ff261f1bbc178930eac8309741fc563d81da009a10ec2f30439564eac992c490eb3d3485241eb8d5a17e40de81ea8597004443a41eb84ba0b2c0f555f585ee0c9aaf5c1cd0525572622f8672ab3b0f3c936553b8aba0e2c25853afab92009a4d4c9a90b954d1e0ee95f4a397012c8e551cf81a2035406c9016a39701340288ff281b7156c0a24035806a036a8b5d351069e001a8acd1670aae145c889c045096142b623f93ae9fb71aec36a4fd988aa1db20acc1591fb23f6a815c55f096d334e240902a82b305647ed4ccf83fe333c1f88cd28e93060406b8748a0fb1afc0ee95eaa0d3157425c50038d66154c3ac4feb9fd605540a790ac9fd742740ac91ce9fcb41f4891815122253f6e854814f21313f660aa91ca9d633ac43394fd1855e0cfa3b6c2610cc51da69a3812d2b39160638b84738aae16aa104c01f0729065e2a3953a8117022c38b8557095a16aa09ec1c10411022e38b85570b561db4b20819702363f447ec90690196020c38b83210b123fdc1718ff3267610e4045818102fa3fbc7f2832f00fa03847f5813d1fea10342c0873d0f0211bc23980030cd62de47fe413da2b204f2045c02f019606a43b487390116101c206813d1fe93f6638b85570b4d3f46093876d832e1c5c2ab85ab0a46400c3b687170b4e16ac834963c8edb59047e485572c82065c38b85ab0a46169c2c48321019605fc0d48fdd20d23f6421c933b0baa1db4203840d027a3f6a3b6c76d0f023f44239500381063b0c555413d889a04f21a9c35307293f8e36886169d5f3abc801812122d53f4633481b09f9708f41274eaf825a048c7f241978e2e155c2d585230a4a3abc6dd85572c821c5c2d58523095a591c2d3906902b205440a68fcb2c8a590438b85570b56169c83484ad0a46145c2928eaf2c8e056406580730642065c99d963d1fb23f747e480510872174430b86690c7a19d433d96431fc63f4404382410f1d590e6e8811705b2590ab23c15905023b3ab1ec12124120f2487d4eafac82056438b85570b5612b4140870b0e2e155c2d584ad02b2057c0b0964126763abc38b85570b56145cb1e86bb0d720b6464a563d8c4a1c5c2ab85ab09da51c2778c00f2c793abe75781211de13f2e889911507923f2a175c29d05d559160c986430c8a59141ca8023028959160c9800f028943ce8798feb1fa1590e5d4808718f5590638b8557007616ac29193a2ac7f01dc03a9094ac7b008c1ca54ab8e1e16aa95dd2bb295558ee82c80392c7302bc990444b88960d54053563780d258d614f82d900860ac2b19c1a7033e2a22b18d6311ace067c54c5631834e067457344e984aa520c274562f889210f42ca562d809a013c160562b84be07c2b14c50d2bdd3d3e2b38f4e88e310dc23856278aae1c4c83056258aa603ec24e562382124e1ab10d4050939587e355869f09c9587660285071845586e289850d17f958662ae8432ac2f0bf40e982ceac2b192470556138912139ab08c2d9270d583e2a4960d85ea1d62b05c28b2c131c5419e56078d5e155417c91d8a38b471430f54b9a65a52e2b02c0472981580e377819f2c030bd44e44e919d2218d46fa55ff8c7a19141495231837a07ba879c127024243ca8bec7eb0f8d44a602b917b0992488a881d23122fa44a40909102a2fb0474093917cabfb15343ac55fb8d9a2732afcd2830bb649ea833c54d20cd57de09c874281d303a40718496abeb0a7415e5331a6620ae2963c54b0a0a4b1a758ceb10da957ce31b81deabe31aa434d82d2abdf154ca3855eda03e) (q (ReplayFast.packedGroup 6 0x155c2ae95a7033e1aec84f947110b221840ab88210ff6399c2cd85b12a19032e2ab855d0112032c0af862b2926150427682191b4e146472386b928e2155c17d8c25039a54a473d42198112032ca4985570aba057c31584ab0a8213b410c85950a323eac17c82fb1aa63054b0881cd192a54d4726459589da12ac31585950d7631c4b0896071a5916562a0947105f62f8c0e695291b5910666d085191c7908660cf862b0d724c0410c95291ccd08660ab8f2e82bf376c6f18d870a32374c0cf93008197524c2ae80cb02be18a4a5081cd1bd9057e2ab855d1bc612ac2a084ed02be37b42d89475042b13b435d8c7d1f560be4b088d3882bf15746ed86af0a82054c3ad94710fe21a2429f813919c9054e2ae82fb039a2fda065c6af292612ac2a084ed0c56054c22e80cb02be399c0ab819f1391055e17d81cd1835054e31585570a821c1c384815308be3a240ab8e7b0b620da44e9881f104e1e9c3ed861f08361924043867f184a0a2cb038d6682af155c0a9845f1d1218ac2fd8e8102ae1adc2a082fb28e1054e315815282bf18ac4a141538aae15040a9841708320da40438e7b02af073461241538d5e1f643e0885b0e9a0be46b3961129b1032ea49854109da117431586af019610640a986890da651c4430815f2459054e315815313920544a51415382be055c2cd881125e1032e31586af0fb21f543e0885b26d6205c3a686d30b36054c34492f08113524c57a855725d22bec2ae8ab915ba0fc45738089155614649848ad281134ba457d86af0aae157455c8add07e218ac45888b515ce1504276845d293e28fc2ca856b0ad2018c36c91d910b2217c43087d7106a1df43dd87fb082e10641ec859b06c60dac06581a7042a0e9c3df87390432022210aced70b66187c31186510bb608543c781faa5d3157455c8add07e2155c573854109da149c28d8aab29662b4a4a1c3690b62250c4e942198aba2ae42ab8add07e2150451f83bf15ba2b9c10c8afb0a365b142be8ad300c6159c372904684332b9c22e84ed0d5e4ba48ec885910be1f5c3be841904325462b67c2f7044a09bc1348b94ad9b58c490656cbab6e4d4435656c9804a0832984c4f90d724c22b63c50528e15b1601c93a2ad87118c33655038aba540a97ac63d0e264bd2813d0270b22408aaf9c2ff033a3bbaaddc36f05710e361c68204a9c71a3497f54bd8e0e10ca424c19d212520f641e88491cc53cce36c812f0ea6218253cc63704d2171c0ef88290f6a1dfca0c812d03f9212635a86b91c7a1aec64e86b71cd629e4733829f29c61a1c3688b7b297a57ccb2385f90c060e746d0851500c656ec1b68f33109156eeadd85c8abe7399c73786290bca57cc6d0851d129957ce733851503bd56ee41387cd07ad52f635b8e6b0bce399c5bd81d3297a1aec64e86b71cd6079c14f89e30d7238f44ef86871ece56ec70880270a1a072caf98c1aa97b3bcca5e8e6ea9c716f41d890d90bf23bcc0e98e6f16f652f64aa8fff03f129e635b8e6b14f2074c5bd85ff1b42145403186d910be1df40fc4a798d6e39ac2db86b91c7a1ad42fc83b1075e368435b8e6b0bf639c44f186bb193a277c2ea829f14f24c32799c4811c2129e635d8c9d0d7238f435a848905a6340c737862714f21b6442c81cd05b21e1c60d94e3043929e627685091eca384241ec83d1cc521261b0836d1c22145c7b2483d8d76327414f89e30d6e39ac35c8e3d13be1ad44248e710cb639bc53c82d9107a384428686d910b2208479996c11cce27d4a5e56c1853e16dc9374f339cde3ccc28e8da113ea17ec7334f338e063cca41ec5170902459c8ac8f65020620f48b5893916f2139253cc6b50d76327435b96c11cd5212633486bb193a0a7c35c8e3d0c921abc2d48e6f0c4e5b0c6d096c505b2356c5bd82750cde211c424885b0db214347088c4f1f66376c56e8a792cb15b1635b8e6b0bda1ad44ef86b91c7a1aec64e86b71cd6278c28e83af0d0e0b3c5bc84e1090238442ff850d03be399ab61c5150c4e1adc73586bb193a192435a86d910be1cb433796c105b2356c13a8b7aad830a7cb5fc5ed05a55af61a7840494f30be41788a789e2f154c78b56b984de57d294fc55315413c5e07d8f0e8b2b150c78b85950d124a7a1c9c3932d7214342898e00ad77159c97756b9872639141c985071c0d45068d19141023a410ab5bc5671cad576e73d862f1d1149460c99398a1eb576c92890f502563fb2928c125023e3f4a832c1ff073e49427ecd2c5079e419204acfd9012929de02a8a76ad1b135c2288eb28fcb090c3f247698ed25a32b5ac4812a754fce17d863927e518863138620ad670e0483456b18a6612cab57c47906de154424a56ad86c2172ab55c2f728a95216a4285530a9e385ab54c7050851522e37686b32915234e32288d2ad4f1c1c0bc5687832205c2839d343085529de0d98f9a888741cc53b8442a9930d341da508185523e6a83acb451f2217ecb1b4065879201927cad4c9172106f60de81ec8f9f01ac7ca96868f1b1f3c3c64a77a0e641d43919080807700ec53b485d88720f0442e56a580461012b51c76b0aed5a8633d9344ad3f1e04237569d8782312a83ac12320e907060e0820e9f6f17cc0f64443a0ea04847db41e38886078a884c3e30be63e541db4f9b86a23e6a331c4550cc520ce05780b10cc9) (ReplayFast.packedGroup 6 0x48c7e4431b8636094c98555ab9592142455555a984362532976c3fd25da139a426c0470baa2132a9ad535153101be206806eab4f12047b2406f886e01ba9f3c54f27cd563e17f883eaacf03d43f0555b9d4e2e5c13a8d7caa8f0bfc175553585fe29c2a97d27d24b219ac94151519ade18a46bb4d61a2a23582a94cea30c523a5a8a2d1451ac20674570494580062512551ca85034e2a8a0e0c69f0d4a1aac0e0551f8d763252a88c55d193154363608cbca9e71ae471e48458c662112916c635245953be2a296708113157c044421d8c5a0872856c5472159536635b961ca727148c9c951d98e2e4762a6bc4392d3953562c4883ca9771574aa354b3a76e575a7b0c55d1ec1527603d949c9cbf18f472f4f3f8a323cfa89bc70f226d5296039963ea2b312048ac442d803e10b23fbc4f50fed528e02995e6822b0f0408a549f854e0b4aa3ec62929dd51d631a94f2a6fb1544a9752c58c66535271dc5131c754b0e31994d683c7013c0f152c1823e52ea8dad57d236942ae2ac94a49dff153477f45bb8b7216ea152c2a528f9418e1a68357096d416e021937ca0af1564b5485aa884301041a7842107293e8634e8fa09fb3063c85543c79fb24b141e583c70786416a7eccfd920ae0f441e69062a0af4b041e990569fb33f64961487d90fa4a42a1ec559286f19041c18428a84b1c4ca12541187d2119a12ec25d03e145160cf81a7152521d62a6836f0a0a21d289fc513227e4e42192c325228945568aa86d8a7f31534b3a49c98a3627229c4c63f1d554de608b8f32a68f1d5c3cc82ea9df71afc9a3459f9df6167a9b8c55f19a54b1e23c86b90a0a152c36992c710b2215c3f587f509e6046c26753098cd64842980c6e524154be680a943d28314bbe02e8612a5d318c4b6148c3834e141c461524b8106492a96ec29d26e14b363598f0ea56f1c5ca66498993121b4a7d3cfa70da949be23d93790a7603dca62522d8aa250da78bc6b31e2d48961b6958ea443045c27a9100a43f0ebc364848109c1486e07d8f10a3b3156c2d251b385f618cc38f514f8a02559a8a0c2f90e3d1cbe39784f2a0ff1c4c2ac85a69fb33f64966501f9d423a9c3258ea49f63598c81d4f55a42246a409090489e9f18a431b8bce9e870bec043855525f20892700c5bf041d3656304805c9b1b14347044d899b1236546c684ff1c013cbe022965a9e3356ac93f4ee785a20b4c12e81bc99cb094c14a8b57815a3dea5a5d1ed22fe048480f41f384ba07ca539c31724b117462e88610948704e417a819d05fe210c77382ea93fb1a7c37349ef890657424e9c5af2b7527262408f2b096201141ca834d09cd250e14f926e91631bbc14e8850913f1c4416f890e902f13e42cf4811a8322c8a406cdbb1b4e13e46cd480b8abe05e2400d3652c111f263e487f982ea3bf40bc47d9802e002c0e847d788aa0c8a3eac2af05a51f262ad8f7e8f771c44aad47a78bda58aa310c621148a0bc4521462185ee0bcc539459985f60be45e4459585f60bd45dd456f889a5af22b6c0572b8513463598f5487b323ec8d941c387b2070c5ab44619cd20ed220cc011004204320e1c1c307b20d9c5a54417808a31121ecc9fd03850dae208840f256d0d8e377960c848f1014215421985fe34b2032c06508724fe210ac1ff0c41057e1b78fb082af03bc83f41538c6a18ac749411185ea3c6442140cb807a027a044c55d0196054c088815701120fc4739851b1c7902262ae80cb0222055c04484a90956155c0af8e591d1614646dd845d1d16067c6dd8219042a100210cce8b033e489210ac0c101624d0c20180230026449490d9221028a027c03583c5113d057e0a9855d019604440ab862b011212ac2ab85270a36391c6cd845d09da057c16f87232281057e723819f29263d0c6a941579bfa146c6e9411181960224255855d0aae13b40888ddb1bfa378c23f8567033e533c63e935d0ff220547a741118aae054c06580890222055c1f8821502be3a2a10ac5271b4e057e2b3819f25dd055ea8f8e728223054c31584bb0112524c25585570a8213b41df81570a660444731845d033e533c64e81171cc6468c16f8f431ab504461f8847f02be159c2b7856d1d02044429f81391a1506b673483b882231af41cf85b313e627bc315880110061f243fc880d0fa2134430f86230222091c5c1806307ae0f642f0836306d611840d6415f88fe42b440082010ff2204c9c48e8108ba067c2cc415782a602242ae85570a820efc31584bb09da14cc2fe81572b4e39ec1b4815f082e117c3008e8882bf16c43ec880b13a5055e22e819f02ae399c2d8836916f6018c1ed95110571055e1f88567229e4b720a9c0cb011212a42ae855709da3a146fb8e6f1d4a149c28d8db50afa394c22e819f0ace11fc2cc88150ff24e2474e85fd1d260da490f40cb8112524c2ae85570a821abc0658e851bee39bc0cf815310263464b07863529420734749415389da56a47a78db50a32394a065c6af0112524c255855d0a8213b4065815702be1b6442d81531bda18a410a415f89da1b4c2ab855d2b4e524c0ab819f1bb61abc276886110b61fec7a78dd30a32361c0a98ded0b6218a4a3a41538aba524c2a081530e3e0734a50415787e218ac2ab855d2b4e1abc255854109da055c64e96111ab60be4a088f2f0831055e1f885410c56)))) (q (q (ReplayFast.packedGroup 6 0xf942338859040205cc09b89df1d9610244d149458fb2223e50a80e911b2312c37284ed000625640f286090c7625f436c88630f6a07344759419033a2514792888ea35f25640f2819d128a197c4474a159416286c4ac88d904ea03a462586e51442263450a4c4b81d2014ca9280e900a60abc9858f069013192c42243a188720e822b8c1090a5d12664a5857110124fb462583a108fa1262883c19b13d53c3e4c0860314153c1e02990ef13ab3f9c08f8fcc932304248b0498d8d6e189c3258fa691531bb4af148839e1e46ba43dc6432b2d21d64418275115121b631a887489e718d42d7933083af151493740e9a20e26dc02980e9246e4b240eb80f723ae01545a580bb017213cc7d8831d2bd2282c2ed87d71ea913ce02a82fd059a24bc35d886c81d34b2400a91070016075c08680f700a61da44c8856501d214bc2ad914b09e646fc436c6d713bd13ce96481d701ee475c02a8053169602f416691312bd21ad443686d71eaa176c4ea4249937a26342a884f281d31594074805700aa3e847a240e980a6256494287690a3a27c40d3900d0a9613b496481d701ee3c1c2cd80d322e2063425d91d7088a01545a580bb01720c747d88249056e21ec36c93dd10b21fac07452c9932228824d7c50d136d23c64d888f1282a07344d75107a50a26444ac80bd0172014c3b481d723ae1464291810913e2069c8b89107139613242c29236a20f27c40d3917100a61da427691d700aa2d2c05e9107122a0b3489882fd0d6a1b4c7598863246e1ed4264832905f2225a48ad1bf0da621843fd8915110a13249c85107822e0adc44b82f9220d4af608488ab2055247e029891e93234b3c4c89284a56b1b0c373499181761834055829712b202e402a831d143624bc46c8275132149ce389867ea0c3155c83049fb8c5227ea915c05505c20a7cb2552279e1e46b290ec5572cd946fe35c86bb122946ee17982f514b146e62ea861684b3011c75d41c184b207028bdc0c3063d29765cc82fb14b91e96a7e87a50cdd45d632684590cd945862af84b8a16702c405050a18aa603ec2794929924e3d64ab74155925205540a891249253110c0a790b28f9f1e2c10e404d809a5b122c9c41100620f041a1885d0f7a0dd2238c07300f242821add2f31ec5031e61e808f84d235ea026c04d055e58ec01c9321015e4b8c36580c7016202a4026941718860fd41f5808f07d20efc0d980530f9e18142ff85e70bda253403482ad05a2164c0f5963d25c20d6c1a084710ee714ac2d14471842217b42ec857f07260f6411690d9253a497c3b992d125aa4b2433584708ee706349529293048224a232bc7730cad11c642e87bf27da1ce43f18eb908e243a232bc43d048219ac32b494d8d9a139c4a686a30d560452026c1b3009a58e261dc26904ea30ea70fc6b10d66387a8adc6b92a3d436603b807300f2430285ac5231fb3155c25c4f75a5c212da7a9c26f160527ae1a18928809b3d4c9e785d9011e0fa401c81b300a61f3c1f585f10c0a17fc30185e70bda01a410882a92c760fd49908c43015202b405880c70b261ab497081150b0e01342d1839322b6046c9134115a1b24eba026c5870b460e4c8ba804d2456046c8b0404d809a10f4335824113d6046c911921d022a42d24f5c5a3228e457c7ba89eb1fb145d6900913b823644ea846c4c1097e49ca7a9c2b1053e58ea787cf0f099212fc9594f0fa56a130495e492980a2111c9f748fb897a467a39ec2f51e1d1cee38285aa858b4c248fc408f80724c8405792e30c0a023a09fc35b027d03ce3539566811f58ec04782c5279e00e499080af25c61b2c05880ad0152310c1fa81b300a61c8c3e785ff0bce01a415782d901e6164c35692e10e7a1c1438485ab125205c439d473d841e08e239dc3932c6245ea2c9c70107b3051c11c40f38d964e6401180f32d950eae47d83d90b264232047d63b00724c8405792e30d96023c14f8f52811f00e499080af25c617b41d5963b00724c8405792e30d9617640638c4307ea0fa41df80530bfe01a4108829f270e0b447729675068254b409f842d09060d6c0a681750e46156c844808f11f60f642c9c4112375023e0478393237e4b2c39d873d27da1e041d1846f2372164c8ba5675ac7600e499080af25c61b2c05481b30bce58f21d5d63b00724c8405792e30d9602a41fa81b300a617d41d595b105a23b94b1e82b0ace7191498f52cb887210f421b92caac7300e4b1c4b3f97262c2c1378b3eace311542c35639ac7207b204ac095000d51862a69460a213598481d47cf87c644242f980250f9e02bc0f64825a9ae209475c40f1832203c2a9ad5351505598e2b38d9aab5356a4991563d80a600dcb1e565b9c62141c745563fa416046c8d1562b91ea05c2b0ed387062d583e47a8172ac1b12eca5684fb1b4942fe03b8073217d58262a8836f275656ea8d5c2f92ce511ae25e84bf235511360c9844d2d4a4e62217c42f08d610a2615c64508652fd65fa8deb0c7230aa5fac6370c6a2fd2b03c6351225579e23085f88ec3067c2838760abaf1ac4317836299830bfc660907ca6af551c9ab907ca917146cb5a4f0f88f604e4377948b1e1e163c08855d18c5e4502a3bc51128ed19ce2318672a7034e044214209801a0822ae1cae70a0a2b22037c0cf00dd3f567ea812521ed4c2e87781291f93) (q (ReplayFast.packedGroup 6 0x15c02983ec81b3182406c42b7800a0adc66980db055e02e405e88f0856f001406d89f1017a02e402982af07ca3cac2bf82b70126163c88142b7817202f42bf896d1e0e48a20eac715114d0366074871503ca002c00b84cb03a1001606d80050a5e036c002839301b2014c00a800b021a024a015d00d208e1644821400581b2036c4f883bf002a002c25d8349021a07541b282b106e20e84002802b00a6046c7fb402b80a6405a002c015001604340298425203610ec002802b110a03ec488402b80aa014c8038fe700ae404c07481e50016005c15b81dd201e0e94198832f0f8a1c2c805802b0ba63eec11b81d0884b164488143a186e2049c1b883a101b20d240748015001604341b282b106e202ac0f280bb03ea0474212916e8743015408e916c86e303641a48015001604341b282b101b627c402a805306e20e840fa91030ad21644904456981d2079405d80ab22361096b508d10874344bc88b859122590dc67e68fe10b223f721b2c05712c507564bd81d48693159406c80db13e222cc89f8a2083ab03a40f2805505b23e84341418f8226063c39840d981b610942b8852f097613b44f883bf00ae015402983a112f6288449789b725ce1aec2a5885910be215c43087eb0f961e443fd80d90c9258bc9818a0b03ba1a4c2f081d522da47c42cd900702260d2408e87c30dae5a8a0eac05500a60754090902683ab01548c385912305036697388570f22217c39687cb0efa216410087eb0a961aec440805700921f640ec81dd03aa282c36484eb0bfe180c23b8a011436125424b89df0c5e0dc41b2965101f249bc2b5866d01b215a49e547d98fd6015c34994fb14161b2427584770fb2125a349c05500a61a4434984970582046c08e90068fb301540fc811d024e45b21d0c0db27610c2631e8f0a857b0a740ec830905790d26a6b83a1069212522b8c0530ed2036c4f881a30a26141c4da442581b603a4029961105b244c436685710ed1036e06d842501d2180c70580bd0176199a212c0db0c121f6206dc0e901b60b6406d80e90e2e079421288750e16190c3fb487581d2036c00a800b0aae156c0869610884b02ec055829508491fdeaf4860e8b030abc4838ec281b7036c49744998a1a03ecb04444588f63c5a212c0e907571c5c19f40db81b615941d584ed0a3a148c51086bb25ce215c3fa89cd26b626da1d5c3ab084a26bc51044258b0203a21d5c4250347014ca9240db884a03a438b80db05860eac0d189ca87570b0c02989cd0a02549206dc4ed0a3a148c06d92e710b21fac1d589a701d243c444b94ef13790eae27692e710b21fac291851d01d21c5c08b83e521e2169c05e80ab0032002c2ac83ff130e027c1d540db8a3a272c08b8523136a03a438b80b90156005400590f10b4e22b408680db0ab203ec04f90ec884b02ec055805500a6494c28e8445084a272c08b917f1fda07d48c7829504620f94b39908923464674208899e888b03a438b81e5017602ac2ce833f268a1c2a212c4ed25ce21643f585230a3a0efc07480bb015601540298425022e45fc7f681f507ca463c87891a3233a0a541189673211210444c3442590c21d4c42c87eb134e109424c844523ad126608991a7030604ba222c58900a648dc2228498864b15943fb424989ea232a0d1c0e923b222b400a800b20c226d408680fb244103a60748c4b0dca28840748c4b0dca0c9491582fd09da000c4ac86d910c61ed40d1832b1302256446c8275064a180c50d41a391b225640748c4b0dca0c9491582fd09da1b6443187b520e2002c00b81a311d617fc0e841a392b2069c4f8819d189602ec0558053002a002c4478297112a148c0d18875021a43ca0d1c325189613b436c885f0e5a22942f18959111e22541f280bb11b202ac14b819b0346176400180bd00ae014c00c846707fe092407b8127023643cc7f88ff31fea3ff4133807913d509266258959111e22541f2846709da1b640d389f10a46147442c87eb136e252c12448a592b2312c4478895064a17fc07486e511b20b84365805700aa17e43248a1b1402228613a9650912b03a462586e51127073430b488f864a180c8d7432581d2312c372895903ca28544478613128a0c940ce81a713e2148c32f92f5112a22b445288a126da224a192c0e918961b945108a1500060c9435b8f0e864b03a462584ed0db2218c3da8a15128a18fc37282e1053e25640f28055064a099433e832b05fa0b5c366897d0cbe3aac2974325989613b44ac83251e8a424c4bec0e918961b94170829f00aa0bf416b86cd111e0abc27686d910b21fac50a81e5136225f429792f5130e18d45004987930e262c850889292fb03a462586e5111e184c50a921d12f926c60748c4b0dca0b8414f805505fa0b5c366869d1e8a223c30982af09da1b6442c87eb07ca4b244fb88a513864c5c8508541096e26c2964c88f282a28027a2c88f12b21be417c88a5282a22824becc4b017a02e44be4325942a251462580e90dca223c30981e5017a02e432f82af064a25f628c88f18afe25b4881432581d2312c372805503ca28544a2865f055e27c427686d910c61ed443087fb10b21fac31f821105c20a7c4ac80bd0176015c29786cd05ae0bf4849832b26fe1be4192859711e215947a28477092a199c4be91bf8e0e19fa4bec0e918961b944a2888f0c26) (ReplayFast.packedGroup 6 0x18824fbd65911522af24f8c6a70bea13aa4f7d1130965277e28a8d9a93b314046c649cd8a02144c72349cb81d605224e1c2d92c45267e377899e937b106441649b78c723d0a4dac103004d26c62a9854515ad26be3758e9293170c4c062436583420d924c0c2f9200523c624387d891d723c44758aa0929b143490d479d86de172a29ec08b1b750bbe1b081678a2e569a06cc2fb28a9022e63886bb0c2e1e7406c80db1b5a2aac4a6898b0116369c2a791190c5236d2045ccdb053a253455587150aae26bc276816705fa14046cd91671302569c07b85a11b4215942bc854922d6022c3ae936b0f3214f417784cb25ea2f8c6678db482cf13b44a68aab19b614040b38d9a935f36b435d87a1a14a20844aa8db482cf459c4c095a701ee0bac6d087a10a921d8c045c1630116059a4c5cd930a1a2aac6c986bb214a1faca778da091371c4c458479d98e20364b408cdb155634b44c095470f3a216c44d498182723682458c5590b5503664c5898101b21abc66d8dad18e236d435d85b10da6216445884770abe042425b836125f9260630b8981131631c435d80db19b636b46c994b71b4e152c3698859133e2f8cb05828b0e2a0ae46c3966501364eda4cfc2f328a9262e4c08617131631c466d8dad1b6a26bc17e9589133d26be4b6960b04ca068c5f1498b98e21aec66d8dad1b260a7428686af01b636d42d886d310b2214423d8da093030864638898b1301269e084888119f5262e66d8d2d1316369c28989a385e2069c94a498b99b6267c280898a933f0a74398811713173ecc6cd498198e2336c6d68d93130234b24c3c09b0ac205d24c0c2f101b636d431481a50a8a36824bec881096525ee38c930692db1c5c19e49598c92591a4a6ccdb05ea2aaa0bbc56102ed076e0ed894d1539226e36a86bb18e10d261a4889b1b5525362a985491b1508664a28c59128a086465f494599b60bfc6384943a35a4144090921490971ac4425492f9cd220c2496d2d92029203e0ff880e92531144230491f8a9e44621b2c4f906c9245e83b853e922b07fc693491189021f62480c3a5096523c62a485551afd23ae2a38a9a91b303d41c68026919312dc459c485090622b60e588a5838a009a24fc55d0d5a53e424f842891370d243138da8846b05e40208234881f103c44d840d0812434244dd28708224352207d0d72532103c9444897896e45842408532912b04248b08cfb008e281a072c2ff034e039496e40e981d232fc17b8bae911f0aa412c488182122202442c6a70d56579a440c6ab2a4521d606e80a290db405413492d890bb067497c400180023dd2416c001129903ce00080f2822b000408a48178002416a400c00113dd1fde00096c082af00040ab47e180021f823ecc0012a991f3e00096ca8f8b000440047c380023e6a3b3c00121011ce600096048d270004ae5468380025792336c001298109ee000827a8bc300047d245dd8002250a2cfc0012b6d163e00095b0885b0004216428580020a122b8c0011d9115ae0008b788ad300049b2453980024c32212c0012621031600080c4804f000401343a580024b821d0c83510590dce13a837185f2067419643658ace167a1a4c6290c5e36c2198d67d150a0bec5df42b98aa20dbc43686870d1222ec15c42c3a45a429215bc36108cd05de04d8ebd02ee0fbca4a41e58c6e18a45ee41db8a8a4a7a0ecc50d1e2d068e0d18954834b1aec88c41a38f9e20a2097c3f11251044e0ce91aa81d30bcc1788bbe81b71bb46d040d98a26369a05ed5bb1e625aba05dc63d263d01561bd879680a71324412400380020414adc400181d2000416f80031302000496780bb01d20004388890f0c0a015402993bd169502ee94280bb00024b3c49740bb822e00043028a0b11b2015446440b985ea3c5a055c5b30bb9027e11a817880af0d0c1b940498aae14c2019c50126f10066342868f1e21005e320820a8003000446c4015a52648e42ed92a4801718d445440058e0e0cfa000d2850092005c06d89f1000a205c43087fb0ea613e425d800100ae002c2978917022e068c8d2400b8a8227c405e80b90156006400a800b0aba157c04f83ff028a226c48b819f2722045c894812f210a45dc8b1859b095200cc7f54057902e21843fd88570fea13e42b3847f27224d7496388850abe2442024c0170976001400080db13e202f405c892d09f6045c4ec857f0ace470c29784ab2205005e51080050002036c4f889cd125e1aec84f885910c21fac10087fb002e15941618519136e277c28994ef116615844d194751402073430489012586286a00bc5130a824d4c9c888b30ac2157c4d189b713be11ec13b84090a71001607482d9226257ec51080e905b257a4b08800101b627c427c80f714164e3442c87eb087e26dc25584af00ad000606d89f1000a0adc0f292bd19a6015c27680bb01b2475c000892d110a24540ed400181b6001415b81e5257a247c05d91d7068627c4669910d087201540298b4b091a0efc02481dd03b221743df93ed0e721d9c00b840706e6000402d8fed201a044c0d240178156002c04f89f1017a02e4005801703a2084475c85852152164486d41e5856e014c1f2876881b357a406c860e817703a40f281d501b60adc0029669039a27c405e80bb017202ac02982950bfe1614332910d246e286c2c882c480af))) (q (ReplayFast.packedGroup 6 0x3c424f8c69b13e1039617880e481171b44045535785e24d5a15cc50505714d6e35c950ca6131a149845075851641d2400cd73100144366b9910c9e7f35cc79f535383224f229a2c70329d511c603a84709c3f1abc70f5331890652ea146c54b051904463778110a62f153cb0149c98d8a27220afc63502bd4c4617895f2a61b15549f9530b8a965b1a8e2c627238901961e48064a6131bc4a7146bd8aa251f2055c6bd015535868a2862925fa06749728d60a5fb2a3c0d38ade94ab295453ec2fb05e629f2970c2f5148129565db82f514a92f065e0850125c116662cc8a8ca5c32f1417d8a88a5b30bc437d86f91a0e34fc15c8f4d056e3382019c19f00652f3e17b82f1176d2f0617b82f90a022932543cbcf150e0bec5e04bcf85ee0be45244a93a5b22f3c17d8a92a5b30bdc17c8a54a5ab34cc1788ce09a7f33b41788d3e998f4b3c66382f515254b466b782f11a1d4b3e17c82f114f94b2631f8f689b7b0ddc98f4c7386da0da463981171b794a2636486a92512167a963caf5196e35dcaf98d18a4331aa434f86ab06be48642fc52c3a9263eaa94fd20b13254a661b68c7299bb0db41b48cdca52b31f42aa8a70a4df0cb4937832699df5ab495e46978d5e16c47da848f0d2d32166a096291529300e6a08c851c52300c1748ceea5130ec42fc52879c2a153c56149b193623882942c2af28de172a937c19d2a691f662b687d89aab35542a1854915cd494e00393430ade13aa56bc5430a9e2b5a915c6ab29760e32910ca6b0a92325a702d4431c09487e0d28c9ea14b0ec4852438d854226d41c6859ea43713b42d58392a42b571c1934e05a91a38526ebc1171c092b66a4981a4956b375c56c85471569375e2a485551bad482e1c48379136a0e94b335205a2b644628ecc4b123b212e28f8c3af0d924b4a8ecc483136928ae1798b0c944f289c51582fb15fd03ae2ad8ec301d605d28ebc523229d05de1b08176a35f46bc53d82fb176546be17982f514a544be8978a7b05f2330a331c66309d546ae56f82f91ab944be17882f5151d312e289955096c3157c8974b5198962d842a68b50a30f38ac6788d45132a301a8c1c5011b7945de14e9648a2e3040c8b6c4830a71200608488012055409e8a78d4e9d93148c95b89a694ff30bc14cc231053129b628c921e94af29b45788a57152a265453f4dd584e621ba6e2d0270aaa37526dfc5491b7d28c66e28a310a8e28d26e2c5550a922d4a560cac11b8a3b228b1d1631586154455a51638aa615546e351598a02323a649c501192544c68cd8125207542a628c8f3c9ffb58c4029d20f241642a4902920700a645c27f8c65f05c23e2a662c63f148d2ed666282f705e22ed263fcff118fd337e675855119bd3ae67fe8eb897ff31fc70e8bff132a34f2897c1092a7144b62868e20a03714347134ac19b8a2b02783cf0720362a3a894caef2006389a88bcca10a0a32027b1c2fb177903c607881911ec60ac2889c7290855443608492bd22070ac4876c38906f2167a86dc6c9075e146496950d79bda154471050d18676065427550a5890e139a850c6ab09cd3fd6654850519113d3e001859f05613106ae695a117a92e6e0ca84e28f8b02bc05680b1063e1f125cccb9b05ee0bc45cc4b9b98820bcc5cd4a6394c6153c2aa8c7496ab51845aa854f146132ae97388630f6a2164a4983271fea5aacb484ba599562e843148ba4995718b431b8caa9ad33d3ca178d68a13f18b4749509385624ee4b4c508580260272531ca630a9a29a2809c36f1a712e2ea958bff0c5a387259dc6eb15e9299659d8c730aaa299259dc5530aa2298a407c29d101d2c960d09418962f021c8094b0797162c5c5838b2505d22cea3e7c5b70d92120428b91592b4e139c1bf831707661f3a79fc55f021256f479f84b297af42145eb862b17b9421631686391b0542062a78aaa97b3036c6d38aab2ca62f8a0f2c1e517b218b46d44c798c8a31e283bc52b0b4d416ea59833ca04f2b5c2a38ab0a0370bec5e54dd58a923752809c0fb0885401e80382f105ee2ee2803cbd105e63322684d5d9063d32967418d63194a30841748d0897bf401c6d8862d17bd401e313863317b9289e17a82f3144d3ff617882f717653fde18b969524fd3fd66b78e93185a343c174c1ff05d13fc62a28c969fc312d400085570a65032e06e80ca9f7703b40864c2f807e010c0bc4a9b985e2a6a7d2c48915090e3e1bf838e9f370e942584c2f8c4e18cc617430d853e20041864f3f890a14e239dc7090e753a6e28c8f3f2736040c7954a9b9d3618b4618438f8b6e0e3c54d4f75a966001a7a2c9b5096d3d0e55e80069e6328fc17c8b40950b1b34ae9484f8322213a523d3f1047128be5518a85148e50645174f2b8a7216e42ee4f238ace3a02788c5b92b513c3e280850d1c053c1e17b82f914a53b262a88ab29d732f2c1798cc2998b2f341798cc4975b4d84ad24a018c6a57f2209c413044118863108a0105ea0bec5d64de5804a004c0e84dab881e37926c6c00f0141362e61982f31a2935fe24084ea9a4f58d40e84cd1853e3c8a667d63705a5312e2a5855116a92ebe356870309652de604484b6957b25a4a594a9d827259ea54dc3a50d25288617c96589437054c6f64a15a772122a216c0130859282ea8382b0940f140428a8cd0936b042c4da4a0185f2) (q (ReplayFast.packedGroup 6 0x218c3da885f0f96216437586af102253f40cd85b5129e594c6b345b5945e291454684652589066e0cd85ff0b6919f60cf8bc88b6b357cb298bcc833717fc548414f8012019435d86d310c61ed442c879b147a053c52b819d2622066a1a0c0632b690cae2db946283372544a0c8bb8829f00240328a3d10320d7c35d86d310c21d4c42c879b0dd62a549d88bd1285e358c6428b3d0da20b840cd8d2900c619f46a78117026204cc0a791771991066e2ab85232cd2409a069c19d15c500261af80650d761b4c43187b510be1cb43e5877d10b21e1c37586d105c2294c0698589001216d43138a3d05261efc13a94fd29d219bc92f864f0c9a066c19585ff06820bdc32990711f5a3d2c13c951912fe364c3a485512d3d0d06482834117c50cae30a8a0d077e0fac1f083e52062497492d805f13d5066e183819b06551efe51e80090d761b4c42c879b161a265459645b58012019451e8ca4874f09a4608400981a6294c1af80650d761b4c42f872d0f96216436882e1147a0a4c9d88d7b168253f45838b1d0c2a0024136895d1a5a0d062f0806300264e8c818400989761bac36882e10d5e23945e188e711d22efc2f0917500c6008c009834107624e8c9ed903f178e23c41d3847b0dae0a6c3df80fd01f221442da8008963b14742ff925f04da2f32583c6d1160e17fc298925f229e2cc2583cd4d179a045c136918e947b07341af40d394a60d7c03286bb0da6218c3da885f0e5a1f2c36882e1163a07341498b230c4e034c13a94fd0cde497c327853507c217fc1df83e5176a4974506925b06fb09e4883832c81a7294c58e806506be073459182930d761b4417080d32caa15045a88ec70bc20df451e8425160e2cde29a86150d920ec42734b078b7217fc1d48b0725160fbc76b4a3d8da20b8429793f314792c8e032900718052c76529835f00ca1aec369885f0f961bac36882e1039a0a4c9d88b23163a53f459b8bb52caa150476385e1084a35c436485ff07622ffe29a84e6976b0b845da85ff0a6a03a403196c520892cde36882e10a5e4fcc92f8b3184da2f1258ecb3716622c0458e82f326152c8e6a0900727352bfe29a90a094f7018c8224a5386be1b441708952947b3d4c92f4953a57a35cc1bf85e092a328f49888b2886bf55a4a3086bb0da6218c3da835f25a22e2413a9695064d0d7eab480651d2d0ba61358a1f02f10196032835f039a0ba44a8895305f21aec36988630f6a067442494192d1d254e17c86eb2622212457f862d034a1524a2949518d761b4c42c879b12a226545414951839a296a174c6bb0da621643f5806506be073454c82e912a218b437586210d7657bc6a24951978653bc5e342e98da20b84032835f05d207344a8863b031d254636882e115321aec36988591022217c3be86eb129e18b417d942f1a4a018c2fd81f903ba357a4a7cbc9177e067c031920d0e464032408c6eb0d5e28b459b92fd160119f68b38517143e41121afc0650da20174174c60900c9034e17882f715fd019635d95690da6218c3da806501a635bc1af8a7b05d2294a1afd311033a20445d940d380ca1b44ab486eb05c218fc0698713031e44bc1af85410ab2069431595e086bf18fc38583172d2a3e2a15ec2f91091034eab4806501a61aec36988630f6a4b9489796950651034e31f86bb0da21b4c42c87eb05c22a3c069818f1a7a53bc6ab418f8aae3da49e594431f25034e4a7895112a62ce454786bb0da21b4c43087fb0ea6215c3c888590cd20b8435792e51aba44fc2a7859b087644bc6619659053a0af4698818f01a603dc07d82b1245634f2069c13528ee034c43740658d761b44ab486d310b21e6c170946100ca09641af867d28de3e4a33eceb90dd63c9497a8625034a337c1748bff0aa22fb21afc6bb0da6218c3da8eb926da2ecc59195c11a09019636882e100ca4fbca37865e80cb55a41f386d105c207140e5947d06be15840328cea86bf55a4368946107ce51f40e581c505c219f415886ab0d3e529c9ef86a90d3e1aac3688f4f06be42849b283b10c250d7e368853507520f941af4ceb85621aa434f86ab1d8e3fdc7a7853507ca0f841af84eb1e3605ca33ec6bb0da21b4ca3e88590fd603dc03285410cfa252c67e89a31cb519f637590ff19d60bc40d24065855a03fc25d81cb038a18fc1708ec71fee0c5cb4a8f4f0a6a3e2c1a088f107ca0f841f5870b1ff649e493d903b24fa19f4919802d00ca52360fa9258a8fb1b44170852f1fed2206233866d11a51cc63f58e211296399a1f3c6d105c2157c084956d257a2204259961d05360f9cb4a903b2cc21cc212cc10904b24af2a37c72327b55186ab48d6ea8870f9c9ed542f8a9e3eaaa0bc3eb27b54fce36882e1229d4fbe7c9865ea7973da435193db096e264c50f53bd81f62bc200cc0fb0aa600648014ad99c0a2b6296cd2d91a194ec6316862717a14ebe2a4854715714d763139140994b346c1748c3c98071bac35d8ca518064c2c316935d17714e6e3758bd1194a18b4985537f8d3e42829bccdc503494db617482ff1e4e30729b2c69f21420ea42cf42b58d7616cc32588e3056a177a67ac2f905ee2902606cc0d132a33d29aec2ff1e4d4bf6316965281b31bac5e28a891a9603642a48d469ac335840b44ae3952a069c57152e5a5fa06749728d5c871b1aac1c64f118b6e) (ReplayFast.packedGroup 6 0x140428a8513011603640a7819b0d761b5443187b510b61bac27686af1e760e1c7b280ef090618240f28bc1056a18b488c82c5033a15243298e38858b226429c42b58dd630245268c110a924d720f2c00909da1b444d3419b8dd613b467996b517d633541c3966926e215040d282f905ee2942099c19b1595036604580090a26145428080650d761bac27680d90aae04ccb348d2c82671aec36886af178a34846a386091a9e1b5442d815b151215248d940d98dd62f24099862d0a82157c2cc91188117002428a80650d761bac27686d10d5e1b5442c882102b6079406c816706c2249c0458f07189e4fdc6e2875881b3002435d80d90daa216428080652a921e6c60641e58da20024276815b0d76036436a88590a26145428080650d5e0ad416281e517b10b163758c4f27ee0b14783945f243d0b1635d86d510b21bac7da836119a61504b5581a505f2294215ac6eb0012302c6258acb2d56066e2a48e3281b3002428985150a02019435d84ed0da21abc36a88591042066c0ad80d902ce0d844938d6e833734946a48c4f26ee34bc2cc9659151904be1b7812e80cb073400480650a1a066a032c1cd0012145404586bb00ca1b5442c8821058a1abc15a82f92cb20c140b38c4f06c2249c6f6430580121404aa48e4c856b1aec36a8859104200241628501056a1bac182830702ce313c1b093b5124e4de2183d53f15990c1635d86d510b2208416282b5060e1be40048501056a1aecabf8acc80cb0734004851501161aec15a80090a020b1403286d510b2208435783272cb20c140b38c4f06c2249c69843058012140435d8d4b0c520c12193c6d510b2208437c8305060f059c1b08927225d0c16abf8d4a80cb2a240328a8e858b002416282ef8a1a4702162c0090a26145428082b5039a369c35d86eb058a0bbc62793d3034a1504a2f946d19a50bbea9f8e3e858b1be4abf91aa857f18acabf42b5839a002428686d109da056c0cdd5491c41063e2868d4482b7157c084897c829f1aec36a88570f220bc414e82ff057e048c77741339a9259a4692406585de3ed2004c009196e01940a78009259e4b1a032c6bb0da6218c3da80090da20b840a7806502662f3c0ad82b5031e066a15ac6bb0da6218c3da82b5283241c40d382ff1a0d0ad65db89a3183d056e5e786bb0da6218c3da86d1164e056c17f818f1e4e2dfa099c065029e1aec36988630f6a00245e7813302b6066eae39071186a0c9a0adcb09171e2c9c137958482671b4417080090d761b4c42c88630f6a053c032813302ba2f3c31e83171722056c7928ad90dee32ac1348c3882b7503c7c5413382ba04cc0ad8b85184e41c417f8d0c82b7066c9168bf119c20bfc838413396ca300483882ff19d901960e68009029e0194099815a851b18bc749415b97221aec36988630f6a3a8c13a921482670194004814f0d761b4c36882e105e204cc0ad8d0d001234fc04d864505e21bec37c88591e9a0d8498f92d882b71b44170800900ca04cc0a782f11a1a002435d86d310b2056c91692d482b7002469f406580121b44170863f056a01940ad8e930c6a37dc04d83071d0a0a3423d8e6e82b7019416286d105c2002415a863f0cd2053c35d830501360c1c0ad8e84860f002471543058d761b4c42d86af06be0c146f388a91cc90c1635d86d310c61ed443087fb10b2066c9168ddf1332265c0d38f271186152c196859b060e0c1421d89c71ba90d7e3578dc7115238320cdcb65245a2d62032c6d1001235cc03283e7033618d46fb42c58da20b8400482b5029e1aec36988590df20bc40cd92d8856b197ca0783171f15066e35d86d310b2208436882e119de0f9a0c7c63b1e4a0174a0b8f9282bb254c12c415ba6161a3c146414f801235da032c109245655b2004c00900ca0ad40cd86d910c61ed40a78b1b02b609a41b88a7082b729041b98ba6829f066c36c88630f6a002403282b50da20b840ae814f02b609a483883712a69056e0048065056a066c67a8a412d2221220a7c63b0db2216467a86eb15fa18b40a7818f02b5057636c88630f6a2e940ae82c504d205841b88a6a858b549c5d042b580ca002436882e103361b6442f88630efa1ed458d82c505260ad41af8269283241c492f837d2a3208621bec3eb206204848c7435f91c22e9c2f08275131a004c5d185ff173a4e8c0319030856b2c6c162949b0dd6096415a82930db2218c3da885f0e5a216441086d111be2e9c5d08b9f04ea249c4fa9651131a497c30b83e11732193c1be925c858b1b441628d9517490b163688d950dd609645d582b585ee058463f8faa8337002463141618c5a549a0aed5271629056e58889811451053e589942f145101960e6800900c904ce8868fe280cb1b6442c882112aa32b2004c0090d761b4c43187b5029e019451e813304ea0dc452d82f724dd04ce35d86d310c61ed451f819d0ca62c32032c14f0c4e00241af80650d761b4c42c879b147a04cc3108a990032461a099c2930c4e1aec36988610ea6217c39688590f0e216c37586d105c21abc0cd82b50b6a185454c8133258a09b48d9866f0c920b1417d8161044904ce35d88e9177e1f3c0318bc5022e04c4099815b02ba59522dac6eb145a2c048d9854916690ad62ab86bb0da6217c3e58523070e59a47b291d70bfe469423b82b51a99066e31386bb0da6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf6a05cc117196502ae16f88df0fd21c5c05589990d8617f437380b91c9a21fc56940b98e464f6c31387170dd611e40c492f70742045c5329451189a02e453541898e2e0f6a030c5d91fda46248b491a3234e01840318459079206243f2919f0be645fa4ccc71705be237c4bfc8e10c2102ae16f88df0e2e02ac36185fd0dce1c8c9ed899925ee25fa4ccc391074253d4639903d00c62c4408b8b5e92ff25fc6738e0317f22d7c4cac26d034525fe4bf8117191125fe7f6806316d102ae308897f039a382408b80aa92ff197489c91a890ff154c07d887e87430e448ce8fed00c6070a055cc81188e2e7c05583a104291fa66dc87171c5e1fa4567855301f625fc43f8e4892ff237c16f871711c121fe1b693ab13e91fa657c8e2f12561fbc3f4877d0f220b7c19f82650f760bf446f951910fd237e46f938290ff2ca496e8b18903b362443f82d905be26544d389a3133225fc57d881d172d269e6c48d99155236446d28c6f033e24ac07d940292ff2b945c0897f125603ec03187f30eaa04c24d1d485158e385c0cf8e171c0e321c5b384652a0126667228ad1103a2dca4cacd89172636dc7438af71caa38b4031819f01f65014495487f932a21fc6dd899510fe14b46c4929d08ca3a2a4cbce8b033e2bea43fcd890a5a1c44373869f0d860ac432e887f14124a924cacea71b1214b438886e70d3e1b0c158887f1b7125fe08b8ca692fb1aac35286a9038207ac38e87472cc636824aed6b71ce125467c885f8929f45941e0903c924b030ca0448eb832a45ec75948cd80f60204215428d9aee0a3446643338bea0b4a146cea505be1814388890f051a13b4373869d27063fec4758e5309f60ccc7b283e90ed123ae47584f51ca50a3616f8711121e0a349c191a5196e045c729428d9d462bd416f86050e22243c29485270c160a343dd8e2b06be237c17e8e9d01f6253c74989251a31253e6488c5108f22412492c9052bae11e43c98efb16dd23ae64188eb1bae45fa482c5530dde0bd496648eb99062d940ee8e2291d323a46cb8d8f09de368a474c8e9225613c472048e9a11e3852473c3c523d523366bb88cd1d4a13b416f88e5ad8a1da2466cd7701be3a92465c1390285037e751871105be037c37386c30cba4a9450486110ea31754b62913281bf36d416f87110ea2037cb0886c70e46128425593db036e1c2c2e98d2704660cfa199cca31cfa2dfc4668e4081bf0ccc74282df0e22119419f833b01be3dec0ca802b260204848d1481588ca0cfc1328f8f1ead1d4619982df06be237c4658ac31c2a363c5b2819f08ca166c40a87512c7e51da465c71105be232c470c1cd07b5232e6da8333119639dc5c28ae9103b11940cf806301f6553c40e813491970d7c31794931196346417a8af491971acc3a687a906da1714348931886671c4416f888b06663e4c373869f0d860ac42e8887f1b69174616f87110dce1b0c34e85571eca1744385487f8086043401183b92526287c30890450baa21fa199c2df1116149446f8333196a38a45788e511b624ef42a98479022e125c3f987550262018c5c743db867e339419d43338666197416f888b0a4a237c388833f01be2e447298f551412018c7f68117196d0cce16f888b0a4a237c38883331906363c6eb8b6500c63fb406f833e866717f4292833322c63ab44658de71b522ba45c2845f00c60f6a465c2df0a4a0ccc8b1944b0bfa14941c8888b2b26232c6e7845f1b2d232ea7888ca8667156429282df11be1c4419f833b01be4f6c98e8b570665237e16f9611053e1b1cb4d8723083203bc9ed8cd105a61ab4469c5e70839230e2ab852909021b14a4b83df09cd226607d849d8b5e58221edc36701f60f6c8be849c838f59ac1c5855d0c8256f4219803f0002071c04e80b1080a4d52193c6fb064e36fc55648519592152470848498a02305240cc5011c99204640885550a8e293a408ca490a922fa23e7cec528491efe51b854916ed19be7cc87e10d2516d6492846711a606d492b87388b330d8498643e79912154c538438d84d2068a1becbf11802303c9a78bdc86bf4a1c2a5855315c10cc603f807b13ad05de4a5827701ee05da193c62b13ed0c1e72d854915bd0c16842842a858b112c1f642b583264fa206cd0b5038a482a045c38d056101961c5880080130194004850d1c56022c00485130a2a01947428db502ce0d842ab8c4f21b659a46fb8e9d26ce3a4a045c0090a02394c032c0650012143464480d90012144c28a850100ca13b404582c5060a0ad42ab966918e10ad6b5a86eb14d231ac5318c7505f218ac15a43058a2a14043758a6718ce0be464585490c12324c3139204858b316c62c8c5d03cb155cb34408b81b2002428985150a0201942768c6303ca022c638816706c21abc62790db296a1b547da885914d6288463b408b8dd6327c5348c6b011618a417c8541056b446435b91f1194107962808a6703ca152464541e585f2456431486eb24090366004850d01b20194644408b993e3234635862921b6334cab08ca080cb022c03280090a1a1aec36a88590f36461a0cdc3a907d9056eb35953b071645c4834414f89da3cfa06cc00909da1b440ad408b80ca1aec375800909da1b4428085150a26022c06c814f0336155c0f296b52cd22f5c4d3833111d644620f2c00901b2053c503800900ca) (ReplayFast.packedGroup 6 0x37941dc806101e2181c0558a410db6037c2be88eb0c3200443038de50c32540c20181d1007e5554186c30d0cf227aa186c747251a360a146c5db1b01004600881b709423aea06fc60714820702030c0610c2a0a3406f85d514a504c6098880c81bf0a34078830d14a6072405584a90216224405282ad020629342f8890b078e203406f490b8e3a3dd448548918f2e59ac1d245f18b6e17cc2f883c7101a3b3435683a52cd62242186c28d149a03c4055932f061a011c30b8a5783920dfc22c430d851a02ac0788a4d0952042c30b81c9055a040c1868a57078e20344fb4a578e3a25a4485430d83923e441288fb7052a0f1c054880d1d9a0c32520c047095a3aea146c53300c31b44055832100c20a32078c0f1039a1d56266861081e302ac0788755099a072c0e2808108b20d3c1d28f650a4a224a3aac0f1015607140e5808108b20d3c520828b0e521d52520c0ab038a072c0408459069e0e945208005096111662cf84588eab0a0c0e281cb01020e9438e87552c220ac410287452432100a3aac233038a072c04083a50eaa0734156961926360fbc29984ab1ee21c9420585f729c20f04475861881e3133407848ab915612da078c0f1075603c452081cd14a7185c526c711256929064f58532826352b409844a9915612d2078c2330516073405586170e221b0c37380f1095a12a415886a51ee103c6394828b039a10ac7f1840f1b0e0c84078828c93ef15f44fb4a3d947a408c1e89242947b0f4c1e69020946f1c4498281eb0e8a0ce2517c1c1145b103c6c34a299b12037a510c0431f75281e94c8c7693ef23ac95149eb85be1c4419f49d7a26614f24d3c7451f3e0cf2022c045072d268e49283b481575b14055468b8d162e424aec5d5078d253eace92748157253c16f80ab12b9253e99d80ab81560abc15684cd2126181c4a746c18d8240924b5c043036e1ab440b85b903a122464bc8961126e23bc448909512d51b0692283cf24911a6e2ea899886fb24941dd435f83ba360206fcccd169d02aeb62835f01be02acabd8ecd06421a6c30b81cd002e0a346f991632af6524c36c8fab10b21fac53e837c8d370d7c38b80df05be1a6a1d0ca5525850d7e05580df2af6549405589a30c2e07341af80df2af63b3430a85cd07421b0487a86150c2e17342ea81cf1f7617bc1e343a185b20e824d1c0df05be1c4434dd3850dce1a7434f869b11c24c6a360c0db154e365c5ee8bdf18da36cc17d86c12231037e05584ed01be14c24ccd543072d25fe219840092fb3e449d3833881575b1405549518046004c08640ab8156254415786d112bb46d42988092848b40b48128ff9048a41424a8c0ab0da2253e2988768921b0a7ca06490b8bde39a499a8460920b1ce41a781c9072d23e61308d088e7b1acc39e48eb9b42598c6d348b79b2636b46c394751b41228e7e08fc707823f0a43fc3cf078a46da43ed4b30671205616c88a2838f155c15785d3096e1a8c76740f181560184b6286150c2e03c42ab87170baa205438e85f3038e1a8c4b48fd1096d20560e387e58bee102c1e084c2838f155c38b94b0838321f44a7890d2085022e256837b011503c607881318a2213fc72240f182625b1429980f10c2e070415781c683834b5c485906a826314ccb62890b208903c67438af71726067c031901880c30b7c388806109da1b9c34f86c30562197450f80f11b7228248248125235103c61588a1f0c2207342ea83c70776030c0e040618e220b7c098806101e21b9c361865d254a1d465048db881e304c416f87510e464f6c3f282df0d8617f438895d90f760cfc43f80f11ef51f9609887bb05be1d44361872327b617f4388887f01e223ac492833f27863e4405988850eaa1ab44be8da68ea319746dc8a091b361eec3f482df23521eec4758925254e0eec2e8c4c9252d070605888b682630b7c2928f930ba1018638882df00c21b9c34e869f0d361d4498d40618262018416f86270e221bac7238d551d7e2052030c7bb05be23e4361872327b617f443f806101e35844b1a829f085a0b4c0e284a102065afc99a83b50bce07aa030c2df01e24f6c2fe86c30c4e1c444758925067e1db47bd80b30eaa254423081c100c2045c6568a7119521f9462b48f98f760b7c3f4871112fd04c63dd8e5705be04c439193db0d860b7c2fe887f120a5844b1a829f06220c4c21681c502065afc99a89b5041e161404088f90e8d241616f86c30e2223ac492876d278602cc3aa833f12a21c7423081c10e8e237e4ae8e8890ff1c4416f83db103b0a7c66741318262073430841318fd20b7c09847e985be0a7c363831125c60b4a098d34b124a0eec09847e588ca1ac498b47558d5216f42df8459936a0ac2098c459022e46248cf839f026111666298cb120ca2e9a098cd13186102aeabb881d015604c46db86271b222aa407d8d9908f2241466c4131903a02ac298813108b20b647188e590c4e11e43aa8117172e4dbc50f910101f62bea3aaca6f01f6241462a4459903a02ac2988617039207341068edb24a90e86b08969b0d9603b2098c81d015614c457b8e551c5a03ec49587f30eaa0e8416c8130874338b457b80fb22862e4c50f8a7a826332e45c9811700c604c2055c0ab1b361c5c16f80ab133217f436186e70e46364c23c93db07424bdc6c386bd1b590e8638b82df11be)) (q (ReplayFast.packedGroup 6 0xb7c12182458a6a52dc049424380220b7c30986c90552205416c82431de25514165880d0f85090e00882df055e0aa424084b70c261b24044824283ab230445c83c51fd6110c0ea81512221090e25a8baf008e0d4a106d1bd11e2009a055c0df019a047405581d4819b033408d845b1fb9075689083c5224502ae093812121f20f1487d409f879e239a045c023072d019634f928907623dfc6bf4011ad8a0044106806505be027c2b0808b0a5a0eac79080ab2c223c240b940ab802202ac1068065013e0b7c045852d1e420eac12981d5046252ba0eac011041a019404f82df011614b42b08f211dfa05d2045cd7301164af204fc01100ca0b7c04f81d50756156c53f8ec283ab00440828065013e0b7c79083ab0ab60a643fc409f80220194106852d0abe1c4416f810905621a9438592bd008e027c4f54065841a0044298824300ca0752121c011041a14c408485331d861c5c2af81d5039a073c83b80a0841b083416f8768841b083405591b8841b083416c8768841b1da4106801113224adc27e82af0afa23ac83691c3023a457a106c1d50156004495b8321132213f430a83c70be61b042f785eb0e3a176476681cd03920aa41578461041a030c05880c1052a0c7c1228243129d07ce16c96371219075630b80ab8156075416e8607015600440ea82dd05be011c300837d0a5a0e441cb83ab1e42542c012834f12d21fa40f9437d861a0b7c6b9810901160ac4aa286a507350b7600885310a660424761805d00820b741bdc1090abe05cc38a95111efa4dd40e842dd8212157c0b9805d1de2551447a960a83ab02ac00882dd03a90c362af856107210b7638a82df0dce181c34c869f2a160ac4084839083ab02ac38a801103aa017416e81090c8e12ca16ec01100ba02ac38a91b507223b3464c41d5815600442af856100ba0e42055c0110156075416e830d05be180495e8f8321e214b2186c71d002214c42998d730212418c72f88c91d8630bc85983b485bb075438a80ab00220b7416f8601257a14b41d58f210fd2452c0ca93c70cf61c2a16ec715002214c402e8d73021240ac464869d0d461a9c617870b00d20b720eac715015600441bd92bd256e3624766870b0cf60ce424581d50c024e141be41d589161c541bd80ab00224af495b8d891d9a1c2c33d8339099607541869387094d0c36245871506f602ac00892bd256e3624766870b0cf60ce426581d5020a0c34253cde51345122e38a837b0156004495e92b71b123b34385867b099607541e3848b0c024e147fd8a2889170f1c253853c86f71c54055801105b20b7c157805d22c246d4766870b099619ec6f2853d078e0ed4492833c848707d434540ab8022157c2ad852d015600440e3c60700b902ae05580110abe156c6c48715038e4e1c158869f0dce275a0e3c0ab0022156c2af870301fe04142668de503a2122c0db81c70bde0ee20e3c57d078e23ac91b40ab8022157c38182df0552184c05583c70bca17bc2f586ad1cd2382c50a40ab85be0b6429e4011ad8a071c38a8011102a0b7c05582af06f6090c27681310aae33ec25c86478d46120c023951107290dee0e485d5039e191a121c01105520abc0e38715102a0b7c16c80ab0cea011c3e78243038a0a2c26583a5047a20341bd88d8901b523c00393b727524fc2121c0ab00220b7c40a81c7055219d43e780470c261c549dc954500d226fc3f084070c7a544404283bd0ede05241a5824f1d9a0b8c12181850a66162440684c30e3a0f74058842e901b17dc34c8669073a10e42fc82570cf24f441f947cf8c261c0c2ae84a30f9e551233ac0ab00220abc16f81c70e2a0b6440684b709721a8c38587150cea06cc4d346758cea14cc35386a30d3a184c16e888508a2169a406c011055e02ac16f85570a66024a3e7c5e91c15071e00881c705be072430b41c78022071c16f91b88db741341e0904e8c8f0e947f041c780220abc40a82df0156185c0e781c7074a14cc25a4011ad8a00422c9c04701020d3c22c430d80d20c3216ec6752d1103c67c896410671004607882dd015600442ab87170b2611cc2568a4105621a944534593802202ac2ab958705ba004407880ab0aae22ac15681030b26085c29286470a7a155c31d93ca8c8f1c5c250852504fa155c32383392966229c4b586130bde070206fd1b110fe037a323c71712fa155c3238de5114e102c2fb802907821c92323c0bb08061c5c4be89690cf63da22c9c2dd0156004438b80f12c2209f42c984ad0be21754aa245f18c7a1f3a2c9c0ab053e0b7400885570e2e164c45385fb0d3212a41694593802203c405585931eca1a7440e45938156004429280f1094f58dc186c90d0c250b7607880ab05ba011c2c9821714ae03c4055801105ba011c1868ebb03a20ab425381b92635164e16e85d5015603c400882dd008e0c3438b93850c2d0c362ab84ad2c220ac410b86a50b3e022c767837f0c8d0b760558011061a3d9434e87170dce155c35182dd1d9d12a69d08b4506710c3605580110a4a03c438b855704fa0f6c30b85c30ba6185476785d9121a102c2fb82630b2617cc261427d8e520cfa06fc27d1fe5004600885330ed101861e3853c80230184300871501e202ac00886e70c0e1a6434f8de52a060ac41dc810b072a02944df932b08060f1c475830c8023018430080f10c0e) (q (ReplayFast.packedGroup 6 0xa8614f8f67020616ec30b417b820e185400880052c6a584408382a1053e05ea150c10d00360dea002c00500c2041c4f58711002206fc03282330ac63dc2032c71107b50016083861500ca041c03080110d92001415886ab05460a842344005800a041c008848b0b6e010c15681c9039a4cbc106448b820e185a032c1070c2a01840028f91020e122c15880110902185c0e681cf0baa4cbc25b870700ca0cea245c011020e0ab40bdc32b0c2d0016083861500c205ec15882a105461a7c3558005020e11a6008853509ce185c1d881cd039e085c013417b820e185400886c9000a041c30b85b714410196032859e800b041c0bd80610022120430b85d5000a12da0bdc2ad020e224c081810b0022041c10b89110c29041e03080110e2a041c36281bf0c0205ec14f969b09123b9a22dc9250f750c7e38a8569076e4342083c0610022041c145817b2c2258d414f86cd063e14d48498f111f750dee29a89bc863f1b3414f84811ece06dc43941b185620cec0ca85352c3d05ee08381b10ac605ea0d8c1070e2a01840d880c11ef60cea0d8c10700c20044240828f0516085c1438715018a06c4158869f21a20c3422d8010861b011c2b641b1820e01843b484ab02f719ec78541078e2a018419f40a5814a28f40fa9043079a40f2052c0a5020e0f441e9926a820f40dc1e69034814b253c81c4061802212ec16c82df102a0294030870102f6041c0d8830d065e001c11d83ef0e4a43c42fb94d30af615e4762844d08720b8ca4e824f10560ef2186c2e702fe25b41f988f911e506c602e889b0f8a41fc29e84d70af615e43f2856922d615aca03410782f6018405282df002208d429a8109020e23540d841078d46041c16f805d06f508d69bb94b71d9905ee03086990d46029440a82df05b20044a538007065e0b9c1f9817b1f660c3447c8234861b05ec3518699294e001c19783f32752017429e8391061a43c426b87e4861b0b9c38186ff0b4a15ac11ac8f302ff05fc171417b8d461a64a538007065e0fcc1738925046a23e4479817b0306231a11ac32f0d321c04351805d0eee184c7bf85eb09d5037e155841680c3018405285610612205416f801108d20184052856106120c7a030c01105be2054052806100ba11a2030c061014a037c18683911a22042411a40df85be004440a80a500c2037c30b833589fa43c206fc2df0022029406f8535296e5492030c0a500c20cd440a82df002211a615481cf0392122c30a433585be0172030c061063f0b7c30b4061814a0184186871509965512030c2df0c2e0b64052806105be004406f853512da563440a865f0f8a27149dc88f481bf1204468406185be185c38a833d05be185c38a8613014a01842f5867f1c161c2415793b92c1d018616f82d900c1029616f82d90022029419a832f01be1a8c34c8703000e529c122831f08d215bc1c585a70a6911a638187010e5210ca18fc00726860b9c11e8ef30e0614f43f2856f069e108430c85a71e5e17dc45c8468848b4d0c27340df814a0cd440a82df00220aa4157831f039e0724245861501be544400b824481bf029416f8011102a0aa418f81c9039e122c2e98d110b9a17540e682d90e520abc13284dd09da5a4c2f1916701562d3c55580df2ad636146c88b1717c1037e42c885f0f0e1df40fb85e901be179617d80872b89178e2e6969309da1754132853509021ab435a80ab169e178c0fb85e5154a077453045e997b607745ce45e5839a036c27685411b0e2f8c31c82fb28e236ea2f1c77f10c61b4c6dd44dd814a0b7c008881505520c7c0e481cf0916185426e85a309fb15ec2bc856889bb0abc008831f0baa3cf405285d30ac6344218fc0a505b20abc154833505be004430b867b1e160c7ca8892f504890c7e30b828b0cf2184c3648f912a8a0c7c1af85f90d4e022429a859d09d50c7e79e817d0d4e0c7c98144698b222b9a1bed2b9079e4ab21afc5e52d250d4e36481571f761794275431f8ac613742d1417d8d924d0427340e1808e2662052c2d901c2073c0e680a50dfe0cf41be93a90139029607080a505be004440a82a9039e072424586150e2a0abc00b85d508d2174c0e6833d0eee3dfc3b8809d08563d6c27140e1902a0b7c16c80110c26185c38a80e1047a093c1f986a30d920cf417393a902fa23cc2f582438ad613aa070c2df0c2e029497a87152a2214d431e861300220cf43bb85eb1efe138a066c0cd0db60f141e792b0819b4aac82583c9255102960088815055203340e781c9039a02941be848b05b2090c38b833d05be174c30a91270eed037e1af8c64819b0abc008824322ce0e44154881505be0b643098617019a07140e5863f0eee178c2f5820d0fca14f2066c2df05b214f49ff824301c20b7c30b8717067a4ee4276861300220aa41579167072223d418f85a709ae07541a98063019a037a1a9c1c3147228cc51d951b14690c7e18f84d50155038616f86170c2600441548243102a03840e281cb26260d4a070c2df04861c5c30b833d102a4ffc2d585a301c21c242b58776894f0724245c5b70419116e79e848116f10df637f905a86a7382c2f1820c863f1c2438185e90eed090e154881505be004412181cf0392173418f8535296e3b3410686150e2a158c453431f8486073c2ea81c9055e2054008800105bb022479e4243855e) (ReplayFast.packedGroup 6 0x3794034897682a300140a881c700c20544266815682a3000cb0880f700221b3400280612c460a7cb1a8189039a31140dc80811d7a185c388933909da18440a8896112ea259c9be897882a30a7c0a841b980060a7c008800500c206240e680652a5a18420c4c0050006584407f801100c2588c0ab8f2b265e27ac99786cd053e52dc29a85d50c2a06241e385f305a5062603d807f042623ba0abc0032c6a0a7c00886cd00c203ae03482d280070014030801100063c8407593c70af643c2075c0050022000c03083ab2b1a08cc77683ab066a3c8412992b7052a03748788ec301d6134c26c82ad12d5000e00280610022000c35282b1021204f40c48607039a055a0c4c01100c2001400186a50562042409e93c10dfe0624032897d0eaa1a8434c86a307624c0ca27872709d50626008800500061a9403082b1021204f49e086990d46055c6f28601002227ac3dd8925063d055e03080030dfe0f6a09ec5350469000e0308003099a073409e889d0c2d05461af81c0827b00140088617000601843628065004a008c00984870c221f841d88a370d8a27ac3dd8289048501960e281cb1e9d000e0028003038e01840328711067e001400180650e22246c03082170bc2004c011813d05320a8209ec00300ca085c00280610bc2004421286c50b7203c615686ac80cb085c002806100061784008842512a62cda001c00300c2019438a833e8007085c0328de5000a018407882b1000606e412c81051332004438a867b260e04f429e933909da22da09ec13d267252dc899413dad260702078c06500c2001410b82ad1bca167c01f835301821c54008888f0d560a1c34f813d04b23e4413286790cf64c1c3858541294e53b427685350c0228b40e0839d01e205446d581571bda1174ac9415783860a0c4d6827c82a34fdc0a885cb104e1f343ee83d507ae11740ab806316a5055e13b8dca82a3062414740f1a7ee0544182815701e2271c2e587c7104e0f5c3ee832b04ee068c60b43538e2a15a4b43833a80cb01840328616866744248cd415782ae2c82195c06316fd0c166748bfd03463852150d62b0f750966002806104b10a3e1b4836d17c90a0e2078a0684fb38741b38de6831333741b4836d0346371a0a8c42b081e3772078c36906da3702002c06100220014445827d01e201840c48151002109f60e684cd0c2d03c603081890d321a8c0028717002209f40789343067643449e34189800a1c5c030833f0312001438b806100220cec18982830d9a0a7cb1a96112d363eec00d82d3168a16dc4f882a10af21a0a0c4c0050e2e018419f80050e2e062419581cf00220184145821706764bd418284a71ef6018415881cf00220014145828f021a008c9a6887501820ffc1db8a2e860b0184182432b83120a2c002801100c20a3c8498305855a4cea0c4c00500c20044445889300c20624002428f8e2e0a0e28b8472800b01849ed800482a31bfc13e887d0dfe09f417382830baa098c7e581510e061c0420585f7086650d2141c6ff04fa1c0c34c87010d463794150963712d2100ca5c8a410865041e3818701000e45ac4bf40f1800e15cca598f91005100160308011020e1c4436281bf000a5844b1a829f08323eeca6d88d305a50016083800500c203c426680110e2206fc0d889eb00221b143038711037e424c35586010cc20a3c22d84dd063e4d0c18241b1808e1a6a078c061020e1c44470861100c2004408386c50e2206fc00285fd00ca03c415884170832072c466820d06a616f4996911313d503c6002810700c201940e580f082af3354682891d19d103c600886c50e221aac07880650bfa06fc0ab801f072e23320abc6ab0d8a1c442cf92890762116c3b6866305060ce2083c1b1065607340e2800500221b3414f96352c2201840838c45119a055c77386cd06660dea195c011036258d4b08800500c21b3414f832b054211a47dd432b8902040c0db896b2cd60742150c29f212506c603082a10e2a06c419f430da376165454041b185420cac00280610516085c0d88f5b09160ac4394830c891706c4150828b000a0cac083947900863d6c34d842a861b0c3421541b185420a2c10b87150656041c0308011076615a40d882a100c20a2c10b80110d92041c25542a18c2a001424582a10656018400883b10ac60ac415184ca854301fc03d821727b20a822b1c01100860ab4253861689170cac083800500c2158c24582b10e520a8c186842b06aa132e29c861689170014083832b0ac6122c7ad87290086132c2154563801a01ec04082170856073442044cb869a21041db81cd2951122e1958107000a018400886c90e52010c156848b039a3114839448b855a1b24245432b80c20cac38a84cb067d137638a90d10ad1132e03081070656004438a853506762e6c7bd44ab855a122e84982ad084a1ab4234c5351e210cae234832b0c2911a610b964d11250cae008810700c211a4158804308320caa234c0110d922bfa195c6c902ae2ffa150c17b042d041e00281070aba0c2430a41078aba0c2400881070c2d05ee32293b2820f2354156832a800b018400880052c2258d414f86cd020e1c440df8fbb05a6179c254410780220014366829f2c6a5844083817b1cd20a84234821b0a6a4c8c7dd44698022018408380052c2258d40bd82a10d9a0cce14f83331f75)))) (q (q (ReplayFast.packedGroup 6 0xafc2cac6370a2d0afeb0d8a5b29de306a0ecc00300ce1c5c15f86eb0c521264a9f86890d7629c43e281d9191112662ac8912888f00fc2ca42bf8006019c38b855918722bd4a44863705f64c24b1489131c55050e7678143027239ba13fc6290c6e232c60c42418f7e153ca3940d181a2150c2a48a5081a3305c2a78a4e80cf002415f80670df2266a033c067134e18bc31480030642126410882bf16ba31f444e86bb0c061b546f8885f03ba16bc3be87cb0bbe07dc0fc94d90482034422386550f1a09fa24cc2bf00ce126454389c489330afc49989a30932170c0ab8067134d24ce15f80671266271670989a692671be4a0a8932857f0afc00449bd9ae20be457749ad9ace0be457349a7a8ba145a4b8c6210a2d1aa617d8258857f019c15f8971134e1a1c2d886d51d461aa457a4971995225c474249a78c6a144c0ef46a98a261aa215fc2bf1347180c00142bf8c6a5054a5a82bf1d39266e63e86bb25fe16c46fb406780ce31f435d953f1bed24ce5f782fb1565126655c82fb17ed019e00484990d76000c31a80670daa16c442c88210b960dbc55a851714aa07140e58e2b14320a0a24cc0030c6a4a5428b87c5038a072c4998283093126661b795dc931344b47d548c78d5e1eb43d788c70eb125fe2aa851692f3008c7d240558906015246cd33111b125de17a9380911f0ab4447494d8aa6253248bc549122d25d61458cc4912b3cfc44a415f8aa2057a4b8c5b128d125ae13689b692cf3a1415c8e2a913b18d43178dfa8a2f4c2444e42c38aa20dbcad682c28147145c0514873822e21ca4b0ce4d2ac643c24a9c36f06d2364a4a7c47910e5248e1798c2c923b14044ef491b81864e52489c5230b552436240837f1509242e6c68f2891e3001c19793da91cf156c4cd45178e2e155c2d385ab0a2e14aa470c3e50b4123560ee8e2691a71bbc59648d184ee2b72466d68304320e7cb4b48c78d0a417a273c6cd09cd104e0ff84129183147495b47278e4e2eaa35ac0a30ee21ad245bd4a11f5512665388c890932143434382c291571434564489391263d8c541489d8ad24462449c2f305ea296a442ce27110a3882448c49719e1221680a8c0690ff140472b47778eee2cfa43ec3510b8121ce35c898890a3338c1f88d009083310c1fa823890570be49f34777987635e461d8776843f09b410f46758c6619d240ecd371aea0fc46ac45c1836e170240acd73021223241c483791149178e084855f0bc6203e9dc880d82f2562c05687e9a73205ca14cc03f05311f3e76480028f9b192c1f891c48bc7000c084855f1e7e14642f145638ac63eaa3e3d3bf1d21158e2b191188f8b297417992e08eef09b45e9476d8c6218bc69847558eaa2b6c2a38ab68eab15542a48dd88d53067c43087fb27f103ce35480f28e4f3f6ca0f94fc8d17248c345881e8db70efc00144f386de13ca360c1cb038a11621b2c30718be327c5358c9706ca323a35ac8750cfd1a6e316880e8d171e4477d468382724d5a33ac26d1f4d0c1e56b83068bc707240e78001074a0e1cb58404182f201040b943d78bc62a5c17a8cca87ab0f5c1ea41118a920442331d0eb0e3d169602685a500d5191e28c8481220612d22f4d2092481178e17c82f115011786879911b201604748b74327864e1adc56043278d5e51c43699163155e216442d83268b4b24e41674595813a037418f4571832a0c6a2b7c63714910f0e081810b004e0d441e144dd834e13722b4c68704b110964288553084914d629a85530a922fea162c2c50851158e35b86bb222d0f5673c86331839010602083d48a6b292c2a28a4e89bb067452844d389a618cc31b8d6a89a72f443178bca8997069c0ce8ae4895b1abc286847b12e10c7e3b89272851f0a3c18f8bd2895746fc214431f851e0c7a253c63d09230e04b0c448b86de41ecadd44698daa216488c94550c5e30f222ecf370eb1116e2a894408867026c1bb9672824b049409681231fdd0496807812522e510962a28adc883312b4205437b9cb2045c65e431386f60c4a1e5c8eb0795102e4a8804487af18dc3178c2087a3042c14143cba292485c09390528787042c7cd424387960f0c12143cba552412c1e592ac87870f441e1904c87ab05e405080ad27310df673985451c610dee17982f719950d7e06192da86272eec1788bd2850f0a1c1898e9486a71d3426893190f52124219acd0b1ace0bfc654432b9c5e44e4715415182a23a0218fc2f914b10c4e31786351bf106960d28cac860b23f40ff893e854344c493f428f85f60bdc54b4289833e06746b242878c6218bc6f54283874a4a7a13ec37d20a109663589358848741441e292b2846b407c953421388f6244a0e3d42d1ccd070e28691828373192c74641898e0e05d20abc1570c6618c43178bec82af055c61486391bd1055e31a863717e5054673585671c9d04f67458e730ace3962030c5010a263732008c69f0d564e92002d4b50da9000eb62801100c20014001813d1dda156c1d58f2106260c44a1080dd018a15e4878413d8022000c366800500c2588c14f8151027a27ac0ab907505a5055e0018011000a0184b118151027a58444f586ff0d9a0a7cb1a8157039a17f4a5484a9059e25a418983111dfa15c420041578e0618440ab8211038a08c413d826307624d1426184bb081620942fb4157a952) (ReplayFast.packedGroup 6 0x56fa0d6c55b00065b140d6424384660a4a099c00305c21b94b62800305c2003430082af0bfa090c18a809321de13fc2888d491c7e04cc7198e4315962db413a86b10dda18bc3bd9140862b5b1400183ca8487000c17086e108e6090a146c28d16062ccc1378b70851b0e9c5988d4e835b06b408f4243ad8a0abc4ea41ad878e24a42d040e58186520a006c003001a5b1418b800707de08ec4668724801b03949f080e50166000c05a8315001a4e8c03d807d05c20abc3728093024a43bc45c888711120bfc44640e580060b844f88a130e1a0abc121950b01ca4e242af880e81cb000c17086e51426000c17082432a1627c41c882a92d8a281c00189f1062e086450982e10486542c1c882a92d8a3fec36e81ad142a362407292ad20a248fc95981f524ca0a6433c90e125724afc208828c942b1c34a6649d580062752121c00305c21b9415782a92d8a000c1708a1313e2090c4ea95031de20b2c36e87c284870abc15496c500060b841218fd9140e0f2e10c83170795090e15782a92d8a000c17082431b12281c10c83172b35090e15796c50006090c08fc219062e047a121c2431f06168a08fd59b1faa04ac08f8fee879715f41e54a1393e218421ffc70f25ed022e007808a84e309c41ff49f18baa000c17086e500060b8430382a92d8a000c1708a0713e1090e18b8242940f0f1c36e81ac93e3197415781cf039228043a88003062e27c2500c3a50969090e12195352d2e5a14b41839f01f6142c8a949f1843255dc95f49d58126347c8778a9f033a27521d3c275074d277e8929017023a45e2072cb49161e2cbc58f80e5168d275e551819f033a349211ac65d0afa04f411a4305860a284a4e2d321009a3e3416745b9a70e010c2dc85dc935326a4134937a93532c141378b86934f1584184499f95522f8413489b6883b1b1c14f81c90839266e0d0954e92cf1b1c45d415582aa474c0aa90a322290a9e2c78027022a08f415345b98d4e1a842dc86cd0b1e3b9a4a9c6cd293d178e9d6943b0b0d0a9e15385e2885f14ac217494f8c664c9ca6f493b83660f6a254c7150c0612a2499c29f123f1b34169490b88f6057a465c6b1140111d600e88cb0d8e11d2473c6ef1779232e14f86c70006181420e43538d620d4a45dc29f05a64e8416840eb853e4e1c08280ea883b0b4420e82d290e7542c1c847c5a0521d2a22dc47b08b51efe4e0839509691a3622f89a886a70d4c346868f117617123decdfd06de38c2378c9532a111a5e09c8cd88bdb1574214442fa7d210ba02bc7bd00ad178e24480f4896701fc03d823888eb0a7cb2f82d083d71b2c14f969b01de503416881e90bda17cc2f381eb1dca24e414b43dbab5e2d1433f438581320e14b3943a1a7420b4a161d397028e0b3a13fc0bf0182199a0d7c157001101161cb8045035d06a62b080972215055e00186d1006605340ab871504fe156c3e788c122b643c490d86d310b220843f581a912aa0b0a0d4c0030b1219a41df8321080e18f497a8ec5188617dc17394d302fe06a4aa0847484ff055c38a800300661b4413f84ed0d2e35cc2af8109019212cc40585e30d46241a13fc00300660e842af81092a72456c369885910ae20843fa87be81931c5431e83810191055e01981572b1200cc368827f02ae170c75687cf0db2077c42c85b10fd60b0e71582c31bed055e13f81570396071400180330d2e44346b9855f02120e94000953906c2456c87186d510b220841ed92848d2f0bbc1d0c27f0db22164410895507410f6e31a8dfa82af09fc01981570ab630bc38b83db055e3b0c05082990de1152ea92876882af085c368827f0066152c2f185c302ae0e8449d8ff48a9700cc368827f0b86055c10b81df0b62178c1d0418980fa062213fc03304fe026c2b08f7d02ea03fc082807d055e01940128880891f026c322871725ee4d1498f427f8066158400186d104fe1c5c3e790ab21e2486c8ad85650da621642a5878d10421ccc4aa87c51ca632dc24788728a9709fc019800321e2159438b90ab0ac21b443e7921b180e3054a18894e84ff09fc42b88590066000c2a584ed0d2e22161c089908d2f1b44b0d8ff509f21aec14e899f29261e3434b8e048a9709fc42b87f510b22084001854b189e1efe4aa87be8f970f842fc47bf9ca632dc74294cb1cdd152e13f88590f1a152c3e287bf17551f164108955133e34623dfc6bb2a7a30e22a5c54b1c0a0584612478d9042255471546f1a7520cf232ac56102e65124102427f8db21b5435d827e8bbf0f9423344f98a261434674446991ce242c9cc43a192ce37da13fcca91fea143c27c8c71189e32520ecc63704b100ce019800882870b8436040679ae240545ea403380ce000c01986890d76456c5388c4f07ce32240a18ff50db221643f593688287456c38b90aa80671b5442c882112aa050c03381d90c8a000c13f855d0702313c21888c901ee3a1457a8cb70066394a13fcaf51c564534737414380ce076432285592a7e2bd40a18d1883b307641d0953f04fd0e8634386850d762eac6548a710f8a18dc2a7825884ff076413f8a5508d20afe6aa851684ff0afc0ec800300ce313c4e687152a22355468c8af504fe0e8215fc89303b20afc234930922322b54564891f1c3111a637886f708d10afe36a88590fd620840ec80030da2170c55f8603110a)) (q (ReplayFast.packedGroup 6 0xaa4062421b843618ec939421b8c12051405a80a50e260c5439f85a70b4627a426d801306b2121c38186ad1f760aa499d4199814a168c3048607028a02d429881990d9a1dec8d04199828a181c3048531014a13ac244848712c61c4c4f481990bf618ec00182b10a72597c4c781c907b60b5a0ccc1cf02190516052814482b32bcc56d83f1156d01262d380490b450336304805d016a029422380cd028b155c8a540cd8eaa524c00181cd051e30dc2d184ed019a0514707853d01f613420a2cc37051e05146a18d91180a2d9c134819d00c60dc475b8854828b30dc1478444819b1d545548adb156e50e456340c580123a842088122816b182431d87130bf61ba43e240a5839a292c052863b0e26178c2fd80b504fe19fa05ad6710cfd02965258145088e02d406285fb014a326c2bd85790c761c4c3038d950d6a294c066861d29c217542e68a511f4645746fe836b255d033630486e8814b18ec2fd8609063e1d2c2bc8447016a03142fd87130c7619fc3038d950d6a18242bd85cd0baa199c12f94e104960c8c528800922ba267c5cb80cd0e7e135c26f827d05520292062c5790af618ec14280c50bf60c7a062c6070af215ec1428d95088e18ec38980c5148e096c33f40b5839a1824001863b0e260a442fd80b50cfd05160a286490c761c4c33f860900063f920a2ca4f2b46293c22384f10af215ec1428a5314aa292c303860900ba21d44ae85fb1d42538433485890332086c67f802309be103c0a282ad02b22ada0ccc6490246176c9489207251e4b2c40e807901ae21d4869840d1bea267455b86510332095a278c7130bf618247c1895d149e294c52a86071d4236ec72c839f114e155c2ce8e3109e24a4a4aeca4f14a6295452586070e2617ec3048a571f0625742ce88a692bb25746dd4a578af618ec38985fb168a0b8414f86cd06360b5a4aec6e912b92956304844729c218ec3898007032a000c18d4a538c12111ca708a5305321ba45094a53839a000ca1d8009275a1734528c5dd0b0d293e38986490c7619fa223c6071b2a15640e6844690a3214468b40b5816a02dc333499f969a036c6c28be1155234ac04382691dc2267a526d48d2075292e3048002888f18f42ea85fb088e54ca265c4cb1af900461d786c909d6004435186a704190f4606c81c507a12926a7090f0948307740914a3d833a35420bbc47b02ed28ee73484e0947332ec659864b196d28de82481f524c128d6af690488ef309d431793150ef21eb40fb9617283528ce7fd8122945f0b6426647a58c9609d43d248d5a932307c3198e8287f31a4c1fc482d92720b5a3a2c6b70e891cde00d8021105910462078b5b03ba31ea1fbcb6911aa322202bc73707ed00c6a6b80310822015a516c4111e262bb2514c11714bd24be1f084db09aa24ba091ca29247247b4091917e94531c8c5a54a218d6218bc3ab492d84da24b250fc6050005171615b85c4942b1a9434c82db138a4f6a39ac3d30e69284e0038abd279e4f6a503c17f05cd27c691a93989177157c08488c8913f3ddc98743379182000a0dac2d9036a50049cb83368fcb0b6c36380030c0a22ea3e4c89f0005174695385d123511e9e8ae81af2d2912f6940927b097a49fa3a2c6bf197919b635786090bf622245eb941c8b3717541c8453d9c1e37641b38d9e835b06b49134255833e153c2cd41e38ad601ec3e44129a13e30b2083c013020e04a40f18697000d078e0098023004a4d0c33687e48253004c0838025025236e40f187a70e8a18741f9866b0bed078e37f81e311f257642d4823b000e51ec10c82550679078e1de86a10d32008c012861d0ea217642fc839d06aa1c940038969272e23d41f9876f27ca078a094c9d5002604a429e860118e2004c083802503de53741de469780060c5a083c26b00d602c49d481068253181c6cf805d15521a5c09449d580060022094c6ff1f9604a403585fb0ee126a631994de92870b6c0064929935235ac59c826d1795223648e81672af9222636a86b71b5d221e0e6943a91070bbcb2d477b80060b82094c6090c761ba433f411b82521c8c08d4129855e04a222bc705297904a63918c4324fe04a489e8a1f07c600ec93f90cf24fa49e422b927a8ecf0abcb5344e3a67a138a08dc7670236048c8a34767a1ee04a48d640d395c6067c0698d628083157caa99161090a010233bc67726c51aa69eb93da86d70dac8c590de8cc7411c29b90008bd716bc31b86a8838f071c72644c18c5e198a239c6b3284510561c38800844b1ac431c88210f0e1d643998415044911ae18b800686670c5c19943cb8a465aca165c2091de20b2c3b343a7807e241c0e843158bd6441214bd277211a466425e9192823f02fc08f4093812643bc14b92c102523f9a14bd0ef1f923f32099c133232646548438457232104ce0918132824b04944a141ad88d6220a099d1ff214e47ec22b91fc823f02b414b400d80060b843728003023e0c5c35286a10d460b8400686c3035a2ebc09941ad862e001c1f78a1f05c608ec3928ecd09825a0a099d6c504763b3410c850b2d09047e00182e1001a17f4157800305c204cc08f855f0dc21b9438595531322120c0238395084e05e208fc00305c2003436182a91f5e000c17086e50dc2003415482af02661b0cb628003035a362408f8003062e09f4b4a9685244a) (q (ReplayFast.packedGroup 6 0x89c9cb833c83371b1446194ec81971464073816719a642a43848707019612cc0cd81e105c21b04153c3a907da138c432419b99a61c2406584b321521c1c28c82af0d82593c0cd40cba1b61464065814f051626ca065c0e72152334c38381e105c20fd402181c5189e42a49b880cb0a320fb41fe83a9081e116400489a083c30abc48741b78a32039c627870319a6523c00389250d3212041858cff25a5039e24086cd053e07340738c4f0a3206dc1bc81e10d422ebc201800706161b349d087d483c30a7c0e680e7036e1b342408519061621f20dbc5190d9a12040b38cd30e06436c2e083a914764cf443283ec82031c549c440e7839a039c0db861281e7137c9ed40e78396078416e80e7055e254a073c29f01ce3d9c36682a705ba078416b810100364d4c079410182023df216ec0e7054e19142ae829f27662442153c1e109020a7c0738f990d9a07340db8395054e12dc08189ab05b90a9e240829f01ce3e640f086cd0e120a9c08182dd902e0abc05984b3000650a416742a781ce0a7c2408f99039a0e5416e41e1853e039c2f38f6681cf07340db84810e06039cb6293db054e078415784b6854f120438196c527b60a9c15782c722d612da153c0e7053e5b149ed86a10d9a17e415791670aea35fa0f0c6a10d9a02c43a593db03c20b1c92941e18bf2196c30b40e79de61c0c159848109760e741d883b326864d441538167096e3d2477e834b2d8a4f54171872527b6186412782c70882039c7a183bd12d208ac0f083f327a24f72153c4810e06516438081cd072a4ecc240870328b207341ca93430d421b040e282d514260abc04d82a680d74f6c7c6806a836f120428d8801036e0dfc1c383510bfa0c642734351836e200414f85cf1ecd06de1a8829f2a1e146c24089ef0d9a285416d8475036d0d46400851b053e1b342408703095e0d442e08605008e1efa400c51b292e1c1c9c243df87ca1b341ef96128fff01349ed467d834e19f23e2c5af03b11b2636490a489274d6c72c434787c60d1a0a7c2df029d0ce62ea8fae84bb491492490b9104a491a0e1c70305d23b320a7c7112c9e1da2052c25d20220ce2030c9cd00c213b44ec814f1e7e07344494061829e012405286eb00c2247443f8627223217fcac8414f903202940a789d9139a01840e1891d0a02274406c81091d7d070e3148516829f16c437580611092076442489d9035e0bdc0a789c31125053e2808d52814b1404729406180c2053c2a385011ba5018603087c5014a4e4c48e414f829e0184a6a86d510b220844aa85011c6d053e05287c5029e140471a40a59bfe151c0e1849300c2150427686d11e1e46d432083830bfe0292249d57900c2557c249854529aa3ed23fbce0d0a922b0a3e2c50115a6152471e40619aaa52b4a8b87c509da14047198547110a01823e2c6d10a8638ea3dbcd55292656ccacf862d1f560bec3d2cae715a6159c56e4773ac66067c5144755969e36e413694e684bf0bcc377825e81a7034c55d473d943e57aa39bc51b0a4e250a374c6ef05e2563a35ac2f910aa0dc226ec133240244ec8cb40d381a609b426e467d85e24f8a26ec4dd0cfa29122f1cba102ae2ea220bcd73117505f636282ab06a2105ca3595030bc605f4308469b85ee18dc3c3967f26291a3635888528ce715042d5466d8aae482c8ec46678c6a2662328c275091518ee31387a48c6318bc1b4868c830b061447945e38d3a12044a186e68b4b14942d28b5d0aaa28fc2dcc5251ae6042406c80408b4b2254518459daa1e1c1c0df457b85b6259a2bcc7f70b7106de24081b707850c9e3ff832680630f04018400f801e1cda29ec9c30f9d13ce2af88148913151c244448785ee121a278c2b3035d126e2a2849a89bf00e42d244db870e243226bc6b109e512b637684ac8033143400c44d18dd61a6a255c5450e79122e3188672891318aca7b44878c663ba2223c5510915111631e84aa8823011c48243db8a52000a1cfc5072b760dbc3db4107820e511a1c5c5d510010dae73f8ca6864f449c7ae431f8fd608040bb42a58dde342a147d08b1e3a1024425427d871615741d28f4484bf18cc3ad425b8702313c291849908ae1dcca4340c7818e2e5212bcffb1481092e372903083ab033c51641998c320c220a2d4e5299504362d8884a819b0e042ae810900d24ee4102960f119d02d615289b4814b4c7c62182c48093111c10d80cd0c12051402480a5039a524c55a9581116d029600181cd1525012612b86eb0436111c06685d500920e740a285fb016a182431d87130006073435a8621021a066433680a500fa4d7c0ea410d8dee0c9a052c713088e18242fd8145019a173410d800300120a7c31d81cd0d6a07240e78049073a02940cc824b22ae045408681491da5092e22380cd0c12000c0e686eb043617ec12b86210cda066435780492b221b64125885928e20e7cb2c862d17cd095e06685d50c122232125c0cd0dd617ec22391190c5637c210dc6071b2906660a286071b2a2b243038d95088e03340a285fb0c1206643ee886115de56ac9c6419983322ae41b38aaa833356ac46840cd8c0e0332062c0fb033a5882024c199043618242fd804900460edc00188868093066438980a50c12086c30380490bf63d6c05a8447168a25a44f485a30c76000c0e686b528760a442ea892f1e56) (ReplayFast.packedGroup 6 0x32c0b5895a819700847ed893080e3256c03880cb004205940b5c07500e601dc16c9611036a42ec9ce91da82cb055c50140cb94962872038c95b00e200840ab816480e321643c380cb12b6216441081650c5e20d476888f702da01c403a807900e658d416c829f2c2207147bc85c7141a16b436586ad01da479c86a816b06b505b60ba826a81db1b2c076813f004d059642c87871406073448180cb80e601dc31980cb04460bcc45e40cb80e601dc10f40a592aa3d647684021814a256c01080cb1205008646d802105f201d4039807704d205c40b682210dee05943b187b3283105c60ce802082db08a43d894188043008445a40cb8042029403a807900e6278445a895b05f2032c4dc847b02e1032e511816d13e61c3c01088b5014a256c17c89e104d601d403c80730aae032c4e7847f02e3067448b416d804222d42a780a512b63b54117875c813f1ac485740219446029404f802105b600840b8807500f201cc86a822d23cd00864a0802102e2256c18b846b00ea01e4039807705e2240c49882ff05d647a486e879f02da08a43e88487143a1c344538a031da2285a0b8c0212aaa05c478d807500ee256c4a081bb062e24c417f91dc837701d403b82db23b505c64f98077037605c48fa81a712b505c6010817100ea01e403b89f31882256c48189410dde0bb43cf87a30f361f443d68a170c5a188c19486810b161bf20b8c1bb02e207d410781ec83eb05ac0fa422d82d6533a107c07300ee0b6c85d41f5a99e07b64ad894105fe24c20ddc0212aa905c6010955500ea01dc8f0807500ee477c4f98591239100860dd8171004201e403990e9216243942c889f282e307b403981bb00ee008486294a51dba3b7c0b889f312b625044f081f505e2150c11681cd2a16280c5108a1c83db48d478682bf037601d4039909b12b6250417f893105b642620b8c9cf13e6159c4f04021837601d4039932b004202b4060819308e2261c0b89091210615f497685212bbe04847dc402183761dd4995807900e63bac23893991f3a41e401086ad0b0601cc03c80772182030c22a84511c02283476081ed216d06ee0dd834b0136083c38693892a2e01d403c807313c226944dc8ecb10061f04188841b06de09c2188c63504e30734501422f93c208b63cc936b00ea01e403b853f1282256c34a9598837706ec386820f93e6026c03a807900e626941078741143a27844dc8eff1db23b2a107c07500f201cc50e89e1139e3bfc76c874283eb0ff4362896309d609c40608782837705b40ba8906813f1c3c2ad809f02ea241c38781752cca156c43d81bb21b20ff485f870f00e601dca70948f217a430c2d083c10a5225cc4af41bb82ea08b4acb417580f201cc03b834b02ea3b7c15f8eea82eb0d2c9ba809b02ea4e5c1078007018610020bac34b00f201dc7828f6b105e11347b7409f8e1e01e403b809f06964e7c7b5844d13d1027e0529559013e565c2ad81750a3e250c2e98c2f1d7505d62ad94aa813f556404f8109020a565c03c807300ee175c1c88397083e109cb6490c0813f0424acb86250ab65564174809f02ea05ac11788db03760c4433d8292837706ec0318073114506ee03c807300ee0ff48608fc5037607d485b431180f201cc86390cb1f7a0f141fe90c8845f01cc03b80db128e23b45a7896512be0bdc134967708e505d62ad81750ab65564acb870f0b56147c4a1807500ee0c4411791da862301d403c91e6813f156caac82e901fe565c387807500f257fc31e94cd0a3e250c188809f0846479a04fc07500e611c484e8fb9212e1c7404f8754862349444f442dd87b6053a15fd25713e109ae11e834a814b288c38882df143e1f940528a0d1262290446d41df92ce184c90e962312ce3a8468a8e8d03be3a0200dc01b00461b049dc4241863624ec16741df95de144c17a86ef285e18a474e40cd8da2090413581af03be18dc10882dd10b220840664241835e090431b82110b86505457786cb0622188415f4311853e0b64667426b8c6e0844135945d1126145a16ec6d909da4ddc4e6426b8b86077c084855f0422203a066c55f0b8604240bc85cb012e0d84066889683bf545c31b81af05ba584407b826b05e613e436c81df10b21a443f5889085bb5734135d5170b2909060a6803305f618dc10885c30a2e153c14f824105b258dc0199415281a3a02120c2fb0c6e145c2a78549048220f436a424190b2218c3da824115161a6ca0c4227844e18d413582dd05f625fa16ec22715ce18d42a6897084d7089c52d86350aaa25c2113cc2d171239ec6b78aeb034209a4a0c95310bc90786286850116bd058e0b187fd2cb906de89a918f023a40c2046c3111315015e067840d00ae02320acc1090152000c0ac419b8bd2277a0acc0e70152157ca8782e102f209ac99d40cb98f202a49f589c88153032c1c4851901ce12040ac80a90166436c990866103360b843b44159838a2d840658379070e0d840db8c4f01ce12044da90ed253e191c0f08a6d0c0a518c2b282e10b5a180c0ac815715d644fc73d41599d5a524ca2e8e990b92212c41387db044e056417a8850844f3a2c75388231bf907860e280cb06f226d4a9c87070e12191c24090ed16c20e1c0db8c4f01ce170436282e1044e0a2c33f877103c225d2113c0cb06f20e1c0db848121da1704362860e83c3))))) (q (q (q (ReplayFast.packedGroup 6 0xabc0b641f5855e024a0decb43053e06f41dc85f305ad06f65a1829f03ea135416b81bd07664d440fc41bd9eb60edc00380c3037907d60b682db03ea02dc1d9861312f214e20fac1f5076d07e614f96930bea592a0fac29f0be6592a0f6c20d0b6e07420eac1c502e602720ddc84f140e23ca0b6d6c5053e4f6c0dd816d03da075430941ed96860a7c3868601270a0ee426a8ee683774f6c0dd861103ab0ee41db80b70af106ee14f816d8be650320b2c6c70bde18520b1ce311d162bec2558d1c829b35bc8098d4482830d7c759410f8a4a053a00bc0171ce605346d08605002e39cc2bd810f002e39cc0a686051b41043e5bd8c9d1cd6058c6ad80171ce605346d08d0305fe0bc483e87950f5e506c3068e70802f005c0a68da102821adc735810f183603342ff8e66821f050435d8c9d29e61a2400b8e63029a36840e680a91cce3844a8b810f0a0a356c36c9611123221620a0c165028105ae0e583a482cb05346d0816d039a306c5bd814d1b4209b42ff8e6b131a39ba00bcb7b29aa05ac73880171ab609d436a88590f0e05940e68c1b1cde087468141418daa216441081411ccd005e00b81631939005e0ea8e67039e05346d089e303920a0c7088b7b02d639c40e68c1b04da5354b0886d505b203dc42f877d03fa3bcc00b857928ae1cbc71e416b809205960ea8e66829b2dec0b28e7303ea1b6442f877d077e000c6ad814d0682306a0a6c16b02ca0efc0018d5b03da327414f8b7b1ce607d436c885f0efa018c0a68add057a0bf40fc81d32c96184a0a6c1651ce607b464e816b1cce053470880e729e6105c1b081ba83db05ac733816509e239ca0b5cb7b02ca39cc0fa86d910be1df41df8063000607346ad95b5183505961df800302d607b40e68c1b0c0205920f6c1f5077e399c358820f1ce218bc36d8d5b021e384410f89430e6e1d040f68add1aaa58c473182f91e8e474210fcb7b00c6399c36d8d5b021e38440fa83bf2d8a4114292851b1cc615f4015420f8c0205ae5bd806302d6399c5bd8e6b03ea0efc2bd8c9d03ba000c6ad8a332d8a043c0068e110d8a1b942408ecd246240920b5c3bf0006181c0e6816a83f7092c81c41f596f613b41df8d3b0a2a144427f8e111ce6398c71e814f02ce356c0f68e67009217f47388e6b04ea340c1788cc109b632720f6c88b02ce459c38785c305b61b14969817d268611aa087c10f029b0534739410f96f6043c24685c303f636841b681f503da2b746d080630dca5b149ed8873207907ee306810e83eb043c5bd836d03da07d43f787a90b9216bc3008e6a83eb13b41b6962483db1c3430093851cd632742d781dd0b9220a43bf806303f105360ea8e630a0a053436c41d5a9aa1b540a6c859104205064aa8e6e821f008424689dd1ce218bc0a08e7316f609d40a686fb2a2e544c2a894d50daa3ac47d3885910c610f441087b504f24f8ca0d824d0e921e043c4846f06da27d40878658829b39c45bd8275028239cc31781d51bb6053456e82f9118e0dc20eac1411ce60ae41b7883d03773ed4737414d829a39c45bd8275028239cc317850d0db24554a74885910be218c1b0836d0f0e1cb43da84671142306c21e950503aa24820a0d4931ce22dec13a862f028206ec56e41419ce22dec73785b104ea0504317848d03da545c3878d030346306c97b85c51de653fa0f6ce6f26520bc468141bb85f2400c3d6837082eb03ec22341419bb650fc738862f028236845bd82752b92211c69d89c682d7059460d41419ce22dec13a8ddb06de279c302814080f318cc0d0965300f105966ad8211052639c40b28e630c662dec13481a723f205ac6aa8f351e6e502a0b5c2f716f609a40b28e6329861eb4410863302d63844a8b86b302e3524c3ac416b82121cdc2af84b91e7e0d842e58e6682cb2dec134816516f609a416d8c9d02d639ac31d8e6e82d71c3c3028da10dca17f473386311162376a0b2c70f16f6222c0b28e6b0d8618143738da100c65b1412541658bb2259c71e8c9d022e463a0b1cb7b056605947398a1f02c60774735416580062dec15981571cce073460d816502d605b63048e7082d709b4a138fda82cb0acc0ab8e6700062dec0ee85ff1cd5058e16f8a1f1465044e73a8b7d03ba327a06cc1a71c3102962a486ed015228940448139014a159474c813d0d62155c291962701b23a9c07b862f02263ce46be40a582720bd42a486ed0152289404480a50afa14ac29180d9107203dc1278eaf2592058c4218e4b1caa1d9404f40a582723cb4054808923aa067c0528e8b0e2e4182052c19d02720bd42a486ed1ada28f4144965d25924dac5108d788113073420a80892cd623f445789db13420c1449e40898112040c8b680a481130e1c0e781c90002022450040a582060e1c4c980a50a320a9c29c40a58c1217fc1c38993055e08d203cc7ad0ca501de3598bb080eb0bcc4a7407380060a7c16c86cd09520b4a027c2f70f89012e027804b03f500860108a1680e30d8420b4021814a285c010807500e220dc41d885b0fe21b5436c8a030d121adc0308a0d00e6269497889e080e713b401085ff2d6a260c28489b880e30084038807900e601dc0b586271406188c34386d510b21e1c243816482d728740b58a0d0bf6280a0b5c07900ee16cc3118a030c5a05960e689028197189ca63407180e2) (ReplayFast.packedGroup 6 0x2ac8b380e70d121abc0268109189e2bbc68a8d8b002e519c54e8e9c8157003c24086d909da0c2c0264073801e039c03980ab020a03ca055c5130db101ce36c86d50d6e0452007c147009a1b6428685ff00e638bc1d780e901c21b543438e21018e515c2128645070a026c219931f06c23fa441088471c4226ec0558d4500e638bc36c84ed0da2003c5b487e1004e22840f38958818f02ac0398e2f1c42351436c811905e2031a08cc62f0daa1a142b440e181561b5434386d901c2051c00b85451a8a301cabe85ff225a29e45b440e1828e038408c80ab0db2038417b818e828f1b5435b901b0db1046636a86850d0e1b6402685ff03b244b2070d5830db102ae07486d92afa1c5c85586d92afa1b5435b901b0bfe44b403984ed28ae227428b80c705ea4adc4554073815601cc08c40ab8156038436c41198daa1adc35c81191c9e180c00d4119809a180c05580490e261b5435b86850d0e1b646b88e8d1d3a345431482f1009a005c80d816709320d84a338547109502ae36c89cd0daa1adc36c80ab022b144c74040ab815604162ff804c815703a407386d90daa1adc079850f0156180c61980cd1d1903ce73d80ed819a3092074c2ef0db103864ec921d1239031e2868cf081171904aea402180421c6a03fc0210e9101b6010886e80d70084624405d804250ca014c0211009007e010878e803b031ca328bd504ea2c3200dc06d003a073400d8dad009a018403f8d9a803b006c0268d9b003e000c03692eb10c61ed403086b905b62d3c074801d0a6600a46d696c50ba65554766806b00ba275c5f1941923e6245465f406b81b62f7c38c8ee32231007600d804d1b3601b435c801f05b60a7c001801d0d96022c6dc861705261d545ef8fa70b6e1924b6281cf00d617e41f98461266e246c467408b803601246d68be3009a01b4030801b02c236d2036c01f05b60382026c01b1b6a006c0268dad003e0b6c5a7800312aa1ea442f8dbb01161b64073957c809b01342db85fb0036000cb6281cd05261d541f989850bb9013600f82db0c260734001801b003e0b6c00e86150c2601744eb8b4f01b60a7cb6285cd1b760b9c7b385dd0d5e545c4a488ef2cf2502c4b7401f803e010c9c3401f80da006c0e9801f169e000c0268613039a36ec444885f0efa07dc0b68be280d7074c0798b4e809b1b2c14f806d009a4f6c00d81b3130a179c35683a500d6366c0e9801f169e000c07680f380d217ec3aa81f71b761dfc35c910e81db01ac00f801b039a36b46cd8dbb2afa01fe35c87a080d7006c4c2806d053e01ac0d980030d9a03cc9c380ff020a007c08a8f2b0bce184a035c6cd00da007c9c3806b039a039c30981cb009a179c9ed8fba80d74e1c036801b053e01fc076804303664e8403581ec81db0a7c7a0407f969e000c03e807f2cbe24dc4a488ef052209a40a3406d853e247c14f801f00da503400e406d80da007c14f940d25de1852036c01b1b36007c001960d0a66275c906401f853e1b1c1698119009a4f6c03681c5053e0ac402181cd0d8e006c001801f0e0a1c1c99f870d0dbe0cc41e186110bce045407682c313ee15f4475874711d1007e08c804d27b6071414f82b10d8e000c0bd80b3017e4b8c30085e70d5a05ac979801f046e471c0f5401f8036046402693db02f60a7c15880bf25c61b1c0018601023e36e40e68dad169e0f64385854102de5a0400f417b8d8e0a7c0018ef705a10466363800302320a4c386860100060a4c33d93ad053e090208cc01b169e000c0bd811902db09a469641198232000c0b689390e961b1c14f903105a601a4021911c82f7006c5f1416d82321b1c14f8a0b059d051e8f1924d05ca496208cc5fd0839038e0018d2c81c3006c6dd40cf8c5e1ac413a86b4815700a46d6408b97c636d42d88a791a5900a60668be2803f1de4696401b803e0abc014801b2d8a02aa00fc01b00525b140e0401d8c26012430a401b80360b6c00e86cb0989007600d82db098a011c00d82af05b60b54014829f00060acc2ec85d5003a022c1cb839101c23114208801f0c8a1bfc26182e30502001c50986170ae624e407182310cfe15ac08c8618803b175400d8047055e00a416a91cb053e00740c28211038a05ac0bd873908420d3c77880f5080e4cb40dd964b03d205b414093510476098c2fb8147086a113c78a8207019e48ea0ddc64500064e5ca158238830b011c15782db053e000c03481d12a8a0b5c2df855d0c2e17e433c867729664dd449c81d482f7006c2ea801d008e0abc16a829f000607140bd8ef10f861c0c0038a1311ea24e40b993f082f70a7c0b58029000623640bd82c7030a1a8442785f8830b0b6c07389c10a664cfc63c417ba6620a7cb25800703d205b62f383f8803b011c00e820903a215740bd401b853e000c0b686cb281a0b44b2f81e70d960b549ed829f14ee0ce41c7801a82db0a7c0b682d10d8e13120b6c4c5053e1b1c1d0416583ea1da2014c02900460d64009829f003e00941aa816d000e04541ab866f077602c43a58e690d8e059430980490a6604c42a5416d80520d641ab80130046007c012829f00064e8c0b6806b022a19bc48d83ba82db0a7c16482031cd100a6b6281f9000606f448d816d058e0a7c014892f076900a61ce80030e4a0b8c01483f303761cfc0c2824e83f307e4b62809283f3)) (q (ReplayFast.packedGroup 6 0x2ae30484a71886313c02a857d007a02040d780970aba01ec04581988103015404b8017007a0e042ae8c4f1cc2022409e8e8b1cb213ec72c80ab0c4a191418680810d623a62055d4d1028a5aec0cf8a6e80ab0154382849880ab15741c0843113261a8c2918055012e00f4105814302a9025e01e8ec9082a15741c08109096e11dc25c84ed007a313c00b857d0116025c0648179013602ac7458543092639647538e9906f630fc68e84cf0d621f9c12f40ab835e5a2c42c82011cf6531440d4097862e025a045c08b0279025e17087a72501022e0d781c681031bb43ac88131d164e4457d407b831e0d9201ec03d0c8a12446218381189e157403d82c50a46149c04181cd0afa183c2ae864508622324276814b07de119c04086190612022c26582af241d022e2ae857d0c320c2400b800f2b22216443082010ff6022ca9e8e5d228a52042cb8e408117005c97283070b2e520471f4081802e15743228431119203dc09e8151038e1e94007854910b220843af8f790df203bc6b0407b807a19142488099188615741c08431119201ec45984b080f7040c14f84a1230219ba034d02f23ee04848c6403d8aba083401e84a72a96101430480b101824ee401f809d02121fa201ec20d0aba00f40459437080a02c401f8415013900f61068209040e04fc0f68381189e00f40409343080a0fb4a54860f0d9607cc2768e8f00d2042c01f85e110161ddc494828d01a61edc06686b90c4203440634069a77201a43f087ca807b083409f83810aba10a405587010e0a01ec0fc820f016a1a9c365855d012e0e9c0f386a70d961f2c7d0803d2d65025e1c08991012e01a43e540b5870201ec05a8204841f081c307420da66201542768209040e07b46278de5055e04240c2857d0f6e48da104c3810aba310c045842b0e42379420242078c0a15ea09fc13f0c1a181432e4203853e0b64a06413f840604fc253860302121dc4a43413f84060e042ae82070922022c21587010c1e113c09f8404840f16a4084948684070e042ae84b9096e1a7435186a70d56127ca7c863d015657642d4803f0caa027201ec03d013a0b6441641f98d56163c01e820483db4e4c0aa41eb9bc62d745928bf683d31bc403c41db985a41c45c441d98236480a0eac51100f106561d5896d05b24ea4878819508d1003600d800c8383038c00d41bd856e172a0ddc45f00f105f61b6807882cf006c006873702ce05f48b341b593fa0ac2068c0d1102214d40aac25b079501b621d806c80bf0994077805f22a22bd4752800f1df20dc202fc6291a1e189c3158629036a03bc00d83bf1ade2baca9489ff17122d8c45c8155050a017c1808303086a01b20daca190c522812077c1cd01de447c4fc40ef838a58d407780270c4a06ec0da82d92c220a7c216884127b506ee0e682d9099a06ea077c1cd0fca0b64b0896350c4a008c07781b510824f6c26681bd0d26183a0ded3610bce57c20ddc7e50c1d06ce2b78ab082a7054c6f689551bed063e1598008830b022400d417d92861b840be417b8c0a006a0b8c3cd00f105be229895682c30dbc1a94115a2ba0c5c7f840e38136177c2f840db80f2006cb62806322ba0c5c81d407982f62aac0018d2d02de04540b886011b72038c6d680790e1e05845a796c527b61c2c2a080db019d05be001801b0432000c00d81151286058403c86c50a3e06147b6800302f65a0408a816f01b6076c6c986b3031e32fc66b8a7501c618040ce8349107d063e001817b2d0206ec0c781b301f62aaa0ddc115000605ec5a7816f01b636746918aa101c618040ce8dad013e36e20d9c17b000634b45218aaa831f05ec00d800318b22984634819d01f625da0c2c6a3048a11aa0bdc01b000601e40b081152b2e086418b96c50475038e2fe811480f3006c0018d2d02e20454300807901c636b43588b4f18e236e413a862f2c86336a03cc07906421504a8b894502f5038e03c811501b6181c1c581cd1b72545c6c98be30d6625147d440799b4e0c840b8811501b62aac0d080e31b5a181c0e6873d1b722f8c3aa8f3500f1038e0d080e30a9e2d3c06d809f030a36e204fd3e30f6a027a0c2c601022905ee08a874102120ba44a1833282e336bc0b7c0031a5a05ec0c7801b18e206146da81710bb2058408a80db169e077431d8a331b72250cb6286070e1a05640b78dad260e364c26b8d86831f000c69682f119b50616555818501c70be407141859b6a16cc0b880db030a36b43148258830b07340bdc11502f6181c6dc80e317c609bc17b832102e2176406d865d0ea22d3c4a782931f0905ee0b88dad01c6036c0278be282e3176400d8b4f18e2077400d80030a82058408a8a3312865b140b7870b1ea21b8ca8b8da726ee42020b7c327043208ea0b0cb4f02c204543808709073636e4001816f04ea34b20b7c1610c86000c00d82191b5a1ac4322862501c6361c66d930f02db151c00b4161800634b45f18db5169e05846d6838d19b5058638481150e021e146dc800305261d5400d8219062e17f432e8a0924d1051e2d8828e8233000c00d8008822b006c4ea8dba820b0d8413b801681e723542828ea881d31bb42a4875881c329ac2f192212365031e36988610ff651c42cb82a481570e042154005801e0012039c5ff0035013600788590d5e05c2007c6d900c21b5435b800f00e6) (q (ReplayFast.packedGroup 6 0x310c2e180c1019a451417380ef0e5200042228603175a14bc0b783ec81df00049a1932d07da455c29740c182320004a8b9493001e21642e180cd198e0134346952880bf524c014811900021b440d7800f10b2035c08d81c50c8a170c0e58027024a4c7ca8b8c2b0e0e0334663804d0d1a03bc1578ea30c8a10ac123925701824e2c48d88412792017a077c119000200a432281af01ae046c092931f019a4514108907308564cb402940cd802e545c014800f10b2584416c84cd01de033402695c305ea13e2092c0290396046400788590fd620841b080670b92172c03086910dee1254715411b8396026c2b081c504f5035e00788591042255450c40d580c221643f58017129638aa066c0f70fd6252c05dcced1586575c714406787be2292014c0bb187202ec033802902ae003c42c88210c6e04647bc86031d3902ee01481570123003c4fd885880cf00a40ab85c30da207cc307403385b258dc166402980ce02440d7800f10be1cb40148845017500a60d7800f10c61ed442f872d0efa019c0668589006604942038119077e0244620801d2bea0cb4126818101764b7c21e80d708de1f7c014804b11ad02ee0d780670c6e03342c48033024a04640008c411c5e034c00b4091802e02440d780331882170c070811a8123019c066858900660492036c6bb1755019e0198c410b861abc08c88e700ce16240d7800f10b2232c5fb80012a2e3a3c3ac406797aa2ef408c83bf0066310461e801d184a23fc586862f024a101c0d78001001e217c43195830e5a1ed413c872b1f9e22849f18301087a5a7c03f40338176019c2c480cd177a02ec0338589019a296c05d80670b12170c11381190066003c43187b510c21fec066866918822f542a783bf0b121b440d088ff03d62c3419683290002099c1398303180e586c4cd806d012102ee05d8145035e310406a801701a6301a05dc145292606bc00788630f6a217c3be813f104231040668119053e0efc05d813b02962554838901504d207dc17e822503a6592c6f7414b96ba199c5b440bb819a4bd43998407019a162431b866906c202ec72f8c4307de17dc3928439068611b43f193ed1ef20e8a0a2c0e10296051400b414b81da03320a2c1af001e216c62086af00162fda0a1c55f0212203a09fc859001e06ba09dc1190012003c42c88210192351433389551a65049603381af01da003c43187b510be1cb43be8859024a35143338d38824b04946fd86671c5d049608c83bf024a2fdc137884525be5ae4329843d01ae11bc12681810fbe00a402588c4824b31043339565180e007411240ed823203266b980c881ab18a431b8c3880cf03b40198c410232019c00080d51c26003c42c86af01d303a400b40d58232019c00085c301aa18d40d940d58d5e3104019800f10b6019c08c800101aa2ae2033c067292600cc007885918821094a2a8a5a80cf005c08c8033001e21644108c410b86049408d860300cd049600b854929260464019800f10b2080442d8c410b865aac055804d177a4fdc61e8c0702721564389847b1d9614ec1f7856511c2397a08dc4d301a63512088c6af0eb21a143478b3b129a5592070c00102310356454801681a7151402640d18c6a1e72064c523008102462828596810b0d9c03c401f803e01461fa87030dfe0cf462187f8803f4f6c19080850476001c00f87030462545200fc3ef0e4a014410883f3047e4f44048840129c217dc21a844f1e2a007c335861c81231c0c04d9514810b1c0c37f870104220c843fc832f279e281c048809b04560fcc04293fd11e64f440f18619019219a4ae7801f088215ca064c2d911f100de38b855b000603246218ec30b5600dc28e9349264243c44b680b116d5032606480d107561c5c2ad858081a30eac4b682e702fe52cc1f9809111e6078c87840c9891e032487894e111e103262ad82331d9d031e294814e80bb0acc12b8ea080830424aa988b30081004625d89d5002232b44ff8ded0d76144c369885910be21843f582010e5a1fec974848b20ce4fe40dc864d0c9e15940c180d514da01740358e21279a1dac2bb894b027652fa008c5890c4e1baca2d8011185a0bcc0d24011995a1aec5028ded13aa02a471085050da6217c430872d0ff64ba483381b90aca07140e5801081571ac4ae840979afa073474c8097034e3a2c05a80ab1a39025e68e81cd1d32025c05a8d7d01570bc405540b58382045204bc017012e35f405a82f11a3902d674585431afa38c4441831f0f5a0cb413285b4815739b43588ea70c5e06f43d4874d06fa025e0848f7c81170f1c1f6807881030004a8b407b882a046202ac17b0af500f60ec82a0800300043068527029e015489b803d189e3d84084860b01ee005c4e5807b01021e940e388df0ace58c4358862f022233e2040c317010254d4b41819f09f648a203dc3171a160cd403d8081ac62485a03dc0170f4a049409c811b2399015600085270aba313ca55857c800300f402a8081035e025c00b83810aba313c8ad80ab0002312c183808b0da62164100807b0c8a10a41f794811c9901ee8ad8c4b0da6215c3fa885b10b23a5c03d83070d5e005c37691af01c21d6472694cb07a9000602a8c4f0afa020404b803d07021574b3585ff0c82056c0e686cf09da07240e7827d074a00042f6835d055a1edc1f586190d59) (ReplayFast.packedGroup 6 0xa4010800100b62752030c549002d012e025811880b7003c42d800b135e1abc094871e809701840198029004200446f2800b135e00049fb942f27fe005c2018e93185a39ec6f6852321cd00ce01080d480530084008800b235e002c0148033135e002c4c440338022002c4d840298042002c094402180220084019800f10b21fac0058e2115d644b4014403380160084710801115d632b435d912d0da621643f58029a9de005a010c011003200840058a0507a20462010c021001639ec575913f0016046405481c68043002c5758e7b0a9e3a4c3578e210a0a1b6442c88610fd620d43fd80211bda286cb2c912f033e03ecb12825527f2125c2048e970d22585430f4021801639ec7108119077e2bac20385050db221843fd875310b21fac2a7800b227e067ca7780fb2c4a24ac12a81351e66125c21d805b031a11f41ba8577100e1ee2008c0290016008400c8033006e3a4c74b8e7b0c4e01ac6568fdb10b2215c3fa809900961bec00b800b195a532c726815900220c7c710406b8042002c0148019006600dc00796111386216404c80f70e6100ce0058c2d1d2e09b4687800b1d2630b40ff82f31d1e26bc368804b0ab614f4019912d05fa1b6442c87870f36088492582ec8097046400589af01323eac040945a8067002c08c86d10e2e14f4019912d1c4232b40d286d90d76435c42b90ab0fea2582014c00b0042006435780090566003c42c885f10c61e1c3be872d0f6a00a47478929009604641df8e93185a35bc0ed8e9713524b7c17b94192a0a093432680cb04f2060403f806b0f02504c2378413061d00a601481190002002400788590fd6002c8968e21020a119a014c02100320024007885f0e5a002c0148e7b1bda35bc3288e96805304647568009001e216c00589af0d5e032486b92d10e3d00860058d0f0052008400586d1018200dc0698de505b214f40ca840321fa37b414c840e81a7030401080170052003c42c82010fd6156c44d907f09da15940eb800b13863882060c02900420304005800f10b226bc357811901c603b486b80d30eb20bc46b740d38016286a060c00b002e3ae406081290232000400580d31c410306007885b00161abc9fb80ed1152034c6e14029802e00842ad800b0da227540048cad11821f3c8788e4d064a3882010c119001639ec0108029145e005c007885904021fac410800b135e1abc2a181c50396026406080d71a1e3884178817702a61d6206bc00b1add03066b984170abe04241f289008133002c276806126ee22fa014c009002e02640058cad1d26343c710829d08f6238c3018e8c8043002c08c83bf0052035c31286f727ee03045d28407000206a435d829d117e4b9c00b8b8b095a216442b86d701fa03e423d87eb0f221254b16834503a206ac01040d78052046400589af019a545c0d280d58016248c68740cda772157c0848001101900a608c800b001e216406689c300023ae401440cd819a003c42c86d1001626bc3579517117e1d6475c871505b258dcb2789330a5e152a066c00f10c61ed400c862527ee15840668d690e2a0b647af80ea819b002c73d800b034e506461640c19a1a18b45d94029801626bc35793f728b61d6200cc029018200642c48119039a01ec4698001144e2d545868b5d0c72144c7d540c180162e2459681cd1456073446980190b12545c5b48b0d0a0a3eac3168b908123182408c40718bfe046202fc60913a9006600c8b83001200a45a08049172a073402f80731719017e007885f0e5a2c344048b908033002c00c8b8300922e2200ccb830032002c013c1cd17110066013800b171204645ca81e5161a2da4319850d0db221644608a3f05f60062013c119004e148c01481c911ba19b2013c1e1004d00a60058b88804f2e5436c88570fea216441a87eb00162e245868b7516d21ae423c892b147e2e440138073171a0854596402796ea2c6c08b84cf0aca43c2005c029035e003c42c882100e2255442d8017004e1abc663800a805306bc00788591042255402f8091090600a450c80bb85b21b02038c027035e003c02f802910b2208431a80710b9502460d780270c6a017c2e186d1001e2164410829f0b8e3de42d680bb01821b2c048940c8183077c30740bb80be009c31a800f10b2208406080bb0b8e16b47bc829f250a1c0c2a086ad0a2e1b2c4de40c18abe4a14b1140bb804e18d40078859104225542e385ad1ef23a74055c29f05b21b2c10180918ffe1ab2013c1af004e02446fb4099803e040202fc05f035d019e4a5801680bf003c42c882112aa009c02f80d11bed017e007878d10b1009e0d7800f10b22084014864502320a7c01389550132017c03383771b7a4bd472f87290d320fec9398603288a0c8c16b405f835e009c08c8001005202644a896112612003c42c882112aa216c02f801681330ddc2334027835e003c42c882112aa009a02fcaf50a92017a033c1af0232000400788590fd6005c57a82ef29de38aa02fcea3015635da013c119018215640148001035e003c42c80d70236071402f8099004e524c322801700ce10a49a1932d080a455c227872924e6035407b9611198e02ec2a2868d277902ee3fb80ba80cf005c08c800f10b21fac014836100ce018413b8e2a8183046400081af01ae04943688029023200040d780d70236071402f8099004e)))) (q (q (ReplayFast.packedGroup 6 0x1b241d980b3292e1c1c38181bf055620c2059c51b01ce1b140cd92d3076612041858103021603c40a7831722d61f6405984e50b06059c445419b81e21b1428d950f0b3a3cf443c87030596543c381851b1e7a03c43628481015254da078c51b01e2175479e40f1a916182c362851b029e039c240810b02064b4c0d285bb01e1039e073819b0c16006a0cdc15101cf1b340738481053e066c0858871055e05e60bc93da83371b340738481003654e485487032a6d065e35980c683270fc42d984d082e7073400540dd85ee0202063c5452479028603f846300d9025623d8446811b085c27e8003075e1c5c39d833d0fae19fa034c1a90006031c0358003018e01a407d804a80d31c5c2ad85a70e2e03dc761806901ba0cf4058833716d501a601b8193269603dc0c980692c222492034c0f70ab605cc0d592b71d86064c16e80030a3a310c99d82b5065e17848e78037012a066c776856b0b12023483c803f0142101ca1b88710d9e176403483e12596195c0cb4095a73e113404a876f0ae6186c00c41938f7606a40d580370e2e0cf414a80f70ab605cc12892b71e4206bc28e80f702e6064c19e94a90b0d01a60768068835f064c3bd853109b24fd416b41ab81ee06ac01b855b02e6064c02493ba8357156c8a541a98aae1c5c4898002834b0ff4235419980da159c03840ad8a86151c0564197877e11ba03cc3c900f106561e7807880c7018c03c418f8a1601e20c6c46500f106161e98078830713fc03c418189ee01e20bfc50300f105e634c817880af10dc02b417b85e23302087c10f0a790226305808882f300e44e241778a8a05da0b7c6b109810116022839082c71bbc9a340cd819a000a0b0c01b01dd056e00b85490095056618b8159066a5a0c2b3829682b3498c8f2853724cd055e1b48078826f481c372922282370d8400b811b026e249c0cb881f015a4fec060409980da0204415804a806b055c0014021813200d401086350021055e705860305161c54b058261067e09fc43b405d80f615740354005800a01720aac0051d31025e0028096816b001405a4153800a265a0a8c0050309036e00280da822b001408a414b800a058a052c005014902260028088828b00141b5413f800a132a09ec0051d4104ee00287bc825300143e34125800a0f5a08dc005027904660028286822300141bd4105800a0c4a080c005061903fe002877681fb0014aad40f9800a2fd2079c005203d03be002915c81db001476d40eb800a39b2071c005115d03860028a2481af001467b40d5800a3912069c0051b91032e0028c7a818300146e840ad800a378204ec005190d02660028b80812300145cb4083800a308a040c0051af901fe0028ea680f700146fe4073800a3472038c0051cb101b60028e8a80d700147184067800a315202fc005127d016e0028ba8809b0014595404b800a2bea01ac00516b500ce0028c12805300145854021800a2d9a00cc0051d4900462a6850702c1003e0028cbc8017001461f400984d23182002c00b00e20024005807b001e0024002800b1aaa004408c80190d6e56445078e9a80330024005811900020062007c00b039a002c004807b001600244ea8001001e52d4002945d00331824a498df311264462007c06b00150026005807100120014a8b800b2926003c008805f15360082007c009000a002c00c81cd296a017c0148c39001e30f2014d493296a545c0148d1905e6524488c4029a96a545c316800f0ac60bcc68d40219b16158a007c0290e4d00260028021001e2164a8b800900161abc0e682d92c2203dca49803301fe00d43ac804d0096005a026c6d12c360bcc27c404b823217fc32e800f10b21fac368894b06564a947cb89bb1e5614ba01ac1cd292100ce004800b2926584407b81cd000a008400788590fd6545c35788930eb203cc0338ea88043024400540098016073408c8009001e216400286af004200cc00086092a2e524c31094910eb100ce010800b039a001404880091be61884a2e804c8043002c002807b2a2e0734a498009001e21643578c410eb2086ca4840058016012401986410ab20044a488005023217fc1c1931f286e4e3c041802100120074007803510b21e1cb67805b1af500862ac958d21e2113443286a8800b0044019800b0042038400240218c4204640e78020800b002c024801129220064025800502222162002c00f000a01ae2ff89d48097012c42c800f0daa1aec1f3404b8de652440359003180e38ac0258e2e80d71bcca488a5b15ea2be4025c26d131a01c48944035987230f44c68c328067002c0e6801700160124019800f0096216461c8bf7187a20d41f8886900e630ca019c0330ab6002c0048717185e292401a85d30e16001c50993a9014100d638b80351d860abcb27404b8016012402582f31a36012c17b8019001600cc007885f0efa09b40fe8ef300b6174cac6405b801635dc4c680731ae1012e00580332942013403d94568067528400b8893275e013400b93af1126002ca5094930092006401986af22321aecaba8a7112d631f2019c06d10224462014c64b0ce9008638b86410ab20e0c98f809d0b4e02b4855842e80230734005c00b00222bac010800b185a3a4c014804b090200444d786af002e00cc9ff8ded1bca021c1f881190806435428c82af0b3212d2019c0610066) (q (ReplayFast.packedGroup 6 0x1400580eb02aa001c20b836100660004064808105e2005c00c8129015a0432019c00b000a04246b981c502d6554c05485330016001c00d81150c2d003e007800c80630574009c0a90019003e9dc8012801701cc007807b009600cc0058031000a00d400b92c9047a029201ac007000a0554358800b024a056c075813f0eae4dac054807100da57dc00b4033801e002c018800701d60554358813f000a00a400d8317020e4b2404c4031801e00c40258007024a04640aa86b102b603ac37e87b5000e067407e832c8063001c040400b801e012c005807b000e02040aa86b1292626dc13480908053001c0b0400f80e600a400280010036003c0258007024a055435880f102b6058c09c80168053001c002800102c100960038005015214cc06d4023899200c2003c005000600040448155000e0b64b1180eb004607cc07c813d0b5e04040ad8258804700d400380050006022401184830c1e16f40554023800e0b640029623000602ec00b807d00be02940714013800a022400084f30285001e00280030002001c00c8013011203340ad81550d6203ac09481010eae4dac0548071002e00140548199215a01ea009c0050006000404481290032001c0aa86b1015200d40e280131ae613cc8868109082e05ac154811b01e9004e075815b000a02a4038807b0096054c0368073014213ecb004007800a02a400180e102220f44002810f0096000c000807b00d2028c005808708860abc8444005800e01ac35980910026002c05a80230009001e0038003004a004c0aa8091000a002c136807303460062012c0050cd217fc079402381d601d4039401380d607340aa8005002601ec06888270fb6154409d80730dde19a400380e726660bd4025803701420064010c489002d007e23d80168027004c359806a8027004c0738073009601ac07582f5003e031c00b401f800e01cc009804b05ea03ac035815b0422039c1f7801f00da0d8c37e871f0e9e204c3b287ed0042220c0cf80fb1e2e589412a813502d211f40168056804301ac3b08072803f19140c38017047a04e49928c43049d004e003801f0023599404d876703120194012802300262202002c09100fe0144019800501960232002c00507260014003961101ee545c01a80211c32020c06a807708f20554b1b8011092d00860358005000e584407b8035001601c403b843f02aa58dc008c7ef0f524054101813c800b001c01a80772cde01dc0038035000a58dc499400580ee0554003803501d6545c00180e71bca004408090930536180c447859f027a001401f8745080e005ca99821300b9004600387152c9e4f6c00189a70c060016003803500ee0554010871512fa048c0738145000a027402d801100cd00860038035005201341798020811b001400740779496001a019c051000e01fc01a803300061474460804921260a7c9bf808d0b4500ce03f8007000600d403580330566180c04b4033801e014403f829f006605e497a4033800e01fc01a80491bca58d44df801900a201ac0aa839900ee00cc06b80c103fe0dbc9274077803201fc0248155000e01a423c815f00f50146035807f00a201da065c9a3000d025e0248155027a16bc0058091001e01c40ee84f5017a402403d8ef325e901de359800705b2000c07380eb001e01cc036829d0092180c0aa8017027a16bc7bc847b0e8a4f12028c07f0a0e01dc07d805080230bcc00880ca80a3001c16c80030096006402887450c0604f2028c007006a01cc16c800b03fe55540288007134e01ec01a8073001e002c3598003012e05542ff8017027a11ec0c9405180a21dba04bc13b2a36005a03bc0070006180c09e800700ee00d4025800b002e3c7c3f787a9202a36540aa407780e61d8400b4007800e01fc03580770096025c04040c78272031a04bc0e701d626043d68373012101de07380ed012e01ac03d80730102034c00580dd003203ac03b878b04de0872069c08100e603ac17884730f52006475a810a812f01cc00380ed01a6039c00d8019020a04f4079865d012e03fc149860f1f0e03bc1f7901c820b006c2ff8155012e00640488995001503be320943d12f503b6003807e81a701cc04080ed01de05b40b380d281df0c5c077800701ce0b847c480fd261d03b618b80ef000e039c05a809701fe0a4c44f40b582ce01aa003c07301da18fc082814b0e26197c05a89e929c215c4003414b820a005c07681cd02aa03ac040806b012e220c03d82f108b5041600b80ed039a387c0aa812501d6039c0ad875b0fba01ac025847b027203ec0cb814b09364b341f78361027613b482b40ed810204140b980491c3e002c048826900d603ac073816701d905ce00580eb0102545c073806b012201b4359940a81d303a43d641678a8a005a076c0ed25f504fe31a810b839a0552073c0e702aa03c6314801881cf0064316817281b704fc90640b39e46393a054c0e7016602a406d877b2d8a4cea06dc0a901660abc00180db012102a604490db016602a40aa8519027a4ddc08586f501e1042e059851926ee056c0aa813d0b5e000405480f9002e1bb412c40f182b6002c2f5804a816703c4362851b029e039c240819b02164b4c05980010152069443840b38166146c36292d30902059c1a695d282cf066ca4b8707055e06fa059c51b0d8a066c96984810616) (ReplayFast.packedGroup 6 0x53240174035800a18045ca80092d8a40ec001927d030a01e493f927b062a0f74072952e80671a5c00496c5207602a4016927924fa01e401b402d8d2e0024b6280332075005634b80092d8a40ec01a80090d2e5b1481d801524f600f4054884c802b1a5c00496c5007640ea009c0090bb2004cb628697207600b400a803daae200d2016c00900261a5c2ec802b03e2048c01695f901525b1481d927d032a213493c402d80125b1481d85d9002a219c01a401580125b14021903a80270014015800900261f24290801526e600f200ac00500261f2418b80050bb2004c02885210c16243c3e480a9005607c4091800900524a0c93f95f925020eb41f18cff089240ec93c927d005a163470c811306de1cd452681dd1dea115c63a4013800a17640158009008e01240a7860d002619941af845508a612f2009c0050092053c023800900520054009814124fe480c09683e32075004e0238049002a1764004801324fe466c25f92808027001401581f10246112c0a78029063a064400b800f25464a6c90783e3025a198a007c00f00250056002814f005617640f88123001200a4afc814100290126023802b0bb207c401484ed00920f841f58a350afa001401585d903e2048c2e885db233e048409b40478092011a028c65d009718340024049800a18342ec865c808f00ac2ec81f10246002401480490096014494191a92d1a011a028c1230bb60f848cf804787d628d40908046809700140048029029e050478c8e46809301241f083e30ed1012601585d903e2048c014922f1c8e011c2c892910bb64a82023d2070bb6484200ac123002a48bc25f88fa805700ac00b4043a4f600ee03c927c805f01e493d402b805e00a4015803b274e048c18b80050f92287c007c00f03ba02ca01dc0bf018600a42c1800500124a0412989eb062d00ae01580050f9200e618b802f801207647d8402b817e030c0148583002602bc43292368013001417e80090e220cea009d47f195100260028009053e0bf436382d08013001400480130c165b12011c5fd0009004e00280092b7e004c3058062802700240e680050012181cadf82932d22008c8184009800a56fc014833500125b149ed80132d2e18040159683030200e403190450dbe00ec08492bd02ba35cc2af81c51fa60ac42c980470ada084475583a704863fb4024904123963efc821818b047e00bc037403b801256fc03196c500520cd4a9a819f201900e60148335001200acb4181812d8a56fc2968063208900ae00495bf00c60014b4a800901525a140be8029066a05fcb6293db208a40f436f8391005659940d8402b80560cd2009c00500125b149ed96952b7e00a419a85d90c221c3400980a926725a140be8063207a0e4431e9307005754d420c819f01f63f32009c5d900125b14adf8029066a004c0318f8300550026014833500125a0c05496850a0e001430296972b7e28cc0ee89091ff61484306802900720a4c274801507520194b664039800a1814b4b95bf1ff61484666803900950026014833509f600ec0048005097603dc302860d1ff656fc5198029066a13ecb4b8043009601442748ccd0a4e5a1421f87f318ae318c65d87b50cf901460288ccd146e0f842ed87ab2bd90146002860d0052047c07282930ed208c47aa858504220f941f085db246e014c2c892908013001401d86052d2e18347fd82b10d561a9434f82a30012072c99d804b800a1834302872307c64c8441980148093497c39181b680132424adf82931bca5a44a518009036d00ee00286052d2e095cadf4029800a012401886051ff6182c294860d005200ecadf96972d2a048c0ee804b05265a445cc80091ee632ec026c0050e1e19cc0b7404b800a00c401d802900921814b4b95bf1ff6048c0ee89090c165a542d7888b2d061c3c29486e70d3e1a6497b82b101ee0f44b428479088e31f2024c005005200ec018888b0e1e5b14b4195bf27b6060c03190450a4a5a14024969502fa40f40d892f70b3501260028029006200ecadf80632d8a181c0e685fd05265a447fd969720622904004c26d001100a601d8028807f3e545c6403b85ba0012014c031062e00a201bc84d24f500d693c8033832a49f2018c0050e1e4e14294801a8053001401e85292d8a3ec2012d4ab0009008e136808e80275b1400d80032b7e2334031903e801f2dd42b38b82801703646a24007800a1c1c00586e70d3a1a7c0078007095e0ac2007c0050e0e002c37386c70152005c2ab814f0abe003c306860b0aba0a4c00981031bca05240128769000a15f40a783e310ca3c0c0ac4013800a1c1c0da800b83ea131c0fa8caf0016121424188ad000a157c00584a5001e07d41f1855d13ca004c0a7860d0526009426e400b800a003c0fa83e30aba157c4f28013029e155c30680a9091a002c25a8293107202c42bf8025026649c49369275219a465c0119276804b00140a7801c803313ec2b392288027001436e800f0c161c0c251800b2a6d003e00988e48017001c257803b0125001e7b287970fa6001c054857d0422002c04589e5000a053c7fe400b868e1da2003c2af0969001600581cd00160064024800f000a02240a8800701520b84098802480330014005808902a2001c07f829305c200a4539400f800a002c04480308017002c00280a90032003c0ae401980e6))) (q (ReplayFast.packedGroup 6 0x8c36480a7015602a4022800f01f6023a000c0ad2d8a08ec002866900aa0084031800d20a201a400082752066016c051904f02e2412c0e68096800b02b4b628029005601a40598069006a0014b6280290142029c0c780630156025c01b808f013203ec02a8fde806f01cc03c402b8082017401580290042006c0338061006d019e02a80290036008405696c50002018c828406180aa00a40568107016100de049803680830184015c02900ce00ac010801b012500ae0108005005200ac0be8041012500ae05696c500520234015404180c6063c020808702ce0314047801100e701540e14067815a5b14014802d00ca08ec31e80730015018604480af00ca00140108029005a019c038806100ea029431a868a815f02b4b628029015e02ce010801b005502beb628029000a025c01a80a1014e018c0c780ab80aa4172049c0ad2d8a00aa044c0210052022c05696c50156022400280630126025c4f6904a815700a40458035815a5b1401580208003000401a40a9800202ba053c001014d00de0008036814b00040f440098002002204ec0012a2d0116000804481330004205402d800200b2039c073260d025e000839080d3000403440938002386a044c0011c4902160008e2680eb00046e5407180023222035c0011c55019e0008e2080cb00047174061800233c2020c7331ffe56d201dc02900c9002e000800a806708043f58177002d00c60ee8050805f000470c86b32a2e00a40108ca92bb6591200dd5950091006603180aa800f0264033863500c100060148007000202a4a264001806201c400380652576000400380a90126159c00b4001802e00c4038800700ca4aec054803100e2001c000809309f600648e181a7014a0104042806a800f001c01d8096800f02a4003803b1c8d001e01d80a90afa02a4013805f005e00cc68586ef00ca06b400b800708fe02dc0208ca9013a0a74054801b1952022402f80012a4239ec7408de300ea581a01dc0730aae00ec2d540b18e7601ea015c063031e0154828400d80c600aa001c00d000502be06f800280ab015400140ad80521a5a03ac5430a8e378a005c00b159101ce03a8002801b01cc00640a7805a05f40464007800e02a4053886b090612c2002c607000902ae0fd8004801300240a640a580121dca051c3ff0009028600495be813b00244d6409b801226f204cc0090ed9025e004833481270024b41409180123102047c0092a690236004969481170024b4b408780125a42042c0091421020eb2b800481030024274407f801258c203ed557000901eeacb800480f3542c00240778a52001203ac6e1000901ce362800480e3149c002406f801234e2036c009153101ae004893480d300246a24067801234d2032c009062d01860048d6a80bf1814002405d8c02001202dc0090525015e305800480ab1b94002405380122f52028c00918c501260048d7a808f00246b74043801235da01fc0091ae100f60048d6680771494002401d8012007201cc0092bd500de0058ac4806b063c0ea8e18806302a4013402f800a02a42938027801a000a010c009000a2d040108b83034e00bc5c48607172a009c58686530f661fec018838b16d2545c2838f010c160632018c00500122d040108b83034e00bc5c48607172a009c58686530f5a18cc17b8293003a28fc2a78f3508b9009e013802f80122d040108b83034e00a458d86b1006a2d740199517005e00c201ac0090d622d040108b83034e00a458d854d0c6a00c63748b2c8043524c0028009006e2e24010803516ba000c018803902ae250c34b80a92b7e2da41c8818f255900e60028009172200d45ae8037171218d4358860500762da401c85b900963cc45ca803f028d00ee01a803717122e445ae80050c0a183400b803f025d00de002860b006d00e600280350b4900de00285fd171a181c5ca803516ba06ec5c885b30f9a005a010c0050a3e2dd42928b6908f213b401a8b5d1722008435e8b888043001401a8b5d172214945b485510a3e2dd4294808504921fbc3e08607172a06ec0104035800a555c2ac8005000655744a14033800a000c0548001128500be3148b9080370024002800300365b1434b8b8312860cd403180a91c321b94015c18f20a1002e5b48009000a00a4644800b0976351417c8003001a181408b83f7005a0aec3ca87af283600aa016c0092d0900ae3068e2e801f00140318fd30dca3f7a005c061001e3884002860b003600140048b691c12182c3038d4505f25b1434b9685005609d4a0d87b10e5a002c28f85fd065619743389055030a4afa005c0091c32002c0c69212805700143038e2e80530154002400f96d200246a2800f002e1bb4067400f801e3864002802905b6005c00480051a8a322471786011c4e1a0c6784015800a002436286a308d60694a7084e0801f003c0048d4503420be45b48013a926027a007c0091a8a0684002800900060b6c5b48e2f0c1a5b1434b80632d0a403a004c00505be000e0028055000a000c302800500721c44b278003001214840159059024600a400b857d001e48da004c0050012053cab988650ed10026004919b002a004c01680b91c9d00b600a8003002600a474080050a42002478c4015800a1814001c02b20b2001401980150c021a5c00496c52076000c091802d24f200d452680e524fa) (q (ReplayFast.packedGroup 5 0x160008005004e0004002801b001200a400c81c503de004400080210b5e077400f804b15f1007e000800b01f60674007801f0a0e3a2403e802c803f01548f740198002008400c886d009630f200cc001005200460258cba800b002400d802100520014779801104ea006400f8a7110ba2eaa00fc02110da00d200cc01b000a3bcc0048011005207140f7802104ea18bc00586b10032008c00f89d306de209ca8e8016804701540108029013a01fc8f78f4703ba033c53840198006008413a86690c5e002c35880050256141c00c801f005e342a00fc00100fa2ae417c80e906e1006600585af003e111a008c001001600842d7802900a201b449680fb00a607140f780110a0e00f403e8017012a01ba008c02100520144496805303ba01b402a800b113201bc051807f23dd0026001801b004200a40028ef300460064019806900a21afc0ee892d00a6004403780090aa212744e9922d023a209c3c987dd1fae0b02019c66900aa008413a803300b63e0401a82f7009e013404e4035804200a45d5817b177900ce334802100520044019807118fa48b44238a39114100ce01082750c7605ec68c40199de604b4095801900570084014806900e218ec0354019804200a42838019007a32a431d8e84803300842d7802900f6007c223801900de0144322892d00a50066010801900561914048402b804200a463e863b1bed008e00d80210b5e00a40028ef3004600ac0078065197621b40958c3d002200b600b80951bf500ae013800080470004011802780960122011c01b0b5e00147798023004e049c007800100ca3a24b04807d1bf5009e00d8021000a3bcc97c800f00ca30f40088dfb1d46007c35e4023804216bc0d392f9001e019461e80111bf60e7c00b401b800a006c0078e9e8037004c01f80211de609d402a801b0046009c3d694c301623a02013c00300423a340098085245a37c40198c331d3a265468a4023807e0bc468a401b800600847468013007e0214779812d0256006417b8c330022005c74e890b1be1006600b86ed0a8a027a009c0030002021401f8e8d0042026c5778553033a012c0098e9e800b00142768164801f012c000400da9fe3de2002c05500420004014805f1ff60004002805f007e4094002802900610016000804b000a00ec828400580520004010805f0036022c13a90390102404483790250c96077465b400380ae000601496c5000a19a40108001005a063c001800d04ea00e400c4003800a19a40018610801b008c014800101160014334802100c600b40c780552d8a1974021864b20dd000eb62805500520004016818f1d9a00840318003004e) (ReplayFast.packedGroup 4 0x40048003008d00060088009007e0004001800500360084004800f005201f4003803120090016004800500790026000805f001e000c00d80050026008400480291cf632a4aed81dd20090026000801300ee003c00480250ab2005c005847b0032002c2d7889d001a2be40ba8dfa801b006c01082750019002600080770011004e00280011d0201dc00980098ab60092002c0010006162404e801f0d660014007805f0042002474f8e8d04ea18bc0148cb32c863452004c00100be00fc002c0010096001400180271886008401485d9003e00240248051008e141c49680148013007c2838008802b3fec0ee802a801300140008589001201540138c43004200a42ec81a725f200747fd802b03ba325465d80230066504400a402b800a00041f183e900aa097200ec01d00690026001802100523a5c0048cac804f000c014801f09de009c0168cad034e00aa016c0050002003c00f84ef0b5e02f401383e90b12008401485d9034e4be40158c7d175632ec2338ffb004500ae08b8082804f015401480210bb201440ee81171ff6461200fc00100be0004042802b0096019200dc059000b000402f80048023017c00040058002006c002801080330004008c003004200a4656804700963a5c004c63b1d25)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36976 : (runProg 6 (evenMask 217) (s36976,get4 s36976 0) p36976).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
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
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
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
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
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
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h63 h64 h75 h76 h80 h82 h84 h90 h93 h94 h104 h109 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s36976 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3737,(R Z6769 u28 28),(R u1 Z4 1)⟩,⟨Z1038,(R (R Z4690 u63 63) u127 127),(R Z7440 u80 80),Z1038⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5273 u117 117),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u116 Z2697 116),Z5754,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z3971 u63 63) u127 127),Z6897,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1207,(R Z4977 u93 93),(R Z7738 u28 28),Z1207⟩,⟨(R u121 Z2112 121),Z5468,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2935 57),(R (R Z5846 u63 63) u127 127),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z473,(R (R Z4250 u63 63) u127 127),(R Z7049 u75 75),Z473⟩,⟨Z1555,(R Z5060 u84 84),Z1555,Z1555⟩,⟨(R u12 Z2252 12),(R (R Z5564 u93 93) u109 109),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u126 Z3197 126),(R (R Z6176 u75 75) u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4510 u63 63) u127 127),(R Z7218 u75 75),(R u7 Z713 7)⟩,⟨Z1749,(R Z5176 u84 84),Z1749,Z1749⟩,⟨(R (R Z2450 u109 109) u127 127),Z5658,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3519,Z6519,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3776,Z6810,(R u65 Z31 65)⟩,⟨Z1100,(R (R Z4730 u63 63) u127 127),(R (R Z7469 u80 80) u104 104),Z1100⟩,⟨Z1957,Z5295,Z1957,Z1957⟩,⟨Z2741,(R (R Z5778 u63 63) u127 127),Z2741,Z2741⟩⟩,⟨⟨Z296,Z4098,Z6926,Z296⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z4994 u109 109),(R (R Z7762 u28 28) u104 104),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2166,Z5489,Z2166,Z2166⟩,⟨(R u121 Z2958 121),(R (R Z5868 u63 63) u127 127),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u12 Z551 12),Z4348,(R Z7074 u80 80),(R u12 Z551 12)⟩,⟨Z1606,(R (R Z5108 u84 84) u93 93),Z1606,Z1606⟩,⟨Z2276,Z5589,Z2276,Z2276⟩,⟨Z3320,Z6252,Z3320,Z3320⟩⟩,⟨⟨Z774,Z4548,(R (R Z7251 u28 28) u75 75),Z774⟩,⟨Z1787,Z5216,Z1787,Z1787⟩,⟨(R Z2501 u104 104),(R (R (R Z5686 u63 63) u109 109) u127 127),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3595,Z6600,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3824,(R Z6842 u28 28),(R u65 Z68 65)⟩,⟨(R u7 Z1139 7),Z4922,Z7604,(R u7 Z1139 7)⟩,⟨(R u7 Z1992 7),(R Z5418 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2815 126),(R Z5798 u117 117),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4138 u84 84),Z6976,(R u71 Z331 71)⟩,⟨(R Z1365 u28 28),Z5016,(R Z7798 u104 104),(R Z1365 u28 28)⟩,⟨Z2198,(R (R Z5513 u93 93) u109 109),Z2198,Z2198⟩,⟨(R u57 Z3034 57),(R Z5992 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z625,(R (R (R Z4419 u63 63) u93 93) u127 127),(R (R Z7132 u28 28) u104 104),Z625⟩,⟨Z1659,(R (R (R Z5126 u63 63) u84 84) u127 127),Z1659,Z1659⟩,⟨Z2348,Z5614,Z2348,Z2348⟩,⟨Z3384,(R Z6328 u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z854 65),Z4595,(R (R Z7284 u75 75) u104 104),(R u65 Z854 65)⟩,⟨Z1819,Z5236,Z1819,Z1819⟩,⟨(R Z2556 u117 117),Z5710,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3645,Z6723,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3863,Z6862,(R u12 Z159 12)⟩,⟨(R u71 Z1175 71),Z4954,(R Z7696 u28 28),(R u71 Z1175 71)⟩,⟨Z2043,Z5440,Z2043,Z2043⟩,⟨(R Z2874 u117 117),(R Z5821 u109 109),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4196,Z7005,(R (R Z386 u80 80) u104 104)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5038 u117 117),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2236,(R (R Z5538 u93 93) u117 117),Z2236,Z2236⟩,⟨(R u116 Z3115 116),Z6057,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z667,Z4472,Z7169,Z667⟩,⟨Z1712,(R Z5150 u84 84),Z1712,Z1712⟩,⟨(R u126 Z2394 126),(R Z5634 u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3454,Z6448,Z3454,Z3454⟩⟩,⟨⟨Z938,(R (R (R Z4647 u63 63) u109 109) u127 127),Z7340,Z938⟩,⟨(R u116 Z1852 116),Z5256,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R Z2637 u52 52),Z5736,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3690,Z6745,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3753,(R Z6781 u80 80),(R u1 Z18 1)⟩,⟨(R Z1072 u117 117),Z4698,(R (R Z7447 u28 28) u80 80),(R Z1072 u117 117)⟩,⟨Z1925,(R Z5277 u109 109),Z1925,Z1925⟩,⟨(R u116 Z2704 116),(R (R Z5760 u63 63) u127 127),(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨Z268,(R Z4068 u93 93),(R (R Z6907 u28 28) u75 75),Z268⟩,⟨Z1222,Z4982,(R (R Z7743 u28 28) u104 104),Z1222⟩,⟨(R u121 Z2125 121),(R (R Z5472 u63 63) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2940 57),(R (R Z5851 u63 63) u127 127),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4316 u93 93),Z7055,(R u90 Z485 90)⟩,⟨Z1564,(R (R Z5069 u84 84) u117 117),Z1564,Z1564⟩,⟨Z2256,(R Z5569 u93 93),Z2256,Z2256⟩,⟨(R u126 Z3207 126),(R (R Z6196 u28 28) u75 75),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4516,(R (R Z7228 u28 28) u75 75),(R u7 Z720 7)⟩,⟨Z1753,(R (R (R Z5182 u63 63) u84 84) u127 127),Z1753,Z1753⟩,⟨Z2454,Z5663,Z2454,Z2454⟩,⟨Z3531,(R Z6533 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z35,Z3783,Z6818,Z35⟩,⟨Z1105,(R Z4906 u84 84),(R Z7483 u80 80),Z1105⟩,⟨(R Z1971 u104 104),Z5300,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u62 Z2777 62),(R Z5783 u117 117),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z318 71),Z4110,(R (R Z6936 u28 28) u80 80),(R u71 Z318 71)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z5000,Z7769,(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2173,(R (R Z5493 u63 63) u127 127),Z2173,Z2173⟩,⟨(R u121 Z2962 121),Z5918,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u12 Z559 12),Z4358,(R Z7079 u80 80),(R u12 Z559 12)⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z5112 u84 84) u93 93),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2285,Z5595,Z2285,Z2285⟩,⟨Z3328,Z6272,Z3328,Z3328⟩⟩,⟨⟨Z782,(R Z4560 u109 109),(R (R Z7256 u28 28) u75 75),Z782⟩,⟨Z1793,Z5220,Z1793,Z1793⟩,⟨(R (R Z2505 u80 80) u104 104),(R Z5694 u117 117),(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨Z3613,Z6652,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z88,Z3828,(R Z6847 u28 28),Z88⟩,⟨(R u7 Z1146 7),Z4926,(R Z7623 u104 104),(R u7 Z1146 7)⟩,⟨(R u7 Z1997 7),(R (R Z5423 u93 93) u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2825,Z5804,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z335 7),(R Z4150 u84 84),Z6985,(R u7 Z335 7)⟩,⟨Z1374,(R (R Z5020 u63 63) u127 127),Z7812,Z1374⟩,⟨Z2207,(R Z5518 u93 93),Z2207,Z2207⟩,⟨(R u121 Z3058 121),Z6008,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4424,Z7142,(R (R Z650 u93 93) u109 109)⟩,⟨(R u1 Z1674 1),(R Z5131 u84 84),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u62 Z2358 62),Z5618,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3390,(R Z6336 u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u90 (R u82 Z899 82) 90),Z4610,(R Z7295 u80 80),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1825,Z5240,Z1825,Z1825⟩,⟨(R (R Z2584 u18 18) u52 52),Z5715,(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,⟨Z3654,(R Z6731 u75 75),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3873,Z6871,(R Z189 u76 76)⟩,⟨Z1193,Z4959,Z7704,Z1193⟩,⟨Z2049,(R Z5446 u109 109),Z2049,Z2049⟩,⟨Z2878,(R (R Z5828 u109 109) u117 117),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z402 1),Z4204,Z7024,(R u1 Z402 1)⟩,⟨Z1469,(R Z5043 u117 117),Z1469,Z1469⟩,⟨(R Z2240 u75 75),(R Z5544 u93 93),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3124,Z6076,Z3124,Z3124⟩⟩,⟨⟨Z678,Z4478,(R (R Z7178 u28 28) u75 75),Z678⟩,⟨Z1724,(R (R (R Z5156 u63 63) u84 84) u127 127),Z1724,Z1724⟩,⟨Z2403,(R Z5639 u117 117),Z2403,Z2403⟩,⟨Z3470,Z6468,Z3470,Z3470⟩⟩,⟨⟨Z961,(R Z4660 u117 117),Z7364,Z961⟩,⟨(R u116 Z1860 116),(R Z5260 u109 109),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2644 116),Z5740,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3707,(R Z6751 u75 75),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3758,(R Z6785 u80 80),(R u65 Z22 65)⟩,⟨Z1076,(R Z4712 u117 117),(R (R Z7452 u28 28) u80 80),Z1076⟩,⟨Z1937,Z5282,Z1937,Z1937⟩,⟨(R u116 (R Z2715 u84 84) 116),(R (R (R Z5767 u63 63) u109 109) u127 127),(R u116 (R Z2715 u84 84) 116),(R u116 (R Z2715 u84 84) 116)⟩⟩,⟨⟨Z287,Z4076,(R Z6917 u80 80),Z287⟩,⟨(R Z1229 u84 84),Z4986,(R (R Z7749 u28 28) u104 104),(R Z1229 u84 84)⟩,⟨Z2145,(R Z5477 u117 117),Z2145,Z2145⟩,⟨(R u57 Z2945 57),(R Z5858 u117 117),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u12 Z497 12),Z4330,Z7060,(R u12 Z497 12)⟩,⟨Z1584,(R Z5092 u84 84),Z1584,Z1584⟩,⟨(R u12 Z2260 12),(R (R Z5577 u93 93) u117 117),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u126 Z3303 126),(R (R Z6216 u75 75) u104 104),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z745 71),Z4528,(R Z7240 u75 75),(R u71 Z745 71)⟩,⟨Z1759,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),Z1759,Z1759⟩,⟨Z2463,Z5670,Z2463,Z2463⟩,⟨Z3572,(R (R Z6552 u28 28) u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3789,(R Z6829 u28 28),(R u1 Z42 1)⟩,⟨(R u82 Z1114 82),(R Z4910 u84 84),(R Z7578 u28 28),(R u82 Z1114 82)⟩,⟨Z1975,Z5304,Z1975,Z1975⟩,⟨(R u62 Z2786 62),(R (R Z5788 u63 63) u127 127),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4117 u63 63) u127 127),(R Z6940 u80 80),(R u71 Z322 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5006,(R Z7777 u104 104),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R Z2183 u122 122),Z5500,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z5960,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R (R Z4367 u63 63) u127 127),(R Z7108 u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1639,(R Z5117 u84 84),Z1639,Z1639⟩,⟨(R Z2292 u76 76),Z5602,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3339,(R Z6300 u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u1 Z827 1),Z4570,(R Z7265 u75 75),(R u1 Z827 1)⟩,⟨Z1805,(R (R Z5227 u93 93) u109 109),Z1805,Z1805⟩,⟨(R u57 Z2512 57),(R Z5702 u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3617,(R Z6680 u104 104),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3835,Z6852,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1161 71),Z4930,(R Z7645 u28 28),(R u71 Z1161 71)⟩,⟨(R u71 Z2021 71),(R (R Z5427 u93 93) u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2838,(R Z5811 u117 117),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z340 7),(R Z4170 u84 84),(R Z6993 u28 28),(R u7 Z340 7)⟩,⟨(R Z1390 u75 75),Z5027,Z7827,(R Z1390 u75 75)⟩,⟨Z2213,(R Z5523 u93 93),Z2213,Z2213⟩,⟨Z3071,Z6028,Z3071,Z3071⟩⟩,⟨⟨Z654,Z4447,(R Z7153 u104 104),Z654⟩,⟨(R u65 Z1694 65),(R Z5138 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2365 62),Z5623,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3434,Z6408,Z3434,Z3434⟩⟩,⟨⟨(R (R u82 Z913 82) u84 84),(R (R Z4620 u63 63) u127 127),(R Z7300 u80 80),(R (R u82 Z913 82) u84 84)⟩,⟨Z1833,Z5244,Z1833,Z1833⟩,⟨(R u116 Z2598 116),Z5723,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3663,Z6737,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z194,Z3877,Z6882,Z194⟩,⟨Z1198,(R (R Z4965 u63 63) u127 127),Z7714,Z1198⟩,⟨Z2053,(R (R Z5453 u63 63) u127 127),Z2053,Z2053⟩,⟨(R (R Z2903 u52 52) u64 64),(R (R (R Z5836 u63 63) u109 109) u127 127),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4214,(R Z7041 u75 75),(R u65 Z430 65)⟩,⟨(R u62 Z1504 62),(R Z5051 u117 117),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2244,(R (R (R Z5550 u63 63) u93 93) u127 127),Z2244,Z2244⟩,⟨(R u62 Z3181 62),(R Z6103 u75 75),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4490,(R (R (R Z7192 u28 28) u75 75) u80 80),(R (R Z699 u80 80) u94 94)⟩,⟨Z1732,(R Z5162 u84 84),Z1732,Z1732⟩,⟨Z2423,(R (R Z5646 u63 63) u127 127),Z2423,Z2423⟩,⟨Z3500,Z6492,Z3500,Z3500⟩⟩,⟨⟨(R Z968 u84 84),(R (R Z4670 u63 63) u127 127),(R Z7420 u80 80),(R Z968 u84 84)⟩,⟨Z1879,(R Z5264 u117 117),Z1879,Z1879⟩,⟨(R u116 Z2648 116),(R (R Z5746 u63 63) u127 127),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3713,(R Z6756 u75 75),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3762,(R Z6789 u80 80),(R u65 Z27 65)⟩,⟨Z1090,(R (R (R Z4720 u63 63) u117 117) u127 127),(R Z7461 u80 80),Z1090⟩,⟨Z1948,(R (R Z5288 u109 109) u117 117),Z1948,Z1948⟩,⟨Z2729,(R (R Z5773 u63 63) u127 127),Z2729,Z2729⟩⟩,⟨⟨Z292,Z4088,(R Z6922 u28 28),Z292⟩,⟨(R Z1234 u84 84),(R (R Z4990 u63 63) u127 127),(R (R Z7754 u28 28) u104 104),(R Z1234 u84 84)⟩,⟨Z2160,(R Z5483 u109 109),Z2160,Z2160⟩,⟨(R u121 Z2954 121),(R (R Z5862 u63 63) u127 127),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z519,(R Z4340 u109 109),(R Z7070 u80 80),Z519⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5099 u84 84),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2270,(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),Z2270,Z2270⟩,⟨(R Z3315 u127 127),(R Z6236 u80 80),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z761,(R Z4539 u117 117),(R Z7245 u75 75),Z761⟩,⟨Z1763,(R Z5208 u93 93),Z1763,Z1763⟩,⟨(R Z2479 u64 64),Z5678,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3589,Z6576,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3806,Z6835,(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z1126 u94 94),(R Z4915 u84 84),(R Z7593 u28 28),(R Z1126 u94 94)⟩,⟨(R u7 Z1984 7),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2792 62),(R Z5793 u109 109),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4130 u84 84),Z6967,(R u71 Z327 71)⟩,⟨Z1361,(R (R Z5011 u63 63) u127 127),(R Z7787 u104 104),Z1361⟩,⟨(R Z2188 u122 122),Z5506,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z3021 57),(R Z5972 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z609,(R Z4393 u93 93),(R Z7123 u104 104),Z609⟩,⟨(R Z1654 u94 94),(R Z5121 u84 84),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2316,(R (R Z5607 u63 63) u127 127),Z2316,Z2316⟩,⟨Z3373,(R Z6308 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R Z4587 u63 63) u127 127),(R Z7274 u75 75),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1815,(R Z5232 u93 93),Z1815,Z1815⟩,⟨(R u121 Z2541 121),(R (R Z5706 u63 63) u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3632,Z6715,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z141,Z3859,Z6857,Z141⟩,⟨(R u71 Z1169 71),Z4935,(R Z7688 u28 28),(R u71 Z1169 71)⟩,⟨Z2036,Z5431,Z2036,Z2036⟩,⟨(R Z2851 u63 63),(R (R Z5816 u63 63) u127 127),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4186 u63 63) u84 84) u127 127),(R Z6997 u28 28),(R u7 Z344 7)⟩,⟨(R u90 Z1421 90),(R (R Z5032 u109 109) u117 117),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2221,(R Z5530 u93 93),Z2221,Z2221⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6044 u80 80),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z663,(R (R Z4466 u63 63) u127 127),Z7159,Z663⟩,⟨(R u65 Z1701 65),(R (R Z5144 u84 84) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2388 126),(R Z5630 u109 109),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3443,Z6428,Z3443,Z3443⟩⟩,⟨⟨Z922,(R Z4642 u109 109),Z7325,Z922⟩,⟨(R Z1843 u52 52),Z5252,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2613,(R Z5730 u109 109),Z2613,Z2613⟩,⟨Z3674,Z6741,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3903 u84 84),(R Z6891 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1202,(R (R Z4971 u93 93) u109 109),(R Z7733 u28 28),Z1202⟩,⟨(R u57 Z2086 57),Z5459,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u116 Z2911 116),Z5840,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u12 Z444 12),(R Z4240 u117 117),(R Z7045 u75 75),(R u12 Z444 12)⟩,⟨(R u62 Z1516 62),(R (R Z5055 u63 63) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2248,(R (R (R Z5558 u63 63) u93 93) u127 127),Z2248,Z2248⟩,⟨(R u62 Z3192 62),Z6120,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z4500 u117 117),(R (R (R Z7197 u75 75) u80 80) u104 104),(R (R Z704 u80 80) u94 94)⟩,⟨Z1740,(R (R (R Z5168 u84 84) u109 109) u117 117),Z1740,Z1740⟩,⟨Z2432,Z5650,Z2432,Z2432⟩,⟨Z3509,Z6500,Z3509,Z3509⟩⟩,⟨⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R Z4680 u117 117),(R (R Z7434 u28 28) u80 80),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨Z1894,Z5268,Z1894,Z1894⟩,⟨Z2665,Z5750,Z2665,Z2665⟩,⟨Z3719,(R Z6760 u75 75),Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3738,Z6775,(R u1 Z15 1)⟩,⟨Z1044,(R (R Z4691 u63 63) u127 127),(R (R Z7444 u28 28) u80 80),Z1044⟩,⟨(R (R Z1922 u109 109) u117 117),Z5274,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u116 Z2698 116),Z5755,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨Z247,(R Z4050 u84 84),(R Z6901 u75 75),Z247⟩,⟨Z1210,(R (R (R Z4978 u63 63) u93 93) u127 127),(R Z7740 u28 28),Z1210⟩,⟨(R u121 Z2117 121),(R Z5469 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2936 57),(R Z5847 u117 117),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4251 u63 63) u127 127),(R Z7050 u75 75),(R u90 Z476 90)⟩,⟨Z1556,(R Z5064 u84 84),Z1556,Z1556⟩,⟨Z2253,(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),Z2253,Z2253⟩,⟨(R u126 Z3198 126),(R Z6184 u75 75),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4511 u63 63) u127 127),(R (R Z7222 u75 75) u104 104),(R u7 Z714 7)⟩,⟨Z1750,(R (R (R Z5177 u63 63) u84 84) u127 127),Z1750,Z1750⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z5659 u117 117),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3522,Z6524,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3778,(R Z6813 u104 104),(R u65 Z32 65)⟩,⟨(R Z1101 u18 18),(R (R Z4731 u63 63) u127 127),(R Z7470 u80 80),(R Z1101 u18 18)⟩,⟨Z1960,Z5296,Z1960,Z1960⟩,⟨Z2744,(R Z5779 u117 117),Z2744,Z2744⟩⟩,⟨⟨Z297,Z4100,(R Z6927 u104 104),Z297⟩,⟨(R u121 (R u90 Z1271 90) 121),Z4995,(R Z7763 u28 28),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2167,(R Z5490 u117 117),Z2167,Z2167⟩,⟨(R u121 Z2959 121),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u12 Z553 12),Z4350,(R Z7075 u80 80),(R u12 Z553 12)⟩,⟨Z1614,(R (R Z5109 u84 84) u93 93),Z1614,Z1614⟩,⟨Z2279,(R Z5590 u109 109),Z2279,Z2279⟩,⟨Z3322,(R Z6256 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u12 Z775 12),(R (R Z4550 u63 63) u127 127),(R (R (R Z7252 u28 28) u75 75) u104 104),(R u12 Z775 12)⟩,⟨Z1788,Z5217,Z1788,Z1788⟩,⟨(R (R Z2502 u80 80) u104 104),(R Z5689 u117 117),(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨Z3596,Z6632,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3825,(R (R Z6843 u28 28) u104 104),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u7 Z1141 7),(R Z4923 u93 93),(R Z7607 u104 104),(R u7 Z1141 7)⟩,⟨(R u7 Z1993 7),(R Z5419 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2816 126),Z5799,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4142 u84 84),(R Z6977 u104 104),(R u71 Z332 71)⟩,⟨(R Z1366 u28 28),(R Z5017 u117 117),Z7799,(R Z1366 u28 28)⟩,⟨Z2200,(R Z5515 u93 93),Z2200,Z2200⟩,⟨(R u121 Z3046 121),Z5996,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z626,(R (R (R Z4420 u63 63) u93 93) u127 127),(R Z7133 u28 28),Z626⟩,⟨(R u1 Z1663 1),(R Z5127 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2351 62),Z5615,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3385,(R (R Z6329 u80 80) u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z856 65),Z4602,(R Z7287 u75 75),(R u65 Z856 65)⟩,⟨Z1820,Z5237,Z1820,Z1820⟩,⟨Z2560,Z5711,Z2560,Z2560⟩,⟨Z3647,Z6724,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3864,(R Z6864 u104 104),(R u12 Z161 12)⟩,⟨Z1177,Z4955,Z7699,Z1177⟩,⟨Z2044,(R (R Z5442 u63 63) u127 127),Z2044,Z2044⟩,⟨(R (R Z2875 u117 117) u127 127),(R (R (R Z5822 u63 63) u109 109) u127 127),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4200 u93 93),Z7016,(R u1 Z389 1)⟩,⟨Z1455,Z5039,Z1455,Z1455⟩,⟨(R Z2237 u75 75),(R Z5540 u93 93),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3116,Z6060,Z3116,Z3116⟩⟩,⟨⟨Z675,Z4474,(R (R Z7173 u75 75) u80 80),Z675⟩,⟨Z1713,(R Z5151 u84 84),Z1713,Z1713⟩,⟨(R Z2396 u109 109),Z5635,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3456,Z6452,Z3456,Z3456⟩⟩,⟨⟨Z940,(R (R (R Z4648 u63 63) u109 109) u127 127),(R Z7343 u28 28),Z940⟩,⟨(R u116 Z1854 116),(R (R Z5257 u63 63) u127 127),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2640 116),(R (R Z5737 u63 63) u127 127),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3691,Z6747,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3754,(R Z6782 u80 80),(R u65 Z19 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z4706 u63 63) u127 127),(R (R (R Z7448 u28 28) u80 80) u104 104),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1926,Z5278,Z1926,Z1926⟩,⟨(R u116 Z2706 116),(R Z5761 u109 109),(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨Z269,Z4069,(R Z6909 u75 75),Z269⟩,⟨Z1223,(R Z4983 u109 109),(R Z7744 u28 28),Z1223⟩,⟨(R Z2131 u109 109),(R Z5473 u109 109),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z2941 57),(R (R Z5852 u63 63) u127 127),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u90 Z486 90),Z4318,Z7056,(R u90 Z486 90)⟩,⟨Z1574,(R Z5071 u84 84),Z1574,Z1574⟩,⟨(R u12 Z2257 12),(R (R (R Z5571 u63 63) u93 93) u127 127),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z6200 u75 75),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u7 Z722 7),Z4518,(R Z7234 u75 75),(R u7 Z722 7)⟩,⟨Z1755,(R (R Z5183 u84 84) u117 117),Z1755,Z1755⟩,⟨Z2458,(R Z5664 u109 109),Z2458,Z2458⟩,⟨Z3534,(R Z6536 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3784,Z6821,(R u1 Z36 1)⟩,⟨(R u82 Z1108 82),(R (R Z4907 u84 84) u93 93),(R Z7485 u80 80),(R u82 Z1108 82)⟩,⟨(R Z1972 u104 104),Z5301,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u62 Z2780 62),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z319 71),Z4112,(R Z6937 u80 80),(R u71 Z319 71)⟩,⟨(R u90 Z1317 90),(R (R Z5001 u63 63) u127 127),(R Z7771 u104 104),(R u90 Z1317 90)⟩,⟨Z2175,(R Z5495 u117 117),Z2175,Z2175⟩,⟨(R u121 Z2963 121),Z5956,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 Z561 12),Z4360,Z7100,(R u12 Z561 12)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5113 u84 84) u93 93),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2289,Z5596,Z2289,Z2289⟩,⟨Z3333,(R Z6276 u104 104),Z3333,Z3333⟩⟩,⟨⟨Z811,Z4562,(R Z7258 u75 75),Z811⟩,⟨Z1794,(R (R Z5221 u63 63) u127 127),Z1794,Z1794⟩,⟨(R (R Z2506 u80 80) u104 104),Z5695,(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,⟨Z3614,(R Z6656 u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3829,Z6848,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1148 7),Z4927,Z7627,(R u7 Z1148 7)⟩,⟨(R u71 Z2016 71),(R Z5424 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2826,Z5805,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z336 7),(R Z4154 u84 84),Z6986,(R u7 Z336 7)⟩,⟨Z1378,Z5022,Z7822,Z1378⟩,⟨Z2209,(R Z5519 u93 93),Z2209,Z2209⟩,⟨(R u121 Z3059 121),(R Z6012 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z4434,Z7145,(R (R Z651 u93 93) u109 109)⟩,⟨(R u1 Z1675 1),(R Z5132 u84 84),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u62 Z2360 62),Z5619,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3425,(R Z6340 u80 80),Z3425,Z3425⟩⟩,⟨⟨(R u90 (R u82 Z907 82) 90),Z4614,(R (R Z7297 u28 28) u80 80),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1827,Z5241,Z1827,Z1827⟩,⟨(R (R Z2586 u18 18) u52 52),(R (R Z5716 u63 63) u127 127),(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,⟨Z3656,Z6732,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3874,(R Z6874 u104 104),(R Z190 u84 84)⟩,⟨Z1194,Z4960,(R Z7707 u104 104),Z1194⟩,⟨Z2050,Z5447,Z2050,Z2050⟩,⟨Z2888,(R (R (R Z5831 u63 63) u109 109) u127 127),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z418 65),Z4206,Z7026,(R u65 Z418 65)⟩,⟨Z1470,(R (R Z5046 u63 63) u127 127),Z1470,Z1470⟩,⟨(R Z2241 u75 75),(R Z5545 u93 93),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6080,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z683,(R Z4484 u109 109),(R Z7184 u75 75),Z683⟩,⟨Z1725,(R (R Z5157 u84 84) u109 109),Z1725,Z1725⟩,⟨Z2405,Z5640,Z2405,Z2405⟩,⟨Z3472,Z6472,Z3472,Z3472⟩⟩,⟨⟨(R Z964 u84 84),Z4663,(R Z7378 u104 104),(R Z964 u84 84)⟩,⟨(R u116 Z1864 116),Z5261,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 Z2645 116),Z5741,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3708,(R Z6753 u75 75),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3759,(R Z6786 u80 80),(R u65 Z23 65)⟩,⟨Z1079,(R Z4716 u117 117),(R (R Z7456 u80 80) u104 104),Z1079⟩,⟨Z1939,Z5283,Z1939,Z1939⟩,⟨(R u116 (R Z2716 u84 84) 116),Z5768,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨Z288,Z4078,Z6919,Z288⟩,⟨(R Z1230 u84 84),(R Z4987 u117 117),(R Z7750 u28 28),(R Z1230 u84 84)⟩,⟨Z2147,Z5478,Z2147,Z2147⟩,⟨(R u57 Z2946 57),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u12 Z499 12),Z4332,Z7061,(R u12 Z499 12)⟩,⟨Z1585,(R Z5095 u84 84),Z1585,Z1585⟩,⟨(R u12 Z2261 12),(R Z5578 u93 93),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u126 Z3304 126),(R Z6220 u75 75),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u71 Z746 71),Z4532,(R Z7241 u75 75),(R u71 Z746 71)⟩,⟨Z1760,(R Z5190 u84 84),Z1760,Z1760⟩,⟨Z2472,(R (R Z5671 u63 63) u127 127),Z2472,Z2472⟩,⟨Z3574,(R Z6556 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3801,Z6830,(R u1 Z44 1)⟩,⟨(R u82 Z1115 82),(R Z4911 u84 84),(R Z7588 u28 28),(R u82 Z1115 82)⟩,⟨(R Z1976 u104 104),(R (R Z5306 u63 63) u127 127),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u62 Z2787 62),(R Z5789 u109 109),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4118 u63 63) u127 127),(R (R Z6941 u80 80) u104 104),(R u71 Z324 71)⟩,⟨Z1341,Z5007,Z7778,Z1341⟩,⟨(R Z2185 u122 122),(R (R Z5502 u63 63) u127 127),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z5964 u75 75),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R (R Z4368 u63 63) u127 127),Z7114,(R (R u12 Z571 12) u28 28)⟩,⟨Z1641,(R Z5118 u84 84),Z1641,Z1641⟩,⟨(R Z2293 u76 76),(R Z5604 u117 117),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3351,(R Z6304 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z4576 u117 117),(R Z7266 u75 75),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1808,(R Z5229 u93 93),Z1808,Z1808⟩,⟨(R u57 Z2518 57),(R Z5703 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3618,(R Z6688 u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3837,Z6853,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1163 71),Z4931,(R Z7646 u28 28),(R u71 Z1163 71)⟩,⟨(R u71 Z2022 71),(R Z5428 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2848,(R (R (R Z5813 u63 63) u117 117) u127 127),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4176 u84 84) u117 117),(R Z6994 u28 28),(R u7 Z341 7)⟩,⟨(R Z1391 u75 75),(R (R Z5028 u63 63) u127 127),(R Z7843 u104 104),(R Z1391 u75 75)⟩,⟨Z2216,(R (R Z5524 u93 93) u109 109),Z2216,Z2216⟩,⟨(R (R Z3092 u52 52) u64 64),Z6032,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z655,Z4448,Z7154,Z655⟩,⟨(R u65 Z1695 65),(R (R Z5140 u84 84) u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2367 62),(R (R Z5624 u63 63) u127 127),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3437,(R Z6412 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z917,(R Z4624 u109 109),(R (R Z7302 u80 80) u104 104),Z917⟩,⟨Z1836,Z5245,Z1836,Z1836⟩,⟨(R u116 (R u82 Z2599 82) 116),(R (R Z5724 u63 63) u127 127),(R u116 (R u82 Z2599 82) 116),(R u116 (R u82 Z2599 82) 116)⟩,⟨Z3668,(R Z6738 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3878,(R Z6884 u75 75),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1199,(R Z4966 u93 93),Z7715,Z1199⟩,⟨Z2054,Z5454,Z2054,Z2054⟩,⟨(R (R Z2904 u52 52) u64 64),(R (R (R Z5837 u63 63) u109 109) u127 127),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4221 u109 109),(R Z7042 u75 75),(R u65 Z431 65)⟩,⟨(R u62 Z1509 62),(R Z5052 u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2245,(R Z5552 u93 93),Z2245,Z2245⟩,⟨(R u62 Z3182 62),(R Z6104 u75 75),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4491,(R (R Z7193 u75 75) u80 80),(R (R Z701 u80 80) u94 94)⟩,⟨Z1734,(R Z5163 u84 84),Z1734,Z1734⟩,⟨(R Z2425 u63 63),(R Z5647 u117 117),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3501,(R Z6495 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z969,(R (R Z4671 u63 63) u127 127),(R Z7430 u80 80),Z969⟩,⟨Z1885,Z5265,Z1885,Z1885⟩,⟨(R u116 Z2649 116),(R Z5747 u117 117),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3715,(R Z6757 u75 75),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3763,(R Z6790 u80 80),(R u65 Z28 65)⟩,⟨(R Z1097 u18 18),(R (R Z4726 u63 63) u127 127),(R (R Z7463 u80 80) u104 104),(R Z1097 u18 18)⟩,⟨Z1949,(R (R (R Z5291 u63 63) u109 109) u127 127),Z1949,Z1949⟩,⟨Z2735,Z5774,Z2735,Z2735⟩⟩,⟨⟨Z293,(R Z4090 u109 109),Z6923,Z293⟩,⟨Z1235,Z4991,(R Z7756 u28 28),Z1235⟩,⟨Z2161,(R (R Z5484 u109 109) u117 117),Z2161,Z2161⟩,⟨(R u121 Z2955 121),(R Z5863 u117 117),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u12 Z547 12),Z4342,(R Z7071 u80 80),(R u12 Z547 12)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R (R Z5101 u63 63) u84 84) u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2271,(R (R (R Z5585 u63 63) u93 93) u127 127),Z2271,Z2271⟩,⟨Z3317,Z6244,Z3317,Z3317⟩⟩,⟨⟨(R u12 Z764 12),(R Z4540 u117 117),(R (R Z7248 u28 28) u75 75),(R u12 Z764 12)⟩,⟨Z1764,Z5209,Z1764,Z1764⟩,⟨(R Z2480 u64 64),(R (R Z5679 u63 63) u127 127),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3591,Z6580,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3808,(R Z6839 u28 28),(R u65 Z65 65)⟩,⟨(R u7 Z1132 7),(R (R Z4917 u84 84) u117 117),(R Z7596 u28 28),(R u7 Z1132 7)⟩,⟨(R u7 Z1986 7),Z5310,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2809 126),(R Z5794 u109 109),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4132 u84 84),(R Z6972 u28 28),(R u71 Z328 71)⟩,⟨(R Z1362 u28 28),Z5012,(R Z7788 u104 104),(R Z1362 u28 28)⟩,⟨Z2189,(R (R Z5507 u63 63) u127 127),Z2189,Z2189⟩,⟨(R u57 Z3022 57),Z5980,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z620,(R Z4400 u93 93),Z7124,Z620⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5122 u84 84),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2318,Z5608,Z2318,Z2318⟩,⟨Z3375,(R (R Z6312 u28 28) u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4588 u63 63) u127 127),(R (R Z7278 u75 75) u104 104),(R u65 Z849 65)⟩,⟨Z1816,(R Z5233 u93 93),Z1816,Z1816⟩,⟨(R u121 Z2542 121),(R (R Z5707 u63 63) u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3633,(R Z6716 u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3860,(R Z6858 u104 104),(R u12 Z155 12)⟩,⟨(R u71 Z1171 71),(R (R Z4936 u63 63) u127 127),(R Z7689 u28 28),(R u71 Z1171 71)⟩,⟨Z2038,Z5434,Z2038,Z2038⟩,⟨Z2857,(R Z5817 u109 109),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4187 u63 63) u84 84) u127 127),(R Z6998 u28 28),(R u71 Z361 71)⟩,⟨(R u90 Z1424 90),(R Z5034 u109 109),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2223,(R (R (R Z5531 u63 63) u93 93) u127 127),Z2223,Z2223⟩,⟨(R u116 Z3105 116),Z6052,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z664,(R (R Z4467 u63 63) u127 127),(R Z7163 u104 104),Z664⟩,⟨(R u65 Z1703 65),(R Z5146 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2390 126),(R (R (R Z5631 u63 63) u109 109) u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3445,(R Z6432 u104 104),Z3445,Z3445⟩⟩,⟨⟨Z924,(R Z4644 u109 109),(R Z7333 u28 28),Z924⟩,⟨(R Z1844 u52 52),Z5253,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2632,(R (R (R Z5731 u63 63) u109 109) u127 127),Z2632,Z2632⟩,⟨Z3675,Z6742,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3915,Z6892,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1203,(R Z4973 u93 93),(R Z7734 u28 28),Z1203⟩,⟨(R u57 Z2089 57),Z5462,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u116 Z2917 116),(R (R Z5842 u63 63) u127 127),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u12 Z453 12),Z4244,(R Z7046 u75 75),(R u12 Z453 12)⟩,⟨(R u62 Z1520 62),(R (R Z5056 u63 63) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u12 Z2249 12),(R (R Z5559 u93 93) u109 109),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u62 Z3193 62),Z6136,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z705,Z4502,(R (R Z7198 u75 75) u80 80),Z705⟩,⟨Z1743,(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),Z1743,Z1743⟩,⟨Z2434,(R (R Z5651 u63 63) u127 127),Z2434,Z2434⟩,⟨Z3510,Z6508,Z3510,Z3510⟩⟩,⟨⟨(R (R Z995 u28 28) u52 52),Z4684,(R Z7436 u80 80),(R (R Z995 u28 28) u52 52)⟩,⟨Z1898,(R Z5269 u109 109),Z1898,Z1898⟩,⟨(R u116 Z2693 116),(R (R Z5751 u63 63) u127 127),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3722,(R Z6761 u75 75),Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3739,Z6776,(R u1 Z16 1)⟩,⟨Z1046,(R (R Z4692 u63 63) u127 127),(R (R Z7445 u28 28) u80 80),Z1046⟩,⟨(R (R Z1923 u109 109) u117 117),Z5275,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u116 Z2700 116),(R Z5757 u117 117),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨Z259,Z4062,(R (R Z6902 u75 75) u80 80),Z259⟩,⟨Z1212,Z4979,(R Z7741 u28 28),Z1212⟩,⟨(R u121 Z2119 121),Z5470,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2938 57),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4252 u63 63) u127 127),(R Z7052 u75 75),(R u90 Z483 90)⟩,⟨Z1558,(R Z5067 u84 84),Z1558,Z1558⟩,⟨Z2254,(R Z5566 u93 93),Z2254,Z2254⟩,⟨(R u126 Z3201 126),(R Z6188 u75 75),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4512 u63 63) u127 127),(R Z7223 u75 75),(R u7 Z716 7)⟩,⟨Z1751,(R (R Z5179 u84 84) u117 117),Z1751,Z1751⟩,⟨(R Z2452 u127 127),Z5661,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3525,Z6529,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3780,Z6814,(R u65 Z33 65)⟩,⟨(R Z1102 u18 18),(R (R Z4732 u63 63) u127 127),(R (R Z7474 u80 80) u104 104),(R Z1102 u18 18)⟩,⟨Z1968,(R (R Z5297 u63 63) u127 127),Z1968,Z1968⟩,⟨Z2772,Z5780,Z2772,Z2772⟩⟩,⟨⟨Z298,Z4102,(R Z6934 u80 80),Z298⟩,⟨(R u121 Z1276 121),Z4997,(R Z7765 u28 28),(R u121 Z1276 121)⟩,⟨Z2169,Z5491,Z2169,Z2169⟩,⟨(R u121 Z2960 121),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u12 Z555 12),Z4352,(R (R Z7077 u80 80) u104 104),(R u12 Z555 12)⟩,⟨Z1620,(R (R Z5110 u84 84) u93 93),Z1620,Z1620⟩,⟨Z2280,Z5591,Z2280,Z2280⟩,⟨Z3323,Z6260,Z3323,Z3323⟩⟩,⟨⟨(R u12 Z776 12),(R (R Z4551 u63 63) u127 127),(R (R Z7253 u28 28) u75 75),(R u12 Z776 12)⟩,⟨Z1790,(R Z5218 u117 117),Z1790,Z1790⟩,⟨(R Z2503 u80 80),Z5691,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3609,(R Z6636 u104 104),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3826,(R Z6844 u28 28),(R u65 Z70 65)⟩,⟨(R u7 Z1143 7),Z4924,Z7608,(R u7 Z1143 7)⟩,⟨(R u7 Z1995 7),(R Z5420 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2818 126),Z5800,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4145 u84 84),Z6979,(R u71 Z333 71)⟩,⟨Z1369,Z5018,(R Z7808 u104 104),Z1369⟩,⟨Z2204,(R Z5516 u93 93),Z2204,Z2204⟩,⟨(R u121 Z3047 121),Z6000,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z646 u93 93),Z4422,Z7138,(R Z646 u93 93)⟩,⟨(R u1 Z1669 1),(R Z5128 u84 84),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u62 Z2354 62),(R (R Z5616 u63 63) u127 127),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3386,(R (R Z6332 u80 80) u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u90 (R u82 Z895 82) 90),Z4604,(R Z7289 u75 75),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1822,Z5238,Z1822,Z1822⟩,⟨(R Z2581 u52 52),Z5712,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3651,Z6725,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z164,Z3866,Z6865,Z164⟩,⟨Z1182,Z4956,Z7701,Z1182⟩,⟨Z2047,Z5443,Z2047,Z2047⟩,⟨(R Z2876 u127 127),(R (R Z5824 u109 109) u117 117),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u1 Z392 1),Z4201,(R Z7022 u104 104),(R u1 Z392 1)⟩,⟨Z1461,Z5040,Z1461,Z1461⟩,⟨(R Z2238 u75 75),(R (R (R Z5541 u63 63) u93 93) u127 127),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R u116 Z3117 116),(R Z6064 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z676,Z4475,(R Z7175 u75 75),Z676⟩,⟨Z1720,(R (R Z5153 u84 84) u117 117),Z1720,Z1720⟩,⟨Z2401,Z5636,Z2401,Z2401⟩,⟨Z3458,(R Z6456 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z943,Z4650,Z7344,Z943⟩,⟨(R u116 Z1858 116),Z5258,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 Z2642 116),Z5738,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3694,(R Z6748 u75 75),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R (R Z6783 u28 28) u80 80),(R u65 Z20 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z4707 u63 63) u127 127),(R (R Z7449 u28 28) u80 80),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1928,Z5279,Z1928,Z1928⟩,⟨(R u116 Z2709 116),(R (R Z5764 u109 109) u117 117),(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨Z270,Z4072,(R Z6911 u75 75),Z270⟩,⟨Z1224,Z4984,(R Z7745 u28 28),Z1224⟩,⟨Z2136,Z5474,Z2136,Z2136⟩,⟨(R u57 Z2942 57),(R (R Z5856 u63 63) u127 127),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z488 u76 76),Z4322,(R Z7058 u28 28),(R Z488 u76 76)⟩,⟨(R Z1578 u63 63),(R (R (R Z5072 u63 63) u84 84) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u12 Z2258 12),(R (R Z5573 u93 93) u117 117),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u126 Z3301 126),(R Z6208 u75 75),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4522 u109 109),(R Z7237 u75 75),(R u7 Z723 7)⟩,⟨Z1756,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1756,Z1756⟩,⟨Z2459,Z5665,Z2459,Z2459⟩,⟨Z3545,(R Z6544 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3786,Z6825,(R u1 Z39 1)⟩,⟨(R u82 Z1109 82),(R Z4908 u84 84),(R Z7568 u28 28),(R u82 Z1109 82)⟩,⟨(R Z1973 u104 104),(R (R Z5302 u63 63) u127 127),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u62 Z2781 62),Z5786,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z320 71),Z4114,(R Z6938 u80 80),(R u71 Z320 71)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5002,Z7772,(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2177,(R (R Z5498 u63 63) u127 127),Z2177,Z2177⟩,⟨(R (R u121 Z2964 121) u122 122),Z5957,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u12 Z564 12),Z4362,(R Z7102 u104 104),(R u12 Z564 12)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2290 u76 76),(R (R Z5597 u63 63) u127 127),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3335,Z6284,Z3335,Z3335⟩⟩,⟨⟨(R u1 Z823 1),Z4564,(R Z7261 u75 75),(R u1 Z823 1)⟩,⟨Z1796,(R Z5222 u93 93),Z1796,Z1796⟩,⟨Z2507,(R (R Z5697 u63 63) u127 127),Z2507,Z2507⟩,⟨Z3615,Z6664,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3830,Z6849,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1149 7),Z4928,(R Z7633 u28 28),(R u7 Z1149 7)⟩,⟨(R u71 Z2018 71),(R Z5425 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2828,(R (R Z5806 u63 63) u127 127),Z2828,Z2828⟩⟩,⟨⟨(R u7 Z337 7),(R Z4162 u84 84),Z6988,(R u7 Z337 7)⟩,⟨(R Z1388 u75 75),Z5023,(R Z7823 u104 104),(R Z1388 u75 75)⟩,⟨Z2210,(R (R (R Z5520 u63 63) u93 93) u127 127),Z2210,Z2210⟩,⟨(R u121 Z3060 121),Z6016,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z652,Z4442,(R Z7147 u104 104),Z652⟩,⟨(R u65 Z1689 65),(R Z5136 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2362 62),Z5620,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3427,(R Z6348 u80 80),Z3427,Z3427⟩⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R (R Z4618 u63 63) u127 127),(R Z7298 u80 80),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1829,Z5242,Z1829,Z1829⟩,⟨(R u116 (R u82 Z2590 82) 116),Z5718,(R u116 (R u82 Z2590 82) 116),(R u116 (R u82 Z2590 82) 116)⟩,⟨Z3658,(R Z6733 u80 80),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3875,Z6878,(R (R Z191 u76 76) u84 84)⟩,⟨Z1195,Z4963,Z7708,Z1195⟩,⟨Z2051,(R Z5450 u117 117),Z2051,Z2051⟩,⟨(R (R Z2899 u52 52) u64 64),(R (R Z5833 u109 109) u117 117),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4207,(R Z7037 u75 75),(R u65 Z421 65)⟩,⟨Z1471,(R Z5047 u117 117),Z1471,Z1471⟩,⟨Z2242,(R (R Z5547 u93 93) u117 117),Z2242,Z2242⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6092,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z687,Z4486,(R (R Z7189 u75 75) u80 80),Z687⟩,⟨Z1726,(R Z5158 u84 84),Z1726,Z1726⟩,⟨Z2412,Z5641,Z2412,Z2412⟩,⟨Z3475,(R Z6476 u104 104),Z3475,Z3475⟩⟩,⟨⟨(R Z966 u84 84),Z4666,(R (R Z7413 u28 28) u80 80),(R Z966 u84 84)⟩,⟨(R Z1866 u104 104),Z5262,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u116 Z2646 116),(R (R Z5742 u63 63) u127 127),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3710,(R (R Z6754 u28 28) u75 75),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3760,(R Z6787 u80 80),(R u65 Z25 65)⟩,⟨Z1084,(R (R (R Z4718 u63 63) u117 117) u127 127),(R Z7457 u80 80),Z1084⟩,⟨Z1942,(R (R Z5284 u63 63) u127 127),Z1942,Z1942⟩,⟨(R u116 (R Z2717 u84 84) 116),(R Z5770 u117 117),(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩⟩,⟨⟨Z289,Z4082,Z6920,Z289⟩,⟨(R Z1231 u84 84),Z4988,(R Z7751 u28 28),(R Z1231 u84 84)⟩,⟨Z2157,(R (R Z5480 u63 63) u127 127),Z2157,Z2157⟩,⟨(R u57 Z2947 57),Z5860,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u12 Z500 12),Z4334,(R Z7063 u104 104),(R u12 Z500 12)⟩,⟨(R Z1600 u93 93),(R Z5096 u84 84),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u12 Z2262 12),(R (R (R Z5580 u63 63) u93 93) u127 127),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u126 Z3305 126),(R Z6224 u75 75),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u71 Z751 71),Z4534,(R (R Z7243 u75 75) u104 104),(R u71 Z751 71)⟩,⟨Z1761,(R (R (R Z5191 u63 63) u84 84) u127 127),Z1761,Z1761⟩,⟨(R Z2475 u64 64),Z5673,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3575,(R Z6560 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3803,Z6831,(R u65 Z62 65)⟩,⟨Z1118,(R (R Z4913 u84 84) u109 109),(R Z7590 u28 28),Z1118⟩,⟨Z1977,(R Z5307 u117 117),Z1977,Z1977⟩,⟨(R u62 Z2789 62),(R Z5790 u109 109),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4119 u63 63) u127 127),(R Z6942 u80 80),(R u71 Z325 71)⟩,⟨Z1355,(R Z5008 u117 117),Z7779,Z1355⟩,⟨(R Z2186 u122 122),(R Z5503 u117 117),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3018,Z5968,Z3018,Z3018⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z4372 u93 93),(R Z7118 u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1650,(R (R Z5119 u84 84) u109 109),Z1650,Z1650⟩,⟨(R Z2294 u76 76),Z5605,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3353,(R Z6305 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z4582,(R (R Z7267 u75 75) u104 104),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1813,(R Z5230 u93 93),Z1813,Z1813⟩,⟨(R u57 Z2525 57),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3619,Z6708,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3854,Z6855,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1165 71),(R Z4933 u117 117),(R Z7648 u28 28),(R u71 Z1165 71)⟩,⟨(R u71 Z2023 71),(R Z5429 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2849 u63 63),Z5814,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4178 u84 84),(R Z6995 u28 28),(R u7 Z342 7)⟩,⟨(R Z1392 u75 75),(R Z5029 u109 109),Z7850,(R Z1392 u75 75)⟩,⟨Z2217,(R Z5525 u93 93),Z2217,Z2217⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6036 u75 75),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z657,Z4450,Z7157,Z657⟩,⟨(R u65 Z1698 65),(R Z5141 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2368 62),(R Z5625 u109 109),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3439,Z6416,Z3439,Z3439⟩⟩,⟨⟨Z919,(R Z4630 u109 109),(R Z7304 u80 80),Z919⟩,⟨(R Z1839 u52 52),(R (R Z5246 u63 63) u127 127),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 (R u82 Z2602 82) 116),(R Z5726 u109 109),(R u116 (R u82 Z2602 82) 116),(R u116 (R u82 Z2602 82) 116)⟩,⟨Z3671,Z6739,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3879,(R Z6886 u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1200,(R Z4967 u93 93),(R Z7723 u104 104),Z1200⟩,⟨Z2056,Z5457,Z2056,Z2056⟩,⟨(R u116 Z2905 116),Z5838,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R Z436 u75 75),(R Z4224 u109 109),(R (R Z7043 u28 28) u75 75),(R Z436 u75 75)⟩,⟨(R u62 Z1510 62),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u12 Z2246 12),(R Z5553 u93 93),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u62 Z3183 62),Z6108,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4492,(R (R Z7195 u75 75) u80 80),(R (R Z702 u80 80) u94 94)⟩,⟨Z1735,(R (R (R Z5164 u63 63) u84 84) u127 127),Z1735,Z1735⟩,⟨(R Z2426 u63 63),(R Z5648 u117 117),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3505,(R Z6496 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z976,(R (R Z4672 u63 63) u127 127),(R Z7431 u80 80),Z976⟩,⟨Z1888,Z5266,Z1888,Z1888⟩,⟨Z2655,(R Z5748 u117 117),Z2655,Z2655⟩,⟨Z3716,(R Z6758 u75 75),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3764,(R Z6792 u80 80),(R u65 Z29 65)⟩,⟨(R Z1098 u18 18),(R (R Z4727 u63 63) u127 127),(R Z7464 u80 80),(R Z1098 u18 18)⟩,⟨Z1950,Z5292,Z1950,Z1950⟩,⟨Z2738,(R Z5775 u117 117),Z2738,Z2738⟩⟩,⟨⟨Z294,(R Z4092 u109 109),Z6924,Z294⟩,⟨(R u57 Z1248 57),Z4992,(R (R Z7759 u28 28) u104 104),(R u57 Z1248 57)⟩,⟨Z2162,(R (R (R Z5487 u63 63) u109 109) u127 127),Z2162,Z2162⟩,⟨(R u121 Z2956 121),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u12 Z548 12),Z4344,(R (R Z7072 u28 28) u80 80),(R u12 Z548 12)⟩,⟨(R Z1604 u127 127),(R (R Z5102 u84 84) u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2273,(R (R (R Z5586 u63 63) u93 93) u127 127),Z2273,Z2273⟩,⟨Z3318,Z6245,Z3318,Z3318⟩⟩,⟨⟨(R u12 Z770 12),Z4545,(R (R Z7249 u28 28) u75 75),(R u12 Z770 12)⟩,⟨Z1765,Z5210,Z1765,Z1765⟩,⟨Z2481,(R Z5682 u109 109),Z2481,Z2481⟩,⟨Z3593,(R Z6584 u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3818,(R Z6840 u28 28),(R u65 Z66 65)⟩,⟨(R u7 Z1135 7),(R Z4918 u84 84),Z7598,(R u7 Z1135 7)⟩,⟨(R u7 Z1987 7),(R (R Z5311 u63 63) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2812 126),(R (R (R Z5795 u63 63) u109 109) u127 127),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4135 u84 84) u93 93),Z6974,(R u71 Z329 71)⟩,⟨(R Z1363 u28 28),(R Z5013 u109 109),Z7791,(R Z1363 u28 28)⟩,⟨Z2194,(R (R Z5508 u63 63) u127 127),Z2194,Z2194⟩,⟨(R u57 Z3032 57),Z5984,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z621,(R (R Z4408 u93 93) u117 117),(R Z7128 u28 28),Z621⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z5124 u84 84),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2319,Z5611,Z2319,Z2319⟩,⟨Z3380,(R Z6316 u80 80),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z851 65),(R Z4590 u109 109),(R Z7279 u75 75),(R u65 Z851 65)⟩,⟨Z1817,(R (R (R Z5234 u63 63) u93 93) u127 127),Z1817,Z1817⟩,⟨(R u121 Z2547 121),Z5708,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3642,Z6720,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3861,Z6859,(R u12 Z156 12)⟩,⟨(R u71 Z1172 71),(R Z4952 u93 93),(R Z7690 u28 28),(R u71 Z1172 71)⟩,⟨Z2041,Z5436,Z2041,Z2041⟩,⟨(R (R Z2872 u117 117) u127 127),(R (R Z5819 u109 109) u117 117),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4188 u63 63) u84 84) u127 127),Z7003,(R u71 Z363 71)⟩,⟨Z1427,(R (R (R Z5035 u63 63) u109 109) u127 127),Z1427,Z1427⟩,⟨Z2226,(R Z5532 u93 93),Z2226,Z2226⟩,⟨(R u116 Z3106 116),Z6055,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z665,(R (R Z4468 u63 63) u127 127),(R Z7166 u104 104),Z665⟩,⟨(R u65 Z1704 65),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2391 126),Z5632,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3451,Z6436,Z3451,Z3451⟩⟩,⟨⟨Z926,(R (R (R Z4645 u63 63) u109 109) u127 127),Z7334,Z926⟩,⟨Z1846,(R Z5254 u117 117),Z1846,Z1846⟩,⟨(R Z2634 u52 52),Z5732,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3677,(R Z6743 u104 104),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3927,Z6894,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1205,(R (R Z4975 u93 93) u117 117),(R (R Z7736 u28 28) u104 104),Z1205⟩,⟨(R u57 Z2091 57),(R (R Z5463 u63 63) u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u116 Z2922 116),(R Z5843 u117 117),(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨(R u12 Z455 12),Z4248,(R Z7047 u75 75),(R u12 Z455 12)⟩,⟨Z1553,(R Z5058 u84 84),Z1553,Z1553⟩,⟨Z2250,(R (R Z5560 u93 93) u109 109),Z2250,Z2250⟩,⟨(R (R u62 Z3194 62) u64 64),Z6168,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4506,(R (R Z7199 u75 75) u80 80),(R u7 Z707 7)⟩,⟨Z1744,(R Z5172 u84 84),Z1744,Z1744⟩,⟨(R (R Z2448 u109 109) u127 127),(R (R Z5652 u63 63) u127 127),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3512,Z6512,Z3512,Z3512⟩⟩,⟨⟨(R (R (R Z996 u18 18) u28 28) u52 52),Z4686,(R Z7437 u80 80),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨(R Z1919 u109 109),Z5270,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u116 Z2694 116),(R (R Z5752 u63 63) u127 127),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3733,(R Z6763 u75 75),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3750,(R Z6780 u80 80),(R u1 Z17 1)⟩,⟨Z1049,(R Z4696 u117 117),(R (R Z7446 u28 28) u80 80),Z1049⟩,⟨Z1924,(R (R Z5276 u63 63) u127 127),Z1924,Z1924⟩,⟨(R u116 Z2703 116),Z5759,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨Z267,Z4064,(R Z6906 u75 75),Z267⟩,⟨Z1217,Z4980,(R Z7742 u28 28),Z1217⟩,⟨(R u121 Z2123 121),Z5471,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2939 57),Z5850,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z484,(R Z4313 u93 93),(R Z7053 u80 80),Z484⟩,⟨Z1559,(R Z5068 u84 84),Z1559,Z1559⟩,⟨(R u12 Z2255 12),(R (R Z5568 u93 93) u117 117),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u126 Z3202 126),(R Z6192 u75 75),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4514,(R Z7224 u75 75),(R u7 Z719 7)⟩,⟨Z1752,(R Z5180 u84 84),Z1752,Z1752⟩,⟨(R (R Z2453 u109 109) u127 127),(R (R Z5662 u63 63) u127 127),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3528,Z6532,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3782,Z6815,(R u65 Z34 65)⟩,⟨(R u82 Z1103 82),(R Z4904 u84 84),(R (R Z7479 u80 80) u104 104),(R u82 Z1103 82)⟩,⟨Z1969,(R Z5299 u117 117),Z1969,Z1969⟩,⟨(R u62 Z2774 62),(R (R Z5782 u63 63) u127 127),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4108 u117 117),(R Z6935 u80 80),(R u7 Z317 7)⟩,⟨(R u121 Z1277 121),(R Z4998 u117 117),(R Z7767 u28 28),(R u121 Z1277 121)⟩,⟨Z2171,Z5492,Z2171,Z2171⟩,⟨(R u121 Z2961 121),(R (R Z5872 u63 63) u127 127),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 Z557 12),(R Z4356 u117 117),(R Z7078 u80 80),(R u12 Z557 12)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R (R Z5111 u84 84) u93 93) u117 117),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2282,(R Z5594 u117 117),Z2282,Z2282⟩,⟨Z3326,Z6268,Z3326,Z3326⟩⟩,⟨⟨(R u12 Z777 12),Z4554,(R (R Z7254 u28 28) u75 75),(R u12 Z777 12)⟩,⟨Z1791,Z5219,Z1791,Z1791⟩,⟨(R (R Z2504 u80 80) u104 104),(R (R Z5692 u63 63) u127 127),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3610,Z6644,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3827,(R Z6845 u28 28),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u7 Z1145 7),Z4925,Z7614,(R u7 Z1145 7)⟩,⟨(R u7 Z1996 7),(R Z5421 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2821 u117 117),(R (R Z5801 u63 63) u127 127),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z334,(R Z4146 u84 84),Z6984,Z334⟩,⟨Z1372,Z5019,(R Z7809 u104 104),Z1372⟩,⟨Z2206,(R (R Z5517 u93 93) u117 117),Z2206,Z2206⟩,⟨(R u121 Z3048 121),Z6004,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z4423,Z7141,(R (R Z649 u93 93) u109 109)⟩,⟨(R u1 Z1672 1),(R Z5129 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2356 62),(R Z5617 u109 109),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3388,(R Z6335 u80 80),Z3388,Z3388⟩⟩,⟨⟨(R u82 Z897 82),(R Z4608 u117 117),(R Z7294 u80 80),(R u82 Z897 82)⟩,⟨Z1823,(R Z5239 u109 109),Z1823,Z1823⟩,⟨(R (R Z2582 u18 18) u52 52),(R Z5713 u117 117),(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,⟨Z3653,(R Z6726 u104 104),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3868,Z6866,(R (R Z188 u76 76) u84 84)⟩,⟨Z1187,Z4957,Z7702,Z1187⟩,⟨Z2048,Z5445,Z2048,Z2048⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R (R Z5827 u63 63) u109 109) u127 127),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),Z4203,Z7023,(R u1 Z398 1)⟩,⟨Z1464,(R (R Z5041 u63 63) u127 127),Z1464,Z1464⟩,⟨(R Z2239 u75 75),(R Z5542 u93 93),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R Z3120 u122 122),Z6068,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z677,Z4476,(R Z7176 u75 75),Z677⟩,⟨Z1723,(R Z5155 u84 84),Z1723,Z1723⟩,⟨Z2402,(R (R Z5637 u63 63) u127 127),Z2402,Z2402⟩,⟨Z3469,Z6460,Z3469,Z3469⟩⟩,⟨⟨Z958,Z4654,(R Z7356 u28 28),Z958⟩,⟨Z1859,Z5259,Z1859,Z1859⟩,⟨(R u116 Z2643 116),(R Z5739 u117 117),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3696,(R (R Z6749 u75 75) u80 80),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3757,(R Z6784 u80 80),(R u65 Z21 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z4708 u63 63) u127 127),(R (R Z7450 u28 28) u80 80),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1931,(R Z5281 u117 117),Z1931,Z1931⟩,⟨(R u116 (R Z2714 u84 84) 116),(R Z5766 u109 109),(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨Z271,Z4074,(R (R Z6912 u75 75) u104 104),Z271⟩,⟨Z1228,Z4985,(R Z7748 u28 28),Z1228⟩,⟨Z2141,Z5475,Z2141,Z2141⟩,⟨(R u57 Z2943 57),(R Z5857 u117 117),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u12 Z496 12),Z4328,Z7059,(R u12 Z496 12)⟩,⟨(R Z1579 u63 63),(R Z5090 u84 84),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2259,(R (R (R Z5576 u63 63) u93 93) u127 127),Z2259,Z2259⟩,⟨(R u126 Z3302 126),(R Z6212 u75 75),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4524 u109 109),(R (R Z7238 u28 28) u75 75),(R u7 Z725 7)⟩,⟨Z1758,(R (R Z5187 u84 84) u117 117),Z1758,Z1758⟩,⟨Z2461,(R Z5668 u117 117),Z2461,Z2461⟩,⟨Z3550,(R (R Z6549 u28 28) u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3787,Z6828,(R u1 Z40 1)⟩,⟨Z1112,(R Z4909 u84 84),Z7577,Z1112⟩,⟨(R Z1974 u104 104),(R Z5303 u117 117),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u62 Z2783 62),(R (R Z5787 u63 63) u127 127),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z321 71),Z4116,(R Z6939 u80 80),(R u71 Z321 71)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z5004 u109 109),Z7775,(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2180,(R Z5499 u117 117),Z2180,Z2180⟩,⟨(R u62 (R u57 Z2966 57) 62),Z5959,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R Z4366 u63 63) u127 127),Z7104,(R (R u12 Z569 12) u28 28)⟩,⟨Z1637,(R Z5115 u84 84),Z1637,Z1637⟩,⟨(R Z2291 u76 76),Z5601,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3337,Z6292,Z3337,Z3337⟩⟩,⟨⟨(R u1 Z825 1),Z4566,(R Z7262 u75 75),(R u1 Z825 1)⟩,⟨Z1799,(R Z5223 u93 93),Z1799,Z1799⟩,⟨(R u57 Z2509 57),(R (R Z5701 u63 63) u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3616,Z6672,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3833,(R Z6851 u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1158 71),(R Z4929 u109 109),(R Z7644 u28 28),(R u71 Z1158 71)⟩,⟨(R u71 Z2019 71),(R Z5426 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2829,(R (R Z5810 u63 63) u127 127),Z2829,Z2829⟩⟩,⟨⟨(R u7 Z338 7),(R Z4166 u84 84),(R Z6992 u28 28),(R u7 Z338 7)⟩,⟨Z1389,Z5026,(R Z7824 u104 104),Z1389⟩,⟨Z2212,(R Z5521 u93 93),Z2212,Z2212⟩,⟨(R Z3069 u127 127),Z6020,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z653,Z4445,Z7152,Z653⟩,⟨(R u65 Z1692 65),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2364 62),Z5622,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3433,Z6404,Z3433,Z3433⟩⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R (R Z4619 u63 63) u127 127),(R Z7299 u80 80),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1831,(R Z5243 u117 117),Z1831,Z1831⟩,⟨(R u82 Z2596 82),(R Z5721 u117 117),(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3661,Z6735,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3876,Z6880,(R (R Z192 u76 76) u84 84)⟩,⟨Z1197,Z4964,(R Z7713 u104 104),Z1197⟩,⟨Z2052,Z5452,Z2052,Z2052⟩,⟨(R (R Z2900 u52 52) u64 64),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4208,(R (R Z7038 u75 75) u80 80),(R u65 Z422 65)⟩,⟨Z1472,(R (R Z5050 u63 63) u127 127),Z1472,Z1472⟩,⟨Z2243,(R Z5548 u93 93),Z2243,Z2243⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6100,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z696,Z4488,(R (R Z7191 u75 75) u80 80),Z696⟩,⟨Z1729,(R (R Z5161 u84 84) u117 117),Z1729,Z1729⟩,⟨Z2414,(R (R Z5642 u63 63) u127 127),Z2414,Z2414⟩,⟨Z3498,Z6484,Z3498,Z3498⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z4669 u63 63) u127 127),(R Z7419 u80 80),(R Z967 u84 84)⟩,⟨Z1871,Z5263,Z1871,Z1871⟩,⟨(R u116 Z2647 116),(R Z5743 u117 117),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3712,(R Z6755 u75 75),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3761,(R (R Z6788 u80 80) u104 104),(R u65 Z26 65)⟩,⟨Z1086,(R (R (R Z4719 u63 63) u117 117) u127 127),(R Z7458 u80 80),Z1086⟩,⟨Z1945,(R Z5285 u109 109),Z1945,Z1945⟩,⟨(R u116 (R Z2718 u84 84) 116),Z5772,(R u116 (R Z2718 u84 84) 116),(R u116 (R Z2718 u84 84) 116)⟩⟩,⟨⟨Z291,Z4086,Z6921,Z291⟩,⟨(R Z1233 u84 84),Z4989,(R Z7753 u28 28),(R Z1233 u84 84)⟩,⟨Z2159,(R Z5482 u109 109),Z2159,Z2159⟩,⟨(R u57 Z2948 57),(R (R Z5861 u63 63) u127 127),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4338 u109 109),(R Z7069 u80 80),(R u12 Z503 12)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5097 u84 84),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2269,(R (R Z5582 u93 93) u117 117),Z2269,Z2269⟩,⟨(R u126 Z3306 126),(R Z6232 u75 75),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u12 Z759 12),(R Z4537 u117 117),(R Z7244 u75 75),(R u12 Z759 12)⟩,⟨Z1762,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1762,Z1762⟩,⟨(R Z2477 u64 64),(R Z5676 u117 117),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3579,(R Z6568 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3805,(R Z6834 u104 104),(R u65 Z63 65)⟩,⟨(R u82 Z1121 82),(R Z4914 u84 84),(R Z7591 u28 28),(R u82 Z1121 82)⟩,⟨(R u7 Z1981 7),(R Z5308 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2790 62),(R (R Z5792 u109 109) u117 117),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4120 u63 63) u127 127),Z6965,(R u71 Z326 71)⟩,⟨Z1358,Z5010,(R Z7782 u104 104),Z1358⟩,⟨(R Z2187 u122 122),(R (R (R Z5505 u63 63) u117 117) u127 127),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z3020 57),(R Z5969 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z599,(R Z4376 u93 93),Z7121,Z599⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5120 u84 84),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2310,Z5606,Z2310,Z2310⟩,⟨Z3372,(R Z6307 u80 80),Z3372,Z3372⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R (R Z4586 u63 63) u127 127),(R (R Z7273 u75 75) u104 104),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1814,(R (R Z5231 u93 93) u117 117),Z1814,Z1814⟩,⟨(R u121 Z2535 121),Z5705,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3620,Z6713,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3858,Z6856,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1167 71),Z4934,(R Z7649 u28 28),(R u71 Z1167 71)⟩,⟨Z2035,(R (R (R Z5430 u63 63) u93 93) u127 127),Z2035,Z2035⟩,⟨(R Z2850 u63 63),(R (R Z5815 u63 63) u127 127),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4185 u63 63) u84 84) u127 127),(R (R Z6996 u28 28) u104 104),(R u7 Z343 7)⟩,⟨(R Z1393 u75 75),(R Z5030 u109 109),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2220,(R Z5527 u93 93),Z2220,Z2220⟩,⟨(R (R Z3094 u28 28) u64 64),Z6040,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z660,(R (R Z4465 u63 63) u127 127),(R Z7158 u104 104),Z660⟩,⟨(R u65 Z1700 65),(R Z5142 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2386 126),(R Z5626 u109 109),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3441,Z6424,Z3441,Z3441⟩⟩,⟨⟨Z921,(R (R Z4636 u109 109) u117 117),(R Z7322 u28 28),Z921⟩,⟨(R Z1842 u52 52),Z5247,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u82 Z2605 82),(R (R Z5728 u109 109) u117 117),(R u82 Z2605 82),(R u82 Z2605 82)⟩,⟨Z3672,Z6740,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3881,Z6889,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1201,(R Z4968 u93 93),Z7727,Z1201⟩,⟨Z2083,Z5458,Z2083,Z2083⟩,⟨(R u116 Z2909 116),(R Z5839 u117 117),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨Z440,(R Z4239 u117 117),(R Z7044 u75 75),Z440⟩,⟨(R u62 Z1515 62),Z5054,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2247,(R Z5557 u93 93),Z2247,Z2247⟩,⟨(R u62 Z3191 62),(R Z6112 u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z703 u94 94),Z4494,(R (R Z7196 u75 75) u80 80),(R Z703 u94 94)⟩,⟨Z1739,(R (R Z5165 u84 84) u109 109),Z1739,Z1739⟩,⟨(R Z2427 u63 63),(R (R (R Z5649 u63 63) u117 117) u127 127),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3506,Z6497,Z3506,Z3506⟩⟩,⟨⟨(R (R (R Z992 u18 18) u28 28) u52 52),Z4674,(R Z7433 u80 80),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨Z1893,(R (R Z5267 u63 63) u127 127),Z1893,Z1893⟩,⟨Z2658,(R (R (R Z5749 u63 63) u117 117) u127 127),Z2658,Z2658⟩,⟨Z3718,(R (R Z6759 u75 75) u104 104),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3775,(R Z6808 u28 28),(R u65 Z30 65)⟩,⟨(R Z1099 u18 18),(R (R Z4728 u63 63) u127 127),(R Z7465 u80 80),(R Z1099 u18 18)⟩,⟨Z1956,(R Z5294 u117 117),Z1956,Z1956⟩,⟨Z2740,Z5777,Z2740,Z2740⟩⟩,⟨⟨Z295,Z4094,Z6925,Z295⟩,⟨(R u121 (R u90 Z1265 90) 121),Z4993,(R (R Z7760 u28 28) u104 104),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2164,Z5488,Z2164,Z2164⟩,⟨(R u121 Z2957 121),(R (R Z5867 u63 63) u127 127),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u12 Z550 12),Z4346,(R Z7073 u80 80),(R u12 Z550 12)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5103 u84 84) u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2274,Z5588,Z2274,Z2274⟩,⟨Z3319,Z6248,Z3319,Z3319⟩⟩,⟨⟨(R u12 Z771 12),Z4546,(R (R Z7250 u28 28) u75 75),(R u12 Z771 12)⟩,⟨Z1773,Z5212,Z1773,Z1773⟩,⟨Z2486,(R Z5685 u109 109),Z2486,Z2486⟩,⟨Z3594,Z6592,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3823,(R Z6841 u28 28),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u7 Z1137 7),(R (R (R Z4920 u63 63) u84 84) u127 127),Z7601,(R u7 Z1137 7)⟩,⟨(R u7 Z1990 7),(R (R Z5312 u63 63) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2813 126),Z5796,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4136 u84 84) u93 93),Z6975,(R u71 Z330 71)⟩,⟨(R Z1364 u28 28),Z5014,Z7793,(R Z1364 u28 28)⟩,⟨Z2196,(R Z5509 u93 93),Z2196,Z2196⟩,⟨(R u57 Z3033 57),Z5988,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z623,(R Z4416 u93 93),(R Z7130 u28 28),Z623⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z5125 u84 84),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2320,(R Z5613 u117 117),Z2320,Z2320⟩,⟨Z3382,(R Z6324 u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z853 65),Z4594,(R (R Z7283 u75 75) u104 104),(R u65 Z853 65)⟩,⟨Z1818,Z5235,Z1818,Z1818⟩,⟨(R u121 Z2548 121),(R Z5709 u109 109),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3644,(R Z6721 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3862,Z6860,(R u12 Z158 12)⟩,⟨(R u71 Z1174 71),Z4953,(R Z7693 u28 28),(R u71 Z1174 71)⟩,⟨Z2042,Z5437,Z2042,Z2042⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z5820 u109 109),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z366 71),Z4195,(R Z7004 u104 104),(R u71 Z366 71)⟩,⟨(R u90 Z1433 90),Z5036,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2232,(R Z5536 u93 93),Z2232,Z2232⟩,⟨(R u116 Z3114 116),Z6056,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z666,Z4471,Z7167,Z666⟩,⟨Z1706,(R Z5148 u84 84),Z1706,Z1706⟩,⟨(R u126 Z2393 126),Z5633,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3452,Z6440,Z3452,Z3452⟩⟩,⟨⟨Z932,(R (R (R Z4646 u63 63) u109 109) u127 127),(R Z7338 u104 104),Z932⟩,⟨(R u116 Z1847 116),Z5255,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2635 u52 52),(R Z5734 u117 117),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3689,Z6744,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3947,(R Z6896 u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1206,(R Z4976 u93 93),(R Z7737 u28 28),Z1206⟩,⟨(R u57 Z2095 57),Z5467,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2928 u104 104),Z5845,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4249 u63 63) u127 127),(R (R Z7048 u75 75) u104 104),(R u90 Z472 90)⟩,⟨Z1554,(R (R Z5059 u84 84) u93 93),Z1554,Z1554⟩,⟨(R u12 Z2251 12),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u126 Z3195 126),(R Z6172 u75 75),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4509 u63 63) u127 127),(R (R Z7217 u28 28) u75 75),(R u7 Z710 7)⟩,⟨Z1746,(R (R Z5174 u84 84) u117 117),Z1746,Z1746⟩,⟨(R Z2449 u109 109),(R Z5655 u109 109),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3515,(R Z6516 u104 104),Z3515,Z3515⟩⟩,⟨⟨Z1032,(R (R Z4689 u63 63) u127 127),(R (R Z7439 u80 80) u104 104),Z1032⟩,⟨(R Z1920 u117 117),Z5271,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u116 Z2695 116),(R Z5753 u109 109),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3735,(R Z6764 u80 80),Z3735,Z3735⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36976 ok36976)
