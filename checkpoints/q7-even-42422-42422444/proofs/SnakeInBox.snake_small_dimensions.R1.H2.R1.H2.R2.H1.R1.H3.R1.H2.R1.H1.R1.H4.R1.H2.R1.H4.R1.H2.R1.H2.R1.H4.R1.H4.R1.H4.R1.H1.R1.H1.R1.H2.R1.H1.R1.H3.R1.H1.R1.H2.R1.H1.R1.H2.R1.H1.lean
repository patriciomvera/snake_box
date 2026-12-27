import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s36427 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277151) (lf 8191029983444245594120) (lf 90117)) (node (lf 57727112241161) (lf 819740897981153308) (lf 57727112241161) (lf 57727112241161)) (node (lf 927853687049044106) (lf 918834384642457654) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 66528037642313) (lf 13691076684) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 24740957921293) (lf 85771235967004) (lf 855760899175383052) (lf 24740957921293)) (node (lf 1499315) (lf 8265105201110486532124) (lf 1499315) (lf 1499315)) (node (lf 14430134419) (lf 126456051843126) (lf 14430134419) (lf 14430134419)) (node (lf 13577312605488510992432) (lf 8855473106447699329120) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14295408787) (lf 9328869434) (lf 130854232637476) (lf 14295408787)) (node (lf 105565935550622) (lf 1026930672914726952) (lf 105565935550622) (lf 105565935550622)) (node (lf 14564384969) (lf 16643981370) (lf 14564384969) (lf 14564384969)) (node (lf 761917) (lf 1130485979774369812) (lf 761917) (lf 761917))) (node (node (lf 1302559) (lf 14362435670) (lf 1044946176573243466) (lf 1302559)) (node (lf 8412670172896167501956) (lf 963864884029112364) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1153045214564942040) (lf 954873078205808712) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3227943) (lf 1130514568553513002) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597575) (lf 3359083) (lf 7305658325498614562824) (lf 1597575)) (node (lf 26941055131685) (lf 85767947239452) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062970472097464516) (lf 105565330604086) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1117020816129425608) (lf 8486511196778003169364) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7527046280383705464964) (lf 9328869416) (lf 7305793440084505690132) (lf 7527046280383705464964)) (node (lf 11437512784544503578646) (lf 8855464061865049227292) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 990910679573217428) (lf 12885426234) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 811091) (lf 1080990361923174502) (lf 811091) (lf 811091))) (node (node (lf 1237141) (lf 1116998270033264704) (lf 909828290939273254) (lf 1237141)) (node (lf 17248559289) (lf 116555346772008) (lf 17248559289) (lf 17248559289)) (node (lf 52232909905947) (lf 918839884214009920) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195139) (lf 1130511268676403222) (lf 3195139) (lf 3195139))) (node (node (lf 14966841503) (lf 15033524320) (lf 7969903275824812474438) (lf 14966841503)) (node (lf 127008023044291) (lf 864785693569187884) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108474425541) (lf 1008916274808094792) (lf 128108474425541) (lf 128108474425541)) (node (lf 3522871) (lf 104465953677374) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483200005) (lf 3424633) (lf 972878683709308936) (lf 2483200005)) (node (lf 3288719399) (lf 864776897476165660) (lf 3288719399) (lf 3288719399)) (node (lf 7449862223) (lf 8486421108292781178934) (lf 7449862223) (lf 7449862223)) (node (lf 7315742797) (lf 136353669906516) (lf 7315742797) (lf 7315742797))) (node (node (lf 1695903) (lf 900814492534374444) (lf 7969885235038023893014) (lf 1695903)) (node (lf 16711622839) (lf 1080958476085461032) (lf 16711622839) (lf 16711622839)) (node (lf 122610110881991) (lf 1080976068271767610) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121147495) (lf 138002266234954) (lf 8121147495) (lf 8121147495))) (node (node (lf 1777801) (lf 1117002668079775816) (lf 828759099868315690) (lf 1777801)) (node (lf 15235342531) (lf 15033172008) (lf 15235342531) (lf 15235342531)) (node (lf 6241755165) (lf 8486466149786613104704) (lf 6241755165) (lf 6241755165)) (node (lf 3260681) (lf 1130522264061280282) (lf 3260681) (lf 3260681))) (node (node (lf 2885984291) (lf 1138794) (lf 2885984291) (lf 2885984291)) (node (lf 5973286981) (lf 112161729380396) (lf 5973286981) (lf 5973286981)) (node (lf 108203214782563847118798918) (lf 7896161338824648720460) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162439) (lf 1130534361507938372) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1188989885118226436) (lf 100064618266635) (lf 8191246156226359771144) (lf 1188989885118226436)) (node (lf 91880723694654925561987088) (lf 918820091930968092) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12396716463577138528272) (lf 9150548930943806783542) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 13503521126143666798638) (lf 136353804124246) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1543675923) (lf 100064886997046) (lf 765703198936973348) (lf 1543675923)) (node (lf 4094124077) (lf 6040272936) (lf 4094124077) (lf 4094124077)) (node (lf 53332287348809) (lf 125351037190202) (lf 53332287348809) (lf 53332287348809)) (node (lf 1693419988130267224) (lf 1130531058946473992) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 86871888846986) (lf 1008922874092453972) (lf 8560262124484747264048) (lf 86871888846986)) (node (lf 125907840311491) (lf 819749694074175532) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025162959) (lf 8855473088855513284672) (lf 123710025162959) (lf 123710025162959)) (node (lf 3162391) (lf 1130496976098770982) (lf 3162391) (lf 3162391))) (node (node (lf 56628540153895) (lf 1080949679992406044) (lf 56628540153895) (lf 56628540153895)) (node (lf 972888033719779464) (lf 9150593961442522431532) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1908841) (lf 1080976068271882316) (lf 1908841) (lf 1908841)) (node (lf 3342673) (lf 828739306377019400) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 286739) (lf 3490145) (lf 7305604282303086018568) (lf 286739)) (node (lf 1400875) (lf 7822239228152575868956) (lf 1400875) (lf 1400875)) (node (lf 113263322349706) (lf 1008906378532044854) (lf 113263322349706) (lf 113263322349706)) (node (lf 132506789404901) (lf 8265105231896812109908) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 81000833945388945089052676) (lf 10470121500) (lf 7305658327697637818380) (lf 81000833945388945089052676)) (node (lf 1507506) (lf 117658213859356) (lf 1507506) (lf 1507506)) (node (lf 48933972254741) (lf 136351656640566) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507057856689) (lf 9150666047623862812768) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14295408773) (lf 136348770959418) (lf 1071975465952673828) (lf 14295408773)) (node (lf 12819284126) (lf 13422362664) (lf 12819284126) (lf 12819284126)) (node (lf 15101272277) (lf 900825484630753344) (lf 15101272277) (lf 15101272277)) (node (lf 2056413) (lf 1130507970007253012) (lf 2056413) (lf 2056413))) (node (node (lf 4228112407) (lf 9329000538) (lf 1044957171689521246) (lf 4228112407)) (node (lf 12027664488512367419458) (lf 1035922479140782124) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 15504023779) (lf 9150539933640156676168) (lf 15504023779) (lf 15504023779)) (node (lf 3195179) (lf 1130534359763107882) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335443) (lf 3285391) (lf 828755799051681800) (lf 1335443)) (node (lf 24741897609229) (lf 85769020981276) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854107422429315212) (lf 900819987072614454) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 61030211084331) (lf 123159530176596) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 385055) (lf 126453166161960) (lf 7010456384819777716246) (lf 385055)) (node (lf 105015642742935) (lf 1116978477548781596) (lf 105015642742935) (lf 105015642742935)) (node (lf 1761367) (lf 1008916274136809530) (lf 1761367) (lf 1761367)) (node (lf 2023635) (lf 136354877866086) (lf 2023635) (lf 2023635))) (node (node (lf 1515671) (lf 954873081225707592) (lf 1071957877524906022) (lf 1515671)) (node (lf 4765294659) (lf 1008923970718318632) (lf 4765294659) (lf 4765294659)) (node (lf 104576584825608357357961242) (lf 7896161332227578953792) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3285391) (lf 1130531059885998102) (lf 3285391) (lf 3285391))) (node (node (lf 1581215) (lf 1080989264223535204) (lf 8560289158177139441734) (lf 1581215)) (node (lf 8486466154191170060422) (lf 7527172396562072010796) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 127558718603460) (lf 1026930673317609544) (lf 127558718603460) (lf 127558718603460)) (node (lf 3506491) (lf 138003608961118) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10000343173) (lf 3539321) (lf 7231979435594699227144) (lf 10000343173)) (node (lf 4228243499) (lf 7527172387765978988572) (lf 4228243499) (lf 4228243499)) (node (lf 14966972615) (lf 954863182601158710) (lf 14966972615) (lf 14966972615)) (node (lf 7584194605) (lf 8412724221582542372950) (lf 7584194605) (lf 7584194605))) (node (node (lf 3288473613) (lf 1080958477897957420) (lf 7305658335394219212826) (lf 3288473613)) (node (lf 16711688377) (lf 918834384642424872) (lf 16711688377) (lf 16711688377)) (node (lf 122609976631495) (lf 1008922871206674490) (lf 122609976631495) (lf 122609976631495)) (node (lf 7986798647) (lf 1130485978969063432) (lf 7986798647) (lf 7986798647))) (node (node (lf 1269787) (lf 1008918475777507404) (lf 891813892698193962) (lf 1269787)) (node (lf 55531042021443) (lf 1117018059967332392) (lf 55531042021443) (lf 55531042021443)) (node (lf 14832804045) (lf 1026926274868363328) (lf 14832804045) (lf 14832804045)) (node (lf 3195149) (lf 137999849668644) (lf 3195149) (lf 3195149))) (node (node (lf 6644129827) (lf 16644104312) (lf 6644129827) (lf 6644129827)) (node (lf 7047159881) (lf 954857686116761644) (lf 7047159881) (lf 7047159881)) (node (lf 131407277777095) (lf 8486457149184428113996) (lf 131407277777095) (lf 131407277777095)) (node (lf 3293511) (lf 1130531063107223622) (lf 3293511) (lf 3293511)))) (node (node (node (lf 900799099506311300) (lf 774704907143184412) (lf 8191264170624869285896) (lf 900799099506311300)) (node (lf 91882494649641645356941328) (lf 8855355975473992138780) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1728595) (lf 1035927976699183158) (lf 1728595) (lf 1728595)) (node (lf 16108085478) (lf 15301640282) (lf 16108085478) (lf 16108085478))) (node (node (lf 10403094675) (lf 100064887128118) (lf 972868784883023908) (lf 10403094675)) (node (lf 4094009373) (lf 918839882200645672) (lf 4094009373) (lf 4094009373)) (node (lf 66526963769429) (lf 1026943867054456890) (lf 66526963769429) (lf 66526963769429)) (node (lf 1153058410315186360) (lf 137998104821772) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 15944730714125) (lf 1080980468130512980) (lf 972881985465417790) (lf 15944730714125)) (node (lf 125908377215173) (lf 7822239236948668891180) (lf 125908377215173) (lf 125908377215173)) (node (lf 123160269275294) (lf 9150666030031676768320) (lf 123160269275294) (lf 123160269275294)) (node (lf 3293463) (lf 1130511269750145062) (lf 3293463) (lf 3293463))) (node (node (lf 10847144912193109426215) (lf 7084324429206577840156) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 1663051) (lf 9150611975841031946284) (lf 1663051) (lf 1663051)) (node (lf 57731273498665) (lf 1008918473831350348) (lf 57731273498665) (lf 57731273498665)) (node (lf 3424597) (lf 7969624018563054534664) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1106053) (lf 3424613) (lf 101164196855816) (lf 1106053)) (node (lf 90067113590792198824411146) (lf 8412535038512355262492) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 42336231399437) (lf 1080963973643714614) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789404873) (lf 8855401042256591503444) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 112710479126669) (lf 105562444922920) (lf 7969759128750899150860) (lf 112710479126669)) (node (lf 1499191) (lf 1080949679992815644) (lf 1499191) (lf 1499191)) (node (lf 102762974726246480931749908) (lf 963875879145439290) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1153054011731837104) (lf 9150621013826612281444) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14295408773) (lf 918839886428602432) (lf 8560054953404329705510) (lf 14295408773)) (node (lf 175926223028284) (lf 112157300195368) (lf 175926223028284) (lf 175926223028284)) (node (lf 136904298930377) (lf 9150485886046581620800) (lf 136904298930377) (lf 136904298930377)) (node (lf 140754267504860) (lf 1130534358286712852) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 1302679) (lf 1138778) (lf 7969876249829001691198) (lf 1302679)) (node (lf 113812943986883) (lf 11543199788) (lf 113812943986883) (lf 113812943986883)) (node (lf 15504007331) (lf 963880278534307912) (lf 15504007331) (lf 15504007331)) (node (lf 3457325) (lf 1130511270421233712) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1089541) (lf 3457393) (lf 8191120055436793167880) (lf 1089541)) (node (lf 90673421238059478307651620) (lf 7379562406379015110684) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 647239) (lf 8855337975369133785142) (lf 647239) (lf 647239)) (node (lf 61030076604459) (lf 125358553464916) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187979) (lf 131950724382760) (lf 6494019608349008805910) (lf 1187979)) (node (lf 9076626847213796245654) (lf 819749693805658152) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232641470535) (lf 13422362682) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056371) (lf 136355548954736) (lf 2056371) (lf 2056371))) (node (node (lf 14564139159) (lf 1008916277022687304) (lf 8560145025396877279270) (lf 14564139159)) (node (lf 5570617411) (lf 14362001448) (lf 5570617411) (lf 5570617411)) (node (lf 6241869909) (lf 8486457142587358347328) (lf 6241869909) (lf 6241869909)) (node (lf 3449251) (lf 765696606900404250) (lf 3449251) (lf 3449251))) (node (node (lf 12953297041) (lf 126453166194790) (lf 12953297041) (lf 12953297041)) (node (lf 4899528773) (lf 7822338316140471222316) (lf 4899528773) (lf 4899528773)) (node (lf 61029942616135) (lf 9150620998433449492552) (lf 61029942616135) (lf 61029942616135)) (node (lf 3350935) (lf 1130514569895690302) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3391869) (lf 8191210127429340741640) (lf 13221666949)) (node (lf 7449600047) (lf 8265042150715703230492) (lf 7449600047) (lf 7449600047)) (node (lf 6510207049) (lf 8855392018564662329398) (lf 6510207049) (lf 6510207049)) (node (lf 16175177957) (lf 9150593984532266614870) (lf 16175177957) (lf 16175177957))) (node (node (lf 401425) (lf 864791193341919286) (lf 7969759136447480545306) (lf 401425)) (node (lf 34638576115755) (lf 1026920777309929512) (lf 34638576115755) (lf 34638576115755)) (node (lf 9076798002144061571222) (lf 1080980466318344250) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130743) (lf 1130496974085505032) (lf 16712130743) (lf 16712130743))) (node (node (lf 50029859659795) (lf 1080976070084001868) (lf 7453340383171314171946) (lf 50029859659795)) (node (lf 55531042086981) (lf 1117019159478976552) (lf 55531042086981) (lf 55531042086981)) (node (lf 1826911) (lf 8486511185782886891584) (lf 1826911) (lf 1826911)) (node (lf 3162383) (lf 104461859536932) (lf 3162383) (lf 3162383))) (node (node (lf 12013887651) (lf 85765799608348) (lf 12013887651) (lf 12013887651)) (node (lf 119310502125765) (lf 8412679162496524402732) (lf 119310502125765) (lf 119310502125765)) (node (lf 135805726941383) (lf 963882476483821644) (lf 135805726941383) (lf 135805726941383)) (node (lf 3195211) (lf 1130534361910591562) (lf 3195211) (lf 3195211)))) (node (node (node (lf 352267) (lf 864776899690758172) (lf 8781623031379431981064) (lf 352267)) (node (lf 105564995944592) (lf 954848888949997596) (lf 105564995944592) (lf 105564995944592)) (node (lf 6107619411) (lf 8855446061760190873654) (lf 6107619411) (lf 6107619411)) (node (lf 16040902862) (lf 131948912394330) (lf 16040902862) (lf 16040902862))) (node (node (lf 46731190509587) (lf 12214919222) (lf 972870983906312228) (lf 46731190509587)) (node (lf 35738356211759) (lf 1035933474257109032) (lf 35738356211759) (lf 35738356211759)) (node (lf 123709622509781) (lf 125351439925306) (lf 123709622509781) (lf 123709622509781)) (node (lf 2056315) (lf 1130507969470382092) (lf 2056315) (lf 2056315))) (node (node (lf 10478164998020038606860) (lf 1008923973335646294) (lf 891820490707484740) (lf 10478164998020038606860)) (node (lf 117111747289221) (lf 8412535047308448284716) (lf 117111747289221) (lf 117111747289221)) (node (lf 6510338141) (lf 7896125307828606435400) (lf 6510338141) (lf 6510338141)) (node (lf 3244315) (lf 1130525563401519142) (lf 3244315) (lf 3244315))) (node (node (lf 1035927981061849222) (lf 7895981168451274506268) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 58829979639883) (lf 126455380754476) (lf 58829979639883) (lf 58829979639883)) (node (lf 66527500754985) (lf 1026932872340865100) (lf 66527500754985) (lf 66527500754985)) (node (lf 3424599) (lf 7305577260705321746440) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597573) (lf 3359079) (lf 999873890375467016) (lf 1597573)) (node (lf 11544125578) (lf 900805692213379100) (lf 11544125578) (lf 11544125578)) (node (lf 121509793849541) (lf 7822284278442500816950) (lf 121509793849541) (lf 121509793849541)) (node (lf 136904835899593) (lf 116555346821204) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 112711552835717) (lf 112159514787880) (lf 7969885229540465754124) (lf 112711552835717)) (node (lf 34638307581975) (lf 1008892085552283676) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510599237781) (lf 1035933474257109050) (lf 121510599237781) (lf 121510599237781)) (node (lf 974947) (lf 15301689444) (lf 974947) (lf 974947))) (node (node (lf 10256777044239291965458) (lf 1026926277485690944) (lf 7969786164642314584102) (lf 10256777044239291965458)) (node (lf 12953575609) (lf 963886874261880872) (lf 12953575609) (lf 12953575609)) (node (lf 9150593986187843240136) (lf 918839883140268096) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 17248952545) (lf 1130496975025029142) (lf 17248952545) (lf 17248952545))) (node (node (lf 12819095707) (lf 1080987064931844192) (lf 8560181070686570725444) (lf 12819095707)) (node (lf 127007486189767) (lf 7896071249239915102252) (lf 127007486189767) (lf 127007486189767)) (node (lf 107598678076773038304280612) (lf 109958277054536) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309873) (lf 1130525564072607792) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630585349) (lf 3473779) (lf 855785093397463048) (lf 4630585349)) (node (lf 1062946280693907596) (lf 864776896402423836) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6375989323) (lf 7896125297933001785398) (lf 6375989323) (lf 6375989323)) (node (lf 109412288167125515646877738) (lf 1117009263874359380) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1302667) (lf 819749693805658123) (lf 891813891356016662) (lf 1302667)) (node (lf 1515703) (lf 963864884028997672) (lf 1515703) (lf 1515703)) (node (lf 65427317907479) (lf 1008918473160097850) (lf 65427317907479) (lf 65427317907479)) (node (lf 1126035161941164210) (lf 138000521404464) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 12416360585) (lf 109960491778120) (lf 8560181054193896308774) (lf 12416360585)) (node (lf 14161584323) (lf 1026943867054456872) (lf 14161584323) (lf 14161584323)) (node (lf 6510321741) (lf 116561118134336) (lf 6510321741) (lf 6510321741)) (node (lf 3383707) (lf 1130507970409906202) (lf 3383707) (lf 3383707))) (node (node (lf 1843393) (lf 15435874315) (lf 1843393) (lf 1843393)) (node (lf 7047028807) (lf 8486421102795223040044) (lf 7047028807) (lf 7047028807)) (node (lf 61029808365607) (lf 13422641224) (lf 61029808365607) (lf 61029808365607)) (node (lf 3522881) (lf 1130534361105285182) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1368199) (lf 3506557) (lf 8191237149027105013768) (lf 1368199)) (node (lf 62125695672361) (lf 9150485866255372320796) (lf 62125695672361) (lf 62125695672361)) (node (lf 7584096333) (lf 8265105215404137693238) (lf 7584096333) (lf 7584096333)) (node (lf 15906676909) (lf 8855473100950141190230) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187977) (lf 954863185621057590) (lf 999900282681540634) (lf 1187977)) (node (lf 94905178124558541550665770) (lf 1116992771199516712) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1777753) (lf 1026938369496236090) (lf 1777753) (lf 1777753)) (node (lf 2039929) (lf 1130512367248523272) (lf 2039929) (lf 2039929))) (node (node (lf 85232590831888008332066826) (lf 963886877550231636) (lf 891813893100847152) (lf 85232590831888008332066826)) (node (lf 112713432342723) (lf 868392) (lf 112713432342723) (lf 112713432342723)) (node (lf 52232909938767) (lf 1026926275271098432) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293455) (lf 138002265882660) (lf 3293455) (lf 3293455))) (node (node (lf 10773096719422698307588) (lf 963856087935942684) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 128106595147913) (lf 11543461932) (lf 128106595147913) (lf 128106595147913)) (node (lf 8781695141208057757862) (lf 117661435084876) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3490125) (lf 1130534363252768862) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1400971) (lf 954848892238331932) (lf 6125012663782550487052) (lf 1400971)) (node (lf 131954281685136) (lf 954848890023739420) (lf 131954281685136) (lf 131954281685136)) (node (lf 14430150867) (lf 8855464076158700388406) (lf 14430150867) (lf 14430150867)) (node (lf 7584211049) (lf 8486529217773582450784) (lf 7584211049) (lf 7584211049))) (node (node (lf 1220755) (lf 112159514787898) (lf 108863999754276) (lf 1220755)) (node (lf 96111964126363120197550110) (lf 918844280247222312) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123709622509769) (lf 15435874362) (lf 123709622509769) (lf 123709622509769)) (node (lf 1007725) (lf 1130522263121756172) (lf 1007725) (lf 1007725))) (node (node (lf 86322065875085) (lf 117657073172566) (lf 972886383511928902) (lf 86322065875085)) (node (lf 7822338331541218279556) (lf 100067101294636) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15101321433) (lf 918844282260521032) (lf 15101321433) (lf 15101321433)) (node (lf 3522845) (lf 138001058709546) (lf 3522845) (lf 3522845))) (node (node (lf 22542605918217) (lf 774704904928591900) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291233317385855918090) (lf 131952938975276) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129454227497) (lf 1035940071595622476) (lf 62129454227497) (lf 62129454227497)) (node (lf 3391835) (lf 7010438362724686807048) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 6125012661583527231496) (lf 155653)) (node (lf 26940786647049) (lf 7084369465202851627036) (lf 26940786647049) (lf 26940786647049)) (node (lf 927853687049044106) (lf 954863182198292534) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 66528037642281) (lf 9150666036628746534988) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 42334217707533) (lf 1080949681804935196) (lf 972854491231846412) (lf 42334217707533)) (node (lf 1466531) (lf 8412679153700431380508) (lf 1466531) (lf 1466531)) (node (lf 1744981) (lf 1080963973644107830) (lf 1744981) (lf 1744981)) (node (lf 141303419363561) (lf 126458870415456) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1286293) (lf 125353654517818) (lf 882809985133166628) (lf 1286293)) (node (lf 12886466742) (lf 1035937872303685672) (lf 12886466742) (lf 12886466742)) (node (lf 16711885015) (lf 7527172407557188288576) (lf 16711885015) (lf 16711885015)) (node (lf 14020074998952721350716) (lf 1130494775867523092) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 2080595991) (lf 123154631229530) (lf 999917876880851032) (lf 2080595991)) (node (lf 1630279) (lf 94564040261676) (lf 1630279) (lf 1630279)) (node (lf 6913040483) (lf 8265096218100487585864) (lf 6913040483) (lf 6913040483)) (node (lf 3260711) (lf 1130522265135022122) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1204363) (lf 3391851) (lf 7969741112153366380552) (lf 1204363)) (node (lf 33538393350187) (lf 1008892084880883740) (lf 33538393350187) (lf 33538393350187)) (node (lf 990904631520952460) (lf 7527172402059630149686) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1117024664621465800) (lf 1008922871877861460) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 7527046286980976582794) (lf 123154362794024) (lf 7969885233938512265236) (lf 7527046286980976582794)) (node (lf 105015777091751) (lf 125354795368476) (lf 105015777091751) (lf 105015777091751)) (node (lf 972894631594852500) (lf 918844280247222330) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 111830139851395718072385586) (lf 15435907174) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10134659209) (lf 12886007872) (lf 972878685722574886) (lf 10134659209)) (node (lf 17248559281) (lf 1080980466318344232) (lf 17248559281) (lf 17248559281)) (node (lf 52232909840411) (lf 8855355995265201438784) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227907) (lf 1130512368188047382) (lf 3227907) (lf 3227907))) (node (node (lf 1302685) (lf 1035953267681312868) (lf 8781560015069509140550) (lf 1302685)) (node (lf 127008023109831) (lf 8855301941074556616748) (lf 127008023109831) (lf 127008023109831)) (node (lf 130307766132933) (lf 9150593976835685220424) (lf 130307766132933) (lf 130307766132933)) (node (lf 3359035) (lf 138001461477438) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630683653) (lf 3449251) (lf 999900281473581064) (lf 4630683653)) (node (lf 4228259887) (lf 8855301932278463594524) (lf 4228259887) (lf 4228259887)) (node (lf 13893198023) (lf 8855355989767643299894) (lf 13893198023) (lf 13893198023)) (node (lf 7315742765) (lf 1035945568885227606) (lf 7315742765) (lf 7315742765))) (node (node (lf 927828394321723526) (lf 918828891312324652) (lf 972862187813240858) (lf 927828394321723526)) (node (lf 1581241) (lf 1116987273641295912) (lf 1581241) (lf 1581241)) (node (lf 122610110881943) (lf 13690830906) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121147479) (lf 138003608412254) (lf 8121147479) (lf 8121147479))) (node (node (lf 1777849) (lf 13422878792) (lf 7010555475006696325162) (lf 1777849)) (node (lf 8338874188302428700867) (lf 1035953265466703912) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101305045) (lf 8855401031261475225664) (lf 15101305045) (lf 15101305045)) (node (lf 3293449) (lf 1130525562596212762) (lf 3293449) (lf 3293449))) (node (node (lf 2886000675) (lf 1117024658312331376) (lf 2886000675) (lf 2886000675)) (node (lf 7047028805) (lf 7896161321232462676012) (lf 7047028805) (lf 7047028805)) (node (lf 108203214782563847118798886) (lf 954875277229064268) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211591) (lf 1130514570432561222) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9740205152083120300036) (lf 109960223064075) (lf 8560181037701221892104) (lf 9740205152083120300036)) (node (lf 91882494582086001678942224) (lf 8265060165114212745244) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12396716473472877428752) (lf 117659958689846) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 13503521126143398363182) (lf 123152416637018) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1812111379) (lf 1008906381149601846) (lf 101166210138148) (lf 1812111379)) (node (lf 4094124061) (lf 7114014760) (lf 4094124061) (lf 4094124061)) (node (lf 66526963769431) (lf 7114276922) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775456473) (lf 1130534357481406472) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 85772310036618) (lf 1035944471588290644) (lf 882809992917844030) (lf 85772310036618)) (node (lf 125908377182403) (lf 7084369473998944649260) (lf 125908377182403) (lf 125908377182403)) (node (lf 123160269340878) (lf 126456722931776) (lf 123160269340878) (lf 123160269340878)) (node (lf 3211543) (lf 1130500274633703462) (lf 3211543) (lf 3211543))) (node (node (lf 56628540137507) (lf 10469310492) (lf 56628540137507) (lf 56628540137507)) (node (lf 1044945627757707400) (lf 123156845821996) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129454243941) (lf 13690945612) (lf 62129454243941) (lf 62129454243941)) (node (lf 3342675) (lf 7010393326728413020168) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 548883) (lf 3514795) (lf 7453178234893030866952) (lf 548883)) (node (lf 58827831877675) (lf 7896026204447548293148) (lf 58827831877675) (lf 58827831877675)) (node (lf 1679437) (lf 1026920777309962294) (lf 1679437) (lf 1679437)) (node (lf 136904835916005) (lf 8412679184486756958292) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 81000834017446539126980612) (lf 94567328481320) (lf 6494019602851450667020) (lf 81000834017446539126980612)) (node (lf 12349489300) (lf 1008892084881145884) (lf 12349489300) (lf 12349489300)) (node (lf 102762974726248130400632900) (lf 900825483422728250) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419314353) (lf 131956428636256) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1745045) (lf 1105978) (lf 828755801064947750) (lf 1745045)) (node (lf 1581121) (lf 954875276826345512) (lf 1581121) (lf 1581121)) (node (lf 136903762026697) (lf 8265042170506912530496) (lf 136903762026697) (lf 136903762026697)) (node (lf 2105581) (lf 1130512368053829652) (lf 2105581) (lf 2105581))) (node (node (lf 6375596055) (lf 131950724382810) (lf 1071978769453793374) (lf 6375596055)) (node (lf 12027736546106405347394) (lf 94565114003500) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 15369789635) (lf 116561655005256) (lf 15369789635) (lf 15369789635)) (node (lf 3244331) (lf 138001058758704) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597587) (lf 3309935) (lf 7305676339897124077576) (lf 1597587)) (node (lf 59926403964941) (lf 1080949679992553500) (lf 59926403964941) (lf 59926403964941)) (node (lf 1062970472097415308) (lf 8265042165009354391606) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 59930565173291) (lf 1026937270387376212) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 647199) (lf 9060565032) (lf 8191048005539336503318) (lf 647199)) (node (lf 7010591510958326464662) (lf 10469851164) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232775721031) (lf 1026930672914726970) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023603) (lf 1117024657037197418) (lf 2023603) (lf 2023603))) (node (node (lf 1777815) (lf 963880280480464968) (lf 7305766428382346068006) (lf 1777815)) (node (lf 5033730115) (lf 1035945568885194792) (lf 5033730115) (lf 5033730115)) (node (lf 104576584816600607743361050) (lf 954868680159297600) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3318163) (lf 1130534358420930582) (lf 3318163) (lf 3318163))) (node (node (lf 1843359) (lf 1117018061242564708) (lf 8560262138778398425162) (lf 1843359)) (node (lf 8486466157489772093574) (lf 8412616112101741101100) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 129757741859012) (lf 8855464086054305038408) (lf 129757741859012) (lf 129757741859012)) (node (lf 3522875) (lf 138004682702958) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221568645) (lf 3187075) (lf 7305766411889671651336) (lf 13221568645)) (node (lf 7449468971) (lf 7822320292945868685340) (lf 7449468971) (lf 7449468971)) (node (lf 16040714439) (lf 8265096208204882935862) (lf 16040714439) (lf 16040714439)) (node (lf 7315693645) (lf 8486511197877514797142) (lf 7315693645) (lf 7315693645))) (node (node (lf 139277) (lf 1116987274916986924) (lf 8560036932408750424090) (lf 139277)) (node (lf 34638710399019) (lf 954863182198259752) (lf 34638710399019) (lf 34638710399019)) (node (lf 122609976533143) (lf 1026937269984591930) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986667575) (lf 1130488177992351752) (lf 7986667575) (lf 7986667575))) (node (node (lf 50029859676187) (lf 1008918476045942860) (lf 909828291207708714) (lf 50029859676187)) (node (lf 46734412161093) (lf 15301640232) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832803997) (lf 105560230543424) (lf 14832803997) (lf 14832803997)) (node (lf 3244301) (lf 138000118136868) (lf 3244301) (lf 3244301))) (node (node (lf 11476983971) (lf 16644137080) (lf 11476983971) (lf 11476983971)) (node (lf 5973286921) (lf 8855392013067104190508) (lf 5973286921) (lf 5973286921)) (node (lf 131407277777063) (lf 954875278302806092) (lf 131407277777063) (lf 131407277777063)) (node (lf 3342663) (lf 1130534361642156102) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1138699) (lf 819740903148535836) (lf 8560199052099731406856) (lf 1138699)) (node (lf 132504104607917) (lf 9150503880653881835548) (lf 132504104607917) (lf 132504104607917)) (node (lf 5839167571) (lf 12214550582) (lf 5839167571) (lf 5839167571)) (node (lf 131957436235982) (lf 126450951569498) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 10403111059) (lf 1080963975187660854) (lf 792726996127137828) (lf 10403111059)) (node (lf 1564735) (lf 954868679756480552) (lf 1564735) (lf 1564735)) (node (lf 66526426865737) (lf 123152416636986) (lf 66526426865737) (lf 66526426865737)) (node (lf 1153058410315055288) (lf 1130494775330652172) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 33537051025421) (lf 1117009264881107028) (lf 999903583229689918) (lf 33537051025421)) (node (lf 117111478853765) (lf 7896026213243641315372) (lf 117111478853765) (lf 117111478853765)) (node (lf 1008928926440472734) (lf 131954281152576) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3326231) (lf 1130512369261789222) (lf 3326231) (lf 3326231))) (node (node (lf 10847144912193109418018) (lf 7379472334386467536924) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 58829174317131) (lf 125355869110316) (lf 58829174317131) (lf 58829174317131)) (node (lf 66528037642343) (lf 8855446073854818779212) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473749) (lf 8190984947447971807240) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1138821) (lf 3457381) (lf 891787497707962376) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 8855256896282189807644) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7315497029) (lf 12214288438) (lf 7315497029) (lf 7315497029)) (node (lf 136904835915977) (lf 9150548947436481200212) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 112711552868493) (lf 109960223064104) (lf 7969786150348663422988) (lf 112711552868493)) (node (lf 34638307680295) (lf 10469720092) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762974726248130400518164) (lf 105559156588602) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1153054011731804336) (lf 126459138850916) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1237015) (lf 954868683447631936) (lf 8781415882289246978086) (lf 1237015)) (node (lf 175926223028272) (lf 1080976068271767592) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101272265) (lf 109964048269376) (lf 15101272265) (lf 15101272265)) (node (lf 17249018097) (lf 1130488178931875862) (lf 17249018097) (lf 17249018097))) (node (node (lf 1564831) (lf 1035951068658057312) (lf 7969885257028256448574) (lf 1564831)) (node (lf 118210990497987) (lf 7379562415175108132908) (lf 118210990497987) (lf 118210990497987)) (node (lf 1876069) (lf 9150548940839411433544) (lf 1876069) (lf 1876069)) (node (lf 3522861) (lf 1130512369932877872) (lf 3522861) (lf 3522861)))) (node (node (node (lf 872488965) (lf 3482023) (lf 8560054936911655288840) (lf 872488965)) (node (lf 97318390292621) (lf 7527136358968959959068) (lf 97318390292621) (lf 97318390292621)) (node (lf 778319) (lf 9150485880549023481910) (lf 778319) (lf 778319)) (node (lf 109412288176133265261609034) (lf 8855473099850629562452) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1187975) (lf 136348770959400) (lf 828755799991205910) (lf 1187975)) (node (lf 9076653869361651826838) (lf 94561892663336) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232641470487) (lf 954875276826345530) (lf 52232641470487) (lf 52232641470487)) (node (lf 1859795) (lf 137999045009434) (lf 1859795) (lf 1859795))) (node (node (lf 1220745) (lf 1026930675263766600) (lf 8781505954281794551846) (lf 1220745)) (node (lf 6644359235) (lf 7114276904) (lf 6644359235) (lf 6644359235)) (node (lf 6241869901) (lf 954868681233039424) (lf 6241869901) (lf 6241869901)) (node (lf 3482023) (lf 1130496975293464602) (lf 3482023) (lf 3482023))) (node (node (lf 15101075613) (lf 1080990363466727526) (lf 15101075613) (lf 15101075613)) (node (lf 57729259987013) (lf 7896125292435443646508) (lf 57729259987013) (lf 57729259987013)) (node (lf 61029942616103) (lf 126457259802696) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375425) (lf 1130522266477199422) (lf 3375425) (lf 3375425)))) (node (node (node (lf 882786900221427845) (lf 3416479) (lf 7305793433487435923464) (lf 882786900221427845)) (node (lf 1450033) (lf 8412616103305648078876) (lf 1450033) (lf 1450033)) (node (lf 6510190665) (lf 9150539923744552026166) (lf 6510190665) (lf 6510190665)) (node (lf 16175177933) (lf 123159664394326) (lf 16175177933) (lf 16175177933))) (node (node (lf 9731940489) (lf 900819990092513334) (lf 855785094605422618) (lf 9731940489)) (node (lf 34638576115739) (lf 1035927976698888232) (lf 34638576115739) (lf 34638576115739)) (node (lf 9076770979996205891734) (lf 14227767354) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577781975) (lf 1130500272620437512) (lf 16577781975) (lf 16577781975))) (node (node (lf 50031738740763) (lf 1117004866834595916) (lf 8560172049193664806954) (lf 50031738740763)) (node (lf 55531042021381) (lf 15435874344) (lf 55531042021381) (lf 55531042021381)) (node (lf 53332690034775) (lf 8855446067257749012544) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211535) (lf 138001460477988) (lf 3211535) (lf 3211535))) (node (node (lf 15235113123) (lf 864776894657396764) (lf 15235113123) (lf 15235113123)) (node (lf 128106595147973) (lf 117659287601196) (lf 128106595147973) (lf 128106595147973)) (node (lf 131407143297191) (lf 8265105227498765598796) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244363) (lf 1130525566756962392) (lf 3244363) (lf 3244363)))) (node (node (node (lf 614411) (lf 900805696441352220) (lf 8560289124092278980616) (lf 614411)) (node (lf 131954281685164) (lf 8265096193911231774748) (lf 131954281685164) (lf 131954281685164)) (node (lf 5839151123) (lf 9150593966940080570422) (lf 5839151123) (lf 5839151123)) (node (lf 1974385) (lf 868442) (lf 1974385) (lf 1974385))) (node (node (lf 46731190509573) (lf 12214255627) (lf 101166881308708) (lf 46731190509573)) (node (lf 35738356211743) (lf 105560230330408) (lf 35738356211743) (lf 35738356211743)) (node (lf 119311441764553) (lf 15301640250) (lf 119311441764553) (lf 119311441764553)) (node (lf 1007723) (lf 1130511268005314572) (lf 1007723) (lf 1007723))) (node (node (lf 10478164998020038557708) (lf 1008923973604081750) (lf 909834889216999492) (lf 10478164998020038557708)) (node (lf 125907840311429) (lf 8486322023603420708908) (lf 125907840311429) (lf 125907840311429)) (node (lf 6510338137) (lf 918844281186779208) (lf 6510338137) (lf 6510338137)) (node (lf 3293467) (lf 1130531060959739942) (lf 3293467) (lf 3293467))) (node (node (lf 126456052375686) (lf 8264916049926136627228) (lf 126456052375686) (lf 126456052375686)) (node (lf 58829979607107) (lf 1080958476085968940) (lf 58829979607107) (lf 58829979607107)) (node (lf 57731273269289) (lf 8855464088253328293964) (lf 57731273269289) (lf 57731273269289)) (node (lf 3178841) (lf 7969660047360073564168) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1138823) (lf 3408231) (lf 6272640657369000624136) (lf 1138823)) (node (lf 94569476931722) (lf 918820090991296540) (lf 94569476931722) (lf 94569476931722)) (node (lf 112713566560397) (lf 7896071254737473241142) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905372803273) (lf 1080980466318393428) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 112711552966797) (lf 116557292929064) (lf 8560262104693537964044) (lf 112711552966797)) (node (lf 65425170161703) (lf 8855446047466539712540) (lf 65425170161703) (lf 65425170161703)) (node (lf 119311307415701) (lf 105560230330426) (lf 119311307415701) (lf 119311307415701)) (node (lf 974931) (lf 9150666049822886068324) (lf 974931) (lf 974931))) (node (node (lf 14429642899) (lf 1035933476740448320) (lf 855785095410728998) (lf 14429642899)) (node (lf 12953575601) (lf 1008922871206674472) (lf 12953575601) (lf 12953575601)) (node (lf 52233044189211) (lf 8265060184905422045248) (lf 52233044189211) (lf 52233044189211)) (node (lf 17248952513) (lf 1130500273559961622) (lf 17248952513) (lf 17248952513))) (node (node (lf 14966579355) (lf 1117015861950873696) (lf 8560199085085080240196) (lf 14966579355)) (node (lf 127008023060679) (lf 8265006130714777223212) (lf 127008023060679) (lf 127008023060679)) (node (lf 107598678058756990325784612) (lf 1080973869248626760) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3359031) (lf 1130531061630828592) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409392645) (lf 3252619) (lf 882806691161735176) (lf 1409392645)) (node (lf 129753983303820) (lf 8265006121918684200988) (lf 129753983303820) (lf 129753983303820)) (node (lf 7449731147) (lf 918834385582129206) (lf 7449731147) (lf 7449731147)) (node (lf 1941613) (lf 14227947604) (lf 1941613) (lf 1941613))) (node (node (lf 1695883) (lf 819749699509993516) (lf 972878684648833046) (lf 1695883)) (node (lf 16711622839) (lf 1008900880973791272) (lf 16711622839) (lf 16711622839)) (node (lf 103367511432038939215151174) (lf 1026932871938015290) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 991349) (lf 16845832309) (lf 991349) (lf 991349))) (node (node (lf 14563844233) (lf 1080973870792310856) (lf 8781541983078813581350) (lf 14563844233)) (node (lf 15235326147) (lf 1035951066443415592) (lf 15235326147) (lf 15235326147)) (node (lf 6510321693) (lf 963875879414054976) (lf 6510321693) (lf 6510321693)) (node (lf 3178761) (lf 1130511268944838682) (lf 3178761) (lf 3178761))) (node (node (lf 1008911880251736208) (lf 15436177510) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 4899528713) (lf 918828889097732140) (lf 4899528713) (lf 4899528713)) (node (lf 65428391780423) (lf 9150666034429723279432) (lf 65428391780423) (lf 65428391780423)) (node (lf 3547567) (lf 1130512371275055172) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1630343) (lf 3539325) (lf 8560172030501967134728) (lf 1630343)) (node (lf 62126769446957) (lf 109961632350236) (lf 62126769446957) (lf 62126769446957)) (node (lf 7584096329) (lf 8412679167994082541622) (lf 7584096329) (lf 7584096329)) (node (lf 15906480301) (lf 1117010363385987158) (lf 15906480301) (lf 15906480301))) (node (node (lf 11879456905) (lf 954863185889493046) (lf 7453340374375221149722) (lf 11879456905)) (node (lf 94905178124558541550665754) (lf 12214255656) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332287348821) (lf 117654858416186) (lf 53332287348821) (lf 53332287348821)) (node (lf 13872496543863466164312) (lf 1130514566271811592) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 85232590957989897477251082) (lf 963886877818667092) (lf 972878686393663536) (lf 85232590957989897477251082)) (node (lf 117111478853827) (lf 1117024657037197352) (lf 117111478853827) (lf 117111478853827)) (node (lf 105784551419033653416149022) (lf 8855464081656258527296) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326223) (lf 138003608223780) (lf 3326223) (lf 3326223))) (node (node (lf 88255274378863047984037892) (lf 1008892084880736284) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107668906181) (lf 8412724198492798189612) (lf 128107668906181) (lf 128107668906181)) (node (lf 9076843046387410583718) (lf 1008918473160212556) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3178833) (lf 1130534363923857512) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1663115) (lf 963856091224653852) (lf 6272586616372495335436) (lf 1663115)) (node (lf 1466419) (lf 8855392004271011168284) (lf 1466419) (lf 1466419)) (node (lf 14295916739) (lf 125356540198966) (lf 14295916739) (lf 14295916739)) (node (lf 62129856913457) (lf 1026943867457142880) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14295408787) (lf 116557292929082) (lf 118759604551716) (lf 14295408787)) (node (lf 11732417495893935505438) (lf 954873077803057192) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 136904298930391) (lf 131948912394298) (lf 136904298930391) (lf 136904298930391)) (node (lf 1007709) (lf 1130525561656688652) (lf 1007709) (lf 1007709))) (node (node (lf 10537312397) (lf 1080981567373705302) (lf 999907981276201030) (lf 10537312397)) (node (lf 8412634141899923931268) (lf 864785690750566444) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17248821471) (lf 8855355999663247949896) (lf 17248821471) (lf 17248821471)) (node (lf 3178789) (lf 1130507971483648042) (lf 3178789) (lf 3178789))) (node (node (lf 57727112241189) (lf 8855211860285916020764) (lf 57727112241189) (lf 57727112241189)) (node (lf 99740291233317385788735498) (lf 136350985551916) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66527500738633) (lf 8855473095452583051340) (lf 66527500738633) (lf 66527500738633)) (node (lf 3440987) (lf 7305586267904576503816) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 286725) (lf 3408225) (lf 6272586614173472079880) (lf 286725)) (node (lf 57727112224777) (lf 7379517370382741323804) (lf 57727112224777) (lf 57727112224777)) (node (lf 113263389532298) (lf 963870381587251254) (lf 113263389532298) (lf 113263389532298)) (node (lf 62129453998121) (lf 131955086458956) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 42334217805837) (lf 1116978478823964700) (lf 828753600296828940) (lf 42334217805837)) (node (lf 1466515) (lf 8486466129995403804700) (lf 1466515) (lf 1466515)) (node (lf 51132995625029) (lf 12214681654) (lf 51132995625029) (lf 51132995625029)) (node (lf 132507192074417) (lf 1080987063388291168) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14295474325) (lf 9329000506) (lf 972886377069330468) (lf 14295474325)) (node (lf 12886466718) (lf 1080973869248479272) (lf 12886466718) (lf 12886466718)) (node (lf 123709622493385) (lf 7822320312737077985344) (lf 123709622493385) (lf 123709622493385)) (node (lf 2105595) (lf 1130496974890811412) (lf 2105595) (lf 2105595))) (node (node (lf 4228112411) (lf 125353654517850) (lf 1044953873154637912) (lf 4228112411)) (node (lf 56630687899719) (lf 1008900880973905964) (lf 56630687899719) (lf 56630687899719)) (node (lf 7181475939) (lf 8412670170690432434248) (lf 7181475939) (lf 7181475939)) (node (lf 3309863) (lf 1130525563669954602) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335435) (lf 3441003) (lf 8781397851398063046664) (lf 1335435)) (node (lf 26941055131661) (lf 1026906483658801180) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062962225558880396) (lf 7822320307239519846454) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1117024664621449416) (lf 8855446078252865290324) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 7527046286980775231620) (lf 125353654517800) (lf 6125012669280108625942) (lf 7527046286980775231620)) (node (lf 105015777091735) (lf 8855473069064303984668) (lf 105015777091735) (lf 105015777091735)) (node (lf 990909030104334484) (lf 954873077803057210) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2056439) (lf 9150666050922397696102) (lf 2056439) (lf 2056439))) (node (node (lf 14563860629) (lf 12886040640) (lf 999900283486847014) (lf 14563860629)) (node (lf 1153027620231119024) (lf 14227767336) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 50033349713947) (lf 9150503900445091135552) (lf 50033349713947) (lf 50033349713947)) (node (lf 3252619) (lf 1130514567211335702) (lf 3252619) (lf 3252619))) (node (node (lf 12953313437) (lf 1035953267949748324) (lf 8191327255104513048646) (lf 12953313437)) (node (lf 7896134315035445444742) (lf 9150449846254446313516) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1062977070778040516) (lf 123158724870216) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3391803) (lf 138001998348358) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630814725) (lf 3473785) (lf 1044936277747367944) (lf 4630814725)) (node (lf 7449485359) (lf 9150449837458353291292) (lf 7449485359) (lf 7449485359)) (node (lf 14966972619) (lf 112162400469046) (lf 14966972619) (lf 14966972619)) (node (lf 7584194661) (lf 117654858448982) (lf 7584194661) (lf 7584194661))) (node (node (lf 1187857) (lf 94567328858156) (lf 828753601236353050) (lf 1187857)) (node (lf 16711688377) (lf 11543085096) (lf 16711688377) (lf 16711688377)) (node (lf 135804250415303) (lf 963886874261880890) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147447) (lf 1130480481410842632) (lf 8121147447) (lf 8121147447))) (node (node (lf 14564139145) (lf 954875280517398604) (lf 7453277332776530870314) (lf 14564139145)) (node (lf 1613893) (lf 125351439925288) (lf 1613893) (lf 1613893)) (node (lf 15101305037) (lf 117660629778496) (lf 15101305037) (lf 15101305037)) (node (lf 3326217) (lf 1130531060154433562) (lf 3326217) (lf 3326217))) (node (node (lf 6644097059) (lf 16107233392) (lf 6644097059) (lf 6644097059)) (node (lf 4899512329) (lf 8265096202707324796972) (lf 4899512329) (lf 4899512329)) (node (lf 108203214755541699262988326) (lf 8265096220299510841420) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3227975) (lf 1130522267014070342) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1188989886728896521) (lf 112159246352395) (lf 8781541966586139164680) (lf 1188989886728896521)) (node (lf 91882494649641645491191824) (lf 8412634117704157593628) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 12396716473472877395984) (lf 1008906378532306998) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 13503516619794991923246) (lf 15033172058) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1812127763) (lf 1026920779927552054) (lf 891803990382395428) (lf 1812127763)) (node (lf 4362575917) (lf 131948912001064) (lf 4362575917) (lf 4362575917)) (node (lf 66526426882121) (lf 131948912263226) (lf 66526426882121) (lf 66526426882121)) (node (lf 136904835801273) (lf 1130485979237498892) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 86871821664394) (lf 116557561544788) (lf 891817192172601406) (lf 86871821664394)) (node (lf 117111747322053) (lf 7379517379178834346028) (lf 117111747322053) (lf 117111747322053)) (node (lf 1008928926440472734) (lf 1080969471202246720) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3227927) (lf 138001058676774) (lf 3227927) (lf 3227927))) (node (node (lf 10846928735012546469922) (lf 6715389547731715719196) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1044953874296258696) (lf 1026915280154820652) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 66527500755045) (lf 8412724216084984234060) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375445) (lf 7305541231908302716936) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548899) (lf 3375461) (lf 7969687068957837836296) (lf 548899)) (node (lf 58827831894059) (lf 819740900128636956) (lf 58827831894059) (lf 58827831894059)) (node (lf 5167996997) (lf 1035927976698921014) (lf 5167996997) (lf 5167996997)) (node (lf 128108608659657) (lf 8486466160781729382484) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 81000834017453136398098442) (lf 100064886702120) (lf 828755799320117260) (lf 81000834017453136398098442)) (node (lf 1458324) (lf 1026906483659063324) (lf 1458324) (lf 1458324)) (node (lf 102762974726248130400632852) (lf 918839882200645690) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153054011731837160) (lf 136354475212896) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10537312389) (lf 1138746) (lf 7010528451209908797478) (lf 10537312389)) (node (lf 35738356260913) (lf 112156226453544) (lf 35738356260913) (lf 35738356260913)) (node (lf 14564368585) (lf 8412616123096857378880) (lf 14564368585) (lf 14564368585)) (node (lf 2105565) (lf 1130514567077117972) (lf 2105565) (lf 2105565))) (node (node (lf 6375858207) (lf 136348770959450) (lf 1071984267011932264) (lf 6375858207)) (node (lf 12027736550504854519879) (lf 1080958476085575724) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 15369789603) (lf 8265105225299742343240) (lf 15369789603) (lf 15369789603)) (node (lf 3260715) (lf 855780694075883568) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597603) (lf 3375473) (lf 7453250292487068925960) (lf 1597603)) (node (lf 26941055082509) (lf 1116978477548388380) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 8412616117599299239990) (lf 1695823) (lf 1695823)) (node (lf 61030076801099) (lf 8855464092651374805076) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 647215) (lf 9329000488) (lf 828753600967917590) (lf 647215)) (node (lf 9076653869361651925158) (lf 131951865233436) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232775720983) (lf 1080973869248479290) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056419) (lf 16107044970) (lf 2056419) (lf 2056419))) (node (node (lf 12416376969) (lf 109960491647048) (lf 7453340380972290916390) (lf 12416376969)) (node (lf 5570601027) (lf 117654858416168) (lf 5570601027) (lf 5570601027)) (node (lf 1810525) (lf 8265096213702441074752) (lf 1810525) (lf 1810525)) (node (lf 3326211) (lf 137999044345882) (lf 3326211) (lf 3326211))) (node (node (lf 1581213) (lf 15301959780) (lf 8560289168072744091736) (lf 1581213)) (node (lf 8486466157489704943750) (lf 900814490588217388) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 129757943210180) (lf 9150611991234194735176) (lf 129757943210180) (lf 129757943210180)) (node (lf 3244351) (lf 1130511271360757822) (lf 3244351) (lf 3244351)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 7453340364479616499720) (lf 10000375941)) (node (lf 4228243495) (lf 7896107269240841109532) (lf 4228243495) (lf 4228243495)) (node (lf 16040845519) (lf 8412670160794827784246) (lf 16040845519) (lf 16040845519)) (node (lf 7315693613) (lf 1008923971389489238) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288473609) (lf 11543863340) (lf 6494019610548032061466) (lf 3288473609)) (node (lf 34638710399003) (lf 963870381587218472) (lf 34638710399003) (lf 34638710399003)) (node (lf 9076798002144061571270) (lf 1035944469373550650) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130791) (lf 137997836386312) (lf 16712130791) (lf 16712130791))) (node (node (lf 50029725442067) (lf 1035940073810214988) (lf 972878685991010346) (lf 50029725442067)) (node (lf 55530505183301) (lf 126450951569448) (lf 55530505183301) (lf 55530505183301)) (node (lf 14832738461) (lf 12885639232) (lf 14832738461) (lf 14832738461)) (node (lf 3260685) (lf 138000520839204) (lf 3260685) (lf 3260685))) (node (node (lf 12013854883) (lf 774704900767809564) (lf 12013854883) (lf 12013854883)) (node (lf 7047028745) (lf 116559775957036) (lf 7047028745) (lf 7047028745)) (node (lf 135805324288199) (lf 8855392030659290234956) (lf 135805324288199) (lf 135805324288199)) (node (lf 3457353) (lf 1130525565817438282) (lf 3457353) (lf 3457353)))) (node (node (node (lf 106507) (lf 85770967138332) (lf 8191327221019652587528) (lf 106507)) (node (lf 132503030833297) (lf 112160655638556) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107603027) (lf 8412724203990356328502) (lf 6107603027) (lf 6107603027)) (node (lf 16108085454) (lf 1080990361923141722) (lf 16108085454) (lf 16108085454))) (node (node (lf 12013723795) (lf 1080963975456096310) (lf 101166478606372) (lf 12013723795)) (node (lf 35738356244535) (lf 963875879145439272) (lf 35738356244535) (lf 35738356244535)) (node (lf 66526963769417) (lf 1080987063388209210) (lf 66526963769417) (lf 66526963769417)) (node (lf 1121531562716496056) (lf 1130496974353940492) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 33537050976269) (lf 14228185172) (lf 1044939579503476798) (lf 33537050976269)) (node (lf 125907571875973) (lf 819749696221659180) (lf 125907571875973) (lf 125907571875973)) (node (lf 122609909481630) (lf 136352327729216) (lf 122609909481630) (lf 122609909481630)) (node (lf 3162395) (lf 1130514568285077542) (lf 3162395) (lf 3162395))) (node (node (lf 100066766635142) (lf 7527046286976412385308) (lf 100066766635142) (lf 100066766635142)) (node (lf 50032947060803) (lf 1035922479409578028) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129454243881) (lf 9150593979034708475980) (lf 62129454243881) (lf 62129454243881)) (node (lf 3490133) (lf 828743704423596040) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1204357) (lf 3506533) (lf 909801896485879816) (lf 1204357)) (node (lf 90068884532267570048622602) (lf 100066027552796) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5167947789) (lf 7379562420672666271798) (lf 5167947789) (lf 5167947789)) (node (lf 136905372803301) (lf 117661971955796) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 95118293049477) (lf 109960491499560) (lf 891813890684928012) (lf 95118293049477)) (node (lf 34638307680279) (lf 8412724189696705167388) (lf 34638307680279) (lf 34638307680279)) (node (lf 117112149942421) (lf 1008911876090232890) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153054011597586608) (lf 1080989262411546724) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 1252030385236402194) (lf 105562445135936) (lf 828759099599880230) (lf 1252030385236402194)) (node (lf 175926223011888) (lf 1117004865827602472) (lf 175926223011888) (lf 175926223011888)) (node (lf 16711950553) (lf 7822338327135587500096) (lf 16711950553) (lf 16711950553)) (node (lf 17249018081) (lf 137998775910422) (lf 17249018081) (lf 17249018081))) (node (node (lf 1826975) (lf 1035951068926492768) (lf 8560262132181328658494) (lf 1826975)) (node (lf 127007083520195) (lf 7527136367765052981292) (lf 127007083520195) (lf 127007083520195)) (node (lf 59930162520133) (lf 117661166649416) (lf 59930162520133) (lf 59930162520133)) (node (lf 3178801) (lf 1130514568956166192) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1409359877) (lf 3359091) (lf 828759097586614280) (lf 1409359877)) (node (lf 96768634470540) (lf 7822284264148849655836) (lf 96768634470540) (lf 96768634470540)) (node (lf 909391) (lf 109963377180726) (lf 909391) (lf 909391)) (node (lf 109412288176133265261609002) (lf 126458065109076) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1302673) (lf 1105960) (lf 828759098526138390) (lf 1302673)) (node (lf 9076653868811560468630) (lf 864785690750451752) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65427317907527) (lf 963882476215304250) (lf 65427317907527) (lf 65427317907527)) (node (lf 1859763) (lf 137999850315814) (lf 1859763) (lf 1859763))) (node (node (lf 1515669) (lf 1035937874518523976) (lf 7453376409769309945894) (lf 1515669)) (node (lf 13356277955) (lf 131948912263208) (lf 13356277955) (lf 13356277955)) (node (lf 6241869853) (lf 8855392024062220468288) (lf 6241869853) (lf 6241869853)) (node (lf 3514795) (lf 1130500273828397082) (lf 3514795) (lf 3514795))) (node (node (lf 1581201) (lf 1080990363735162982) (lf 1581201) (lf 1581201)) (node (lf 40136939708425) (lf 8265060173910305767468) (lf 40136939708425) (lf 40136939708425)) (node (lf 57731273252903) (lf 1080973869248757832) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408193) (lf 1130525565012131902) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1122439) (lf 3441021) (lf 7453367386077380771848) (lf 1122439)) (node (lf 35737416622121) (lf 900805694495195164) (lf 35737416622121) (lf 35737416622121)) (node (lf 7583932489) (lf 116560447045686) (lf 7583932489) (lf 7583932489)) (node (lf 16175177901) (lf 8855464093750886432854) (lf 16175177901) (lf 16175177901))) (node (node (lf 1187981) (lf 900819990360948790) (lf 891813891624452122) (lf 1187981)) (node (lf 34638576050203) (lf 100062672109608) (lf 34638576050203) (lf 34638576050203)) (node (lf 9076798002144061472918) (lf 117653784674362) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781943) (lf 138001058430984) (lf 16577781943) (lf 16577781943))) (node (node (lf 50031738707987) (lf 13691314252) (lf 8781541985277836836906) (lf 50031738707987)) (node (lf 97926090784102505085681668) (lf 131948912394280) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332690001999) (lf 9150593972437638709312) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244303) (lf 138001863180324) (lf 3244303) (lf 3244303))) (node (node (lf 55528357437477) (lf 918820090991149084) (lf 55528357437477) (lf 55528357437477)) (node (lf 110514274869385) (lf 94565114265644) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870068535266394310) (lf 8412679180088710447180) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3293515) (lf 1130534362850115672) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1155211) (lf 918820095219302428) (lf 8781695088973470040072) (lf 1155211)) (node (lf 131953275011216) (lf 8412670146501176623132) (lf 131953275011216) (lf 131953275011216)) (node (lf 6107586579) (lf 123157516910646) (lf 6107586579) (lf 6107586579)) (node (lf 7584211053) (lf 16107044954) (lf 7584211053) (lf 7584211053))) (node (node (lf 1243008891726479364) (lf 12214951990) (lf 972874282441244708) (lf 1243008891726479364)) (node (lf 34638576148527) (lf 1116998268757737512) (lf 34638576148527) (lf 34638576148527)) (node (lf 136903762043093) (lf 126450951569466) (lf 136903762043093) (lf 136903762043093)) (node (lf 1007707) (lf 1130512367516958732) (lf 1007707) (lf 1007707))) (node (node (lf 10537361557) (lf 1035945571099918422) (lf 972885284000301124) (lf 10537361557)) (node (lf 125908377182341) (lf 8855256905078282829868) (lf 125908377182341) (lf 125908377182341)) (node (lf 1585320401457348696) (lf 8265060189303468556360) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3391773) (lf 1130534359494672422) (lf 3391773) (lf 3391773))) (node (node (lf 1035927981061849222) (lf 8412490002516081475612) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99739700883462732043010058) (lf 11543593004) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66528037642341) (lf 9150611993433217990732) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277145) (lf 6272568599774962565128) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1204359) (lf 3457383) (lf 828753600028393480) (lf 1204359)) (node (lf 11476942986) (lf 954848888547131420) (lf 11476942986) (lf 11476942986)) (node (lf 121509793800333) (lf 8265006136212335362102) (lf 121509793800333) (lf 121509793800333)) (node (lf 1117024664621465828) (lf 14227816532) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 6346382602072256233604) (lf 117656804573224) (lf 891813891221798932) (lf 6346382602072256233604)) (node (lf 65425170161687) (lf 123155772080156) (lf 65425170161687) (lf 65425170161687)) (node (lf 121510330671253) (lf 1080969471201902650) (lf 121510330671253) (lf 121510330671253)) (node (lf 974899) (lf 131956697071716) (lf 974899) (lf 974899))) (node (node (lf 14429905047) (lf 105562445267008) (lf 882806693175001126) (lf 14429905047)) (node (lf 12953526449) (lf 1026937269984591912) (lf 12953526449) (lf 12953526449)) (node (lf 51133398278171) (lf 8412634137495366893632) (lf 51133398278171) (lf 51133398278171)) (node (lf 3162371) (lf 138001058545686) (lf 3162371) (lf 3162371))) (node (node (lf 12819095703) (lf 1117015862219309152) (lf 8560262135479863541828) (lf 12819095703)) (node (lf 118211393151171) (lf 8412580083304722071596) (lf 118211393151171) (lf 118211393151171)) (node (lf 107598678076771388835266596) (lf 1117002666804461640) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408183) (lf 1130534360165761072) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483134469) (lf 3375481) (lf 891813890416492552) (lf 2483134469)) (node (lf 129754184654988) (lf 8412580074508629049372) (lf 129754184654988) (lf 129754184654988)) (node (lf 6375989319) (lf 8265060179407863906358) (lf 6375989319) (lf 6375989319)) (node (lf 7584194667) (lf 9150666041026793046100) (lf 7584194667) (lf 7584194667))) (node (node (lf 1302663) (lf 94567328596012) (lf 999900282413105174) (lf 1302663)) (node (lf 12953526455) (lf 1035922479140667432) (lf 12953526455) (lf 12953526455)) (node (lf 103367511405016791359471638) (lf 1035940071326974010) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 958565) (lf 138001460928574) (lf 958565) (lf 958565))) (node (node (lf 14564139157) (lf 1080973871060746312) (lf 8781559997477323096102) (lf 14564139157)) (node (lf 13624729795) (lf 1080987063388209192) (lf 13624729795) (lf 13624729795)) (node (lf 6241820749) (lf 8265105220901695832128) (lf 6241820749) (lf 6241820749)) (node (lf 3211529) (lf 1130512368456482842) (lf 3211529) (lf 3211529))) (node (node (lf 1335331) (lf 131950724382826) (lf 1335331) (lf 1335331)) (node (lf 48933166964745) (lf 8855355984270085161004) (lf 48933166964745) (lf 48933166964745)) (node (lf 65428391780391) (lf 131954818023496) (lf 65428391780391) (lf 65428391780391)) (node (lf 3178821) (lf 1130522266879852612) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1122313) (lf 3383707) (lf 7453376393276635529224) (lf 1122313)) (node (lf 35737416572945) (lf 7822338307344378200092) (lf 35737416572945) (lf 35737416572945)) (node (lf 6510157841) (lf 8486466144289054965814) (lf 6510157841) (lf 6510157841)) (node (lf 1957999) (lf 9150666042126304673878) (lf 1957999) (lf 1957999))) (node (node (lf 1450129) (lf 963870384875814966) (lf 8191210137324945391642) (lf 1450129)) (node (lf 94905178115550791936065562) (lf 105557411708968) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 48934106603593) (lf 1080981565829988410) (lf 48934106603593) (lf 48934106603593)) (node (lf 1693419988264583272) (lf 1130522262853320712) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 85232590957989897410068490) (lf 116557561413716) (lf 1044936280431722544) (lf 85232590957989897410068490)) (node (lf 125907571876035) (lf 16107044904) (lf 125907571876035) (lf 125907571876035)) (node (lf 12913153249393756454942) (lf 125357211287616) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178773) (lf 138004279394340) (lf 3178773) (lf 3178773))) (node (node (lf 10773348921001831055364) (lf 1035913683047612444) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 128106595131529) (lf 1008900881645305900) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266164902) (lf 1026932871938129996) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211601) (lf 5534653800828964536328) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1155085) (lf 85771235835932) (lf 828747003226963980) (lf 1155085)) (node (lf 3959873587) (lf 116558702215196) (lf 3959873587) (lf 3959873587)) (node (lf 14295916691) (lf 1035927976967716918) (lf 14295916691) (lf 14295916691)) (node (lf 7584210993) (lf 8855464099248444571744) (lf 7584210993) (lf 7584210993))) (node (node (lf 10537312403) (lf 116557561364538) (lf 122058139484196) (lf 10537312403)) (node (lf 11732417495893667069982) (lf 109957203165224) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101272279) (lf 868410) (lf 15101272279) (lf 15101272279)) (node (lf 893021) (lf 1130531059214909452) (lf 893021) (lf 893021))) (node (node (lf 121506572181645) (lf 1117010364392734806) (lf 1044943977549987910) (lf 121506572181645)) (node (lf 8412670170696942895236) (lf 918828887084318764) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15101305049) (lf 112163608428616) (lf 15101305049) (lf 15101305049)) (node (lf 3195173) (lf 1130511270018580522) (lf 3195173) (lf 3195173))) (node (node (lf 26940786663433) (lf 9150359765465805717532) (lf 26940786663433) (lf 26940786663433)) (node (lf 113813212455107) (lf 864791188308705334) (lf 113813212455107) (lf 113813212455107)) (node (lf 66527500738601) (lf 126457528238156) (lf 66527500738601) (lf 66527500738601)) (node (lf 3473755) (lf 7453160220494521352200) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 548869) (lf 3440993) (lf 7010456377123196321800) (lf 548869)) (node (lf 57727649128457) (lf 7527091322972686172188) (lf 57727649128457) (lf 57727649128457)) (node (lf 112163810721930) (lf 100061598400566) (lf 112163810721930) (lf 112163810721930)) (node (lf 66527500509225) (lf 136353133035596) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 80999653353768227677749252) (lf 10470088732) (lf 7010510422517748121612) (lf 80999653353768227677749252)) (node (lf 12282388643) (lf 8855401011470265925660) (lf 12282388643) (lf 12282388643)) (node (lf 51133264076869) (lf 131953610063926) (lf 51133264076869) (lf 51133264076869)) (node (lf 141303419363505) (lf 15033253984) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1220741) (lf 131950724382778) (lf 972888576092618788) (lf 1220741)) (node (lf 105565935550622) (lf 1117002666804314152) (lf 105565935550622) (lf 105565935550622)) (node (lf 136904298930389) (lf 7896107289032050409536) (lf 136904298930389) (lf 136904298930389)) (node (lf 2056429) (lf 1130500273425743892) (lf 2056429) (lf 2056429))) (node (node (lf 6375596059) (lf 126453166162010) (lf 1071975470918910040) (lf 6375596059)) (node (lf 56630687883331) (lf 1026915279751823404) (lf 56630687883331) (lf 56630687883331)) (node (lf 7181492323) (lf 954873079279550536) (lf 7181492323) (lf 7181492323)) (node (lf 3162411) (lf 1130531061228175402) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597579) (lf 3457387) (lf 6494019600652427411464) (lf 1597579)) (node (lf 59926672416811) (lf 1035913683047759900) (lf 59926672416811) (lf 59926672416811)) (node (lf 1062970472097464460) (lf 7896107283534492270646) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 61030211084363) (lf 9150593983432754987092) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 253969) (lf 126450682626059) (lf 828747003898052630) (lf 253969)) (node (lf 101717107859607) (lf 126454307012636) (lf 101717107859607) (lf 101717107859607)) (node (lf 990910679573102740) (lf 109957203165242) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 2023651) (lf 131956831289446) (lf 2023651) (lf 2023651))) (node (node (lf 1237129) (lf 918844284475113544) (lf 1044936279760633894) (lf 1237129)) (node (lf 1597507) (lf 117653784674344) (lf 1597507) (lf 1597507)) (node (lf 104576584825608357357961290) (lf 112163071557696) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3260675) (lf 1130525562327777302) (lf 3260675) (lf 3260675))) (node (node (lf 15100797085) (lf 1080989262411497483) (lf 8560262136579375169606) (lf 15100797085)) (node (lf 8486430125394151096454) (lf 105564659515436) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 129757943210210) (lf 8486529204579442917448) (lf 129757943210210) (lf 129757943210210)) (node (lf 3440955) (lf 138002266783818) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9463472261) (lf 3506553) (lf 1071957875511640072) (lf 9463472261)) (node (lf 3154468903) (lf 105563585773596) (lf 3154468903) (lf 3154468903)) (node (lf 16040714443) (lf 7896161326730020814902) (lf 16040714443) (lf 16040714443)) (node (lf 7584194637) (lf 14362034262) (lf 7584194637) (lf 7584194637))) (node (node (lf 1140957193) (lf 94567328989228) (lf 7010510430214329516058) (lf 1140957193)) (node (lf 2039993) (lf 100059450884136) (lf 2039993) (lf 2039993)) (node (lf 119311441649815) (lf 116554273030202) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798679) (lf 1130484879457419272) (lf 7986798679) (lf 7986798679))) (node (node (lf 972878684649324680) (lf 112159514902604) (lf 7969786166841337839658) (lf 972878684649324680)) (node (lf 55530505150531) (lf 1080989262411497512) (lf 55530505150531) (lf 55530505150531)) (node (lf 15101304989) (lf 1008911876090445888) (lf 15101304989) (lf 15101304989)) (node (lf 3178765) (lf 1130534358689366042) (lf 3178765) (lf 3178765))) (node (node (lf 3422904355) (lf 16107266160) (lf 3422904355) (lf 3422904355)) (node (lf 48933166948361) (lf 8412670155297269645356) (lf 48933166948361) (lf 48933166948361)) (node (lf 128108608643271) (lf 8412670172889455689804) (lf 128108608643271) (lf 128108608643271)) (node (lf 3260743) (lf 1130525565549002822) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13490004101) (lf 117656804573195) (lf 7969903241739952013320) (lf 13490004101)) (node (lf 91882494649641645491159056) (lf 918820093004709916) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 12396716473472743178256) (lf 1026920777310224438) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 132507192058063) (lf 125351439925338) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 5570256915) (lf 1035927979182309430) (lf 909818389160312868) (lf 5570256915)) (node (lf 4362575901) (lf 475176) (lf 4362575901) (lf 4362575901)) (node (lf 53332287332425) (lf 737338) (lf 53332287332425) (lf 53332287332425)) (node (lf 1153058410315186392) (lf 1130488178260787212) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1286173) (lf 1080980467862077524) (lf 909831590682116158) (lf 1286173)) (node (lf 125907840344261) (lf 7527091331768779194412) (lf 125907840344261) (lf 125907840344261)) (node (lf 123160269340830) (lf 12885770304) (lf 123160269340830) (lf 123160269340830)) (node (lf 3277079) (lf 1130507971215212582) (lf 3277079) (lf 3277079))) (node (node (lf 10847144907794660253730) (lf 774704901707366428) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 1044953874296242312) (lf 8855464070661142249516) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 57731273498697) (lf 8486511192379956658252) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391829) (lf 7453115184498247565320) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 9518817198302440800260) (lf 3391845) (lf 8191047997842755108872) (lf 9518817198302440800260)) (node (lf 58827831861283) (lf 8264961085922410414108) (lf 58827831861283) (lf 58827831861283)) (node (lf 5167996941) (lf 100062672142390) (lf 5167996941) (lf 5167996941)) (node (lf 136905372803303) (lf 963886875604074580) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 95118293082253) (lf 9328607272) (lf 7453250294686092181516) (lf 95118293082253)) (node (lf 1507476) (lf 85769021243420) (lf 1507476) (lf 1507476)) (node (lf 102762974708232082422267924) (lf 954868679756480570) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1085498367919587504) (lf 8855473108646722584676) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14295474325) (lf 900825487919087680) (lf 7305676356389798494246) (lf 14295474325)) (node (lf 1441187619047702576) (lf 1008918473160097832) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16711885013) (lf 8855337980866691924032) (lf 16711885013) (lf 16711885013)) (node (lf 1941725) (lf 1130525562193559572) (lf 1941725) (lf 1941725))) (node (node (lf 1302683) (lf 1106010) (lf 7305793463174249873470) (lf 1302683)) (node (lf 12027736550504854511682) (lf 1116987273641410604) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15504007363) (lf 8412679177889687191624) (lf 15504007363) (lf 15504007363)) (node (lf 3309867) (lf 1130507971886301232) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7158066364012550996100) (lf 3408241) (lf 7969759126551875895304) (lf 7158066364012550996100)) (node (lf 59926672416805) (lf 10469457948) (lf 59926672416805) (lf 59926672416805)) (node (lf 647243) (lf 900819988146356278) (lf 647243) (lf 647243)) (node (lf 61030076801067) (lf 9150611997831264501844) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 9961593105864873607178) (lf 131950455947304) (lf 7010510428015306260502) (lf 9961593105864873607178)) (node (lf 9076653869361651925142) (lf 136349911810076) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106488855) (lf 1117002666804314170) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056403) (lf 16643981418) (lf 2056403) (lf 2056403))) (node (node (lf 14563860617) (lf 1008916276754251848) (lf 7969849215037097885734) (lf 14563860617)) (node (lf 5033746499) (lf 1080981565829988392) (lf 5033746499) (lf 5033746499)) (node (lf 6510321755) (lf 8412670166292385923136) (lf 6510321755) (lf 6510321755)) (node (lf 3350935) (lf 1130494776270176282) (lf 3350935) (lf 3350935))) (node (node (lf 1843357) (lf 126452897759334) (lf 1843357) (lf 1843357)) (node (lf 1646665) (lf 109962706092076) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 125357748158536) (lf 1892455) (lf 1892455)) (node (lf 3277119) (lf 1130512370872401982) (lf 3277119) (lf 3277119)))) (node (node (node (lf 13221601413) (lf 3375485) (lf 7969849198544423469064) (lf 13221601413)) (node (lf 7449468967) (lf 900805693421453340) (lf 7449468967) (lf 7449468967)) (node (lf 1071978770998051014) (lf 8486457137089800208438) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7315497005) (lf 8855446079352376918102) (lf 7315497005) (lf 7315497005))) (node (node (lf 139273) (lf 100064886734902) (lf 828755800259641370) (lf 139273)) (node (lf 33539064422427) (lf 1008906378532012072) (lf 33539064422427) (lf 33539064422427)) (node (lf 8191327264458147414166) (lf 116555346772026) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130775) (lf 1130494775062216712) (lf 16712130775) (lf 16712130775))) (node (node (lf 50031738724379) (lf 112159515033676) (lf 1044936280029069354) (lf 50031738724379)) (node (lf 55531042054213) (lf 1080990361923141672) (lf 55531042054213) (lf 55531042054213)) (node (lf 1008927826794610844) (lf 8412724209487914467392) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3326221) (lf 16845832228) (lf 3326221) (lf 3326221))) (node (node (lf 15235080355) (lf 819740897712603164) (lf 15235080355) (lf 15235080355)) (node (lf 99135754527523827993837576) (lf 8265105209906579554348) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 128108608413863) (lf 116561923440716) (lf 128108608413863) (lf 128108608413863)) (node (lf 3162443) (lf 1130531063375659082) (lf 3162443) (lf 3162443)))) (node (node (node (lf 221195) (lf 85771235573788) (lf 8560262102494514708488) (lf 221195)) (node (lf 132504104607889) (lf 7896161312436369653788) (lf 132504104607889) (lf 132504104607889)) (node (lf 5704933395) (lf 8486511180285328752694) (lf 5704933395) (lf 5704933395)) (node (lf 131957436235982) (lf 15435874394) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1220629) (lf 1116992772475125814) (lf 891806189405683748) (lf 1220629)) (node (lf 35738356244527) (lf 1008911876090232872) (lf 35738356244527) (lf 35738356244527)) (node (lf 12691900407449987498056) (lf 15033172026) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1153058409375531192) (lf 1130500272888872972) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 10478164998020038606868) (lf 117656804606038) (lf 1071961177267748926) (lf 10478164998020038606868)) (node (lf 125908377247941) (lf 8264961094718503436332) (lf 125908377247941) (lf 125908377247941)) (node (lf 1843297) (lf 7822338331533634011208) (lf 1843297) (lf 1843297)) (node (lf 3195163) (lf 1130522264866586662) (lf 3195163) (lf 3195163))) (node (node (lf 126455045701766) (lf 7822194192156302082076) (lf 126455045701766) (lf 126455045701766)) (node (lf 58829979623499) (lf 8855473077860397006892) (lf 58829979623499) (lf 58829979623499)) (node (lf 66527500755017) (lf 123158993305676) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359063) (lf 7231790284410349322248) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335429) (lf 3539301) (lf 972852292208590856) (lf 1335429)) (node (lf 90068884532267569981440010) (lf 864776894657544220) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 100344827939107644646129676) (lf 7527136373262611120182) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132506789388489) (lf 1008922871206723668) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 112710479093893) (lf 112159246352424) (lf 972878683977744396) (lf 112710479093893)) (node (lf 30239992635415) (lf 8486511165991677591580) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510599237829) (lf 1026926274868150330) (lf 121510599237829) (lf 121510599237829)) (node (lf 1007735) (lf 1117018059967381604) (lf 1007735) (lf 1007735))) (node (node (lf 1252047977422446610) (lf 1008911878707740736) (lf 7305703377987562766374) (lf 1252047977422446610)) (node (lf 106115691389105) (lf 13690830888) (lf 106115691389105) (lf 106115691389105)) (node (lf 16711885001) (lf 7896125303430559924288) (lf 16711885001) (lf 16711885001)) (node (lf 17249018049) (lf 1130494776001740822) (lf 17249018049) (lf 17249018049))) (node (node (lf 10671579287) (lf 123154631311456) (lf 7969885260326791331908) (lf 10671579287)) (node (lf 118211393167559) (lf 7822284272944942678060) (lf 118211393167559) (lf 118211393167559)) (node (lf 107598678076773038304280644) (lf 1026930672914874440) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244337) (lf 1130522265537675312) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483101701) (lf 3391859) (lf 7969786148149640167432) (lf 2483101701)) (node (lf 129754184655018) (lf 7896071240443822080028) (lf 129754184655018) (lf 129754184655018)) (node (lf 5302214727) (lf 7822338321638029361206) (lf 5302214727) (lf 5302214727)) (node (lf 109412288176133265261412394) (lf 1080980466318524500) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1695889) (lf 1138728) (lf 855785094336987158) (lf 1695889)) (node (lf 12953526455) (lf 954857684640038952) (lf 12953526455) (lf 12953526455)) (node (lf 52232641372183) (lf 112156226453562) (lf 52232641372183) (lf 52232641372183)) (node (lf 1728691) (lf 138000118751274) (lf 1728691) (lf 1728691))) (node (node (lf 1777813) (lf 1035937874786959432) (lf 7969885243834116915238) (lf 1777813)) (node (lf 13624713411) (lf 737320) (lf 13624713411) (lf 13624713411)) (node (lf 6510321749) (lf 9150539929242110165056) (lf 6510321749) (lf 6510321749)) (node (lf 3547567) (lf 138001058578458) (lf 3547567) (lf 3547567))) (node (node (lf 1843345) (lf 1117019160754192486) (lf 1843345) (lf 1843345)) (node (lf 5973286983) (lf 8412634126500250615852) (lf 5973286983) (lf 5973286983)) (node (lf 61029808365639) (lf 1117002666804592712) (lf 61029808365639) (lf 61029808365639)) (node (lf 3440961) (lf 1130531062570352702) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1237127) (lf 3473789) (lf 7969876220142187741192) (lf 1237127)) (node (lf 35737416605737) (lf 8855337961075482624028) (lf 35737416605737) (lf 35737416605737)) (node (lf 5167980561) (lf 963870381855916086) (lf 5167980561) (lf 5167980561)) (node (lf 15906676941) (lf 125358687682646) (lf 15906676941) (lf 15906676941))) (node (node (lf 11879456909) (lf 918834388870463542) (lf 972878684917268506) (lf 11879456909)) (node (lf 32439015923739) (lf 1080963973643681832) (lf 32439015923739) (lf 32439015923739)) (node (lf 9076798001593970114710) (lf 1008923970718318650) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577650871) (lf 1130507969201946632) (lf 16577650871) (lf 16577650871))) (node (node (lf 85231410240267290920763402) (lf 13691347020) (lf 855785096081817648) (lf 85231410240267290920763402)) (node (lf 97926681079912863791333380) (lf 136347495776296) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332690001951) (lf 123158187999296) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260687) (lf 138001997414436) (lf 3260687) (lf 3260687))) (node (node (lf 55528088969221) (lf 954848888546983964) (lf 55528088969221) (lf 55528088969221)) (node (lf 128107668906183) (lf 1080958476085837868) (lf 128107668906183) (lf 128107668906183)) (node (lf 9076870068535266394278) (lf 8855401037858544992332) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391821) (lf 1130531064717836382) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1269899) (lf 954848891969896476) (lf 828744804203675660) (lf 1269899)) (node (lf 1080969475564863632) (lf 8486457122796149047324) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 102157552558725185994768402) (lf 1026920777712959542) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 62129856946225) (lf 16643981402) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10182981046450943836164) (lf 105562444922938) (lf 104465953177636) (lf 10182981046450943836164)) (node (lf 34638576148511) (lf 12885426216) (lf 34638576148511) (lf 34638576148511)) (node (lf 14564384981) (lf 1080990361923141690) (lf 14564384981) (lf 14564384981)) (node (lf 1007675) (lf 1130514566540247052) (lf 1007675) (lf 1007675))) (node (node (lf 10537361549) (lf 1035945568885194763) (lf 909835988728627270) (lf 10537361549)) (node (lf 8412670172896167502018) (lf 9150404810258172526636) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15101321437) (lf 8412634141893413404744) (lf 15101321437) (lf 15101321437)) (node (lf 3490077) (lf 1130500274902138922) (lf 3490077) (lf 3490077))) (node (node (lf 26940786663461) (lf 8486276978811053899804) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291179273090748661770) (lf 9150666019036560490540) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129454227529) (lf 125358016593996) (lf 62129454227529) (lf 62129454227529)) (node (lf 3359067) (lf 828744803935240200) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335431) (lf 3539303) (lf 7010510420318724866056) (lf 1335431)) (node (lf 1417261) (lf 963856087936090140) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 8412580088802280210486) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080992019110461640) (lf 8412724220483030745172) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7526974222789667537028) (lf 9060433960) (lf 972878684514615316) (lf 7526974222789667537028)) (node (lf 11437512784544503578662) (lf 1026906484061798428) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 990910679573217476) (lf 1116998268757737530) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1007715) (lf 136354743648356) (lf 1007715) (lf 1007715))) (node (node (lf 7896026205551422750854) (lf 1080969473014235200) (lf 891813892429758502) (lf 7896026205551422750854)) (node (lf 141300197695665) (lf 1035944469373550632) (lf 141300197695665) (lf 141300197695665)) (node (lf 51133398212635) (lf 8486421113790339317824) (lf 51133398212635) (lf 51133398212635)) (node (lf 3187075) (lf 1130507970141470742) (lf 3187075) (lf 3187075))) (node (node (lf 14966579351) (lf 15033491552) (lf 8781695121958818873412) (lf 14966579351)) (node (lf 127007486173379) (lf 8486367059599694495788) (lf 127007486173379) (lf 127007486173379)) (node (lf 107598678076773038304034852) (lf 13422510152) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3424567) (lf 104465953628222) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630618117) (lf 3408249) (lf 909828288926007304) (lf 4630618117)) (node (lf 3288719403) (lf 8486367050803601473564) (lf 3288719403) (lf 3288719403)) (node (lf 7449731143) (lf 8412634131997808754742) (lf 7449731143) (lf 7449731143)) (node (lf 7315742821) (lf 131955623329876) (lf 7315742821) (lf 7315742821))) (node (node (lf 1695879) (lf 864785695783780396) (lf 8191210135125922136086) (lf 1695879)) (node (lf 136902151184567) (lf 94565113888808) (lf 136902151184567) (lf 136902151184567)) (node (lf 119311441748167) (lf 112157300195386) (lf 119311441748167) (lf 119311441748167)) (node (lf 958549) (lf 138001997799494) (lf 958549) (lf 958549))) (node (node (lf 1515657) (lf 1117002667811340360) (lf 8560262118987189125158) (lf 1515657)) (node (lf 14161600707) (lf 1117015860944044072) (lf 14161600707) (lf 14161600707)) (node (lf 6241820701) (lf 8412679173491640680512) (lf 6241820701) (lf 6241820701)) (node (lf 3227913) (lf 1130514567479771162) (lf 3227913) (lf 3227913))) (node (node (lf 2617548835) (lf 136348770959466) (lf 2617548835) (lf 2617548835)) (node (lf 57729259986953) (lf 9150503889449974857772) (lf 57729259986953) (lf 57729259986953)) (node (lf 61029808136231) (lf 136352864600136) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195205) (lf 1130525565414785092) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1188972292932182020) (lf 9060024331) (lf 7969885227341442498568) (lf 1188972292932182020)) (node (lf 62126769446953) (lf 7896125283639350624284) (lf 62126769446953) (lf 62126769446953)) (node (lf 12396644405983100600336) (lf 8855401025763917086774) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 62129856929895) (lf 131955757547606) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1204243) (lf 963870385144250422) (lf 7969885237237047148570) (lf 1204243)) (node (lf 4362575931) (lf 116553870164008) (lf 4362575931) (lf 4362575931)) (node (lf 66526426882133) (lf 14362001466) (lf 66526426882133) (lf 66526426882133)) (node (lf 1693419988264583256) (lf 1130525561388253192) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 711654513434574986) (lf 1008922873824018516) (lf 7969885249331675054128) (lf 711654513434574986)) (node (lf 117111747289283) (lf 16643981352) (lf 117111747289283) (lf 117111747289283)) (node (lf 12913148743045081579550) (lf 1035933474525855808) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3195157) (lf 138004682096676) (lf 3195157) (lf 3195157))) (node (node (lf 30239321546787) (lf 85769020833820) (lf 30239321546787) (lf 30239321546787)) (node (lf 1044953874296258756) (lf 8855446056262632734764) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 9076870067985174806694) (lf 112157300310092) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244369) (lf 5682227753418909384712) (lf 3244369) (lf 3244369)))) (node (node (node (lf 24740152582149) (lf 1008892087766876188) (lf 7969687071156861091852) (lf 24740152582149)) (node (lf 3691405331) (lf 963856088204754972) (lf 3691405331) (lf 3691405331)) (node (lf 14430134467) (lf 8855473083357955145782) (lf 14430134467) (lf 14430134467)) (node (lf 7584161841) (lf 125359358771296) (lf 7584161841) (lf 7584161841))) (node (node (lf 117108525670547) (lf 117656804573242) (lf 127555697704996) (lf 117108525670547)) (node (lf 11732412989545260630046) (lf 1008916274136809512) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 136903762043081) (lf 16107044922) (lf 136903762043081) (lf 136903762043081)) (node (lf 892989) (lf 1130534357749841932) (lf 892989) (lf 892989))) (node (node (lf 990878240020267148) (lf 14362402902) (lf 972888582535184458) (lf 990878240020267148)) (node (lf 8412670172895966150788) (lf 954857684640153644) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17248821465) (lf 7896161336625625464904) (lf 17248821465) (lf 17248821465)) (node (lf 3162407) (lf 1130512369530224682) (lf 3162407) (lf 3162407))) (node (node (lf 57727649128487) (lf 94568469331996) (lf 57727649128487) (lf 57727649128487)) (node (lf 113263389532354) (lf 900819985864540214) (lf 113263389532354) (lf 113263389532354)) (node (lf 57731139051561) (lf 1080976068272013388) (lf 57731139051561) (lf 57731139051561)) (node (lf 3490139) (lf 7969669054559328321544) (lf 3490139) (lf 3490139)))))))
set_option maxRecDepth 524288 in
private def p36427 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcbc0075305887a10e4982532584063d22991c0d325bd4c860749270a4a702d405c9252a63f19a43388673085a099298ec84b0f0d4a767c092151efd4a460e19291253a2d6298dc0790432087410f81bd25214c660e185bf03d54c5e0579315a56a4972989c1151e314c4606680c91d894c3e0fb81fd1d994c3641d873ea5eb07f497a5309854a4c22985c6311ed94c2694f92f2a60f19f492b52c184423d22392c72525814c167b692151ed54c0e0d78568a60302bc95b8118a5ff04fc76752fd895212dc2b68f70a5f7034405752f990ba1e8a97bc0c106114bd601a805ea5e71ac4352819324e60ac418452f19eda16fc7e152ef909a1d2292bd25704c54bb6148925ca5d73cbc79f85bf242a3cf28e6c6a30e06473441a52e99dea4b9477d52678b321a8c933880ca5cf21343c452b5a56a1e02972c44925914b8e3a8884b0e8d4b8602780a0a5bf01d4023809c8e3f00cc395806303ce1cec006871f0f820e2a957c43b087e3f0a397c7cb015e1cbc3ad472b8efe1e1438f872b0e761f2495752dd8e4a39b63aa80ae99ef034412292ab1e663dfc768843f0cfa39b467b815325b702bc3a887550e3e1c9439d87c5255f4abc03152d9815e0e2c3aa92d790761f1296ac071048a10d433e8ea11cda33dc10582630f2a1c7c3a8877f015e4b440a98f2ea5a706f410e52d18386079a967c32f096e0e3a966d24900520872965c1e524ba06f410e8f76a593132c2b652c79f2a48547c952c58c620cbc29183faa58748547e352c18eca045295fc0df01ca49c479952bd80be000c08a426584ca02ba95dc4b71f494ae638387050d2219f45fc47298e5202ba95bc765256b20ec3aa47298e521d5a132c75904ca1e663958798a5674ac47a1818b1e254ac60c181871e4d4abe003838aa55b091492c52ab80de01c479952a99e6a060c78d52a780ea05ec92952a590961d82951c0af24ab495439d52a1896e046294fc6b125360a8c1444f559eaa3b341da8f56a53b082c573529b83260c2294cc1cb04394a5e2d7838ea52b0c5c1518302a5270a4418592888e531ca43b38114a523090405792590eaa0c2c39283030f020a440f2528f83060452946c17724f14a2e099828aa513098490781e4a50f212c3bf5285909a1dba941c7070479476e205921508363f2c7e0843106520ec493f8fd9088a15a42b6856f0952476a940c84b0f8149fe2188187015e1d443aa871f0e4a1f6c3e2845f0aa60e2293ec84d0ea549ee0c9831b060949e603b8160a49b1ac4352805700b20ac49265277816a09c293ac71f0e76017a939c19306320c12938c199249149be0fe811503ca49b63b388290f0549ae08a805f0ec2212c39d475f909a1d7a934d26905863eaa934c30305723eaa933c85d1069499603c8218a3e701ec8f95263827e3b8a411c853104549863c280af0e561d62152c2a506320c0a92dc07724b5497e054925d8386079292dc0eb02c949661309257815e1e5492ac84b0ea1494e026809ca4a310f421c924f9f9648547e8524d817a0c22925c2bb0dd120c634087338e6620c2924c07702c9491e224856ca48b19c406083048f430d942a4849e8e6f1cdc3d041cf839a073c35c52438c261b9a39ac735108d49063d98310a47f0474158523d829e05ba90fd21f0f4548ee3638385097548e6140828aa46f1b4491ac2bb0dd54876389921ca4671c041885231823a134a917c5750d7e11ac40387e9091948b63d9879b90ba1e6a915c1a1060d48a6163828aa44f186c346522588f213dc911c54b020a1282910c2c302160a2a36fc6bb0dbd1ffe36785030e2e0b1437547e990861fa23d4c7ff10161ea23fbc85d0fed487e42e883ca43b183c37347ef81ba09c23f2c61b0dcd1ce63f2873190ba1fba137c26f018511d6381884f10aa1ce439887f71032204429385970b321a6c19680450b8606fc23a45078a0e1c54373447588da11d41aa800f0f7a212c38e521b9082210c40352198d7e1374235848aa42f0054015837888030cf4200521580f6110c19e8408a427482c1dc905ea4231c54377520f8efe212c3ca520d816a02dc2b4520b87920edc831520980b60e9c36983a4a40f001c0018431076e12bc1c49205822e480e3e3920190521d9a8ffc3a70b9b171c2e686b8a3fb06542b451fb817602fc01751f98e0620444218854a3ef016c22183a4a3eb01ec76f91f3888a10228f8c44d018547be2a28426a3db06542b251eb8e2e1bba8f4c6cd0dd9479e2178462a3cb151421551e3816602f40dd51e180aa477e1ee8068a3bb037418e8278a3b70e248ecc45f09ab1f0442587da880301ec2218400899f135435484ce8acf3b6c2918ede8ac7159c0608562a3af1c0c187885110a61ed28eac54d0e21474e29986f507de19048e8c527239f1c0c3fb91cd90ba213a31bc6f50c820fbc31b51cb8d761b742cc91c9907e203e429880e8f2308c438187911066215a8e3c65b238b151438851c38dea14cc1f7852aa3831c541608e4f8a2a1baa708ce111c4a137c7274e1189c613a470851bf8d761b1436f51bda37a0b7c1738a2aa37b290c1718c9ca3770b9c1748ba2a373290c17289faa36f11ec23e802ea36b1bdc13e82ed05be0b628d9c52f0dea154c2388526a36346c427184e51a1546c668384ed1a7946be8d78c2709da31628d7c4e309ca30aa36dc6bb0db5) (ReplayFast.packedGroup 6 0x16cc7918f29075a0e9c1eb84d0a77f09940c78f13032a3c9c0608f171e2a07e49c58ac900de060433885af019e498412692f31e3d498693081e69e4309940ca8f2727163c5c564818f1e2601bc0c080c1048e3c8479586710b5e4efc0f3878510061d649cf53bf83fa080478d93771e513c861328f17032a3c9c9c5818f1e263c8479293bb8a464ebe3188e729e432b240c78f1300de030405c921508123c8c19383370b7e3c8401c83b507161f0c4268721001e038c78081351e394dde0609376961b10bc0574ac9817206f40e1821d1e311eb60c087ac8ab315640f447ad8f0220ec3d682fc8ed30b546094559a41e099a132c113031e15640ca826525e63ce2132c55904ca044c3b481f925e63d4a3b4c1130ab24ebc13280c101721c2435886a50e0e4eec15a87691592090412393891ef608749bc802d1de210242138fb1081e148c5864ac9a66e03940378181018202f40678433015e1d443a987551096213441d873b0e421dbc3e8878103ce16bc3388fb90b7e3ebc90a8fb10a4605640b38ac9064e001c9dec3a7075e018a564c0b50172003c1fa80310066102c04f8ef0906f214c41b86a28ed34cdc0c08ac90ed20792564c0c101721c243838241048e3e3c7bd821d26f200b47788409084e3ec42078ac8a777044c97947698f0a200c3b49366a75f4bcc7da455984ca044c35886a505d60a6415a8559032a2b6c0fc8f5aa74b070c16a92d3843e0842479c1951e85156614c8c6b049a4e940c78181017223cc9dd8559019e02bc3aa883b0f024ebc96953bb91e61544089818f03021a943578c6309ae485479f8439019e02bc9808755001220ec3c093af03c94e966358c13029e068c50a42658226063c06080b90d621a943578f2f25e6065415a8f671ee2099498285231eda48542048f6b09ae00b425b821d1ec20b5466f530598d64b061768ce684cb06547b8930502264bcc7b3818f1e5e01bc0c080c101724e947ba866d0ce64b047b0821d043200b410f84091eda148c6a6826b1ec603341218264a583044c9798f67031e3cbc16a8ca102264bcc7b3824901824e947ba866d0ce606547b8930525823d8c9dcc31d1ec94b060c78f2f00de060406692c104c94e9608992f31ece063c79793a51ec20b540d48ca0a76f485426b8cdea74b06547b8811325e63d9c1289305031e3cbc0378181018202e410e8219005a087c2048f491eda148c6a68f65063a3d8c06693a4a76b07e401b805ea5474a8c0325337817206f40e19336a76712a42b78562a76316bc33853af831e07e479653ad87764eae01c8060a753092411f8f8ea74f030421b843b1f8e3f642e9c5d30ce14e961019258a7470f340304179806600d477581791e054e861288f88a73f033c0574f55818202e402e8f59242a10247ab8327066e12dc7aa8388a52f4dc47a541f5818202f405c8fb1242a10247d7802d064e12dc94b81f4a73b12dc66f539b818202f405c921508123c8c0168327066e07d479085af27330ed41c553978b5e07ba9cac2fd0ce60c2c13c52bd8182172c338526ba57a200c3c281e50012001493552bd8e861da495e53938882494295ad2b503d14e460fc8f52a71f0c2c10f8270a71b4de4772538b887210f479292151e454e267c782991e354e1e9978c9aa4fb003c057927d0e414e16401878ea7071a14334537fa6fe3d1a9c0c7c507114dfe16a8f88a6fb1a148ee537b8f621f2a9bcc075046608629bbc6850cd94dd697180aea6e73ddc16a8f8ea6e301e494c536fa69e0c529b6c0d704e14dae063808700c24da6986874aa6cf039408a536585aa08429b1c52f08e2154c294535f81ba4d7a9b0c19906094d7e0c79249003a00a492d80770d621a9493d82b503de030c9ad8278a6bb01c4108535b8cce1c14383868ca6b30b9412b831482c34d4c03b879f0d62063c0b0817505720a2a9abc707043a08ea3d2c8530f491d3e3d8874ea6ab00dc79653538f3e0ae479b5351a4f63cd29a7c8410f6d4d361da8f3aa6971b749a4c703107e214c428479f8f3e4d1e358828ca68b1a9435784d7025613329a0c3bb266702bc92ad25500c11e7e3cf932180ee03a40ba81628f3f1e7c997933305863cda39ac7350fd9486e90d85748ff3080c796479f8f3e33f23d9c2c305111e9e2e781f28f47214c3fc479f8f3e359c16186b126423e8a3cfcb590de20c2c16f83031d7a3e8c642827d05b61e8c3d3885d10861ecc41e879f26820b1c757534384be0c3a9a0c6c50dba0a7c0ff830ea4831e8c42e92409083210c420533f9e72496c78f533d9e3a4cee92d8f368fcf214c3f3533982060a2a990c28b26423cda99bc21d1ef54cbe185932f19f94cd633e8cfaa6674cbc64d52d3a4ba07949698f32a6630c5c79b532f990a0bb46b3532d8ce619a2995cfb108763ee295dc07704314ae60cc8308a4b7065c92d417980ee05e2959c077006600d47788f0902f303a40bc8162a54f035495352719e6618c479f524da49a49a412992b8a49b49cc35886a503260c2492682b1158a3d940fe81271da9159e2b38ecaa49b064c1849273249a499415492bb0cd219c40f78673085a1134014927125564acc182830b1ef208fc0688264a577094c35286af0ba6172c99484d71e3a3ea495d8bd2a6531c14383844d0d2a19b295fc23f04823d82950cf851efe4afc0c592a0a64f)) (q (ReplayFast.packedGroup 6 0x63c1329371255606049d080af0ea61d543ab884d107620a43b787890f8a20049fe8191032a3bcc0fa8f5502ae4ffc00480e301ca0844780821f254e3c541148ee49eab06540c8826526e2030405c82d527b23c647c28f81077612dc204832707113bce67382d51e323e1425b855e83eb059c0c7826526e24aac2188181255a4e8405793fd032a06443aa883b0f8a1d4c42687890ede053c9ff81f51de64b4c9c7821f04223d540e08f14a71f030405a80b90e121c1c04e80a30032013c2048420a5a71abc352838309ae4f949ce8ee4a4a70a4417f4ef38d5e1a941c184d700fa05a49f2939d1e0107d605e80b5030209940c79371255607d421892ad274202bc9fe8191032a4ffc9c7875510761f143a9884d0f12030405c87090e0e4fd49f792d327e23d5410f92531de64fb42134f55831e09949b892ab042208540e08f5f1eb618c47aa53f580664fd29ffc6af0d4a0e0c26b8f19273a3e129fec431255a09940c780c1017a02e49ef8409276e0cdc79d53fb881610129fcc03700c14fde205845ea7eb063c1329371255610c40c092ad27424d029f9c3bb00c14b4e78c8ee51e2a494c0e092d2a7e3030405a80b9080a027c77b85231df54fbe1329371255a4e8421881f5031e4aac0c080b5017a01440268eed271e3bca9f6c33708114fae25a91cca7d316bc17cc1f304e20a4418582f8a71f02bc3ab88290f5e1d5441d87c50ea621343c483b506520e2c2d781ef03e606f41488211271e0be29f3c01703dd4f967938f0f1df603940b48156a7c71abc2a886a50706135c6738cdf0a464f8625b8f24a7bf09949b8818f27bb05849388f46a7b718c41fd53d9830206440ca8f191f0a12dc9eac5230abd4e8612493a0a76f1d5441d87c5064e00b41da939707154eb69d68f3aa7330a440f652ad8862030433686730ce216bc13292bd031e4dc4955818101724ab49cc8f8704920eec05793b70eaa118441d840b0f8a10141c5832f1f9d4e6695680c10cda19cc33885af031e09949b892ab030202e41df93b727324f541c6838b096e0c9c197840903223c929ead2ab0302030405c87c50f8e20ec41487550ece02bc1248f330322118478c840b01ca12dc20281191f020bd49e9c52319cd4e6605c80c1030209949b8818f255619c42d792ad077e4edc3368673032a3e141248465015e15bc3ad937b27314f2e25493bb81ca045a9ccc38d071612a4197856327314ede3ef87e110761ec43e2875b071602bc193832f04924e6e2048f80a55b07d4132818f255a3ce494a8f36a55b030433885af04ca4af40c0939b1f6e06740d083bb1e524ab47eb539b818219c42d78181077e4d340c98191255a3c7a9a6c19503263ed2956c0e524050a7698687de83eb09940fa829d253e3e3a901c4b7022e480c1c6429d84ca4dc40fa8f77031e3cd416a80c1053a3e4c90a8f950ba63e7494bc63119f9494617491cc8ff3092416a800b001a05741f98216853b063c0fa8f3504ca4dc47bb82d5053912e601681ec853b0e0c35286af0322065478d84d7273a3e620fac26501821c1438381f5279619b20fac18f04ca4dc4955929f279207d414e826526e24a7c9e484b90ff210ec9cd47f9831e09949b892ab253e4f240c080af0eae20a43d7829d05f61d44425873b09721fe494b80370406017a3fcc18f04ca4dc4955818105aa058410587f9255912e60c7826526e24aac0c08f89032a3f6492880af0ea2212c3ca8f5f04060884130429d84ca4dc494f93c9031e4aac0c080c101724eec14e8f4726fe06440ca8f2b1fb2039492880af0ea61d54426883b0ede1f140ae85231fa248542048fcb064e0cdc25b8389076a3f0214ec18f04ca4a7c9b893c927760c349558181018202e49ea84b90c5218c4317939b015e1d5441d87c5053a23cc79f8191242a10247898f3d064e0cdc25b934d07114e6606080b91f9a48542048fc7064e0cdc9cc539b88824f4a14ec2d519ce063c13293712556060435286f10d5e02bc3a987550eae213441d88290ede1f143d782ff05224f640c88195053a03940ab8535052a148423893b71f990a76132939b1e490a5614e829523994f6606080b90d5a1c1c35e8ec119e6101420493d786c216aa25cd2ab03021a9437886af1e663adc21a8191032a02bc78c8f850ea61d543ab80e5109a20ec414876f0eca20042598f81253a485425b84d702320bb466f44b381ca148c316862702ba05642ae855f05a614ec25c84b323994f56955818126a64cbc14893d5086a06440ca8f191f0a039498084b71ce6148c94e53d585aa33f29e9c43f032a4b0a9e8d2151f994eee9b892ab03eb065479c8fb91ef63ed40c88f1f01ca4eec0c08433015e1d5441d87c51f6207d490a82911f5e4f3e25b9300a55f4abc7e584371fa1067e7da819f1e3d4f363a880aea7974af434a53c9a752090c7bd4265832209929e3c0c10ce21ab435293770bb648542178fcca78b4aac79981c324c149d693a8750a7873e6c2e48f92a7830eec23253bfa77e093c1288f66a77f3dd41268fb8a77b00dc0ec52c3a5863f329ccd3991f7d4e3639d93bca7173e042918e6e9e430a6c14991cc959318c46714265832a09940c7818101723c4c78b8f2700de2b249c58f211e3208740168f1503f24efc795824f2782498406680c7271a3c6a9e0c0c1017a1a9435785af0b7e) (q (ReplayFast.packedGroup 6 0xc1418483bb01463f34197842f019e0244037940b071616bc334867327c608fc7cc940f862e3ea29f1c42f015e1d443a9884b109a1f6c3c493e2a8170a447e6842f019e01bc3e287c7107620a43aa8767015e091c7b8931785524d9c9f2415182260c2414880cf00de4a6410e8f71037a3d6c0fc803700c61cec425871d001e054498b54018146112c7e383bb065e02dc05d842f019e0244037818527be3e1412480af0ea21d4c3aa884b109a20ec3ed87890f8a0e2c2d786690ce64f8e230840b07de103420782151f7e3bec970c21f25c14f7e94c8f71049a4f7c7ad53a7819a031c777527f880a1024205832724fd49ce9d380aea4df212c926c7db08c105560fe92608147028c04881130e121c14383815524e619b4338926f00f64854202840900420cdc061842b0126035c34a8611249a0eec658526fa4e619c433680a302aa148c0c38fb128164f94072927b02260c2414887050e0e1a547ca85cb047e3db40e1926ea4e7024405185230896111c7e1940b27c50556291818700de044c382870702aa19b4338927300f61014a04840908163dec94e8021064e0c14137927f0d2a3ddc2e592bea4e7044c7d88f81060a033c2198079253208647b6826b1f2a07f498d415580de02ec21684471f623e0406792991eda3d640fc931b24f63e52051c1130e121c1c051807b088e10142048021281d028e0aa82492802148c0c3809100de4f9407280cf086602bc3a887530eaa212c426883b0fb61dbc3c487c50f02055c051866d0ce219cc2d794051f86174c7b68299038607aa051c433017602fc05b844b1f860eec99380a304210556291818700de0554939807b088e0084204540180ae024408987090e0e49cc12494110a46061c03780cf086602bc3a88755109620ec3ed87c50f02500433686710ce616bca028fc30ba617247b68fcf280f080496854058866033c1dd84650aa60e32a00c06f0a46033c0c38433015e1d5441d87c50ea621343c4876f0ea2212c39d8057017602dc2258fc307764c9c10880a302ae4e5e0018060a64f06f400681c307164e5c7b640a382ce1c24383821f264e0274051804f08414c9e3848707084e3bdc0428cc2a4e7148c0c3806f02aa5024a00929c82ab3e042198079253208749fe81bd280d02460a9815501224c9c7da92731f514e6e339826694ab008406140918e0e501403d8447080a1c24204833708560c9c010840b281248549cd8523282605540a981130e0a19b433880c30b5e024c06b80910d2a18449018a55249b4b147ab8f9304424932901d29d1e3210f41dd9202a80b4e6c2918fb124e63e9a9cdc52305aa501400f801b004202fc10e939aa82705540a99413264e3ed4a0bc2a51f514c5e037842f282e3e141239316a82f10bc037931b282b49ec7cc532780de0b547c280792532502410e8f711f9a06f41268f5b03f200dc067842f24c202bc2d787530ce221342258721264e3f1aa09c52300ae5014a094a55829e0eec93f820d14a9504e02b81130e121c1ca05941180f6111c2028409281f0cdc215940d81aa030aa05cfb1054a3e9aa02c52302a601bc16a9405255a01e494c821d037a501ca04c079043a00b42238408a80f3f0c7b68f590896033c219824d03f219c42d79260a80b0b540a99401887a148c03781130e121c1ca0093fd9f0201e494c80cf27f9500603d8447080a1024205802d064e0cdc215940124ff01bc06783bb24fd500612180c3043a035c7bb53fd87763db41268f5927bf02bc0fc8037274f1d54969d30d00c5044e0678112852b3f6425b8f2a84cb1abc352838309ae4b4a0fac4b719a9044e132818f0182044c0fa8f3d242a174c9ef41f58226063c13293712556060406082950322064c0ca93d1274e02bc3a98757109a20a43b787890fa220049ff85d327fa05649fa81f4a7fb4ffc90a940127fa4fbc072815d05aa500e9d78fb0a7fb3cac9fe8fb8a8031bc475b8f7b253a3c647c28f8901ca057473982e309654ffe7918f7f1f5e4ff607282d502b94fd60ac815b01ca0b5478f53f1800e01829f7cf1f1e4a1fe49ed52bda52a3de225cc2d519cd0a56089818f04ca4dc49558181018202f405c81910326065496293d1255a4e9c16a80af0ea61d5c42688290ede1ebc95e84b9242a4f649f2829501ca055a14ac2d50de214d49f68fcd1d82148467e82fb05fe18a431782e705294fb616a9296a7cb3c9c2918f24a7b33f64291924e89734dc495682d51f8e148c7e182ff08120a4425c52bd831e09949b892ab0182044c0c993d1030206549d380af0ea2212c3ed80b90cda4af42e986731f923f1c1e6852308c24fec7e153d1a7a209241258faf0ba63ee29e8d3711ef63dfc2e993a0a76f20ec391419fa742067a9d3c0c1276e4e4c7e393a727a14ede2e984331f8d4b167d78fb5242a148c7d852ada53a148c7c24113831e09949b892ab03024ab421881131e8e3ccc9fe824b015d07d60728f188227044c0fa92ad070609949b886a50d5e064c0ca934d1ef63ee49db8f1f09ae12dc7d886310a4639120cfcf7b04963ee2089c1f508624ab40c7826526e24aac0c08113033a067c7bd8fb9049602bc3a9884d0fa24edc9628fb0a76f063c1329371255610c40c081f5255a3ee47bd824b015e030405e80b908124edc19b8faca5a73c647c28f55896e391a0fac431255a) (ReplayFast.packedGroup 6 0x19d635286f10e0a197c33a8db9239a1aec35f8ebd1d5e38ec94a850b0dd54a46057875510761f143ac880310561bc498b927b1d793ae60c3806f05aa033c1248209272602bc3a88755109620ec3ed87c51d724a4467e921500f64e4c38287070d2233fc32f867d1f260eec96ec14b071a0c9c2a993f7080d4a469c98249015e1d5c41487af0e0a1c1c7ce869105f633fc12f8ae69d734e4c0578759100620ac3ab88290f5e016475c82ff05f60a4418592910e0e198c339827901ae08ec1394eb9a72602bc3ab88290f5e016490a8fcb05fe0bec148830b1d724a462d781f29d7302bc3aa883b0f8a1d4442587db00f6052ca0283270ce61024332c0b704f10cce06791db01224b7435280a3242a1ab42ef9393030e01bca0b9291272601bc0c38fb9049602bc3ac880310561d5441d87810f8a1d4442587db0a36148437894230b7e4b44a028cf90cca07f431e82d7059e3ae419954239ece4c269848f64a5233ebc7b592911f25505e048939323b64b747dc86a50146485435685df282e33e4a0394218b7e49ec7b3541780de061c12580af0a36148416b82cf282e506aa0fcfaf060a507618b8fa4a82f505ca03541b82264f8e7b393e30609505e3ac880310561d5441d87810f8a092c08986f1038616fc98b81eb1d7a502e1488308a80f49ec7d752dd8122028c8ed818700de0b541249407019e4e4c05787510eae212c41487db0f5e4b7417f5345866e035c21552dd8d4a485435685df19f24e4c9a292dd1ed54d1667e865f077611942a9934519bd501e0678f7504921a9490a86ad0bbe4e4c057875710521ebca034a5594aa1022a03ccf905fe4b760f08ae6a3b7476c96e938da6e24a7c7bd52dda5ba02448ed8fb90146044c067938d277e091412783051ec64f8e18b8f64a71b01ec10e802d080e102c10c821f0d4a485435685df2726061c03780af0ea2212c3a39419280e106c9bc938c9f7349a47dc52dda3b6028c90a80912726061c0378f891ec23dec12780cf25ba1d94089830905224a8478c82a51ef14e3638487050e0e10ac348809b2816053c67e8cf90cbe33fa93fcf751f963e747e081fd00720ed403151db8146024406791db26e24ab49b893a100f6146c2908523107202dc93f4839a6e20eec9c9806f030e4e84057875710521ebc3a8884b0fb63e24382870710720bf4348938d1eed0bf69b893a105f60c2c65887050e0e09e4346861105f920e69b883bb272601bc0c393a1015e1d64401882b0eae20a43d7875510761f143a8884b0fb63e2475b86f10e0a1c1c16982cd262e16bc2db85bb0d4620e4419882705fa1a447bb867d1d5a1184320863885fb016403d81f303de0a4401682fd080e0c2c20582790ce6118298bc665262e198a8edc09105d64efc35280a3242a1ab42ef807b2726061c03787050e0e02bc3a8884b0e8e476c9f18219043a087c01684070816505c0a78cfd19f2197c67f869126f2501ca0cc0330115505e205821f015e1d4442587470d4a1ab42ef87050e0e0234a03937901361a44a05caad1556197c55354079dd63bd477493eb877616fc0fc92daa7c702449c9806f030e0bac9df80af0eb2200c415875510761f1435280a3242a1ab42ef851b0a421bc49568eb71ec216fc7518cf90cc60b4c16693178c7a0cce1dd814b071a0ccc9f551db80f601bc0898f890432087410f802d080e3d7c20591db006e022c77f41c5815e1d64401882b0eaa20ec3c0926103d2198c0e2829b0cee4732790cfd10d5a1a94790529183fa4a42790c5df0f4f4bc467c40a38a46033c0488fd10a3614849c9818700de044c05187a71f02092c05787530eaa1d5c426883b10521e243b287810f5e3c8402c93e31f620c241489316a7c73f44382870705aa243406180dd0d223e549c6c67d19fd3c8612581131eda3c847d88309060a0a4493a4f219eda070c1258ec1030e01bc37882d50422085c17d82ff0c860b943178f208f4f01e494c821d1eda007c01681bd049e3d6405781f9006e1d44930884b0b5e4e3497840a38a46033c0488fd12726061c0378113017e02dc227838301463e0412580af0eaa1d5c41d88290f021ebc3d392c506120c1414892751eda0a8c7d35275a4ba07f47d383171f291e9e2918fd10496061c382870705aa0bec17f830b052249d49f187a70d194f8e67f867d04f23e5293ac2d5030e092c17f85231eda0a649f28fbf82523e9a051c0bb0122148c7e89393030e01bc94c8f6d049e3d6405781f9006e49d2048c0a3012201ec90a8447080a10247e3840b064e0cdc7df83b502a310c4067866d0ce219cc2d7846109aa052a048c0a31f9a10bc067811302a219b433980911f0a4f8c054818525623ed4184830524f60a44154830b1f323dc4907c1fd04ce483c92e53e38ce216bc0518fcd085e033c037811327c63ed4184940b28023f1c2e985c91ee23f5c12381c304024982a00c42f065e052a9f1c6710b5e10bc067806f049202bc3a98755109a20ec3b787890f8a1e043fc814b1f8e174c2e48f71280e3f5a0a5c3bb0715024633686730146033c048806f02261c1c03c9299043208747b8821f003e030c7ad826d03f23e6411e824124ae023c0a589d082a3028c7e680bb016e112c7e3832f077650047da81511f0a4f8ca09d4172561504692e877f0e564e6e42585af0f2a4e6c33453e38226)))) (q (q (ReplayFast.packedGroup 6 0x1e249ca93ed038e016432e875510761f1416a83bb264e084410f8f210b7a3e52790c3bb016e01640378185015e1d5c41487af0eaa20ec3e2875110961cec9f893e9029507262b78464838f4e5432e838305f609240378185015e1d4c42687d10f121dbc16a8f210cba1a941c186ad0bbe0b54124818500de1bc4292851f0ff218c41fb821719ea08543278009038607240e385bb02ae3ad4928539581221c1438393c1272a503c7e8844d280f19b433885cb0d294e569e082fb05aa4e547b68f9503fa2b9a9e0c2fb049201bc0c280af0ea2212c3ed80910226501ca078fd1089a19b42b486730ade4f02a07c05905f609240378185015e1d5441d87c50ea621343c4876f0ea2212c3ed82d50122044c3fc83bb28020ccc1c485af08160fbc20784a927ce241410a856d043e02dc22680a11dfd501e1c180910d5a1a949ca8fd1089a4f2e336867127671a142ed539585f609240378185015e1d5441d87c50ea621343c4876f0ea2212c3ed82d501221fe408983bb06660e241f784a9042e15b40e1844d1ee90cce1dd83892766117a17dc09106660fa417d91d9281210c496ec435249d47661f4843125390bee222807b081200b410e8113088a15a42b7807b08120cdc193840508160fa494e8f7d05f60ed48ec4333a5ba10d496e8251030a02440378113015e1d443aa8757109620ec41487db0f8a1d943d7833326e23e043bd8f7f25ca112498b8f188ef74dc419782fb0ef63ddc33e83bb08ca4ecc1c442fb82260bea3bdc32f00b2094405b83bb28020e242d784a90ac615bc0f9846505224e52199d2dd04a206140489291029a0ccc048818504a201bc057875510761d943bd93bd82263dac97284491e2e4c5e9e5856c8ef70944057807902261c1c10c821d043e007c0de823d0ef61124a06477b8ea2212c3bd8f931eae07f49de433384a201bc0c280af0eaa20ec3c0875110961cec1c181d91eda4bc47ca81fd03ce001402f41d980de02bc19981d91ec50bee2b684a905f5076603c875110961dec10c821d043e06f47a4803704060762199c0af0eaa20ec3e29316829b01e403780af0122044c9bc8219043a087c00f81bd029a4fdc1998fc2a7ef1124774c0dd01850cce3a9884d0e421d44425874700de3d5c77a80370665053603780af0ea62134390875110961d1c774803727623db4775832f02994ec62df81f924c13ba63a9884d0e421d44425874700de3d64774832f006605360a68086a52309440378185015e1d5441d87c502263e047b093171efe4b9422492911e314c5e2df9400a5bb02441f68fd1085e3e2403c929905d64efc0c2806f19fe02ba948c56d01ca0a642549300a4d70eec03180371ebd33fe3a8884b0e763e2403c92991eea4ed47af43ed830a01bc089844d0ad215bc67f93710ba619b43388f7f1d8619cc2e583ed1f0e1f041df884b0fb6119267fc113089a08bc75c8cff24a716e476151db83fa0a649354ec3886210bc7e14eb9848609347b14cff822608bc226818500de02bc3aa883b0f8a1e041f6862d0cef4ec428d462d889a16e638287070cda19c42e486948a373dac7bf8f9300f208740fe81bd03cd0fb6089844d0ada12a49fe832f05f70eec1c4422f889a15b4254818500de1ab4352866d0ce21a142ed805b25ca037406180791f023d8478c824d085e071607280a385324c02048c0910146071490a8fc7045e033c28d8fb528263f641f6824b087e01bc0e182fb0b7e16e4930451b819e01bc0c282d51fb2146c7cc85bd8e0a1c1c33e869119fd146e90a851b1fb23f1c21f824b015e1d44425873b0eaa20ec3e285bd00b21d5c41487af0fb618b40a585af24a607ca316c07b064e102405b82fc8b7b3f647e3843f1ee216fc169d3f1071508be04880a31fb2071490a8fc7087e01bc7c280cf05a63ed40c2822e8b7307f47cc451ba42a0eec7e3422fa42a3f1c03d83bb27bd071604880a31fb23f340e280cd018e3e6477d927b1f6a4de411742ff8b7e33d20e2c09101463f647e681c51f6a0b4c7c2863105fe0fb694f8f7085ff028c17d8f9903fa2d6217dc113281e0c12169c11300f24a649328f71043a0c24182821f049e06f4148830b1eb607e40f2877f10961e541309414838b02440518fd9038a4dc4117d3ed1f09071604880a31fb210ec037818504a202bc3a9884d0f123dc40e28f850c620b540e18216838b028c7b880911fb210ec037818504a202bc3ab88290f5e147c2928ec30de20fb47cc81fd045e19dc0e282ff05f633f414d8293061a18b48e641c58cee01bc0c2825105a60b340e285bd0b724732117c07904a202bc3aa883b0f021d4442587951d861bc41339257061a087c10d81bd24c207947ad85bd0b720a4c11791cc87db01e43a9884d0e421d444258747014601bc9bc8219043a3bec10f81bd00660ccea0c808707da05360a6800e8147033c8ed809101460ccc75c8fb904964e4c0c3806f015e1d443aa8759109620ec40187db0f8a20ac28d929f1f1e4b14330c67d1d7a198228dc091272601bc0c391db01460ccc75c8fb9049602bc3aa883b0f8a1d4442587db0a36485467e94071d7b01ec1dd85210cbe3af2290c3bb00f64b7228dc06f030e092c28d852105ae0b3c90a9407015e1d4442587db0eaa20ec3e2807b07764a442dd85b70cea3af623284610aa6102c1c48327080d) (ReplayFast.packedGroup 6 0x4f4467b45bd82261c1438385d30cda19c47d785cb060a507434a40918392024408981c70b7a3ee421a8ebf24f63c8497292f29e431c1438386911ed63e4c0fe867d16b93afe9df8cf783920244089814d0ada12a40e3806f0fbb3ebc9728f1f01ca060c3adc0af256e045a2dec1c9029a071c04887050e0e16ec2de866d0ce21a542f085c9278609047b545bd8122071c0a685bb039215647d785bd242a10bc7d8455982261c143838305061219b4338830b052219cc34a85af0bc217249e18f6b03fa15622dec1c90122044c0a6856d038e01bc7b38faf1f1e07f497284c11e3e3ecc0c183cb254516ee089856d0e121c1c111805b242a4fdc336867100ea1a141cd927b1de2109c7db8fb1081e0f3449343ff80c2001c1c442d78e0a1c1ca0341c985ae0244089814d0ad215bc2b684a9038e01bc21883bb03924dc426a8fb9253e3dec7c7824b0cfa11943f087b10eb602bc0a985bc83930eec21882d70122044c0a685690ade15b425481c700de16ec7dc87bf0fba054c05781c907fd1f7635283830d5a177c3ee45bb87761352292c2a906110b5e0898091029a15a47e481c705ae071c0a68091022615b425485690ade14941dd84d51f7210c4037832f07121f043e2884b10761f6c3aa845f081e0fbc2dd80af02a6241433ac0dd08e916ee9b8824b1dda270406b847489ab10c433686710ce616bc26a45b780f61022292c1c7070605341118fb92842053404881130ada12a42b4856f038e0e0c1118fb9077616dc1ff843f0d4a1ab42ef806f0a4a33e226ac38d09aa11921ffc43f07061d443aa884b10761f6c3e2845f07120e34205832707fe4bc22dbc3bb038e0e0c0a682231f7210fc04881130ad215bc2b684a900de0cbc1c487c10f8a212c41d87db0eaa117c1f78cfd0a4b054c057824f283505360e380910e0a1c1c224844d1f7205347d785251f261a4494f867d1ed607f45ae45258226071c0488449029a507a167c1fd16a505360e38091089a3ee422287050e0e053416786910a4a4a7c7d88f8f0c6219f47564525812211343828707059e1a440e38fb9029a092c2228449085a01bc0a486ad0d4a177c2928631039202bc0a98cfc8a4b3e547b692f103fa4b520e4c75510761f143a8884b0fb60eec1979401071216fc2548f630ac619f40e442cf838e02442228cf7059e3ec494a8fa6859f0b3c0e38091089a3ee494b814c859f024422281c7059e0b5e93d8fb0859f10b403781c7012211347dc814d0496054c057875510761f143a8884b0fb60b3c16b8cf70776149428f832f28020e242db85bb0952158c2b7867508c933de0e38091029a11140898cf71d7e3ec418283171f4d3afe048844d0d4a112435685df038e3ee4089863119ea16fc9f14cf7838e02442268fb9029a092c222842d00de044c0a980af0eaa20ec3e287812836070c2df940103d6502c7d8414d838e4e34048844d0e0a1c1c0a686910776071c7dc8445089210b405d81490d5a1a942ef87a70432087c0ec81530fbb33e42df85bd1ec507663df806f03b23e547b681fd260d1efe122824f1ec51e9e02e8f771ec207f42df8cf6829b071c0a69371257a3dea0a6c1c7012211347dc844508921ab435285df029a1e9c3df87dd26f249ec7bd47dd838e49ec77847bf8e121c1c03e840f084e330a0a6c1c7012210b4037811302a6053c3df8787029a4de47bd8305062e3de20a6c1c7012211347dc8445085a3bb40a68eea8f7f071c048844d1f7211142168f811eda0536127814c8f0f00cc197840f01121d2c3a4883b109a1f143ee8332838f033c0e3477f853218c4607447580b2030a17dcf8926f23bfa111c6ad0d4a4f2a0e3c09102260bec12482d5038e0fa42228569264e3ef41118fc908cf1c143838435280e493a111c07b012211142048337242a3eec75f81130ad215bc1938021080a102c1f4855100de1bc47b592dd0cba3c847c981fd038600e41e280630e761cf439f884b109a20ec3bf87870f7e1f7c0f3821704220d541ab84670b0e190c11185310bc611d296ec3e925b93ef62189326877b0ef41da8fbca64f024408981c7088a15a42b7807b08120cdc19384050816485417d8249030a01bc05787510eaa212c41d87db0f8a0ccc7dd9317878a117a7e4c07b08120cdc01084050e0e030c06b91e4838f0bec16a80910226071c21684311f923f0c97293170ba610d47e853179e4a0bac35886a51eda0ad4928c29918253f2621781c69e431ab4352866d0ce24fdc9d941c785f609240c2809100de044c057875510761d940e38f2127da3f0c9728449262e3c92790c1c705f609240378185015e1d5441d87650ea2212c3ed809102260cc42b684a923a23f249de8f21038a3f0c9728f249f93044c2b4856f0ce23f242e59328a3a3044c198856d09524eec8e84fc98ba619b4339868508ca0f347e44f2181220bec124806f030a02bc3aa883b0eca1d4c426878905aa4ef40e1821707de3c828e8cfcb25ca3caa0e2c18500de0712790c0af0ea2212c3ed8113066215a42b7856d23ce117c33983cb0cda3f542608fca866311242268fca838f0bec124806f030a02bc3aa883b0f8a1d4c42682d50122154408986f1272a4fb476081c70ada12a41dd83890f121dbc037800b001a0cc40ab8217042214d4174862923a1071e17d824900de06140578753109a)) (q (ReplayFast.packedGroup 6 0x3ec20e4d27b039116ee95a80ae845f0a6463541c9839208bc3ee842d086210d421785bb249d1f761178f6703920244037811319ee15b42dd84a9277e3ee43ee86ad0d4a0e0c7794cf7812201bc224844d088a3ebc7dc8fb10b7e0cbca008f5714ab1f0c199c84d0fa108be0e4809102260ccc2168431086a10bc117924e866706140e4809100de044c199856d095208bc9df80af0ea61d54426883b0ede1e243e887c50eca33dc52a91d1277a016c90a92e5038a4fbc94880dd1e5301e40614a55822615b42548091045e01bc0c280af0eaa20ec3e28cf70ea621343e8875110961f6c39d85690ade3dac7e581c51e46130c7e283cb08be102c52a8fc31dfb01ec2024a55812201bc52a840f27b63bd49bc8f7e99ef0eec67b422f8446016c90a93f7045e1f2e16a8900866706140e4809100de11242268445277e02bc3a887530eaa212c426883b0fb61f443e287cb1ed63db47ba832f1f7a0cca3e5c06f030a02bc3a9884d0fa21e243a8884b0e8e111422480bb01221f2c1dd83311f863ca41fc83f50c62001c7b747cb80de06140578753109a1f443c4875110961cec2268449088a02443e58fc31e5229541fa47cb80de06140578753109a1dbc3a8884b0e76024496a806f030a02bc3aa883b0f8a33fc2df92db280207e47ac41c9812201bc0e487cb1f763bf47da8f671f5e061c02d92151f624c1c9df8fb9015e1d443a987551096213441d873b0fa21d947ab832700163d3c1d783cb074a3ecc25484c7022e3c7a983c1130cda19c434292a30b5e3edc7bd83cd048e3d727ddc433085e4b0a77ec7cb039202440898efd1f76016c96ec9911dd14b5616a92bda72e05727ddc6ad0d4a3f2c2ef8e6f19ce39cc4c7865f05aa39d49518f7e9dfb024408982230cda19c402d92150d0a16bc9518fbb1dfa12e47b04efd830a02440378113049a02bc3a9884d0fa23d741e68fcf1f0e0fd420782d51dfa240406b80c29ebb3d7492ac0af0ea2212c39d8063000a49827ddc18500de001c7dd8f73079a3d8492a8249015d4a8e03c8219252b09b40614fbb801a0614037824d24c23d7610081f91eb91f2e0e4809100de02ec21687cb1f6a3ebc0c3921508963ec49df8fb9015e1d443a9884b109a1d1c3e88f57000e3eec9d78f7a9f774de410c8ef1043e103c0454f57a7b60fd47bd840f26f23bc27a7c0072722018a3e5c42d0392024403781851f764efc05787530eae2134414876f0fa220047ab92150f964a547a784b90e121c1c951855d08a60fd46f1929d26f2109a951cfcd1f0a0fd49bc840f1df53d3e0e480911f7610b40378185277e02bc7ab8753109a1dbc3ab8829100248543e5929507960ebc3aa883b0f0202fc193800b001a057495184a9075216bc0f381eb03f20bb47a7831d1a994a8e0c2842d038a157c793812b1fa53ad63a9884d0f121dbc0c2806f249e33fc3fc92bc8f970614216806f0de23ad47b88f6d1eea339c739855d059a15cc25987caa52b1d4442587db085a02443828707252a4a8c95e8e731b3e0e6473786c70b0e16cc32f8e7508c21a3430b861b0c822cdc7348e7703f2472a95ec753109a1f443b78185085a02dc05d809100de493c67f83f505aa102c206840f02b63f0477f8167009e027a951d2150eae20a44008753109a1f4404892a319fe0b54653839719a94a8e0c2842d01760244037855f27be3f349ed8f84a52b1d44425873b27e13d5e0488f6b1eae07e459b4fbb830a10b405d806f088e112c7e18f6b049a02bc3a88753109621343a3876f0f121f4479483f5000e1fe47b7cf7f26f2086477a821f01153ca612680b7017601bc205840d081e3eec77a9379009e3dfc9d280a094ab001c03181f91ead072604886ad0d4a0e0c0e482230bbe29547b38ebf1f7129561c181c904464efc1dd843100de044c0c280af0eaa20ec3e28cf701ba3ca403d8a549e531d5441d87c50ea621343e886a507061ab42ef8431012201bc794814b1ede4bc42df83f51f7b4f6c2078eeb9ec24de47754f6f8eaa20ec3e2843101221a941c186ad0bbe3ca40a58753109a1f441dd806f1fb23f447ba8cff09560fd42da82d51faa10347ed8ca707b63f02794c3871cdd33de1c18389071a0c9c19785b725e23f420e4c38301221ab435281c91f6a3d9c0c38cf71f723bce2ef8ebf8b7e39ba67bc431012201bc2238fb1065e33dca0085af0b6a19a43428fb699ef1f0c3e2884d10761f443aa83f5015e103c123874f9de24de47bd41c9877610c4037818503924efc05787510eaa212c41d873b0f8a1d3c67b812100c2001c01a814b1e2216fc7814cf780de061405787571052200405d80911de60a549ef821d096e3c540de93b11e2d1d3e3aa883b0f8a1d44425873b077610c41ff41c9830a10c4037874f039202bc1268f71096e12ac3e5cf1702563dba0e4c74f088e0eec2188383012201743a98755109a20ec3b787c5029a052c2d786690d0a071c09581c88e9f111c0c280bb077610c403785bd015e092412693fd1ec20cbc9bc821907123bac10f87cb081e1d3ca0c45bd8ea61d54426883b0ede1f140a6838883930f946cf41c7838e16d47b884b71e2d071e7eb84b71e5105360c2809100de002c197815d05aa4ff2048c0cf039205340e380910b7a3ee421a8ebf253e3e3c1228cf69d7f49ec0e3814d039202442de8fb9086a) (q (ReplayFast.packedGroup 6 0x19c434a86111b3d0f6e0fe8064829b024403792bc824b052c04887050e0e04949b8814d253e1a441fd83db030a3bcc7dc8f7b088a19f4292cfb10c6239c21edc091029604949b8814d253e1c14383869107f6067c1dd806f015e1d443a9884b109a1cec3b7878907b6002416a84b382b63ee2004c09100de057467280030012018c12c821087f74dcc67343db8e0a1c1c3488f7705533e240adc67d1ce905360928113089a0534779852525610536223844d024a4dc41dd83830296024408986a50d5e0534182830906160a4415182a909ae056c1ed823f03b239141068cd487b70eec0a5806f015e1d5441d87c50eca12cc0ec8fa907f64f820eccf99096e3c6a0adc3831f0a3e0478c832f254212dc3b5937b07110536223844d024a02dc05f80bb0776052c048806f0e0a1c1c1ed93a9015e1d443a9814d109621342d787db0ede19a49f386730d2a1194230840b03b23f347da840f05aa3bec0ad8167013d07661dd80910ae633dc7d98fb1081a07647d643db888e113409293710776052c048806f0e0a1c1c7bd8f851eee3e04121832f015e1d4c0a685bd109a16bc25587d10cd23e0c1fa8695081a3df40ecc3db1b3d04961dd814b01221c1438381250d2209a40ec81851f7239d433e8f8f1ec63d3475b85bf03f21caa0ecc14b024a09a40378113015e07643aa883b0f021cfc184926905224c64984473f8296049413481d9077608240a5826901221cfc3cb84b91ecd1e5e03780af0ea621343b7875110961cec048814903fa495403185bf00063ee49bf815c8e7f12e47c74269a77e1efc93441d98e0e052c05d81490776049439f8219043a08f410f802d00de02bc3a8884b0e761f6c134879703b23dd40fe926a8f2f0eec1c184070816106c230867d24fd1cfe1c186a50d5a177c38287070d221e9c7c442699ec63d349f58f9c824b0eec0a58113089a049405481871de63dc47cc8305061207f41858291039250447c241c98176087410c81bd043e4a22092c44d029601bc08981c906120a440928f711f3207f412080af262a3d3a092c14b024a082413492bf048e3d8a134c125022607241848291060a0c2c22383bb029601bc057875510761f143c0826907f649d47b643fb80de02bc3aa883b0f8a1d4c42687d101220cbca0083fb0b5e0a9698f820b19cd09a67ca832f07123e2c25b82a51e35049608981c9060a0c2c22380bb0776052c0378eb5043a08640de821f1e9e04941208f6d1e9200dc10180630e761cfc425883b0f821e5ca0082691eaf16bc9964125829601bc7b18f951e9a0cbc01b81f900c61cec42587c10e3a0e2400784b70956038c78d8f97024a3c1a7a7c0bb0776044c182830b1d6a086410f8447015e1d5441d87c50f023adc98f92590b5e07f4a008f6c9d6f044c184829101763d8c7a681f925953ad67bb8f61048207f4057925527361d420e4c44d01760eec0a5809100de07247b88f991f6a07f49ef8f8519ff0b5457041c9888e0eec0a5806f039233fc7b38f8f1ea609040fe803724e533fe32e83bb0296024403786f10e0a1c1c75c93fd015e0cbc3a9814d0b7a21342d784b509561f4433483fb07ea1a542c386410bc218d44108d9f10ba186c41e86db1ced072622380b701760eec0a5806f275202bc3a8814d109616bc3ed86690ce6118467b840b1ece3ec47c7840f081a07f492b8ef125c23eb20a5c1130392052c564c42d086210d42178fbb249e15a42e98fc91f850cce05783330ea520e67e38f851fb2485416a8ac91f9913561dd81130ada15a4254856f09a91f762078946829707240a580590122044c96e414ba4f6052a3e9c44b1f491dee19793da89670e24005832f02323c9217cc4b7022d052e0a582f9030a3bcc2248fae85f3052c0e493710fba024417c8f7b1f5e3ee490a940285f307249b887dd033e01bc0578757105220043a9884d0ede052c0488eb5025612e47c284491efd04ae9b8806f0de2339c739855d05aa0b342b9929d1d6e12cc7c1812b1e31052e3ee81c9012201bc08983bb029606140c18ef31f723c7c2228fb1065e3d5c3e9883b0f8a3d3a0a5c1c926e21f740cf809100de02bc41c8753109a1f440a58fb51f7211147d8832f1ead052e0e493710fba067c03780af0eae20a43d7875510761f143a9884d0f121dbc41c80b700b202443bd82d502ba002c004814b042216bc10f82f88ef74dc47c284450eae20a43d7875510761f143a8884b0fb64dc467f877b1f0120e61dd87dd039202440378113015e1d5441d87c510723dbc7a7cf4f1f453dbe2a883830d4a1abc26b8f551e3d20e603780af0ea621343b7875110961cec1c18551089e0eec05b809125aa1d5c414880107d20724048855f0aba12c42b888389e9f016415381ed03e600a42d7811f09520e323eec1c926e20244226844b1de61f747a5cfaf09723dfa779c185030e3ed23eec7dd03924dc47bc8fa319ef024425c47dd8896111c22680b703924dc402c809100de1a943578cf7015e0c7413c86670d0a07cc15384d70fba3d2c1248f1f1f6e3bcc7a94f4b9f0e3c647a58ef3896e08145934cf783920eec9b88059012201bc08987510ea61d540a6884b109a20ec2d787db0ede1d9433481f30ce60a4415384650ade0c740dd816726ce4fd478c47dd9f6a09247c2414d8eaa20ec3e28753109a1dbca00814b029a) (ReplayFast.packedGroup 6 0x44c0f28f3900ee059400e8ee900064cfc79c92b302c210b4223844d08963ec47da84b31f5d0aa603b8165003a3ba20f2c0cf0ab2000c08981e50552174c79e80770ce90aa6067855900060584384870704464854154807700ea3cfc21383ef12ad0aa606785590446016c0898ee883cb033c2ac866d0ce619c42d782a9049201c400184310776135413080af03ca1d443aa884b10761f6c3e2940508c23d0c7e6840b00ee10122acc003089a09842258447085a02fc05d82a9049201c4057875510761d942ac85bd0cef000c0898f3d24b60594791802901be4e6408a45bd8006044c0f28f3f1f9a496c0b28f2501be0be22acc2a900e20924001844d04c210b40578753109a1c84225844701761494038800302c2044c79e8f6b1f8605940e183f301be03a400780351e151496001844d04c2111c21680bb0226079479f8fcd1eda146e92d81651e4a037c14c93ce8553000c08980cf05524dc47998ac900ee19d40018f3324b63c6403b811302ca03a4782803502c2111c226844b04d23e1419584b387e60fee1dd84b700c20fb61c492810e750f6e00181131e723dec03b92cc8553033c00181130552088c338866d00b60e0c2d785c925464a747998f611f0e01cc2178077049a0f349fb82611eb90aa606780030176111c226844b05520cac1348261049a10b40f2432b8006044c79e92cd1efd0aa600181131e5e4b347b042698006044c79f92cd1f010796001816107de0792130c189031a3c9c92d8f4283cb01cc1dd81c9015e16bc3a88669109619cc92641c980e61cbca004003819e000a0accf671f721ab435285df1f5e16fc735414d82520ad20a5d3051a9904ae216940924a504960fe81c8815b4c2c7ba409180f202bc3a8884b0f2a16ec9308291037a4c1410d821f04c1000e0a5809102261ac43528003085a02b42188435085e3eec92784670ab24b1c095921525ca3ec47b6812507d904ae21a8431085e493c0488f6b1f5e3f0c0fe940919fe4762092c2b51e4a002616a8299180d000e0a580910e0a1c1c154869100064a7c93480090cfa2cd40fe9308801304940a582a900064a7c9348f2104d21c14383869100de05240898f63001202bc0c392a925ca3e62004c1130ea61d54426883b0fa21e040048f7700f208741848f4d037a0a440fc81e4801348547ca809100de18c49ed83f9166639c4195820108aa3e447cd83d31b31000e0a587050e0e0aa4348809107b6056c154800326e2067c0378091024a052c38287070d220f6c28d8185015e1d4c42687d10f121dbc3a8884b0e760524004400382560f6c0a587050e0e0aa434881250122044c1fd8003030a060c33b8ef280070aa41ed814b0e0a1c1c348809109660aa41ed814b0e0a1c1c348809102b6053403c82a9277e01bc057875110961cec048812502961c14383869107b60fec02d812b249e3dd40fe800300c60ebc1e583c51faa3f0419a83a50952131c0e28f2a800701bc0578753109a1f443b780910062001c001800500660fd40ac85bd1dfe102c0b3821f0149053615493bf029a0f6a095c3db02961c1438382a90d220494048873f26e2067c28d81850255146e7dc8faf1ef619f490a8524825701bc0578757105220043a9884d0fa21e243b7875110961cec9b8814b0e0a1c1c1548691024a02440a4876b089220e40958009a49e3e249bf87f90a3600223b5cfcb1efe19f416a8ce48e7f0f6c0a587050e0e0aa4348812501220fec2248ef301220494154814b0e0a1c1c34883db07f648549df80bb00de1cfc7dc8f671f6219f40fe8e7124ae18c410f82191ef51cfe04882a902961c1438386910176053410e8219037a087c2de815b1ee916f603780af0eaa20ec3c0809103fa496496081e4829b01bc0578753109a1f443c4876f0ea2212c39d814b0e0a1c1c1548691024a02440a4815b249e3e249bf87f9029a146e672845507e90fee0ad8fca87b7052c382870705521a440488f8f1f3a0fec0a5807925323d8c1288185012201bc10e8f4d037a07e49308e730cbe39d2154c1250296044c1ed830905520b5c15187d28553052c154851b0ab209042dc8f6a8a37044c184829100de11342258f6b1f8e07f41208187263602bc98a8f7e87b704940a5809107b64dc416b844b1e950f6e09283db0226146c2de818503063bcc7d78677a5923c7a2dec12507b6146c0a585bd0b723eba2dec0910972052c037812507b6090c057875510761e0428d85b90ced146e0a5809100de02ec226844b1de63dac7d7824d03fa02bc3a88755109620ec3ca87810a3616bc334867324ae099c10f930504320a4492e8f7e8a373dac968851a87b7052c154cf93089616e2092c14b01221ab435287050e0e0e0c2de8691024a4a7c93485df02b63afc7b1412582961c1438385bd0d2202441ed937107f604940c284b2824b16f41ed9371033e02440a587050e0e1a441fd8125077601bc05787510ea6212c42687db0fa20aa47dc8f7b0cfa1dec4c5846127f63ec2154c5bd07b64dc40cf806f015e1d4c42687890ede1d44425873b0122052c38287070d220fec1dd82a905aa00221edc14b0e0a1c1c2de8691012201bc9df83db015e06147dc815b1f1d0f6e38287070d220eec3a8884b0e761cfc0ad83db1ee91cfe1c186a50d5a177c7b18ebf1f3916f609283bb0296024438287070cda))))) (q (q (q (ReplayFast.packedGroup 6 0xaa419541eb822615b47958f111f123dd47e58189053200d40e184c1096a3f543b08767109620a43ae878301ee07ac92e84890b5e08047e083a707a63f6a2acc0770226059406f925b00060584039843b0c623d8478c8299022a1d9c4148757015e031c1abd28d1dd90d56001826100ee044c0b280df24b63e247ec84b500e24e4c3b388290eae1564057432b800605840898f3d1e8e3cbc79f82d100b601cc21d807926f24a8c9fb8f2d1dce09840df81f9018e498414dc65f16b90a4e0e393bf015a000c089832b0ada12a42de83e900f61014204840b005a00ac193833724923cec7a38f2f25d600e41da843f071e1f043e187c91096213440187bd0e421e141ab8355043a000c0b0863f0b0a3acc37892ab1e66070c9689319001e08040fc829b052611bc93345bd815a044c195856d095215a41c181c7277e1a9435785bd24b618a627e84d28b7b0e0c95780031e8e3cbc79f85bf065e0e3c79687c9037e07e4401878503cd0cae35281c70d5a0e0c2ef93bf015a000c089826106560fa403d840900560c9c19b92491e763d1c97583b5087e0e2c4dc87c510761d549cf455d80ee044c0b280df24b6000c1308f2b052a3dd414c93010ab3031c1fd432b838e000c13093bf015a044c15480cf07064abc0018f471e5e3cfc2df81c885a3000c9ee42518d4a1ab41c185df05fa0b42056c42d017e02ec0e380030226033c056832b04c215649b893a104a2496c0b2802901be03a40f7855d07d2485494e8f2300e215c6057855f83da1d5414887248abb16bc9b893a100060984067842d02c2113c2e783990aba01c405787510eb2212c401873b1056157c3188fcf0cf2198a2afc0cf1e223f6c01a93a28abb1c14383868d1f123e1c33c83cd1b79156600180ad065609840e393bf0ab10cae05f80bb00060584089833127ee111419586311f851566067842d0176044c128925b02ca00a406f821d0a420fa490a929d1ed63c8c03882990e511486216800302c20b4c03880af0eaa20ec3b284b50c623db42588f24896b3cac2588f7485a710b405d82691ec23c640398299015e4adc9894251819e10b405d800302c23cf47a3921524e23cfc9bc821900e63cb4773821f015e00dc20792e3011502b605f80bb038e000c0b0811304a2496c0b2802901d208749d0808d03de16bc0568445096609961dd80cf085a02ec0e482691e1a01c401a9332815b071c128925b011a02fc05d811302ca00a40f781ed052216bc10e93a10776033c216800304c202b41328071015e1d443aa884b10761cec3e282d2815b0e0c227800304c202ec089825102ca00a410e93a101be496c067842d015a01c405787510eaa212c41d87db0f8a1d9429081151e4d02b605d811304a20594014821d2742033c216800304c2072492d80df24063e12046c0bb02260594014821d01be496c00181610d621a9415a808d088a02b4259c1891e563c940f2c6311e3102b69d080cf085a000c0b081e505fa01c4057875510761d9405685bf1e5612c614c811483cb0e0c35286ad0bbe033c21681c91eda028e1658f24811b496c35886a5056a0e0c35685df0176044c0b28029043a4e8406f802b24f2059c1dd80cf085a000c0b08261089e101c20581e50146099403880af0ea2212c3a387db08c2339c105808d1cde197c1fdd28d1dfd07961c186a50d5a177c7ec8f711e4e16fc16540a3a7420eec067800302c2079417e8071015e1d443aa884b10761f6c3e2845f1d7a154c79580a31ee90bf67c485bf1ec107961c186a50d5a177c9d080cf05a201c40f242d19ec23c64165c299190109461dd80cf085a02dc00181610de23acc7a3825107f64dc49558f3324e218bc314844504c23d0c05787510eaa1d5c425883b10521f6c3e287af10023af417e855d0abe0b2c1688571096a12c48e643fb80063d1c12883bb0706033c21681610d5a1a942ef8f2f0b7e12cc938844507f639ba259c00326f23cb477381f90e3d0fee0018f471e5e16fc1c186a50d5a177c12880cf085a09842278f431372079605787510eaa212c41d87db0f8a14820e3c0030226033c0e38f3900ee059400e8ee900064cfc79c92b3085a111c226844b1f623ed47d7832f07f5071e0e381e50006044c28d85590966088c2de805b27ee3eea2dec1c70cda1a1433885af03ca033c00181130d621a94111805b27ee4a8c137826102960ad492d8f2f1e8a093410093c48ab30e0c25982228a371c24383807700ea01ec77384270fba3cfa259c1130ce9071e0e38003089a0984225842d017e02ec067811306563cf4038824924b605940578f2301be1d5441d8765022a19dc14c8f6a838f000c226844b088e079435286af038e3cfc7e6925b1e4a135c7aa41c7838e4dc4001844d04c210b405f80bb019e044c259925b02ca00a406f81ef0b5e50040e487c7049220a47c28f190ece0be2259c073038e4dc41dd8003089a098421680cf1e6609240e480af0b5e1d44334884b0d0a1cec7a293551e5a081403141c7800611341308447085a02ec0678113038e3db41348f3f1f9a0934038851a838f000c2268261085a02ec08984b324b60594014821d038e092426ac24d1ec1071e19780730776033c0e480af0b5e1d54334883b0d0a1f140e383888967000c2268261085a033c797824d039216bc2da86690d0a3d120f2c0cf0006) (ReplayFast.packedGroup 6 0x5847cc8f1b03b23c1c7bb939d006a01c41dd820b26d62f4c04d8eee8393000c0898f351e264aac7a380cd087e02bc3a887550eb2212c41d88030fb61f1441581c90b6e0c9c19b8f3b076a0e2425484b70ada3d0a0f5c00324b63cd49558f47019a10fc05787510eaa1d64425883b10061cec3ed87c5105607242db8337275907260018f47087e3cd406687050e0e11143488f430cc2056a0aac44705ad023602f9215015a000c089808d014e02ac13084450ada16dc2de84a9064e0cdc92d84c31e763cd479e8f2f077a00e40fe83ed00c502360568eb900be48541f48003011a4b1c79e8f6b019a496c2dc408d815a017c75c813100f6044c0aa8165005602342044179896e318a0aaceb902620fa40018f471e6a3cbc975843f019a07f49e280031e8e10fc1f492eb03923cba098d2150006044c22394090b6e00ac19b92491e763cd479e8f2f255600e41da80cd03fa018c39d884b0ea210c4057405f80060584098817926e20b4492d84b3026205e49b882d100ee044c0b280df005202b4195925b2742055402f8f251f0201c40f580af085a119a0f5c0590abd017e098817926e20b4403b811302ca03a406f802b005202b4195925b0006058412893a102aa01cc586800302c24dc40f280590eaa20ec3b2805f0c624e64989405f8eaa20ec3b2875110961cec02c8f111f9600d402f8061022e081c1d784a91fb6173c1d4417982aa04c4056800302264efc149925b24f205e40c482611e4611249814179815a04c40aa93bf05260cac92d81790c524b1a0bcc131277e02b40aa829300ee496c195811302ca00a406f852103d610bc95d807300ee044c0b280df0656496c05787510eaa212c41d873b0eca12d414a82d302f24c9402f42d380e602bc3aa883b0f021d444258795043e000c0b081fd04c6197c93081e9037e0a6478a42959e3612c47b141eb80ee044c0b280e901be00ac00e927902ce496c2ac81eb06a90a4e00181131e8e3cd479f8f3d1e5e01cc21d8293031209849728f1285270334057875110961cec0668003276a3cb20aac131015a000c0b0815526e20b4492d832b09660b4403b811302ca03a49d08383255e0a541498f811e1a0b3e038803526810a4e9d08073015e1d44425873b0006058403b811302ca03a493c816705261e1c31883fa852b0b4403b811302ca037c92d8383255e000c0b082cf00e602bc3aa883b0eca07941698631052a045a169c2f91f0907960f28f2a859f3e047928fcd00e212dc3ad42519f2a3ddc3188f9c82ab0e0c09880ad059e496c0aa808d0b7905560568131277e0b3c03b811302ca037c01486a524b60cac1c186af0a42099409893bf015a0b3c03b925b0656044c0b2802901be14841c192af0aba02bc3aa883b0eca149409880ad277e0b3c92d855d00ee044c0b280df0d621a9415a832b07064abc0aa82512576087c169455d8d5e1a941c184d70d5a177c0398fd11e4a3f3497884b712ed0b4e0fe83830d4a1ab42ef855d24b216fc67c82ed0b7509467ca93891e360764039930082ab0b3c03b925b0656044c0b2802901be14841c192af05a609441aa8f9500e2070c97881548a43087429042cf87061a9435685df00063d1c79785bf00060b3c79a41c980f208740de81e702a30eec3954131815a04c416b8151026202b40e4925b06563ae438287070ce219b434a85e10b924f0c7b585bd0b73476c79141c9800616e479e4151826202b416b813102a2496c05686b10d4a0ad40e446299eda476c79245bd8006044c35286af04ca0982195c113251a4e9a169c32f086e01cc75c80770226059406f925b015e1d443a987551096213441d873b0e421d943c082d30656149678b92fd022d0cae03b811302ca03a406f925b0386003c01a8f071e0207f414c925c85a701dc089816501d23ddc78292f51ec1072603b811302ca007492d83830d4a1abc33880c30b5e03140e482658ada18a42b441c99d720e0c00186a50d5e098426b81c71f2a3db47928fcd03fa12dc14c8acc838f10dc0e44151826202b40018f3f05ae02b40018f3500063cbc0fe832f0706000c0b086ad0d4a19c433685db0c220eec0a883ef15f904c60568003022602ec05f842d089a112c06782610262496c0b2802901be03a410e82a5038e3e4c7e18f231e1601cc05787510eaa212c41d873b0eca4bd408a93991ed5071e05680bb022604c40b28029043a0a940748003089a098405f81c703de16bc13242a5a7524f247bb4293819e3c1401a93f2838f02ec08980ad02620594014821d01d2037c92d8003089a0984067842d1d720b4c03880af0ea2212c39d81c71f2a3db497a8f0c838f0cbc21680ad1d72000c2268261019e02ec089813102ca00a410e925b01be03a41698071015e1d5441d87c50d621a9415a81610776099429283890b5e4c1415281d88263000c2268261019e112c2168f351e7e3d0c79e824300e607241dd832f015e16bc3a887550cd2212c41d86730fb61f1423283890ae612dc7a08f1302623cda056c00302c2044c0e380ad1e724cfc7dc807702ca4acc015829300e2092c3188fb1242a10247d7842d088a033c7da83bb03164cca149c3db015b071c08987090e0e02b4149937105520b4403d840508124d1423a4293815a000c0898293065601ec90a84091e7a00ac0b2432b8526071c9df80ad0226)) (q (ReplayFast.packedGroup 6 0x2b6014801f0d621a94357812d055a02b408f412580063b3c7668ec5049a00f420780cb01574dd404540318d5a1a9401880a727ba06140c18ef31f623d9c7bd8fb91e3e4b9431885df1f5e05642df815319e9029e0558f39031209840538f12815706140c18ef31e3e029e97280de80634aac00180ab024a4f74098817903921ac435282b505aa00c47b692511e4900c635886a5056a029c1c182d502aa036c01881b105324fb47954119897201fe29193e505323dc2018c2d5119e301c60783f10a46079431883f301ca3dd47ec8331038615b425481c502321d9c3b2882910761c9c3c68771001e08440ab803100fe087c0b3809d1dfd05e6001817903933b5c09f8fa282f31a9409286ad0bbe04c49ee86b101560ad416a81791eda3c947e892f1053230320bcc131024a4f7435886a501560ad408981790d4a1abc132417985aa05540e48179180d072635286ad0bbe07247ba8631265e3d9418e8c9a83930a647918f2b03ca0bfa0d8d3ed1ee905e605b80bf0d4a1ab42ef87090e0e303c606863107de3dd47e58c010b6a109c2108fdb008e477a0aac0031d9e3b243bf8ee2826304949ee86b10d4a02ac15a80a71ef63e047b08f191f120a6421d813107060544224856d09520714224856900063b4406d80550e121c1c0658eed008e055421083d500d10556023807501b606bc04f4151a55a31aa098c6ad0d4a3dfc2ef82fd1901049635886a501560ad400187090e0e04949a98f391e7e3b2c7978f1300aa036c14c81510896030c03a81310a3505467978f1305321a9435780df1e7a135c0bc8f42824b02ac3848707024a054402d8383089619c42e4815527ee15b403a84c10736109c0b08fb11f6e3bc47d9840f0792249a0b0c2d51219055635886a5056a1c24383800901b6030c03a842702aa3ec496287dd1de1055616a88cf1202241447c93e507de0a647b641518d621a9415a86af0446037c26b800902a23ec47b38faf1f6a3c7c25b852318ae3e8c59381e11c86199c8ee41518d5e1a9406f84d705aa339c9f281511eda3f0c7e68299096e30120a8c6af0d4a135c9f285231ee23f1c14c8c05095e05047e940098d621a9415a80031d9e3b2476b85670011049635886a5056a000c38487071da23dec7c08f611e32015406d8299024a112c061807511d22384098c42707de235a092cf190d4a1abc06f8f7f09ae3e1425b852318ad02ae055812527ba049c098411385aa4a5c0898fd88263000c35686a51d9e3b5c76d8ee305aa18c4671856725ca177c17f8ed8824b02ac02b800301ba049411180c325ca049c76580030ace1f2c76b412580060494097c1271d95049622680031f7e04940938ede824b02ac0938523000612e476b411385aa4f4a056c12f099902ae00181271da102a635686a51efe177c17e938a814f029c12482471ecd029e26a8f7a811b3e9c02fc5231f51000e001929f00bd000e02f8161026201ec04680ad014e02a402f800302263cbc79a80ab1e660c14184821d06160a440168125081102ae04680031e6a3cbc0fe8131242a3cf41f480ad0156029c054805f02aa49a4975815125a1055605680a70152017c0898447060a0c24336830b052219cc907413182aa023405680a70152017c00181131e5e3cd40fe813100f2499410e821f060a0c240de9292826307f40018f3f015a029c054805f02260b44799830506120c2c148920f24be19cc3c2866d0cd2200c22585af0f92500479e40df889a088a056c05f019e4a7c0aa80ad011a485402f80030d5a1a947978f3d1e6a07f4120813124d2177c21f85bf278a229c98d40ad819e017c0568113060a4dc406f81b1035a49e20d8c05f00063ccc11f935081bf017c0568113060a01640e4807724f2059406f81b1018610b40ec80af00e201cc13441d980be044c18482910eaa20ec3b2811500be044c18482a300064cf20e4c05f015a044c18482a300063cda056c05f0d621a9405681c924b60cac9b092b9062e0ac20e4c0cd00be000c9a840ad80be02b40b0805f02260c140018f2f04824cc479a4161a4b64bca056c0ad02ab496c979805e815b02340018f351e7e3cbc21781fd00063cfc039805f022602bc98d87551e6620ec3c092ed0611023602f800302261ac4352830506120c5c99d82b080bf000c08980ad00be3ce47c7933f00ee05941958029005602347d892150812101c7d7842d088e111420583db043a067c7dc8fb500e2062c14a80ae811b000c02f933f1e7201dc089816501be007401480ad06560584039808d1ece4dc47bd82a50c623ee40aa857103163ed40adc44d05ad055621684370ba63eba046c0730006017c79c8077022605940748f0924f2059c056832b25663e3c97a873d109a1d249468ef1081e022202fc0ad0006044c02f807b242a02349b882a502aa056c05380ab04c211142b685b7080a16f42548327066e102c92d84c31e6a3cf47a383bd07120a4c3e0415ba42a01ec1f4800302261a9438287070d5e072492792c71e7a4a74066925b02ca01c40158409080e10b4222840b015e1a4496184d70ea219f40ad884b1cbe1f6c2a984628393485403d81130d4a1abc0f581c924f20594195802b01d21024203842d088a102c26b81d904a20a54057807100da0d5a14ac7510527212c3ed83bb0cfa1182128cf89059e3c420ecc1670006) (q (ReplayFast.packedGroup 6 0x3c640e1852305323e1c98287ad03fe07a2056c031025a02b400441c3808e05e20d8c04703031a540bcc61100d101fe001807f02ab3b6c09f8fa6826304fc7d4412f8e0a04fc192412580063b4c0928f98825b3e142918113000604fc76840df8eae02ba03fc03100fe0984018807f1d72061403780df089a15a42bc812d025e0b540e18155043e04c4108878f10061d640acc42f25f5055606c81af25bd04c609f8f8a825f11342b684a91d7206140378f771f060344097412d889a15b425485690af2154475c87090e0e08e4213812d026105461f78b7c825b0614037842f02a23bbc77c80d1015e07143aa8ee5107604b49744151885e0b54065840f038a2df411281271e3504c6226856d09523ae40c2806f1eee3bb47c180c9025f10bc057862d0eaa3dfc41d812d865e0edc9c040df9d72061405680df05aa070c092842f01b201bc7cc80d1015e1d4c426876f0f12084410f92df254e059c78780e302ad037e0928f84815b1c243838239084e02b416a80df1df60496291813f02271ac43528705055a0c940a540df881e2df465b82250a463e62056ceed1f0a148c0aa407f9d72061403780031d9e3b4476980d1085e0b540e180af0ea621343c4821104423b32018c0030d621a94357803100fe3ce47658f2f11e615440c88141056a3c4c7a084d1053212b4631407f80fe028e00181c880ff028c01880b900061ac4352807f1db63db406f82b51e4a0a643b48f81043a09a40568fce81bf3efc03fc031032a01fa054c631270d01fe35886a501520ad403f80a3070600c40c080b9022608249bc8219043a087c06f411980063b3c7648567045d037e1c1806f0d5a1a9406f82690bae04c2089c12505aa046408941259ec23c6414c81508227303c603863127b101fe01886b10d4a4ddc03f8f6d1f9e064415a8f25053202b67ac81fb15b5029e14c876880ff00c4060866d01721ac435280a9056a029c9bc821904d6052c0ca8523018219c42d7937700de06047ad8efb00fe4f1c7b88fd703f6093406585ba814f00c40ca86b10d4a02a415a80a3070600c406080bd00061c2438386af015a044c0a58567255a01fc16a80a708420f5419a814109a20e92089c0c10cda0694135938e815b1c243838179084e044c16a80a700fe0a6405641139ec23bb4956840f053230ea053cc0f180e0fbc60040a380de00c40608223255e028c7d88f671f723ebc99b832f0b7e064478f80e5014e18c43a78f53007a003c390884d0f864b3c9a640a78182088c0ac8523032a3ed2051c6a50062030411186ad0bbe1ac40538f6d1fa24bc40c882b50145029e01881950d621a9405482b50062030411186ad0bbe01bc05c87090e0e044c0539379043208742138179043e06f407281b103b207ac2918251015b4ee40a540a9832200c2053c0a91f0900c600187090e0e00c403c9379043a005c00f80a7015a3cfc7658f2f1e8e3b9c06d80c3024a09a413284271e8a103c2d98dfc824b02b40538f471e5e3ce435886ad0d4a177c79e85bf024a0ad41658f12824b02b4001812e815b029c0188079043a007c00187050e0e02b476b8fb9024a0e0c9fb8269258a1a347db86791ce904960188209015a1d3c7a9803d014e4cac7d8806f277e01e410e81bd1f5e0cbc0928f1f01ca060c0078721109a1d4c06580ae824b000c0938ed6815b01bc053803100f2087400f80170432087c9bc82090d621a943828707030a02b41c193f7025a036c09280c3056a0994134868d02623f3c7b68fd10cf216cc75341318e0a1c1c3468709084e05e409881e500fe0a6473a86791ee507960f28c850cbe321a098cf75053204c2134c0db003e005c1ec806884cb036c1cc806882630bec9ec840f187504b600180df1db504960188079043a007c0568029002e1ac435280db025a030c156811f072e01a206fc0031dc610ec09240ad830a01bc05393bf00624de438486b10d5a1a9438392af0bbe02b415a81310aa2109c06f8ec11eda3c947e892f11dee0a646348c7d181a310406582cd038a11c48e940df8e0e1c249bc842700f2086410f821d00de061406f86a50d5a177c0de8209036207ac1288261827e3d92128c7070e12109c14c8ee51e46103c2df8dfc83d74de410481e504a207ac77541e583ca31a2128c5bf1dea07ae2078c4483cb31f41f78c40836301bc79582fb1ebe3f2c07281b0826300c403c821d003e4de410c821f014e01bc0c280df01b6113c06140dfa55e04c2056c0a7255e00c403c8219043e4de40938130814f00c403c821d26f2000c38486b10d4a1c1c357842701be113422580a71e863cf479c8f3f1d963cbc77380ad081e0ad478984d7053212dc61c40a78062037c225844d0e0e1c249bc842700f2087410480030d4a1abc0538ed71f621d3c7da8faf015a103c2918f1f09ae12dc6e840df80f2087400f92a30cd9029e03780a7006201e410c821f043a4de406f8ec3026202b40f28f6d1e4a3f0c77b8fcd049a0a6407284b701964c020f2c0df0d4a1ac415a8223016e01bc383870926f2109c03c821d037a007c00b8219043e0824356817901ca0764291814b04d619a403485db18d604cc1ee829902fe3c0c7b48eeb02d2105453041d99f8e3d6c77d81b1865e00f420780cb0116003c9db874a82f31c1c384842727ca3b940aac40f1bc504c600181251db5) (ReplayFast.packedGroup 6 0x1f62166c80b0eed0b2e4198826855b20cc40e42a990661f32153c8331025087642e821c854b217441042a390ba206210dc7b104350a563d887e0852720a4400426990521fd2108c84d0421099e426877c84cb216c381426190b21c0a128c8510e05090e4278702845f215c381422390aa1c0a10ec8350d45086e3f18476801f1cb400742198e46003a108c721001d07d638e800e83e7039494741f18dea4d8a0f7c7130fc9029603a80a4814301d405041ed80b207b20f5c07b080507a603d840683cb01640f841d980b207ba0e4c05903e5071603c821a8387016c1d3411f80ae047a04fc075013d027603a809c80d30154034415f80ee057a0b1c07702c506f602d83a88363016c1d541a580b60e920cfc3e900fd064603c821c83031b3490e4179867a47da0b2c0031dc5056e0018ede82b3000c76e415580063b6a0a8c0031db104c60018ed2825f000c767412d80063b32095c0031d8904960018eca8233000c76b4113819a4bd2057c65b046d02a636786e6814715f42bf8710811b016c1d64087832a15b203fd27b0011017e425876c8013021c7d38009010e3e8a004c00924b6021c0c786b10d4a0abc02f807702ca0074051405f8012052435886a524b6021c157879f0e0a0234192818f251a1c24383805f084e01fa051c02903d9021e0468009000604fc76d8ed700e6063c93c817502ce4a3492d80031da63b249888ec51d8e090c0c4803b0146021c3a4884d0ea60562051c003043e089495d8ed0811b02349b880590012496c03b80030d621a940c7928d01ba028c93c8165055205d40148015085a07b40f782af063a4d7c13882790b96087c0bc819f1db63b247628ec700e60624065803b081e02aa046c00924b61ac435282b5000607240c7927902ea4a340a4879f24b61ac4046828a80ff01fc0a5405f80be3c72048c0031da9023618e813f0296000c38487071d9e3b6c764829907de109c622407f87de311202fc2991ec900c6057926f0ea1002603f80091f4600c4004c11300be002435886a50122046409f8127055e02340548faa811b016435886a5055e052c0f985cb2652023208cc09100be04ba048c11305aa017c004937100061c1c7698119012204945708c9304ae08dc5c141258006056c2b3409180121c141928091002e049208cc0031da63b6c38287071dc61a4408c4125a6e2049406a807500063b4c02c87071d9a08dc110809d170606948f885668123000c0488ed900b21a9435781ef03da172c15393291d92159c76f84d703e904960018ed31db61c2438382391d8a08945c58b83084e054202fc6b10d4a017c089812b024e04fc1578fab024a02a60548fa6824b017c089812b027e3e9c004805900be4dc4089812b0d621a9438381250476011c09380dd027e0abc0f681bd03e601a403a81ad0352027c23a840b085a0e640c8412581ba016435886a504ea09c4092831d002e04b40f6412b80063b6c9f68ee2824b0c7406e80590d621a9409382af035207b40f9802502f24d6c23a405f8006055400481250122037402c86b10d4a10bc089812b030201d40238127027e04c4157840b03da07cc0de819104f2052c9ad80c3032a017a0c8c6a50d5e0504269813f049206140049371255606e40d6856325be087c9b2878f10061dcc3ea805f27fe0cbc1fa41818e121c1c213813f024a03749b880590d621a94383823b04ea04c400b801303da07bc157935b029b064406141318d5a049438385a70122037402c87090d621a94357812700d20abc0a0813303da12841ef802d06fd04b609382ae8257024421780031db20cbc04880031db2049477083b905aa092406e937125561ab4383812b04e2087c76685a703824d943c5883b0f8a0e2c2d78671089a159c57085e919c104ae001831d1da904962e593828227002400193711da204fc7bc40ad8736134a053c3b925b1024622585d28013002403fcf37000604fc76540098012028a018c003027e3b5a004c00302aa002401887050e0e02b434881950aa23ae40c2806f0d621a943788125012210ec053812b055a044c28f807f061a4cbc75d862707de034433e81590e061d44428884b10a61f6c40291e708c215bc2ba8569076e11247d2412b80064bfc01880090e0a1c1c3488091014e04fc00186b10d4a19f409482b51d920a6464340a7814e3e2a054c2d5015102460488faa824b1c1475c818500de0c2c19280910876029c09f80031d9e0344057867d0ea2212c3ca930f04cd04660018ed105aa18c499a40ad815a000c0aa40ad815a00c4001811902623b7a08cc6b10d4a148c089814d029502b63828031064a04fc15b81290231029e001813f1da50246001926280ff19f46b5400980060024048815480131c1c018800900f2086410e823d01aa06f400f8eb90d621a9438280c1032219c433682b50b5e01fc0d881950322000c7678567261e3b2498281e705321eb2048c7070062002403c8219043a08f406a801f1d720614037812b018611340928091027e017c089409180f2086410f80031d9e159c068930f01223d5c92b407f803e005c00187050e0e060476940098d621a9403f80091eda3e040c882b5014e3c92004c07f018219b433880b5017a00c435886a50e0a1c1c0c88195056a02b409681b1001104b60ca81910b5e02d405e8eb900063b447bb8f611f0a)))) (q (q (ReplayFast.packedGroup 6 0x204428d42f785c219344b2820b0a36053c4ae40818d8a14ec2b782e10d761bdc03d807500d601e403b872704a220fc36f84ed09c61f2c13e853b04161efc86790b3211a452c17b82f5010210bc3dc47cb89b2059c03a80770fba25e449c847910161e8441d907c8e4f01ec03a863b0c9e190c41589ad12ca15241b78428845714ec46682e10d761bdc16184e904561c9c36286df107e094432689ac8e4f13a429d86bb00ea01dc3f688e504a21c9c41f80ef0dbe0eac3e586c30bf6237c28088d4845701e4274853b02ce0b8435d86f700ea01dc42b8859110246fc41f82510c86202c867822b20f9220603c88e90416453c30185f111da239c42ec65110b716242d3485991ea00940f682e10d761bdc03b91bf107e094432188070c1226c440581e12189215e29d84e905c21aec37b885704a220fc8df888c90af190c45648558ca620e2395c72b0ae9214e32088c690a3150429a8946909f01d403c86590475209603a807904d62092426c70f0471212e03a80770a96043c0bf48438da602b2278c54309e21d4241dc085129d19de33b8222907301ec03a842690671aec41948358b0a0d5a419d3491063180c1de480b90162202393c5370d7613a4130822305a21c9a415c643129d20a61f78404904f11b41ed451b8dee01e403b82dd1e62146a412c65504712086418822e903b08bc15383828ff31fe447a481985da235a409c8891023053c4c84723816209e2204c20b0e4610223dfc6f705c21efa405c14f1311202635a828c900f201c4de8649118d201e31e86431191200e2fe85f51161200637b87be8f3b1e943ce47f985da24923fac12102520a3a3ecc2eb0fb11fc60a7851b05b51fb632188e88fcb00cc3f1c06126d2119a3f0c95d09d2260a3eec96509d2265a3ecc07900ee435c8a682d522d11f5e39a83da8fa71b3c375472f8e5e088a3e8c76907511f3e40782510d3e0d5a3e6c6cf0a061c5c37547cba13e435c0b490968f93072c0ec47c5809e02823e0c11d08f2127c26884d30892167a3dfc6430416090c97c82d88f7b07440e986b88b3f0cd42cf47bb81ba0c7413847b981ca1d6a3d8c207224d1ebe083828e8f5b064c06147ab81ba1e9e0ca80c28f3f112c0d84797a3920ef23cac2e506211e1602b87848f2716141fd478f8d761e368df82e526911e26172825b23ad1e1e37084088e671a0439988448f0b016c26746698066103c04442178a460fd20abc18301ca055a006c43b0c62092c065840f01121d1c98e830d07ee0fe4006866902a6085a230c29d08c11e0e0e0822926b9065e2d586570cb20292075c19701d6047a3b8c4430ee11e0627884f906f11dfe50e82e7191d1df62c183568ef711ac26d83da8ef3160c93347778a861c423bac6d10c2a1dce38986e881d303a40af4771867a070a3b7c7130e210e06328869486ef0ddc00c83808edb013c20d833706f11dae35a85aa8ed30b4413047678a5e15d2378c63f0de11d963f3880f07061a841d447618c2e16923aec2c3051d1d6636b82ae8eaf0da43aac47909451d4e1b484a68ea311e4250474f86de16aa3a4c7190e210b3616682608e7f1634017472f8fd20f6a396c71b0e211cae40288070fce1c9e42083db0d361b7a392c58d0b1600ba36ec53b0db91c8e15282428e4313a41d4834508550ed629883b48e3f4d3c188471d821e0a32381d3490db51bc603980710ce91b8642088248dbb01bc03682e702e11a8e3fd867790821b7a33ac585087d0ed623683b48cd301cc21d83168cc701d4a0643d1866a0f440d24661809e027a31ccefd0b6e0cdc8f246358c72060c31a46398c7242a40c590dc8c7306240c2818d215518d60c38185217d18ce023809e8c5f196c214462da3d648440dd462981b6189e02591e08963062425845d7819600fc20a808a834306842b545d380ea05fa2e7c54b0e210cfe1a0833f0d7116f62a284208b770ce41bc432386461c4218fc31f0e2116e614082888b3f0f4c0e1459d80660f1420a80610b374da404445998d161c422cbd22d061d15c63428274829b015c0a6456784f2157e32a823a8abb06848f8455989e611e43d0452b86520e22294c44d0cdd149e339861e8a4b105404445218a92128228fc0b50609146e97c824289af00b41bd44d5822e4a943ae44c388960cd40e144b98c8a124a25ac291060d12ce19a837c8927099417f8310867715140dd433986760ce435c42b388da0d2c1d442ab85561aac15940ab80da02aa248c05b23fd123e0679316891b10e4967448b80da4daa23bc5e1242511d606e827888cf01b4a0c44638796482a21fc6f30c7110263798634880f1bcc31944058dea149a201c6bd0b350fee35e859c82af01bc0ab408b80da022a109c07104250576037815c87ef01cc1fb43f580e60fd21fcc07307f10226036808887e71afc24743f18d7e124a1f6c6bf09210f6e35f848c842f01c410b43bd8d761b7216cc6f705b10ed637a852a875b1bd429442dd8dee0b7216dc6f705b50eae35d86e087531afc245421580e208521d3d1bb23710e9635e859e87071af42cb43578d7a16621aac8430fe10cc6421881084a3214c128432b90a61f5a193c8530ee9086641d8218862f212c9e641f5909607d2186c84b0f9d0bfe3dd87b885fb1eec3d542fb8f761e4a16bc7bb0ef10b4e405880885a3202c3f642cf9016) (ReplayFast.packedGroup 6 0x2cc02d805900aa00840088873207a447c759837d0c2a22bc13c8ae090e70ebc059805900aa008400883bb0762407481d837d0c2a22bc13c8c0490c70ebc372805b00aa0084008850f0a0625c4439860f0c2a218a439c8a3122e02cc02d8055133209e412f903507764562431c99306fa0e143e6ceb320791ce647588e2870f016c02a903d077241120fac1e319ee227405f80bd0a0615aa0f1c9430a2e2272078c2c5113a143c38b889d01e21ba43668cf519ee078c60680591cbe44920f1c5171269077e32687cc81e303c409b889c81e3227428b80f1113a1364010801103be3ad41be860b0c2a140c0fa845b03c6259a0fac05b12e2264c1c2909c83c726644d9897b0a6e11ac91d87390ef5077e078889d09b224bc49485030a6e48bc49540f198d200d40d6889d0a2e033c2f084d900b600840088eb703c6183c305837d1d66218c497892900c221cc449893b126614dc39e80f10c8a15d4735880511a61d940ef83490421078e44e8c69006a3adc02b85030a2e033c02d8eb922f642f41dd80e110c6018449589350e760e1c0fa81e31cd6234a75cc0bf017a15aa75bc89d0a0602fc05e80590ad64492634c89d017e02f402a850318d13ad602d8eb507760f148504eb580b601547f883b11fdd23ae22d88ea9d670eec1e2917097072e0c45788a29cbf16d48c442bf8da20afc4444cf780b6015467b91a9079a418267bc3bb077241ca4bac05b00aa41b41dd91a4913b31f444e48af8c321854449845b115d258e23583a8913b22741639182913b016c02b805512c6228c63e84cf113a136c270889b11260f941f0861b06ca22bc22c889692c73acc16287170dd61b3435587d31cd6488472f897519ee136c4b14eb380ae015416381470206478a735c6d105760ac272fc05918fa4492722c25f06292e0e3058615170633dc22d88eb03c226ca721c05b00b201541db83cb204136666cc84db09ce24aa6ccc92f09ba25c25c1c60b0c322e0a67fc1f703f240da4b1c96303c2236267bc8e303c2264a67ac0bf017a1b3c2b54cd58cda17724bac97511ba078444e4c7d817e02f42b44c698ad6410a607d17b0b7e462a606c05b22f5301680881f720692f4e0fe81f921e52e0e46981e112692cce32c8b278ed60a22158c05900ae0a041584b0d8b12176a57ec05b00aa40f40fc90f895c3016c02a903d03fa45621ffc7410f8e0eec1ff4ac99506138c54a49b188be4b4c3ef4997a3f6070a4bcc44b038525de05b867092cb106c4a7c33703d524e606e831b037615e40a341cf839e07b20aec52302b91a4e06a817701391a3e347870b0d25240e06980688ffb0b2c3fe48df8c96237a47cc34f11d316141c148e7857248e246fc34d0bf60e0a46dc34f0ec915962c4856491af0a14080828c91ab197c2c384069103196c04d82388dc70d741b6802e814b013c052461d916e0b0c04088c70c3a237c38b86e311ce220447288e90b06191403a8079070608ec32d828911ae1aac1a683510dd6235428588da91d30204463861d11be1b8c44088e50c8a239c4748717101e20bc16180b906120c9412986809103213c04046e39376020442781e10586020430e88f90102209405d866b05862204463861d11be00940f687f50172009c03c86cf011a0c2448186e3129e270449c865f2225253e8579133225644bc32f84af12f124e603b82d52246260485284af2191240e03c80772222432c16a913091f3209438b88890dd6145c30f48df904a271a30ec081104a237c427861c91bf231c01281ed0102209416188f911da22c446f89b491f3231c0408825058623e445480bb115a19ac32f918c91f3231c0408825058602ec03d807911f2453c8c0866b136218c48c648f9918e020441282c3017619ac01281ed11be4634474c65f11d1237e0f09126919f26dc2f688b2918f231c2f08081104a0b0c46f88b1136a17c42f989c3119e24f246fc8c711be23ce30185eb1151237e46388b70bc20b0c30285ed136e24dc467c51723d5231e0408825118e1b344e389cb0c0622da463c5e1010220941618889118e270c45885fd109e26a2463c081118e17d4301884f1149231e16185e11112020445985f9109e26aa453c6cd11131c5c374488181020b0c3ae810b109e240c47e807b00ea009c00980790476196c47c837f120a24041a883ef22e521661a284a290af42d488a829922ad02064868081119a06cc44482c31322053c42b820b1381215e03c8077219d159630685a48103159404089ca8f971f2c2d34855845a42323e6c1d5074915962b282c30f9a2602415c4ff0fa515960d6856490271b34374456589520b0c05d80b900ee1594415881321b120ee197927c905726842a98990902300940f6480b80f601d432b84268fdb13ec3e947dd8a8a2152040c081037226823ecc6a1051e03bc1f647cb8d6a0a223dcc2d107511e8629e86768a37194438840818102146a393c3ef2365146e0d6888885ef1534213422b8c9e20aa040c8cd05c21aec37b853b045602043f688db04ca090c16b87f711c2053c0f888df08f20bdc03a807900ee13dc83f90d10452430a17bc53b09b213b446a87a111ae02140b840818fea0b0c466822b0d7614ec17086f70102193412187f704ca0bf413e81670ade0bdc28d8989101607c416d897909ee1f6427687ca8a370b84326827d0416)) (q (ReplayFast.packedGroup 6 0x40ec49c80571fee03841d7806d00021b947f0840b0641076e02a80571fee016480e802100220904068875b03ea1b942058378822703c402a801d022631a20b4c0f100aa0074634893900ae3fdc07080350227410c2bc886281e30eec00e40cd80ae051a01ac18b05f1007602d801d006a3acc00e805b006a03341e6917c819b016c01a801d00b2447c06780cd0e7624ca066c035003a24e402b805b217203841d780cd019e03c42bc917b031610cc0ed857f0afa01540a8811322b20c6c43d87108227016c02c911f03fa090442f40f1803a00d402d893900ae42e40678059223e03c48bd818b086607748ac81690482044c42f873a83bb00d400e893900ae016c85c80e1075e033406780f122f6062c21981db00b2447c02a815101660c6c43d81dd022e0454254829103ce125c388868b04f1079e010801106fa2e0c28c41dd803a00d402d80cf00b2447c90087411265076e02b805b2172016488f82ab22ca093414c88610e5103c601a805b00ae42e406685e109b2016488f855101e211444cd81db03ba0bac14c82ab11c5077602d915922ca0c6c48b8313269e0eaa0edc01d00b600d42a8845100b2228c88f40cd9272015c01a805501de051a01ac01d00b612240a18cf702860ebc44f8939003a00d402d80210022033445580e103b613544d981fd0482044c39d873d0e864a1c3af82670f3226640df81e70b5e098c1be859303b9098e19080b30022120c1b780f702ce027410f852704c50c8605980210022027c1bc81670641076e0668035075e016c4d981fd02261cf497782671332076c1e5909883b706fc0108011127608b420581db0b260dea49dc05b003e022c2cc821f044a071487748ab80b6015c1e590c0913f24ec00e489d84b60b9418a448989120c741d7805b180a21ec44bc3c5079a466243dc0b30042004443982770cb619641bd44d580b6264a244c489028602fc02d8021136607ac4cc81f91156225c44f83ef07964682244c31d00b601540a8833b063e016c0a18992867702f4059854d06750c8624180f682d3016c02c8ae1223d00ee2a58378803b016c02a8939207a05a402d80551d7a015402d83af017a02cc010801109b2007424184e7091213ac829837900760c842a281bb0592266a190cafd00aa016c0a887110642478c2bd87150f0a25f201dc3af003a120c010801100b60154244905306f22bf427584e70a9a136402a805b02a21c4401d85510f0a06bc6cc403b80b60154830857b113a266a00ec05500b602f400e803b1fca1354804817702bd135602a805b00ae3fec077803b1fca13640708151017e02cc0088183022e1d8c94284d5013e027432d887b1d823b0c4ac896f094e053c4b2905d02ba1c44830857b23d93b0e32d805b00ae133c38883210af6478a760c05b00aa10741e0905290f721ec258887689ab015402d80571ff603840c181170ec61d7c0b380f70082404a01dc05500b6015c7fd80e11d8240240c184d500753b0605e801d249105a602a805b00ae3fec2548ec120be12b47619060807700ec0b480f69d8702fc05e856c99eb0084008854319e93b0602a805b028640f275fc6b309493af60a1905e9d6f0ec482d4c058d1247722ccc22d01150c7e18f8599180924e675b814312713aee10591b49d73154c4bf4eb79d6e015449c83bb026e3fb275bc93900b604dc84e4eb58d861b7a49ccc69026a24e272fc4b712fd24e602d893907760f2c851493980b6015449c8ff098d3016c63483bb079645e2721c3bb076e016c02a847720dd091e12392d08f831b5c3e04cf78796457a67ac54506f131a602d8055207a0edc8204c0d8caa1c42602c0b304f1067e0cf8154904f14c44134afd804200441be865706f126ce02d80591c8644da4ccc3cb2209264e1e583cd234d25ee41f87e707e1228e0fe88a292730edc7f948eb8e6a1b6a349c5850c7e0d5a2eec6250c4616242d545d98bba1a9c2ec44b18a921d42228c3af00b6016402a8021002211744318693207a447c1e58eb322f2114484e849b06fa164c57e90f9006e4ed40df88ea88a31a4c02d886300aa40f41e591791d6645ec02b90b900b2447c228845308ba116c1d780f1017a03bc01a80e112f61cec39e8743254a4bbc3af8799096245944c99095133224e40bb816721aa03dc0c18483022e12a428c499980ae016c85c8059223e02cc008915915c20904131821f0142027420d917700e60c5c0c1817721a9264e02a805b207a00d407780bd00ae007c044846702ce087c0e28939229208948ac497b80aa016c81e8059223e24ce9da90f88d271a4c4698143079602fc05e856b12e91a4e46983c50796218c229845d075e016c0108011026a25ec349837d126525ee05f84f723fa25d249dc3c50796016c499c143232d1a4e1e585930952050c3494929883a1c42475c73d04ce077242fc85f062d1a4e02d805900ae004486091372146441401a80e1037e07e49da873b0e7a4a949778267022e12c40ed81832326087c86f83190d26478c84c81670111234e431805500b631f483048af8cb6026c215487380420044329865106f5219e183904e90cb0cbc1fa48638776218c02a8c7d0286410a431c3b718fa25d2372c05500da01cc4328fe1083640fa0fac75b09ee219a0f1c24f0482411c342903481e3227407881f50dca078c431850f075e) (q (ReplayFast.packedGroup 6 0x128276dcedb0a7214ec5324edf9dbe346c2a08a3a9dbf14e429d8a329dbb15044ed4edb9bca150454a4ed99db237bc2a08a9c9db314e429d8a6c9daf38742998dce9dab190431f8dc683bb19540ee4ed39da614bc29a8a729da7385c29d8a708f2f18fc3cb88e89da3094c18a4ecf8c9a0942766c8e90f731ee440a4ec58a7e3b12765c9751df93b262c685aa9d8f14c429b8e629d8b14c429b8a8a9d8714c429e8de29d830d443b24ebd83aa472a6edc5310a7a14dc6ed4eb38a6214dc7324e5f8e26186c3774e4389d231b26f8c643173936de2a285809b33186c28b86ee9327264c40a4d938a6e283a39fc5ad0b4e0dcc39f40a98a0602a23e8c6bf0fa105ce36b811d09a101f603e81728eb717ec3ad4d7f8c221a3267bc6c90d7a17949a54cf589be13a47244c058c7e30124bac0b712e931a6634864d0c962eea634cbe50c9e37c2602c6430c822eda4bac27112e92e0e0428261059e105a57ec5ab0b4e185c1bc4ae195c22bf452e853914e52bf629d85411b892b8629e85370a7e298a540cd150a8228d2530c253046d26e631f8d1c936707dc18749b18c8218fc6f249998c8218fc532499385a20fc24bcc5890c12169a4bac4470d2125c636985d492df464c1d8919092cb137c540495f88da228a1abd1f906ad252630385ef1685250e06083068bef17d42fb8db692770bb443149398002250a499c001127d1df6361877c922f13a439083aa8e870d9c3a14903a6de1b7a33ac63f0ce923e62fe8b5891c70d143a147218a9a20fc3f3872091ab1b4c26648a38de6161c36088371145168e36784cc876b473c1da41d383a6169a25ec6c1097a168a469c6b30d4e1332457c3670ac922ae26f8676914720fc1de489f84a220fc1d540ab819602aa18fc4e309da35fa189c313063d21ee0688030803f007c0c84873869e4862433c4e709b63642431c71f237d21861b985aa83bb09ac0ee485f86e610aa429c64504c91fb641f86da8f831384707479989ce13a426d8d928f27063c0dd47858c7a18fc550477f8c7a18fc716477d89c619da3bdc0cf13610ffe06783fe8ec713dc3e041c7819e071a18ec0dd0639117631f845c883f1b0c20f41f585c607d22ccc03d0b3105760c3815c8eb718fc47c4525819614922cec7190d29122e065859c837f00cc245419b833606fa3a1c54d115d168e31e88d488cf14dc3bd4073818e119a001c00323e901c603780731e7e485479e80711e664dc479794091e8e1ab435285a28333058c0159279018216dc0cc80088e73015c01080bf0b6e016497980088dcb1c543f646e18c9e214a351c10311cd18ce37b890c8c0b011c48145a38b7e177c4dc457f889213041e845798a0a1602293c6c30d4646ca26ac501099d13262f481d50c9a1df218ec31d037512f637086de896b1cec03044898efe0b7c1718a3488ef0b7c1718a3688c72a241718cde883314c420c445d86a21e4a22bc45708ba191c3228df088bb115c74a864b1bfd115e31e86410c7e37ca228cbc90c9238da20fc4df08d612f220cc53f0a7a29821c3c54309410ad62fb82b486770eec44b43398daa16242ea4313862611da190c0db04f10c7e189846320dd0c4e1dd899285f30ad46d6860316010ad630286011691099e264924684c7034c319424d93da27d41a889ee81d3066c0744211819610d405541f58a6a48f20f3c6b90672078e2c8802e83bb1c6c34841db8b9225e20dfc4450ad106763898169858e1ba20acc19d060d0456027809c822701bc072818324f901063258382803b00744af84e312b1007627484df12e1000600e800100820eec02b8055076e3ffa07bc549094903c6298846d07510006000804182860102000c01d077600741db8041003a24e41d780551c860ec4218905703ba044c67a816901ee03c40708055022a1ca43b1806d00e600043af8fe920ce106c19040f780aa05640689037180a0c7a078c3af00aa00741d89057022633d449c80ef017e02f40c5897501ee03c20b4c055003a010449c80e1086205a402c9023017a0a4414c8866822702f402a893901de0104070801d1c8610c41d890570226413c0b484b50082007472180550762415c49c80e1086205a40ed80bd016606ec0df81dd0e52062c46941dd80b201548118241049e40dc9be907083b701540ac845d08ae032c06889491fd240dc19d841f063d044e02a80bd016605a40dd81bf00b2408c0ac82eb049a0a640c481130e52117422b80d1129240dc19d831e837f01b40378fe902ee40320b4c05900aa408c18e8319206e413c12080d10532062439482bd10c1044e1d7805900ae1c3c57e887309421ce435486b7056903de57e87510ad903c600e805502b21c442bd87851cbe41b2020c93900aa03c407b8041202103de0f3840b03ba015407883af1272015c7fb80e118d2007421883b12076044c0c584b703b640d40b487630ebe4bbc1c38059203a024405980f715fa40440df8211065e40fc20c841b06463f84065808b0eb6087c0f1827681ef015402b8ff701c2016480e80bd0166120c07b81670a1206ec18d84f7055640e414c88dc83cf015407883af1272015c7fb80e118d2007421883b12076044c0c584b703b640d40b487630ebe0e1c048802100220de41bd8483092e168c1919011008203dc0b3850923c507760b487630ebe03c402a801d0762) (ReplayFast.packedGroup 6 0x3ae201dc075009e24e401d8f09043e03543e24dc385ca370c7c182da9b871aec10f8bf919fa304c67786f31b861e327c1c2ed041632125e9cadb15ce0bb457b486390c640445e990e29e9313b46524eb39e923aca460ceaf0416340201dc03b26da230269bc3b9079a40f24afcb9117f62fd45e68bd917e22de413e86bb12bd230601d804f00ea19444608f8b1a6e3c261b08eff9e763ae61418285005d34de02787c5016a25dc348870d242e492477f48a397222f8c5fd8ba717f21bdc16f8dc30d071aec78e8676838f1a0c0e3871091271aec451486390c63e0a0e3d245001100ee027807500761db419b8f09017e3e220c2c5f116b1023e8bf912322d245e4820918721ae093c2df8185038d00ee027809b0076023c03a86511d7208dc69b854b06c60414912807f0e221a2c2d386b309421d240de8f8f1f2200044494f919f22158c2274f8f837a3e3c2a8844f127e3e460d180c29f1f158c0a191889a6f194475c8237009e026c30283790b16169c2f0819f0e92026c1a28e091a6d3ae600f804f00ea3ae47c5c3631f1304147c24f878c82346a7c2c8d7051a0a0c0174f7f9bde0fbc7324eb9809e026c1bc802d0321370e29b8dc290c7080c0fb901c8d0f0bb416f88628b9f043c147403b8ca2173c11b86850d0e169c356858b00761c422e7c6510ce206440608447005a074c182800906f21a0c2e7493f933e3ae44c74935a2ba07f48934893912624d42f8893e8e93151c3a44f4782fe068c9244e099f0e3e147044d8d8dae48fa69bcf7f107e1f9c69b80f11b16373c2298e289a6f39947a38de29a23040c1474c7398e6314a685cd0b1a2234dc2738d549a17363427584e91a153e1e6df8e4109ce3a327c2c4eb09d236927bdcf7b1aad3e0e88a8bd320690b7616f82dc9f0332c466f921919a53dfe1d58f7d9ef23a327bacf75222a080481a462f8a9a18ba7bdcd1308a6349a7bcce0708a636fa076c0ed09a53dde32387029eeb07fc103901c8f431aec26f87a09067191c4194ed7813608ea31cc3370b5500867618ed680230044010805500b60dfc1f043fda3de18e41fe91f29c1f383c27584df1b21383e6c384e51c1d3dce68284e51a513dc61a78f4291bf161446f4f6f8d8a321a460c001118110fe10483e9087d3db687891070c6244227b5c33503793da62c284069ecf17ec2fe85f5160934ee236846b1a753d8e0ea8b5e9dff040c77f43f381de0fca288c6cd0e2a14449214f619aba0b945f54f5f8c862faa705c4e31c151df635d877c8b1f14cc6f441e38da61ae42c781e29ebb194c1b284209d7b1b1475e4f5b8bfa2d027acc35f09493af62c2863f1d792f0e27184e917853d5e1a284a6906b18fc41a4f558bfa2cc27a9c4f30ea13af62fe8ebc9e9f17f4562499387360f7a22ec351132611722adc1d50ab60eaa7a6c0d10cfa091492b4f4b8c9a18fc5e448358db6156e8e4883481bf037c149855a9d673acc7144f498a6e14bc70e4f4788a6367a0f7c6cf09fe07ba77ac25f1de93d1627f86ec9deb17e43404be79dea18f4321863f17cd3d0e37991f911d139c637a86f31ce13d062c386c90cbe170e0f085c298d30d9478247fd8ffa101a602cc0518d13cfe19f808c9e7b097c5c94f3b82060a3279cc2c326713cde32885a69e6b111477e4f338fce0f6c077828c9043096c4104f319a260b945d7410d821a0a32164c517059247aa687c45908a6343a797c04f02fd3cb637185a49e570b04376482d86da16a2151c2a310593c9e29e8dea92e31bcc757434b869648623c5c58912e11d86328876084330e6c1f241c1838208643c5935c9e4b16242d44971873625c2791c6c31155385e32885ac9bb7376c70b4f218ca225e278fcf1f0c9e19045e44f1f9b96190c5d84eff82fe03540504e51802e00b41bc4e179c2e370e29c852f1b85385e6e285331c2d389e6b785391b05384e3798efe97972f2c320864317692f2e6f4864f17b91e1e3c383bc88a3114431e86431795217e36286c1189d025e2a68657012e217a704ce2909da362a639cc7309ce30ca6c6cd8d1a59368e12b830e9b1b13b46824799989613ac615431f9b1a1e6418f8e129b1b38246c68da29c13382471384e51b05363626f84eb1b19368e6d184dd1ca1384e70984e11b113c7636286c119013c6e35d86769e2f043c78b4f1981ae09d278bc54b1e2b1294789c6b705193c462528f0f8d6616aa2e9c0770ba53c3636286c31835352e37a86f31a953c2e29c852f18753c261b7894e97f32fe43208dff8c862f025fccbf50c9e38025decdff0c8618f45fc4bbb97761904321863d17792f5e7848e710c862f5a784c63d0c922f52783c6430c7a2dd2782c54b020a14342534f038ca21dba457c657115d3c06632853318793bfe37a8e729df7145c8f44e1984a21ed418a4dff9d5a19245fa4bf38a6e14bc70c4bbb977637fc3278bf29df314ec29c8a669b6b0cdc0f44bbb8c8e19245dd44f588f213d26d4cdb50bea18046d44db59d2a17ec6da4ef59dea19243228be49def1b146424ef59d2a19345f94ef3809a0272778c5390a5e377a2d1c53b0a5e2a3a0b7c53b02dd13d627a85a28b231b542c886b89ddf013406b809c9ddb28e42978a3a8e071aec3814eeba4361b7a774c3450f2d3b9e2fe89e29dcb472436d4ee38ca2162430485a49be318fc6f84ee18a1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa22260c4c102f108c617082309f8f1d943f644d7802e135a7e2c6f70e053f0e14182889f83196442d4fbf8cb2169a7dec54906de127a7ddc44d0f550a7e0f0829e800b44ec88b800521111b5e1bf850506f5028623c86d72461011e02380a09f731d6c2758ee49f6f014424f482988e220a2418c6c510613ed632b85ac9f63152c2524faf818e018a7d6c6c903c23b3a7d5c549094d3ea61a680409d4b1afc29f82509d1f3a3c89a85b122793a3e2da85b323452d3e5a78ea516922d6c2f18b50969f3a3c5a78b470bd62d0a5a7c5e50bea2d3a747c5f10bfa180c7474ea59d4a3a6c2f68e909d4b17a42fc8ea49f4f17fc74d48119022030a7d2c02706f53e662fe89e09f2b4184291905c9f1f11144a747bd8f7a07127c5c6d90c4904960cc81249f0300cc0304f7d8d8a1b0c6134f79802a3de27bdc27d05b53de6015837a8887162430585a68397072c0f6433d88860cf40464f778cca19ba7bac70b046d3d1632a82369623042c14747678aa61d9a39ac7351d6913ee38a84fa926b1b3c7a2489f9d72227c01745798a861c642bc489f81f20a2a3eac2bb0ee51ea6085850d094507ae22281ea88771adc35584d087f30adc91c43f785c609421d6c2b70b71091635d854105ce227a10ac7a90759084e02e8f75126900363238b10800f18f43208b12800b18c4122843b081e00341128007000a0fdc10993850fa9003620782250c620914068843b001a022c3a3931d061a08540a783f89ee710dc19783889ed3448c14c91689ebb1b5c4bf4f49a2de16fc8b241f1829e07c2770c54b020a3b8214fc27d053d3c461b487609dff47e40204eeb8a6e13a47754efd84f60872769c53f0faf11ac3eb86da9d9f09f4176829e9d9719442b2c3690ac9266e254801d12d6136c4cd4e278f7a06420b7c2e702dd0ffe21883fe89f71b3c27d462f813618ba6e1c63f1ed132a62a48f5c98e73b1476948618cb62182474c63f11d11d3e32b874e8b3303242cc49798cb232fa212c6d12381108e212870f084524be1e293aa8f9f1af476747c9873614041f247998d7a1f3a3acc533044513ee27d86e68e3f097c8eb434b8a7a0d2a2d0c05106f115d608f82850515147e284838688531c7c1de42f78bd63dda16ec53b0ae9074e338868c82e701d403d8428823b46b48d283bf20d9034e08e81730d6e1d62050c0d3014104362c583630b4902ae298853d128d00ee71385370a7a35d2016c79918e5007e328803b0cee04344bc823b047a1f24136801f0a3e0dcc0348651047a1534205823b043e0acc0e982f7005232a43458685018210b422291d524920c140ad812d277e04ac0928187007a02aa00fc03b0ca2043411d884f0a3e00b4497801f167d00b601d810d0a3e19442a582dd0b4200b41594d218c821df629c877c997f16342d341d383a606420c7c18f249125d67cc8d6c9267446c0fc9038925f194411d851f125e074c159492f8ca208ec03c823d0b421a2c01693570e2124ae2c6802c8e9307e4891451f8ca208ec2d5858d03210ace0c8823a821b043426c82b30ca2147c087875109421abc3a48cbf1266000449784e31255147e0d78e09021908c61058230838f3dcc26f84eb1a0d04367908651021a1c6433b803b038e47948f7836112ea16da0e3c651021a1c6415986771d9619443a486ad0b4e1c640e3851f0d210886110830e821b24e40868cbf8ca20acc08785d31e222cfe1ba8f8a91470d8c23d84a490ab193c3218cbe8a3f1a2c28f80090e211db632786431a41043608689331d1a272c159803b1ef21944215836106e63bfa16ecb3f1df900b6328802c8337450442a90ec821b04343288f950b4d043608682b30076194421386770bc20eac3048f3b0502228c7c78f491ef5043633b89390c121dc42f083ab107e1f9c3d282b30076194479d827b0d6a0a0c14282810b561db41b98051114604340bf81491b863dea086c337068a0de4028810d051e05fc35b827b0d5605240cd8143099a3dec16e8f808edb01ec3b642299efa451c849822921e93e066698cef0a6e3e027becf7d044208b48484f7da10608948784f4990920bfc9ac8b4108a62c5a79cc0b104e13bf62d385ad0d6a04341bc4ca98ca216dc77e836108551fbe30385ef16a50ace2a585471c120acc2a3854d1ef90ace38686510fde32a4328870d0a9a1fbc34a85e10a5a152c15947ef8cee1fba159c6a3056532a6304869495fb181c59b497785ca0b7c5c8451f8a3e09c24afc97704e1149605b8270807f00fc292476d866e00ba33bc2c31a2118e631c8ca909d6332231cc4e91e910ace35d82b283d307a42c58638805b005c0168afc82fb09ac11e403b80761c6c0be86510a96043c9a3871086331ac479c417d80760c640be875c85672fe47098f1d0db620fc3f382b312be0b8433b43198ca21c6c30287110d5a02442d5876d06320022159ccd319ce32c41598cc29f2716dc00447998f3213b47c94da385ca368a7ced04122b607f48914f9b8206051a0e1c449038523064608bfa9f3334041768c889f2f1aec44f403b80763e5635a8f3a8077194401d85aa9f27309461584e918652cfe2c585a6962b2c1c59f8453162900ee328897900753e4617082e519413e3e10f8d8b1e6236e46d98b091b4a36fc29b86f30c861b042f887029f130bb467e4f839b6617c45844f09866a) (ReplayFast.packedGroup 6 0x8ae115894b0a5e251a115c5330a72260a109c07500f2157a106c505070d081e11586e1178102ae055895d0a6625120ecc161000906260028825109e05860b088a50c0626a20b0c8030009047e27b810b096102361f786410ffa1012013c07b00ea0d9c21140059396001405d80270046004c01285e1023e265c046815d858e24d208fc0050176009c2f086cd02ba0694281811e82bb145c36685e1023f0b1c376411388ce1afc3b440cb8cb6475202ec6490f11006e2f083bf112d0016002805d0036029e14082bb0511006e163801b017202ec0588811014e01ec01180770bc2032c08986e90d9e047c2b68671116e080489290ad2242431488f91290b622252089c5e101621c4c13c8213116d032e36687730195029e2f082bf0586229c30e405d921200144598201137e01741d680bb0172006c058807b00ea01e403b88110fea0b0c8909085218a447c88590ad018e00cc21b832f041e0834089405d916626fc0028201017602e400d80b100f601d4035807900ee248402e881111de24243fa830105da44348639087225a42bc895820f041a031c019818301ca10dc41d405d8d46242444288b3137e001410282070402009405381ed00ba0eb442780b100f209c4465820b21d5017601281ed116626fc002820700ba17844d586bd0bfe17e431f894113861b5c4ce811d075a248208ec53b05c61bdc70c40a7910a439408e80a700f2438208ec07b21cd029e002807500ee0efc0539079029e2632053c20b018e00cc20787e2800b02ec03c8025014e062408e81d9000a05844df89b71212213c465820b0ce20ada002c11d02ba062405385e1055e1b440028715249500162f082930da202ec335800510161c349254005804a076400289b5132a11644a64005800a08e481242bd9202082c4c4400580f20adc03d8e8f00ea01dc2d985b1000a432215bc2b70b6616c488742b7a2aa16d488942398b6a41920aec11d031217840ae89cb0da21f520aec0b10bc209e415f82ae823b062405380b10bc20ce408e82391e42029a08ec11d02ba213c03c8775137e22cc48488cb0416409c12b8921056e40a20aec0bb0cd9047605d85e1057a19b414986d507021c6c490815d02390af679080b10473213c13a4189814e17840c48239017602e400d80b1057a020441288110cda176215ec84f1e7108e60c48239109e029a157c8cf138508e6058861d04e106260c480b9061106260538189121a23d411c8249909e233211cc2ed138201e4105914304ae22da0c4c92500ea01e404086590471029e0538189139602c400985e104921c4c0348517058e1bba124c0bb0172006c0588811055e17840658248855f1b341244189814e17840c482938da202c400980690a2e3caa124cff11375062605389ab00f222cc2f485f9136e270c36a89bf023a05744908825057a242446581d5041643b20aec0b906160c1208ec8e705720a0409182ae814f0474053815d134a26dc0b089b50bf222a20b0c6d10bc21f520aec11d0bc226b42f485e311661b443ea89c6823b029c164811d004a079405c807900ee406c801830902c2407a08ec5b51375032e05d8cd4814f029c05c8309075a0c12053c5af059201ec03a806b00f201dc4e587f50822057431a811d1fba3fd48008ffd049210f419780cb014d05762f080bb017215a427d856c823b1fd420885af00ea01e403b815d1fd6403c81882d5049204743e192e70f06406208ec07b20d20cbc21b8027002617841c7838b095e0ebc1d9811d20b2143c1be415d8b5e01ec013801300f201dc21e84b702ba402c81682d5049206241c7838d06520ebc82a837d09ea26020c4c07b00f240b403a8fe70f864b9c3c1901482bb16bc03a8077091a1f0c94281890a0e3f7c16a80e502b9062624687c7052612dc21e818900f201dc9ea90048a0f16bc24692d7087a06240358249019639b2208c5af00f601dc826900708223fe444a9050882301ec82680751fc61b3401380130bc22394288850706fa0ee482484230822249a472c0bb017215a244ac18301ca12dc902848c911b23244de820b120d0b2616489cb00ee402403c902b00f6417405d80b90bc21b341638f94859317844dd8fef1fda3fc447285e90bce02e4011802503b2225481081ef0582047c4468ffb0532412c164830691cb3fb401288a503b240840f082bb11c93fc67f885e90bc622c27f8c9a90bda22927f7c9ab0bd222ca36bc02700261f741f286d707c53fb603b900900f240ac03d905d017602e42f08fed1f2b1ba438a87130cda15a48328f950c6226227f6c0bb004a1b4433881e520ca16cc810473f8cae1cfa7f4c6ab05113f9632b85a48edf19543b74ebf8a920dbc75f874e9fc31bcc320854104a13f6e2fd86c31dc93f667ec8a230a6e28727ecc53b0a7e33227ebcd2d0a7628d2772cee511d13ee62fd8fb89ddb14ec29b8a74998f331c29a85311439331e510853f198d398e776853b0a6a351a2c7cef10b1e398a06bc0d7013d168e2d18a990a6a398a7eac6f30c7a3c6a7e9c2e90a7609427a1c35111d1207e412808084371cdc40f400f8436003a497c0cf125d25f631f8f4288531b14214401d803a25f27e8cfbb0d19170e36485c28eeb0aec3ba47878b0e197c2f587869f9f0b7c17691b5061e29861048a609f9b0bb47e5c6f705be475a7e4c1ed039a)) (q (ReplayFast.packedGroup 6 0x211c1698766859f17ec1678df6893314b426c864107de143427b8d9f1c8e1b0c24c8afd0e0512661718ce686ab09ec14642a58a86152404682a506aa1904709852d09b212646d284f31ca61b0c78d854305c633ba24cc08d054a13642868d9f09ee149c6ca43f9961217f46d743558a1a35f2152ce1309321524152895512ae0d5431f84f51bed0d562a484990a5a13641aa8df70bf60fe438182e319850fe626c86c5188a3e5c17383f91a4d0d562a4895712aa13d2167c5e10bde16942c48dfc854b384c24c84d908a619042a1852d0e1a1c3c22a8e8b06aa39fc2c285fb069a3ea44068815054a0b3c20384170cba02143488be304d609146ab43558a8626844cf84f4811b15242a18a9d14da2aac2b28aa30b0a16c42a1850b155e15245368a9307de2a74296870d0e1e13cc54484710aa6023422c865d06aa2ab46bf8aa68acb150c2858aaf0a9229b454983ef153a14b4387875114b613cc2b28a89154e11c42a9858706aa02323a8c5430a9229b42298a9c8a1715245368543153a142c2d8c45314b513d638784f509771dac14640ad8a0202b21aac4e30d8611c48d985530ff621041aa86db0b6212ea394c4e90e051bbe37b82e31e351bb6329871923891b8638d865504d61a5236bc6191fd21bb236ac6cb0bfa137c3eb467b9d720a32336c8090b5119ae1a8804081ef0dc407b46378b12183441646358d8a31ac319c2b90b71178e14082b91b1916d61cd8b0c8b670b9c16f8a208adb14fc527444580f611143d3455f8e160c92297c26b064914ae15d83c520bd08fe036823f044a495a288c4791f79141e27b875089eb0d8c1ba849d1f0903f614280fd05191236174864f170510161b28faa87d70da425186b30ec10efe32c85aa8753137c23583510a7a0ea21d8c2e50f9d0e3e7ad8e7e871b0444146438b883636d2194c4e309d234a2177c3350349072e0e5823a80c70eec031429b85362d6215ec33505790b5614a845e85930ec4295414d81ba053206dc05501b6030a031c0cf00c50af61e981da85770ec41dd9056856f353c2748d2e852713a45ed427789d22da213acd6319f20bb4640424998f635741768cf28457131425f86b8840f2e9c102cb7905da2e42100cd391aae13a46b641fb97f62f8c2748bcc83b32b142f88bf0835b15342104017802e027a0cdc0c70fc90626005838882c3058487f912703f241120b0c161040207ec8084161a1c6081480e40d398aa334c1768d388173337c63182ed1a8902ae68982e705be2862041c6f7196101de368924a80d70b9417389ea80970ee41dd8eb6804f012c0344005921a02c428381ad043e09c42f0800500d6066c0b0865101061bd405c82e1004e247448d88910c863b8c3038345060a01dc4878189015616741b4846d0fa20ae406940278162141c0d6821f04e20014035819b02c2020c45b860704ae270403d8079041645141f78f21126e009c4a641ad8492066a0c4c91b121e3b2c4894161800a17c445b40d389b202ec05c856901a613d2055c8f70d76234413e87f90f7d01de03d85310a5e0b2415d8077195206bc1154077865202aa035c00502c2020c002806b109e01dc20581890716220c35d86a3035a14420c4c0830dea0014427880700ee14cc35d818904860a940ec86030162223c13a80050c06081c105888a840f020c1f7807b00f218dc33d914483130014301884f031206b444882df080901de103895104ee22bc03b4277856e0012103c2070bc2001430085eb0cae3ed442d8367126d081e149800480ef001447988b10be226d2035c173010602e4058807b00ee213c085838f077e09dc18087f503b2101410382af00d62f0445d886907de0bb40a790da855f0e3445f42078a96174a0ecc005137a180c456406b80f601e4105806b12a223b41f782ed22a1020e15788a1010600142fe86070be226144968ecb130d020e041884f0337001445b85fd1359020e0588507000a1234319820703360624138808283371aec35181af11c208ac46287e10f1a2452041c507124a233424682071202020c31982d5000a1aec12192f900ea01e415e91b511c20ae40cd4083891a001435d80b901620764427850704ee0efc18087f50a22180c456888f1122222c035c20b00f601d4035807900ee096c04188192285020e1059145219a42c4845914307d6060c072808305de0bb4394451192d2254448f890711da26f4464853d05be09f41768800877f02c4427827700ea01e415c86a3077e2544441888d1192021484643bf8572001403c8603112222b41df825b111e082c8a04507875a231a0c4c18910de0b84434448d891a001227dc6c30f4113d627a84df09d225ca27ac95b09c62582246c48d130a009c49686071141123600285fd1141104623584df07b5101600289070c06223a1dfc84f11150e2e464888d071625420b9c65702e50ece8df921f23690e3e1fc88c6871b21c448e8915122223dc105838b80f601d403c8077010a423c83d83ef029e241219cc7190eed062617382e905c623dc0c488bc85770aec03d887d05aa14cc654887485ab0b5429f85410a762514194c7dd12c10b5643c853d0a6e21d43ee887e859314cc29789270fba24c215dc53b0a6a21443ee898282e715241b78172856f24f430388b0855f00144c5860311410a4e4a88603113108e62a185050ea5) (q (ReplayFast.packedGroup 6 0x1ce405e80b30e6b1bb40dd472b8906102c8f185f38a26004214cc64b1015004602d805507ca185c008427989be1cd40bbc53f124903d6163804281bf192c2c18efe819b0b7c44b40438086248c0bb80df04f203348f1899f12b21dac42482ff0d46236407a88fa819b037c49c80bd016614040668103037509e649c80bd0166143406681050375037e021896d1272144c06f4177808624e413c896b01c3143406fc10b0199010e13c89c90086267c49184831272016402b8513019a03bc081817701be137c75a80e12176448c41f82990fce215c43540df9272144c066810300ae016c2f980df09aa25fa06fc9230aa2037a2f9c10305d7248c17382df10d90ac62f083e482ef015c49c8043133e144c06680ef1246016415582b105d63d74070c4df1d6a20fc42487e705fe48cc2084043808615bc35191e2808713a44918939008603842f988dd0dbe212417f88ff01eb0b7c071c2ed06210386274853700b6015c28084d5019a1544077872a808711ac29b84e91d6a20fc3f383db12c6010c254856f017a02cc02b8937126224bc39e875f0376059c24580f501c2038c83b8177214d24de2f98eea9263016c02b80551fee12dc81e492d9ed242ea42bc53f082109e673582788c5b24b487c4279927218b430d80b304f2248c05e805900ae0c1c4e288f1116a097c42b462d927202f4059805700aa145c7cd862c925b16fc88049278a861602492c4df12c5080e10190228bff014479745f38d861b1446e45e785c20b8c4fe45db8bb6179c74885ff1b61179e2f985e91b59176e5838b490bce2d4219dc6b50d561ac435b81cf0bb5033602a80cc80970cec025906292432484651845919592486229845b1981247e085875c90072d841748a00854f160c2ff82a68d031b4440142a38f420a8c340491d8a96129a203c65f080d246e65f81e4922b2f0c5e784df178924462078072921f012403445f79b523a5c2fb8eaa85f7146417cc31f230908c617d8230856b0ad47b382f91b56181c5a342b5856a36ec7d38b5a856b0ad417c85f9160d243612b8d6a9217137c72c490784ae097c5fb49058d7a1afc71746cb8d861b2a480c6550b3923de2388d2a91eb12ac85c48f389d22c8a477ca5d14d6297c20c88688807137c2748b28879f2d6c561825b15e90aa60ca8580854f0a9c15482ad08060f3c0fc85c48f0f1b043c348ed8a723b72472ce111d12397426d8e3c91c3186449a48d18d764d2a44ac4ad0a55104e44a8a2e881b154c6ca44078826103420348cfa33e454c318919a919b0ba45bf48c9959e2b642748aca886f10dc52a8f72884f196430b85ad12f21b8a08ac427022a1082463c8c71bea193c5f448c78c9a192c5df48c5888e253a285c50b0bbd22fe7de86b30e9d22f62868404917715cc8e948b78d7a19141fb459785da165c7d6479d912e1e747d648b38d7a25f2152c6f70549141e1769241112d028623c850709ee028407d8335093d22c62748826915b004c7d2485b8c1a216a454ce370c823732453cee71545037e48588f112da221c4c782ed01bd229617684289143191c3228df688731904660421592f23cb206fc53f029e11b410a8f7a80df01bc291843901bd225644a8a46913314ec249489785da3dea44ac2ed142922468ab867d22dd223e7eb853f0a6e28ea446ccb309d232e2445cdcb0c7a3732442cead0c7e3a72441cd5b0c7e359243fc6ab09a5219635586b10d6e389a123cf7b05b214ac93682468d971b1463141098d96322207dc0fb021200ba3fcc64b0ff102362a5808c815b1b4c05642318c8608c2414c53310511ec60fe87b0886f10dc43247fd8a1a1ff2164c431059104460888f1290fb08cc78c48798a923d622dec6530b7921d60638f8090e309ac7a2486f80663eba050c4f701411d5e279875682fb19540be482d8ca620b204fc17b013d0bde36082f690d31afc79148518caa0aca41dc4351e99164631f8ecc88bb14f422e4287850e1642416c713244d20962fd894890330354330452b83064eea15dc52b076e0aea295c52b07820f2c829452b8a56465a0dec6a70d6a1ab40de48158a8a195c408c3670841203638c8db6858b1c5c162480b8a720d442748fc6900f042c28347538a1a1d4a401c50f2469200612192f91ef51ff6084836b09451fee13d88368e5f1afc39747338e660ef23fcc53d1d811fc62c185c28fcb09f43f8471f85ce1c7a3f1c2e704451f862f981e122711f563098efa8a5f1c6c29747d18c7e19345d047c78d7a1afc6c247c386ce1d823d3cfd10d291e862f68f408f1b185479b47738e261dca162c2c50f130a2435586ea8f07053c7bd47778dee09f441b477585821dce28187d28ed7138c75a47699b7e36942718d948ea318fc7b845cb8b9607222f7c3671f6916de2db89e905be279a2dbc2e505c2285a2d8c2e905ce2e6a2b2c2e905c62e3a293c05b1e11142e19f81a487ef1bdc1fb44998b6e108a24bc2ed1a25085e21c8216853f088c34f838284370a7c10d85c2859f192c3208e98859b1c941df42a585c60b340fa409f81aa0136026809e811b02342a482a50a1e381a152c08d054a143c2868dbe837b0cfc0de42a5811a150c229850f1d19023604685491c02150c743850d08a636e2046c08d054a150c2a48f7f1c26126438784971bc6136428684f71afa376436182cf0db6) (ReplayFast.packedGroup 6 0x1b822c6c58d01f5144627b85108fdf1fbc7c14931816e03040dd492585ca0b9c4fa4047814a011c1f349238a6e14e46e448ff973e0b8464c48fb89c613a470645fb89d22c7a2dbc5b70bf623c617182e916f5215e2a08dc6904b2fc41708cf88bcb17945a585f11d2517962f285fd16a5135641284d5104a215c58048dd8a6e14f458748d98a6629c22eac6670ba922d61738a1e80930dac1f38049094d227e1738fe0913704e41f24897868a258a443cb250bfa38c2440ce0b1c3d21fe58c84e3163521ee00281b70356030a43bcf4f17d521b61728b84903b2bdc2fe8d5c8fcb1b0c2f9cf551cad0d7e2a485f30942127c1af80fa8be7152423d85f301f60dc425345fb85ce16da1fcc3f90c0e17ec5a547cb9fc202cc53847c79f6e12822ecc719000a178432987a710190e6633383990bb11ee637988688f0703bc47347698de63a6239bceed0a7e2a522c8ce2d0c062c722b6c2e71d49091e2b68247149514763e587b9149d0bf61a28f1685d70d443cb42db819636fa123c56d0a76360a065cc3501960174658891f14b636bc36286bb1b1614fc0dc8e090dbe1bbc41f87e71b3e082623682da8197017461a80ab1962344c52d8507029e367a02ec209123e01741048247186a1b140418cb11b5e362c7048da50a6e1b7c41f82eb175e09ac38d8b090bfa01046be80cb01364a0a175c2e10f9d091e0d98209986a08246588d13035e1a1c9128768841330d46588daf1b16344c16f86bb010636e431f820905b233dc13285fd0e6e0bf412342098a62367a02ecdbf056a017448f8497186a08242148d12831f063c04d847c8413017465882df123e344a02ecdbf056a0bac02e820903723822104cc350d8a1f1c1048dae85d70bac65882e314b50bae33b805c8413020c6de8d8b1b3e1b6c32285312691017615a886d092e02ac3f2851d0156125c3e380830b2220fc17587a504a201743228209195a366c3c18a568a3b147440e8a4a841330c45ff8a050b7e22da02ec4970f8e36146d58d0d195630b46cb805d04fa08223f2c7c7010636246d68dbb186632bc6ce8a590a3a19143f2486d90da06bc704486d892e0c0c15a8625232a050c8b64591877a1b1461a42eb908220fc3e3808305d609442c88d81016635ba3d5c7ab1495207629f85351b01125e40e8c15103a125c645481d99620bb461a44918d7a207219fc33f092121ae29d88d090af17c46d3480b8e1e08f23e5c5350a8235ca3dcc53314911eb608588e68bff042c91c45bf940a14d461442eb85d616fc6bb447d8a96128423e8f46831f152c25084a708fa11ec0c785ff06f5004676880108a171acc35b850a8f57296426f8a4c81431b0c46840018002028207dc00101f5109e0008426842b000410a47a780021e9a33dc0010cf50b3600082cc888b000422241e38002078a27ac00109e91dae00087ac8e4b0004392475f8002227a3acc0011f751cfe0008eb88e73000459f473580023e12399c0010e7d079e00081e68dc70004371472b80021eaa37ac0011e511b7600092948cc70004331455d80021572137c00104dd030e00080c2805f000401745f3800246da2dfc64b0c8a35ea2cac06b14620ba45c945918a6214f46b944fb8c8213ea2b6c53f0a6e2942020c53d06a20a6434c869b0f7201022b5c7f90fd9045608a809d003247ca28ec5310ad901760418d971a1a2eac616853105da0172118c2310d250b6e3bb859501e10a8632d8ed6848f0b7c13e82ed0d8a3b3c434824705410b6636288d084130b7c41f88490f4a0bfc16d82d9061e053c10482531102294a264c4c903aa095c118c231102d13562fe85e516051296235859085d7191c3258daa81c3042c25240bf8ca6479205ec09b0a9a05fc4288029031d007638c868c8003007449c80010a2e0b1202dc6590f95007600e88b480b345e489185bf230d015e35b887e803b007449c405588d61dda00ec51d01c20004161801d05d6015c05f80bd00b215ac49f912503f243f200ec05705d6007405f80bd00aa050c2b5893f208500761758057003a015400082c3208100764cd801c80af016c02b84d505d631f2110c22105191476161800085d706e400042218d6e0e1a021c5eb0085003e28e800e81eb0b9417682212369010e36080f48003010c15c800081eb18f432f87328003000449c40b38dea1d62000c0f5008604d405e80b30376154417580f5000223c4491887705ce259c021889b04be0c543db884110620b1c4b542eb81ea17cc8f1873905d517ce07a80bd0166042c0dd85519e26147a179c50d0563488c35b871c81eb0004081828d0d6e3b844b640118136196c11e400181ea23c400089c90086016c02b80550d8a050c0d7899f0a6e13a477586df0aa220fc26a87e707c20d144b1897e800323c40088001110e015402d82f309b2248c36282e7062a1edc42082b107790bce49182e70d8a240a000c001116a248c12f89c4802303d44e4400181ea2724478872b0022120c39c800109d2267c175c6ed0be5000600086c500b6015417585e10c2e18444d183e1068a3b944d740018d8a19cc491888705ce0002175c05b00aa0f92008c72b11e2221c3af86730d920bac00880019246000426c8513237e267c41f88491dd60c9c17f8311062a1b7417982f1086621ea008c4830e7202f4059873500211d7e07a872b12a6)))) (q (q (ReplayFast.packedGroup 6 0x36c086865100920fe42f0854d06ce1f0c04b88110d5a1ad4353933907be14040a281ac821b1784024810d0e32036c1c08651003a06e44af418590ae29d2086c4f907f2036c08684d90309043600285e10ca23c44086858d07d517562ea89f705c62e222eac2e905c2289a27cc1850092046a0c2c04907f217842f284f9128e14ec2f781848af314944fb82e5147d149617382e9173d076663784e9189d061627c818505d207620c2cbf90c663c74341894d030a25f2282cebb19dd11f64da89ae871f262c63d411b928e13a44a2410f85d22e4206dc5e5009301240d783f90092036c2f0838f09b2046c087847d01aa24743e2847c871f012406d854b07f23b2c3198579021e3d4c36585050dbe20fc3d28c051c2614941c788770baa20744f58f1b1d763bc22ecc2e1192917461b5835b0e7d15e602480db18d20fe206dcf21009206bc06d4495892a30f429e8c4a892b14e429b8c3681b7036c1c78537110d036e02481af01b5078e7c88ba6823b31d42748c5481b7036c790849481b7141408e8f211c26301406d81e30d8a3c6c292c87705c227aa282c677009112564de838e86330c6417282df16c10c665fe82e116c5047618c83f9115e047424a89fd05c2270224ac2e505be279a08ec31907f222bc06d81e3103a04741c741e38d761fbc0f189c50f7e0b8434e88c8823b221c274811c8633194c024871b06324752215c5790a76150461e43e387c629f429e8a6c87c714fc1b2c5411b9d0c76540853f0a7a28ca154c98f189614ec5044049809214b41fc831d1d960d9415485050bc217ca1b2c5e10ca60d94654842b264648541f1431d9e420124453853f110d0aa676d85fd11da2c3c29d89d4843314fc29e8a6480933c84024420d85ce0b944ff411d8d8a384c78d91bf107e262c1d8863f17e9012645383f9000a1784024811d0e321674289868f0e1e199c15481b7018504764e4811d0ed20fe435d80db041a042c45e8c05103a22641c7420d91f2047617482e7132a17f45ce41018fa237c46ac404984a61da44e483f90d7616dc06d80490a26176440e8c0523ad01264e49277063a012206dc633049217f440e89eb05da2b6a024c8a707f2036c2928049139216dc08e4049800a17842828543041a167434780490266040438383e507ce1744293849503cd04763b486330d7620741c7887713d60864249811d05da095c56d452581b60fe42f085250a0a17ce085820c8a4b272412986bb103a0e3c43b89eb023a086632686431d31036e06d89c90b6e17841fc86330ed223e42ce863b110e21a42f9839b04320cec94540db939224ec2db92770a4a221c3b483f90d76144c06d85d90fca17cc60288aa93fb2b742fe8c96927727242db88f98c6620741c7888709d227ac49d88f893d72b9c2fe8cf281b700142f080db0f9123263b486330db21fbc0f1864318f63c6c2fe88c893cf2acc2fe8b8693930fe41618633000a1784144828f06760e544e3c1070e7d27163198ac70bfa302a00cc0190139175631988f88af3281c29c8a0e84cf3be454c420d8e3215e42a182a9041a13c404382670d521acc2ea49c39e962f1c3218e2a92cf259c61b85411411259e29f853d140d25964b3853f12c916d636985b48e6f3bb439b8e1e93832e742fe8ab483c718cc5b885fd1561046e1b283df195102b600285e108f20e6c3fe80ad0676046c0f149bd89d2221a47ccadb0bfa31ea3b4c6f311f21da23f7c63318ee17f456a43f987f21fba4ddcc2f0c862d924dbc6c30d8a31724dac64f0c822fb24d7cdf9135e3102204c65d081126be5dc8d1f131232f24a6c6bb0dbe253441f49ad8a6e3c6a4d5cd5f0c862e7a4d4c543100d26964d28ba90c822eb24d2c6430c9e35e21dcc3b914d214cc54843b98a8214d46f0401b80360ee41e190529347150429a8c3a93432edc29c8bda8c0333a429c8cba87f30fe43008dbd0c062c224cfc99f05be0b945c6499f97460b8464e460187f218043038b5c933b3a146a98c7117be2624676499b8a7e14dc4ed499585d20b9c55a498f8a7e364a1fccf2107f1263617182e11399262e6ae8e9917d633cc4c4c20b0765261638d89850649261e00285e106760e8439f4985835209ba4c1c6f70de62e2a4b6c3611fc922a64b685f11c65222e4458647115125fe17282df1566180c5c6495592aa180c2f88d60800f25fc2f885eb000e2d524bfc97f1d4219046fd498189be392a0d6c3e3067a3cfc0d68423016e02724bfc63d0c8e37e2491c9231bce14f4710497d8de63a8a4b9c9731c4a14e46e649738a6e3c9a1efd21507bd25b658f85eb164525ae4b485eb163e137c59549699646137c5974967961615044eb49658a7a27524b0c659047925762f88bee8bf7257447985eb0bf62cea479c8f31679257630185f11d0213a4719495b800a17842d4866d12b3162c2c649578be23a9a4aacb5d0bd62bc24a9c9530c0617c471985371d01254e4a985eb167614dc58f4953967a14dc591495185c22ad243fce110c06100e201887e89f3278c2f88aa6843313e410c4939802a24e24a6c6f304a23f846ff40ff81fe3ec24a5c4e909be374a0e9c52503a525261b48f04928f3a0c2f88b40928b38d42f88b24928333142718cc886530ca469e84df1a5924fe5e584e91e3d24f64b28a72927300142f085ad0b4e0dd439249378bc2) (ReplayFast.packedGroup 6 0x15046ef42679df2099c2a08de883ff1b2c46841e78d76088c46883310d321b0c362838318b5001e16b81e7000e1784161805a802f07fc8ad400783ce001c00b83f90b1a0ba433b87c287f318cc1fc82d70c6e07d43d981e68aaf26344e882e91565079e16b8007002e0fe42ab8659000a17847e089550b5a0b9c1b681e70f8516363db85eb0c062af22abc007002e267c301897f12a22b72233ca7b05ce34d216bc2d70d0510262048a2505d22e1a204c2e105c627d2006c00d144a0b9c64b43b9877228ac17089fa87730b8c1748b8c873734741738a64815b2a6c1738d5280632a541738d4e801b0b7c1718a3c800f0e6c1fc80070bd6180c056800d0c6600c4569439b8f0a02b21ccca250a7633a2006c00d015b0b5c003400d815a0fe400685e106d23c92178c53d129504e646e8b1b0a722c2a056c63307f20034018c63703ea00c479d8138801b0fe434780070c06005c1fc85eb001a00c45a686f30d8a02b2006c63d169a22bc00642199c76334c69c8ebb179900c61fc868f035e00c20f3c97901fa1b8c1664031800e180c2f581e716a5001e00b80070ed218cc00b839b000e0fe42c6803112921fbc63888af188614e4204403187361e1409c4007800e00c41cd801707f20bc4379888507321b1410c8105244a22f42c8877d0be908661cc8467135a0862003c0310d8a0fe4319800705e60ee431b81f51e750ee61cd80170cce1bcc056c9530bf63c6a018c6c50736005c1fc86bb0aae17c4018810b117a39c41dc845704a220fc31986df0d3a201c38480ac8be317942abc39b0f0a04e435d80070cce1bcc00b87c3073617c429d8251107e1b142fd86de873717cc4d485f3002e0fe431985e10db21f242ab8b4f07360cec79d4557802e18cc1fc85570ec11f260f380170ec3255c5ae45f38be61a0e00b876116b917ce31980171ede06bc00b86bb000e1e140f386830f8622a433386df0a7e1bcc9a44409802e17840038fc11ce23c6c00b8e7107f218cc2f086bb0d321b142f98c8316ea3044204878a8f6f257456045f1967a17c4740478587f21a3e1b4895a8ccf005c5aa85f11d41001e00b83f90bc2199c2f780068ccf22bc7e08bba8beb2c4c2fe8df28b232cbc2fe8e5480fb1b7c481883f04a60c9c03e823c83cf18cc1fc81e70aaf18dc0fa8555851204d414641e783ce0b5e30185f51695079e00b81e70fca14fc10cce2d0bfa2c8a0f3c01702720fe473886330bc2079c1cd85130431079e31980171ede079c3338f1a83cf005c442413987f218cc2f085550c6e07d40f38289051a04e43e441e78c660fe42aa863703ea1ecc0f341f5800a178412e41e7802e0fe42aa887f03ce180c45785e11f822eec34786bb03ea1edc11186f315e6227455f41f58c66210475a91bf1599079e1fc8555115e17847e08637002e2eec34786330d7600142ab86d30b6a261c0f68029197e3c94383834503ce0a3423480ef1ce2099411182d70fd20fb46688a7b03ea386a2abc633002e17cc70883f90aaa22bc2f08fc117761a3c7388f1a8aab1a3c00b86330062180c2fa8b39168a164456884e90fa100c634780170ed21b1417886f308ce3c6c178801700621e12233c39911e613a42fe8e2c87330e6473e42f1802e3a542fe8b5480630fe431985e100620e6c28082188063005c3b4881d168e39f42c8845708160fe41d78e111caa46fc41f884710921f9c16982ff08ce03bc018875d1105097619d83950e7d00c64d38e7d05ba0c4418a85570aaa0bc412e8030903b005c2fe863f16a905ae0b5841681db03b435c47c38f8617ac30189dc87bf20741ef8c4a903b13a42718c469023222c2748e850c8237aa3f7cc7109d231423f2cf9915410d9620c83650fc91a3e00b83f915c21fbc34788af0bea1cda3f7c68f0bd61fbc29b853f152d1fbe710853b14ed1f9637d87010832236447747d18d8a3f523e2cc6d0a762842006c63d00191f0e4f085f115491636319858d15ad1efe3208dd68ed318cc63c85fd15ad199e4b485fd0ccd1d862fe8e9c8d3b1a742fe8b3d09c62cba359c35104f11a7673e84e31ca91a3e3478a7b0a763892347c5370a7e2a6a341c96b0be2242c71946679c5a137c72a45f38d861b1462f458d8be231fa27ccd4105ce2a121ccc5fd16790dae4bc801d83da16d200bc3f9002e0e6400e41cb86d2385a00bc3f9002e18cc00285e106d60cec1ca81cb0e7d0dae085828c83970dac286806707cd005e1fc801d0396179400b801d07f218cc00285e11e760a0c19d8851072a025439f43eb99c2154c66c40558b0e01521efc4df18b1005e1fc8017003a178413689010dc2072c1ef4017803a0fe400b83998396179200bc3f9003a17841f586e10396005c9ad86ed07bd005e00e83f9002e072e0028380802f18cc00e85e107f20fac2f28655073207b400b81ca88fb192c6e543eb803a0fe4002838110f6007449b83df914e207417388f88703109c0d680f90519086619d828d11360a220c2c8ff05ca0b7c5c4411b92fa11f478d410d9a9e14dc69740ff8432061206dc8fb1302388204bccf51101012636089b6803b01242f0810d01b6194400e83f9021a036c07f809717f2376c70980490c66046c34188250be22b141708ae681ff19440028f1106d224e435980ff0e49007600e859d0366257a0d6c6b505060a143718760812f)) (q (ReplayFast.packedGroup 6 0x23ba213c0550ff2001c36282fd06521b640f184270cae007c27d809b0d9211ac683845b1a8513ee47b845b1e61109e00386c505fa0ca43fc805503c6109c68384531a2d109e36d883f0fce1b6400f895d0696116c69141e38db2341400f845b1a6901563fc80070d8a0bf419486db107e1aec02a8d2d1a7a11ac0f18d1b115e35442c388b483c7078c37984fa83c7001c36286db107e1f9c380841101de03f408dc5d9173501563fc80070d8a0bf419486db107e1bcc35d811b115e078c69c87290e86190c4d58b9900aa2dea0f1c7f902361d0c0f1411b8ff2001c36282fd0de6046c08184270e5203f447c44278de634a46908d1482371fe400386c505fa0ca436d8845055a040c21380fd12d203f400387010db620fc3f3896308d60d14003828d0cda09ec3068893023503f642780fd051a1ad4371c2830dc60efa213c88301fa085404a806706da014a10ac65912261c9421382151a6a2bac30687a11a611fe617e87f912d525f668a88df1a0925ae00386c506521b6c41f86bb1a5a34f46a7846b0b0a22d63bb8c948ff3001c36282fd06521bcc3fc88b512d634bc69f872908d618ec6f8896d81361b224b5c0070db620fc41186f30c7e23643948b970ab6253245ac00706521b6c41e883f0de61aec38088b51ec2220c40e896999220b845cc48b58dfe1b6c41f8823116a026c32d8d2f1a7e11ac36447f985fa0ca437986c5000e25a43fc8d2f1a3a190439447f98db620fc379863f0ff21ca43be8d1492d3001c17e83290e02357436286db107e1aec379883d0ff2259e40e8d388ff3345c3fc8d2885fb1ce417e47ed8fda3c141a2880f0f4623a4634894912bf34746a78d3f0e4e352217ec2fd1ab925766878d0285fb1b1400382fd0f2d256e4598c7a92b329fc059817314bd255e32082d892ab1e846a0495192a22f224a9cabf01eb03d457149519b460bb4667447d88fa38aa2adc6430ab516d65678903139d073639f8288803b18342da801d039a3cea4a6caef15d62ad456e82e10e5123de69a899f11ed0dae306836a92771b6c41f880f11d20d142c2863f104624ec1508ba29297354c8de89031485251e65984591991251616f87b70ad6330249ec10d11d924ee69a856b1a451d3e37986bb13a62bbc3a78ab49273190c2b6436386c61cfa491c58703c217161c285c482370614491811a926f0b7c1728ab28397072c00f49178caa1c4418182491f45242e0fe9156920b219411b400f8d8a3b948df883f0d761bcc2c28837065a20f431f800f0ad6121446e82d8801f46fc41f88230de21b147728835008a161431f86f311060b64007813903aa2dfa480c90103aa2e5c2b58b94920714ec7cb490195d615ac574404394c2010a47fcdcb0a72388a47dc6430c7a2e8a3f1c63d0fc523e63218641172914162828be291ef1bcc0038ba3133a190c39448f391a23f543218ba291df18f43208d2291db001c7b088d091bb0b7c1728b7c91b72e541708c8c841f09f424240e78ad63ee4681400fa37e20fc3d286c50d7603341d9820f0eee039c00748d98c7e22d214bc46b0d8a0a5a3dfd1bf107e1f9c36286f31faa0b644b187be91af190462148cd8de6259c12888c98c8619045b348b58b0a3b9443bc34505411e3e3c78f9705be2e022e0c53905b1164617382e513dd107e43b8590852f161c44983850b8a0a5c20f4437886e1702455c9a3140e02cc50648a985ce0b7c50048a785ce0b944f2479d973228dc69e874f8c863f4a0b9c74f02e61e7242ac85517151e764ac8ebe871b235c16683bf0d6a0e3207bc6b701ed032e36c80ca8bb70b7c3ce404189d2010226ac4d50bb5042636181088f0f18f43c34733914e1cca39cc7391e2d1e2e306878a8397185c0e545b58c1a16d2453c58b12d9227635d890490f311ec43c47218e0e0aca364c537122d0a7e29b8720847f1af414f421b8d92086a064c0c9047d12362a0848c8e5314dc394462f89ca3f6a21fc84f09e90b3642782cc85430a8421f862e913724f427484e314dd221e44382e31199221e50e82e113dd209641282e905c228a2442c2e313c920965c582e313f111de23b88b51049220e4408b9705c2323a440c2e505be2dfa43dca0305d22d8a2d8c5b1147521de5cc82e9146d20762c2881c90af28ec1718c94904b11dc648473990961ce240ec46b1dfa3cca3f4c59317420b8464d459385ca0b7c5c5424d8fca0934786856b094b2e5c1748a34849b164c38082e505ce27c412684a513dd1f963f28a3305d22e523f2c2e505ce27b23e8c7d117420ba452047d185ca0b9c4fc47c98ed215ac24447c3999e0b7c69947698ed232341718a328f6f334416f8d348d1f1b6c41f880f0e021bfc77288db11be1a3c16f8d148d530b7c679450b8d52142a3c2c2e705be28a23b4c2e705be286a3b0ca5d05ce3452384ca6d0ad629f236fc0071c26376c7cb469d8e060b648d7468f869e0d3465944858d7616143cb84850439199e3338d9509be362a341ce230a7629e2333c4e509d638522fdc5fb0a7e14c450645fb989214d450445f5942214d463345f3947a14d46a445f1989a14dc63645eb9d8e17aa07dc9e50a762dba07bc28301f603dc39f425b84b63e2418745eb97e6388a2d6ce3b1d4a2aaa2c8cd291d4a28da2c6c7a504323a9451743f991ee34a216bc2d7151e14cc53342d78a6a) (q (ReplayFast.packedGroup 6 0x1e8c16f804519d232ec66c8ce107d620a2022c04705be0db436280070db21a3c16d8525008a14344a240458d8a011c00383bd107e208c10f82df106a3b940228103051a09ec2c286bb0de620dc196836d08e607041f482830d6a1adc1a2865510a2084c04a873f032208dc1a1839103461b720e0c6f11b8619d412581c088e711cc2378cc48a4b33242b58cb88a1b0b7c38083bd107a20fc37986bb128e116440e8cb486db0db4252c10b0aa111ee0038c05124a23421d3c50905610db61b68173074d10fe1769342874f011c362800706da1ce41b8810b071a1bcc1d388d10c86190420fc68716f90e9e1b687391db10e664518f1506ea1cd21b8c10b087d0dbe1cc86430d0e2e1a1b6c007008e042c1b683a7117a0dbc1f083711ebe001c023810b06da0e9c45e836f07c20dc41ccc6f305b20e6437986bb13120bb45ed889913e90fe60a480cd19e50dc632d810b10f2152441c83711e290e9e1b6810b008e001c1d386c5000e1bcc1f08edb11a20fce3208df687c31bcc362863f1dca0b641a2852d1e290e9e173810b0d8a0ef441f87a306de14341c38a8314ca00c43938a8c870f1aec27d436f85ce1b142d88aa2831f212c085887901ee4ce445e8143031d0db602380070d0e152c08586c51e2a0d143cb8cf286d31b6453784e50f550d5600386f307c60b621a5c4d901660da41a540b38d8a0ef4420883f0de61aec3208fe101660b6429c8a8a86970d2c27684e51ba50d2e6b884e31ae90ca632b8513115e0d9c40a91e5067a4c8c1f042af8c8209120e3cdc91ade37040e385870b890856235896c80c3033c03041c79b920784585416d8c0a18a411e416b82d639242768d8e82d713946d741119bca138c6ea40558c0226244d040478d8a0154194816b06aa04443798007077a20fc02388fb148e34e44788ea4808f011c0e386c5077a19640b682150b1216ac1a28d390a7e09e46a184771fa9085642282ad0e860db20b6c659109e071c36283bd107a1cc442282ad107e1f9c51b8a350cda28c41a5846b0b1228cc2d5886106c20d141f9867a808f1b141de8845055a20fc3f386f30a260abc10a88fb083e0dbc457860d063a011c46884a509be10440b6909a86df23ec37983f91d4a0e9c4ca87a10a49085632c885b07f214fc10a836d9a862554576435d909e2ccc144835d06da1cfa157ca37146a290c4e985d909be18347e089e904e609648b041118a12150c085838d070e228c253811106de0abc39a43f99a6a34c43d08aea86ab1b1423d832902d617cc0e380070db620fc02a83551dc60d1469c8d450fce05dc52343558d8a071c00386db107e1bcc523835507f22e64321841e87f31b1400386db107a1cc442282ad0de61c9429f83f90e06165414b857887f3001c32189ab052e2e4a1aac6c5038e1b6c41f87e707f21d0c6948d410a7e0f6c44980ef06a91d0e42282ad107e1f9c36287250a7e05dc371c411068a03bc34ec809077d17ce3288617070216740db827088f705ac32883290a120ce608583870d5e0ce2234c5850de620dc13d828882d735746a286c502d6001c1de883f0b0a1aec2348777194111a62358d3887f334ec1fc416b86520154284810b0a86128425386c5068a11ec234810b000e1aec1de8797107e246451e85f31a9205ac1b8c3710cf505ae3d1832b1a3a177432083ef02d6470a194c3292362015437986c5000e1aec36d883f108a20f415687310dc61a7444787430f3a16dc468864311f627a45cb8b9304f20a5c1a28ee313551d0e6a286e300aa1b14194800723621a7444786f30db21d0c3a788d11faa23bc5218d3504f20d140f1474f911e46c436d883f0fce1d3c14686b50912225c1df474f911e46c436d883f0fce03bc20884888e871b8c32c80550d8a0ca400391b10db620fc34e888f107a1cc442282ad0fce3c84336872504f2104425dc34501de12ea392cd051a62248c575469d8216398c39286f3000e10fc34e4725871a05cc47c443f8b6e0e3621f884f071a0a3445183750e7d1b8e00386c5065246c437186db107e203c3928d071a7e1d6c694472580aa1b8c00383290d8a46c46ae888f0ff11b8e362832900aa17be0038e63236217bc00386f30e861a722f7c10b001a16c636d883f101e1e5c1a28f150a9202ac46f876886531c9402a86f30d8a001c35d83bd107e21141568859065217bc2d88d430f3a1964576885b12a916c644786c5077a2114156883f0fce1bcc10a88f30fce223c10a83a70b621d3c3d08579115e11643f24215909e085414686b5050a1b8a10ac0ef020e03e420882148bdf223c36280070de60e042f785b711a117be30b85ef11f10e06427838090b31c943a9c10b0a1a0da61b4875309461c3c78747f9877a20f441f86f30d76259a392c0550de61b1400386bb077a20fc364888f0e4a09443a1c63f1ab91c9623b86c50d92357444783290d8a0ef441f883d0de61aec40e84888d930ef441f87a30d76042c28688bd12be13ee1aa84fa8cdb28c451b8a35052e28fa2eec6f304a23f844dc45d993a6290c3d08a3e89f71614379880f106e23a4234885880ab06bc02a442786c21cfa17ec97d1a5d078e32b85dd1f6901566ab80550ff2001c36282fd06521bcc36c842703c614dc3948fd509f6176400f8d428bb318ec36c846b12da007c47d44fb8d8a1bcc39486d9003e) (ReplayFast.packedGroup 6 0x203c379856d043904460888097038f245475e8402822313643628007077a20fc35d810b038e13ec08841c789b20ac208cc03b0d8a011c00383bd107e1bcc35d8119038e085426f82f305ce3f842b6863d1bad0bce01d821509d6137c02381190d8a001c1de8845055a036c0d781c703ae196436c8a870f56276431e885b0f4213e41aa4215808e00ec08c86c5000e0ef442282ad01b606bc0e381d70cb2222c1aa82e708ce0da44eb885b0f4229da0e3c6c5000e0ef442282ad01b6075c41f86d90d760e0479081af038e137c27587ab113e35c20e3c6c5077a2114156883f0d760da444f81c681b7075c32c86d9063e0e0442d8e1108061e8406d41d782160e3208cc03b09b21b140238007077a20fc40781d708ae0464179833906aa0b9c10a821d89be087452f433982160882179c1af02310a5e66984df19bd068e71884df1cad046601d84d90d8a011c00383bd107e068c296811905e6044208cc03b03460bc438081d709b21b140238007077a212417f810302321e5c1a2891d0806384421f894083af087c01d84d9008e001c36c8655052e06bc19c81d70dfa0d920ebc6c5077a20fc3d286f303ae0b7c06682d90c7e19044cc814f1bb9075e36283bd107e1bcc35d81d709be287c1738fe10ada18fc6ea421d9e862a0a0ebc6c5077a20fc411883d0de61aec76a88d105ce1d845378a7513ae29c42c287972396075c23883ef068e093410e4297807613643628007034614b414b8edb05e72b843cb810b1ead0a5e01d81a305e213643628047000e0ef442482ff107e1e9408181190f2e0d1448e8fcf1281068e01d84d90d8a011c00383bd107e1bcc0d181110c7e2344173889b04331aec08584fa82231aec56482e71fc204420d1c03b09b21b140238007077a20fc40786f30206046431f85850f2e23441a282df123a2504335888c823305ac17980968077046437e87010076068c1b686c5008e001c1de883f0de6051429f89ff131216320a2c6c5000e0ef441f87a50431046601d81a3008e001c37985b707d60b62022c0071e3e1644468403b83460db43628047000e0ef442482ff107e1e9402286591f9e00ec08c81450a7e28ba0a2c6c5077a20fc3d2865910920bfc14b41198d8a001c1de883f0f4a196442482ff1f9e1f9c4208cd30de61aec02a8cdd0fc6287a01dc6c5008e001c1de883f0f4a011432c884905fe3f3c0d1803b06da211415687e70ce604641c8404583460db43628047000e0ef441f86bb008a0514196853f151211ac55185850eee28ba196c65b0d8a0ef442482ff107e1e9414bcfcf19a505160d1836d07c504662968719181a331c18182ed02323e8a022c1a300760db40238007008a051414b832d08e718fc31e8e9c865b1b141de883d107e1bcc35d88d10ada2a2440e800c828b151438c86ed065a0924181891702333ecc0a28118808b068c1b680470d8a001c1de883f0f4a1bcc196800d05b219044cc80451bba053c066427f8c7e37da126c27f0381068e0d7803a808b18fc3208cba80770db40238007007601140d1824d0b6e11cc3438fd888e71b1437988d107d7190c3438b90849b195c36283bd10920bfc42282ad107e1f9c3d28fcf1fb209347ea83918722015466f439199a233141c08f21194a2b7c4918ccc8347068c00383910e021bf439b83eb133614fc29b8ebd13e50fae37983b312062c6c75e8bc48767275c75e89ee87231b1400386f3072224947af88d087231b141de883d107e1bcc35d863f07620b641738591103a27c20d1c0070cb6068c36283bd10920bfc41f87a5071f3f3c7ec41a38d8a001c1de883f0de60cb400688d1071e068c3438cd8834711ac67986c50d76068a1c7c68719950cb636283bd107a20fc37986bb0c7e0b64244881d08ed0a5e379877f05b208561738a7c808b00ec2a681030ba60114109c6571e761ad414282830b560d841b9802e808b084c003804706da00ec022838f000e011c1b6803b008a1b141de883d107e1e943798f3b04f6121410c4213800e011c1b6803b008a1b14379821311a218fc1c742138d8a001c1de883d107e1bcc35d86ff11063d8440e878e808b040c36283bd107e208c46c809b0d0e01144b080bd08e9011632d8ccb19d2085466c403b86da011c37986c5000e011401d8ae1052e16dc10988d0852f2b843628007077a212417f883d0e622114156883f0fce1e9437986591f9e09344688fd50c8232d46598cc107023c84651829719790936244847700ab1b8c4b1403b86da011c00386f300760154109824b9bb60b62109c6c5000e0ef441f86bb0c86190478f8bb316fa11ac0d1c3b30c561dda02ac03b12ee011a01dc103008a0db43628047000e0ef442482ff107e1e9436c80fd0cb20a347e786b50b560d1400f8055034600ec4b9892108aa32e20d1c6f30d8a001c46887bf111501561de883f0fce1c044908cc912c6335a022c36d008e1bcc3628007008a30140078ae108f60934468400f980a1bcc3628007001e0154476400f82061b141de883f0de61aec2c2828d04f6003c41b846b11020b6409c8ebd17621df45e24045808a0db4023800703462b84379821307e60b62109c2e71545068e1b6804515c21b1402380070de618fc46882e70e1101161b68047000e01140d186870de618044ab8cba834718fc36f40458d8a011c00383bd107e))))) (q (q (q (ReplayFast.packedGroup 6 0x760188007001e00ec91280470d8a0072023c88309d2046c16f886c8063003c01d86f3000e011c018805d15c20b6431f863d0c8220440338de51b8a0e042758d7480cf190427684e91ade0e0476a405d800e136408581d7100e1d5429680b3068a22cc6fb4031808e003c01d86c5000e017417383bd107e211440782ad00ce01ac5398a6309d63d0c528803113b60e041b580ad0f422a5a035c4e90911019e00384d90216075c3aa83450f2e003202ec6d90d8a017468583bd107e211440782ad00ce13a468d8f4315de0adc1c0836b015a1e846a840678d8a122402ec4d902161d541a281d70f2e3572023c03b001e1b140039225020601741de883f10921e9417f804700ce196407e8fcf0c71019e36283bd10920bfc41e879b107e203c379806713620b6409c806b02d601146f2406b9c3e332434982ed13663b3a033c4e901b5011e02e81030076489400782df008e03f431c404780ba0b7c3628007077a20fc407803b00ce011c65c8f4319d1011e00383bd107e203c9128e1f1b8a237c0238d8280cf017416f803b244a003c31c800f09d2017416f86c5007648947188047800e48943cb834511fa011a02ec00f0076489408186d91a1603f415b86c5000e017427482eb1a35017601d92250d8a001c4898797068a011a029c6f30c82170200ec6f3077a014c41f84e91f0e019a007c03b0de61b14003805d001e16dc00e8ae117f21c0a00ec6f30d8a001c08588070a5a02cc07387030c86230c27a400f80ba007401d86f3000e489400780950496001c00e805d00764894007809500d61bcc320804505b214e45e289891991025636c82df05ca237449b8b8508b202544cf406b8c86107a02ec01d237e212417f883f0f4a1bcc362800700ba01ac32c81d71f9e2b8404b87030c8246fc41f87a50cb2212417f8fcf1985025e1738a230ed211648de8381012d01ae02e86f30d8a001c03580e715c21c0c31f83f281cf042c1f080b31bed01ae02e803b003a46fc41f86c5000e0b9c03587c9001901ae38086ff043e0cac00384f702161d541c383451b6a0e6c0188a8d07de46ac20b8453037e294c1ee906680bb00ec00e91bf10920bfc41f87e70f4a1b1436c92250206017432c80fd051a3f3c6ed86b5077e0d1400f806b0dbe3f5421c406b80d603c46538ce508aa32da035c9470f6d017601d92250de6001c02e806b08ae092a035c05d0076489400e86f30d8a001c32a806b1bb609fc38140db8de63b54125406ba37e212417f883f0f4a1bcc3628641008a0b6429c8e1f1f9e149202ec03b003a1b1402e86a8808b1bcc320853d05b1007637986c5000e01ac47c801d1dbe16dc381401d80d623e401d86f30d8a001c91286db107e007438180671a2a14e4696401d800e1b1403586f30076489447c8045129a1b6c42282ad0db2236c04a899f0f42061400e84551e61025600f86510a02007430b818503c2246c89f406b80d63b7c37986c5000e025438180ab8c82349a04ac06b1dbe0114003803b0dfe02543b48857012f114c05540958d8a1b6c42282ad0de60e041b585d90dde2b7464c87a1129501ae01d80450d8a001c9128103051a03f435a86db077e20fc1a287e700d603c468c8d4708a63422035cd2d1a2a114c68240678d760944394853d1a35014e3798d2d1a2a190429c88d0808b00ec37986c5000e014c08080451a9e347429c8f610e050116362800700ce3b7c2db804480cf1b140039225120220d2029c6c5000e014c76f804500a600ec0038d5d0d8a1b6c41f87c909ee0862029c03b0de61b14003922500a6019c0868d1d0c821c0a033c0530c7e00ec91281030de61b1400386db0e063b9441f852d068a203c2e9804701ce0bf2029c6c5007601746ae40478a02040c79d80530d6e1aac35a80470cf5017600386db107e203c37f922502061b642c28383068a3cec35b86ab0d6a1a3c02e8501008e014c33d807900ea02c42b3823480a702540338052808f0e4c2668f350685011637986bb0db61c0c41f85dd133100ee3628007008e0ef441f88490f4a0bfc01d84d9008a01ac04b88bf01b606bc194866681b7136445f86571f9e0a5a04bc0470076011403586c5000e0ef441f86f3012e036c07f81110232137c0b58a8312722f420b5c6f30c7e1e5c24388d08233001c023803b008a01ac04b80db028903fe023803b008a06bc03540db81b618fc0d140db835e1b141de883f0de6036c468832d09be15b424387971505036e1738a7d09be2a2204bc06b02161364110406b89b21b1400383bd10920bfc42282ad00d6036c45f891526b2100a035c06b012e071c362806b012e161431f8797068a0ef442482ff107e208c3d286f30cb60a847e7889b0ada2502035c4d90d8a042c2028fab1dd205aa022c03b008e046402280ff035e01ac10a86430c823c7c26f8bb2842b011c01d811901fe06bc022806b06aa044617382e50b22137c4f8406b800e042c11c806b0222190c32089a509ca2eca035c2e705ca01ac27289f082231b141de8841107e1bcc35d82d90a3a13944ac8fe10a6a374207fc11900761b140238007077a20fc3d286f301fe245449f82e51d760b64178894081ff011401d84d9000e042c15883710695011608c803b0d8a011c00383bd107e1bcc35d8c05022212940d782150b22011407f83b312ca3f8475e8bb0842b) (ReplayFast.packedGroup 6 0x3c1de883f10921e9417f81030076153404d817f0292033400e86ff0021007602e818f035e20fc003801d008e33c467584e90a6e238c3b2401d8136196c6678cdb003a33aa01dc1af0075011e9128cce807700343628007077a20fc3f3803b244a011c0358de91b9613a49128dcb0cb2014c6ef406b808e003400786c5000e0ef441f810310920bfc3d286d900d6191c32c80fd1f9e007c67d406b808e1964362800f000e0ef442482ff107e1e94006806b1f9e33aa035c0470cb200ec912800d001e1b1400383bd107e212417f87e70f4a14e403584e91f9e014c671406b800e01aa023c00d1c0200ec912800d001e1b1400383bd107e203c42080ad1cf6388c32583510a7a011a056c00d015a192c74c40ad8a7200ec912800d0d8a001c05684e900d502b629c803b001a1b1400380ad244a1b140038ccf0f863f1201dc00d001e00ec06d80f11bd214dc07340f1807614f406d86c5000e0ef441f87e7001a03c472680f389be0152078c53d001e0034073c4e90cb21b1400383bd10920bfc41f87e70f4a01547e78cda81b7003470086c5000e0ef441f87e70076003406d8e4d075239ea06dc6c5000e02b614c8e988077003401d81d71c7500ee3628007001a00ec7118dcb08fa14e4035cccf0f861bdc46840479cf608fc16f8cea8077152c082800f001a38041678f15068a00ec29c8e8680771b1400383bd107e203c4208e99047e0b7c67e401d88d60a7a007cd67001b1b1400386f30076003c00e83bd107e01ac0238511015a0514006863d0ada083416c80bd8a622a4a006c03b003a00340358047001e144405681450d8a001c1de883f0de62ab45de856c815b003c04b804780d60034362801d000e0ef441e883f0de62f9c05e80470ada083416c80ad041e28ba023c00f0076007405e811f000e011a05ec1af007600743628007077a20fc006806b244a2f9c3d286f3028a25dc394850480d7003c033806a8167040c02e406b801e00ec006801d000e01ac23986c5077a20f408f80b3008e20fc37988d1015a121413e8cc6808f1b141de884905fe122402340b385ce0b7c51740ad8de615b455140ab81e6022a035c00f0d8a0074003806a801b0074003800f0076003428880ab015a16dc01080b3040a10a2059c6c5077a20fc3d286f30c863aec7ec82d8815b003c04b800c8157003c033800c808f034c188403180f201d411d400d803a003c01d86f30d8a001c0068031004216dc08f804711a218fc32189c305260dba023c8a51fb100c600680310206003c0d7854d003a00343628007077a20fc3d286f3008e02b47b08729015502b632986c5077a20f441f8823101e1bcc35d85850f2e1a4c1a2835306920a3413d8421090a20dc1f488d1076211bc16f81c0815733a475d8bda808f00ec912800d028900c631f8f5e8043194c010400d801e00ec01880070076003c00e80ab0ca61b141de884905fe20fc3d2811f071e011c00686ff0c7e0924214400d8d8a0ef441f87a510920bfc329811f071e0032023c0070de6122405688d0801b1b141de883f0de615b416c82df001a16cc511846d09d2011a056c63f1c6102ae362806b877a20fc3d2854d0136011408183f902fd0076007803b023e007403580ab11f616dc37986c5000e234469c853f148d02ae00386c50076003c08f801d00d6006444785b70de623443218ba680d701ac00780978a9a025608185d3042501ae00e803b001e047c03585b702021bcc3628007077a234441e8d5d1a7214fc242827d142d00662a284fd0ca61c644068303036e1c442b083fd00323e4a035c1af003a040401d800f023e1bcc362800700d6253475e8ba680d7040449e401d801e0074033c84f00ba041c07c82cd06c21cfc09a828880bb196c146805d0d6a4f5a02ec84f051a19ec35a886080a7209c25d80f0803b00ec007801d000e357436283bd107e208c407811f0cb634e42a2821f0de61aec2c287970d260d141a9834908420fa402988370eee0932029c46d1a9900c627e87dd101a06ac0db856101850076003803b001e007401840478d761b6c029883e8063001c0188d5d0d8a0ef441f811f0db21aec100811f111e18fc029846d008d014e2c286f30ff63cca023ca3907ee324a018c11f1a7100762a681030ba6084c08180bd0d8a06bc912821f008e014c31e801d077a20fc411803080a7354c6ad84e91275011e697804591c61e5a018c58510ee1e5a00ec65b1a9e00746a4402189fa151440681b7022a0ff200ec46d12d9003e007803b135200740d785b70042001c3798bf905b10076362801d000e0ef441f87a5007600c432c884905fe3f3c00781af1352210435d8053008e01146614047808e373a029c2e7145d011e32087ca80630074003800f0de606bc0188419008e0b64022827e808f1b141de883f101e0b9c0238a6c806300ec00781af1352001c3798ed50912008416c401d801e06bc00e831d00621bcc00380ab05b100c60188a4705c63282023cf43001900c60d7800e803b003c4d4803a801f00ec3798007001e00c400e85b7008e24fc57082d8808f001c02384ed17960b642968806808f001c08588070a5a0b64602875713490076018800f00761b140039225008e00741de883f0f4a014c033804500ba2ed2033cbc51d763322029c6c5077a20fc3d284e900a62ec402ecebb1119)) (q (ReplayFast.packedGroup 6 0x3cc61c404581b6234201dc0450076306a04ac6f31832311c61b8a09184a1394157407d835e003a02ac4eb1f2d014e31e88d6805b0034007802d00a606bc2fd40538a5a1bf438080070d7614244d4810b094e0d141d385f511d20cc445588bd0b7e18bc62b85351415011660c84df183500b6008800d008a00b463d800f09fa1bcc00680070d7618fc459825111a20d143da8c5518423c743a88c3515b6264c3088e451edd0116006802d18f61bcc003863f03fd00b6007800d035e036a008c4a5001f00b4008852d001e00340b98095055100b6007800d008a001c006800f002200b402985f100aa14dc5b7855b159d01565b4855b1595014e003800d001e004401686fd0e021bcc02987c501f6156c2da4053821603da016c02d008b047408f810b117a46ba016c52d075600b441f810b031e203c3e288e9068a3c52016c3ab107e208c40786fd055217c42c2887711d1006602e884f16660a2408384268023003c00686f3000e1b6400c8173008a0c64029802d115e076436088d10c860042029c00d000e003c00c8045063205cc20586f307563e5c41f88471092190c19382d305fe2da45b188b916de025c4f28ab105ba0c541888433031a034412a83170e8e02ac5b0814f16d901160b986570de61b6402e80ef020603e408382cd01b60d141b3802d07563e5c41f863d0fce0fc460c8a0918a201f4790885e80330154022800d0de6001c02980cd0c7e0062029c045001a1bcc0038052815705bc055817080ab0114007800d0de6001c08f810b117a46bc029cf970c7e31ea022c00f001a001c18c80530202015406d865b12da1a6c0228c1f05be302a02acc1905be300a029c00f023e063c02a40439e0e2342007c00d001e010c24a87390855010e0788043001a0472021c007001a003c07880430de63e5c1d5863b0c8220fc61b87e700a630ea021c0f1001e003436c80f507be00b408280e70cb20e041b587ef03b2010c3c341058632040c07e40f5800e0eac00680f50203307416f8c0881eb003407a80da81ff30641738a0881eb20fc3f380f1001e003418c865901ea0b7c6018053180d03d6007800d0632040c36c80fd182e007c68740f181e2003c00686f3000e03d408581d7119223447cb869b09b207fc3ab8755068a03fc61184ed187903fe37986bb01fe283c5b78c6507de123207fc6bb09da22ec61440f58de61b644a49225235e3e5c31e86410396310a078c00f001a03c40eb80e681e30034082838d0631003e006800f1e163c02008c27716dd003e379800d0022001c0078f97023a001c006800f0de600447cb84d9021607fc3aa834512b5039e453887a801f003c00680db9152308202ac00d1152001c78686c90bdd003e0078007001a040c00886f31f2e04747cb84d9244a24741a281e6801f001c006800f05be01546018c091816010460040cd9c86313202ac1030a963c541a29225001a001c365879718f5003e60b800f183d006608e8f96802318fc3208c3e801f30740208c19244a306c78684e30fda3b941a68c14801b0034066800f002203c43628007077a20fc0b986fb0dfa1c042d64011801e036c00681af05ad003e008800d0d8a001c00783bd10920bfc00c80e70fa22fd412d8eac8033033402a81730d8a003c00383bd10920bfc06d8011001a025c00c83291c1e04343438b8a80ab00445fc8011001a03c43e8805481e306bc06dc0cd001a03c406d826702e6038e34185370a7e2a6206dc011001a03c43e880cd0d8a001c06d800f077a20fc42487a505fe05cc08082d901c633ac5ee82ed01ea46d2071c6c5000e0ef442482ff01c603fc274810da6b21a1c57140e381c62e2a07fcbc926b22c8206dc011001a03c43e886c5000e03fc06d41018d8a001c1de884905fe1bdc4c1935915c5036e008800d01e21f44362800717421db406d40f1801a033407380970e7203c2073c011001a1fa406680e7012e1b1400380ff877a212417f8e1305b2038c42a40e7802200343f480cd0d8a001c5d08d4b11a2025c3b640cd8022003436280070d76003c1de883f10921e9417f810d0fa2033454f8be501ce33c417691b507ee03d6113830e81cf14d473340cd8022003408680e70d8a003c00383bd10920bfc41f87a5101e03fc080852d022a03d4088853f019903d60858509094e0d141d281df01e904060068011021a1f443628007077a20fc16c81010f3104564fc853517a904360d780e78d8a003c00383bd10920bfc008800d01ce04345f29359168904363e881150b46043208ac0070c9a22945c5410d8fa21b1400383bd10920bfc41f87a50f3223444c181d512a503fe3268bf481cf1b140078007077a212417f8011001a039c678811517c9039e008800d001e164c3628007077a212417f80e701fe1bf437d810d022214dc675811585da1e52088c6c5000e0ef442482ff12a22c82086c00717ba1ca45e440ff801a004400785930d8a043437c80fe821b001c1de883f0f322344080c6f71306075457140e78206039c07bc54d0ba621e407b871c81ff1b1400383bd107e0ec45fa40f191fe14f429b8de881cf30142c9858f00ab001c02a40db9a962342066c00d15550046008800d001e1e140038f89085102b63f3820880d713ac02940559c260b62023c4df007723ac02a401d901e1f9c1c186a107d9004600686c5000e) (q (ReplayFast.packedGroup 6 0x6c777800f07420e8c13580810512041424c4013812e006c161801301320a3c311808305860a2435a81051fca0b6c09b80448133006c00980830586035c147408380f201d4040884d0105004e161828f0036247c04b801301ae0262009c01300ea01ec0408423109e12ca04cc6230ee20b0c007828901e20a1414181050e66041c3af82b501320e74211887d0cde2d6446783c50141035e04b800f07420b0c4e38288812f0b0c007828f05121adc355810c8107020432d883880370eb400787ff0222006c48f862305860a24078861d0d6a035c02d85a9010602ac293809682230b0c147800f05860a24088891f020e04541d085a10e7e2ccc0404115801e0b0c36982890d6e0432088c01b0586189406b80f18512058414181ec81072b840418afb160e2bfc27480f081af035c16d410d826e040609084d28037003c3ff83ad0586003c080801b08920a3c090813708760a22080c101058609ac04089850636040200dc101123e1c6c2a7851b0e5a0b6c1bb868900350416055852682030eb438d82c301ff4a6c19240fb851a1ad47df40f78b8e08aa073c3352411011607383c9008903c65838b0315f22c142ab82f681cf01141e083cb20b5038e015837c81b713d41cc40d781ae114c22d8b1281af2cf422a8b0e813b127c38785aa8133032c583400f8cee003a047c3ad0611011602283c3078a41ba007c91f001d019e04c80668097012c80e4067a2f20eec820404b8776447a022d19d079a415a016c02d19fe405c0fe90f4805b446410190e8801f0b0c078800f008a06d41618289050600b408383ad103e1d7c35a8f370d56067403384d506760e7c3b58984805b0b0c14586ab033a06a40dc85190095003e16180f10bc20b0c022803b075a0a2414786b70d621aac0778107001e06e418f8519036a073c4328f9d10e202741148ac31572273455d8ab70d8614ec3eb400f858601141d6881f051e041c14482830ebe0a1401d85e104d61a2434281ed005a06e40d4831b02c6003c18f826f011e149c1cf8b270c41023e15d8337011d012e91c80e6801f048404181b9063604dc18f8247055624b46198b65140a30ac61389bb05d2003a023c90f051d011616180f100960b0c06b803b0372038c02283ad0f661d7435a828301de041c040804700ce03dc2fb85270b51011e0258825075a1d7407785e10c4a036c5dd8e1301f62aa472d8e3908d6011a07dcef70e05039e2ba814681af0b0c016804b058a06e406b86250bee0bea06bc7b305061aac35886b705862ccc32c80d70646039a07bc6ab11120cec0f2816116ae277c5908ad5165a001c3628ed281eb20fc3f3884107e203ce443822281af0acc027841d01ae24142dd404b8096015616180f08097015436c800705860a3c0258067837204dc17c404b81e6015436c81b9063e3e2c161828f01de16e400386f301b62b8404f804b0abe25845938bbb068a1b2c38186db12f6221a025c1b900aa1b647c580db15c2188c18f82c3051e04dc0da810705120a0c35a86ab0d621adc2dc80070de607b403387bd0ae22eec2ef86cb02f21c0c7b6804b0e92155a079c2c30636015436c828f036a3e2c2dc92f701b6027c4b080810ed5036e161828f020e0a2414185b901b503c6099828e81cf389c11b40db83c600641b080810ebd033635f82a4817f367c2068da4809740bc838863120cd006e00d804a8157014414740a1a0d640cc3189074812f34dc04b409987960edc81e4097a08a0eec8be407d8d6a0d0a035c1d5046101560dc805480cf035c1618b330cb239441594055807636fc746845b1d61010e161804280a71af43a84047923e38e429f89710e5d01160228d911b0e136c6d04045808a219c26e8e4c808b1f047114043a3d622243558137051500ee162802d858604dc1474021897a101c32f8436802329f429a8e1c801f1b0c2718702801b003c0068c84801f0034008800f00fa17ea007c00d0042004401686f3000e01f401d800f00ce039c7838046801f003c01d802d0cae01f400680210de6001c45783671e3a479402280e70085011602e809901f20b3201dc03b001a0084029807d00221bcc00380db008d00ee006802100a601f401d802d0de6001c35d804501ce23447b78f1d18422de43c5865d10410116006802100a601f401d802d0de6001c1b58f1d0089011e7cb8c5509d630d2010c00f002200340d785fb001e00b401d81af0022003400386bb008e008407388cd107e1bcc35d83bd1e3a18d45bc8c45142a3b8c1f783450919011e006800f005a06bc3288011000e0e047908f1d00ce1bcc1de8045107e19043f38c37187601ac611403b80fa004400685fb00fa004401686f3001a001c01d80e7008e3c1c0ff4047800e0034007802d002201f401d85f3008e025c02a8643137627945b58279068a3b8c05f85bd16e64c8c0bc83850576050c3e6405581ce1bcc0508055184d028607387b8812f311c5b48a09180630943618643012b1394377404781ce1bcc464809510d2306c5058c39184e13ac122403b8de6025c01d805d0d9603e408380db077a0b34468883f068a18f43f38a1318a205dc62f403b8cb21bcc02980a10076011c5058c3905ce091446884eb0092216c7be40478d86011a01dcf0d0075028662380ff0141025e0338f2100920e043798095077a20fc3f380450c82) (ReplayFast.packedGroup 6 0x1140e787190b021c3c32e8695030a178430d861103720ae474f89751d52160c6448b5f04363402022c28905021c642c0870f008a1a542e586ab01c2009c0e7805b90c62d7a022c0270e32249c406868501ba06e41f283e704e20cd4055805b06fd004e38c8927101a004c01383af06ee071c0224027826604fc1474013875e073c38c85810e1e3c8401381110026385a013c0d9004e04fc59341118c2a076415e8555075e003c140830312ea028605083cb022107661d785ab0576162c0ed41cf901a006a022c3af039e0ddc02241cf875e0ddc31085c90575072e9868874838f011415d811b03b61f4c367847f025213420dfc52b0952158a0c6c00f060503c6085818d01e106de38a8e4e836b0b1c37241a3858e17fa087c6cd021d0676366818f8c1e06720c6c6b72451062606c862682fb0e5419d416f8c7e1af4459822f068a0b2c150409f88d6027a09cc139001d04760ea8ad8823717243cf4113a44a12c43304035a54a4a0425b843d031200d2088c3b72095038e00a80e281ff03fc4df410f8c161ba2083c6591d9100060008762820306f47b585a4800311e4143800081c31c4c30d86e881bf1af429e80de817b14841bd84a2815b381c1a88e40813f1af43bc4099801a19dc00e40218c9a026200ec00d000e006c007801d0d361b1436585590bf631540dc811d075620fc3f3809f07b5007648f81b9077a20fc010863f0de602b438087e70d7a0074161875d08d203bc05e83f719ce11b466940bd94fa22c4549406f8f66271c3ae4021923e0ef442282ad107e06e4010800f16b22aac64285eb00de3ab445b8cfc80df0774370865d0c2201bc751409f81de1d72010c1b900421a6434b86c516f231d450a816f15b6193429d80988043247c010809e815b23447628a7d10d638a204fc1b918e60ef441f86d90d7a384c46887cf179a07ec5bc8b91015a2f6204bc2c30a5d023630886e0803718cc00d800c80df17a43f84041830e01ba00dc0070cee247c00d401d953a0fdc677401b8036027c0dc8ed9075a01243ae80ef011a00746228def1c0a29b466186c509d22284377401d8c9602f40208351012e04745a0801d107e20c204fc1b91db20eb40248c7b15463a7473f8e310d8a228427486ef19e5006e00d817d013e1d72046c08d0d8a315200dc3ad003502f6020856b0d8a31d200dc0810db21d74081801a814b3dac6da844e813b093c1084095a1ee446c0fb9156810b003c00640498092021400782c306b902361f18cd31b9e29f45928e3f0dee0b8c41940858c660032024c04901071a8c68882c30019012631980490db2006c32b800d001e0d9c1618b268093020400640218042043c517401b8036003400787b30eba140435b86ab050603e41c9810080430b8417189fe803700842aa86b7155e381c5fd808500923a7c0c7801b1c820d44046875d037203bc041408d860625d484080a52205006e74f86bd1c0e2fec3278aaf12e2006c48f810b12ea35b428f88991d1901260108e0717f6193c05e8e610036155414186b50092390435f808d12e21d740dc80ef02263a32046caaf1c0e2fec042864f16be02f46448971060625d46b6871f1d62194479085ab03ca3aa405281e1210d01262aa86b50d6e046c04e808d01c1008604a875d020e003c0108555009207d42f24049812a1d74077804900420f8c0db86f7036a30140ff40958042012460286cb012a0f8c08885fd034633cc3778aa282232c945a589e3162e1acc598409587c60c0c2db86cb0222063446840498042155435b891f021616dc28f804905b61b2c6028ed9012a181c1de88d1107e1a7c37b880f19e63ea4661409593c62cc404a8ae680931adc02440218aaa06fc006800f01ea06b40dc8020838324cc87b41bf923e00320dbcae719e6334c60986d519bd06d6443816f0812155c36a8462831f3a7c7b18bfa831b1bdc7a88ae719e607545c84111849202e4069811110d20d4437b8cc282d705ac1e741858ca2185c2ce417789ee1d520b9c2e7113105ae4838d69120e05aa07cc0f9020e00ba0b8c2df0a0d05be40182e1110905ae12c8ba482c70b7c17389d0827318347e040f58c6e183412e409983aa0262079cfc303c9037e1a880de809317443d44021801e0ebc3ae80ef1c2631cc024802111ca245409c864905c2058a010c0070d76384c63986db107e211442087e710460ab40b5870301ea03cc1dc85d5104a209c208802082d72f5c41384508043161c010416391a221fc78d4161870a1f820a3c14f0bb5018e0318a4505c6327a0a2c535054902f67038541155d018e17382df145900de01b80628023004429f80bc8273250426f84e919ad044620980d3017209e44ba41058222041208dc37506c504661b98426822b25bc1e083b7231d044617082e5193d04165c782df174901f635b807c81af035c0828e9a821b33bc6ab82ed18e90416322864b1c0503fe465820b121103c628784a10e1a1baa06bc6470c8a37d2050d04f0776464a04cc6bd06ad020e7308e8d1c82136c04140979c7e13a474540839d5e381c720845d1d3d015632885aa801f0154007401389860c4a007c67703720b0c048800f0ffe0eb4009401b8bce1594516401380261c6c16180ff05860a3c009826b1dde020c04b87710102006c1618289020a108a041c2c3051e004c161826b012e)))) (q (q (ReplayFast.packedGroup 6 0x12c88f8019224600cc01b83b7004a1f7c9868051224200d48428875016d00d620d804c804b012c88f80610032448c1db8431000a15bc099901d019e00d4012845f210a448420588750e8209a400d84ef095607ac89240618032448c1db8431066e448402887df016e0096002856f019e00d4012845e80a3006489183b725ae022c7b9404b80a2012c80e405180a24214059805f8032448c1e588750e8a0a5439e92ef018e00142b7845f085e448403d80af00e64452028c0192246012c80e80cf079602ec01a404b80a200dc1ea8068806b00cc01b804d0032448c002856f019e0f2c01a40198096017c030911d09360062030c05f009604ec80e803f086610bc89284c12241012e002813b203a15bc88f805f009610c4067803f223a126c030840b00c9018601f911d019e00cc002856f006e19842d09085066e21d48908745081e0b5202fc513000900fe01980050ade01e4497829d091d00ce019817b210900d6205841b01aa117a019c133007e44740288167000a05d40d381b3218a04c40728183203a031c036856f006a449c01992a500be045c218842f0952447c89083d302f100ce80e8033018e1d1c39d8669011221d4890840b075e0f2c025833722461e040bc405f83064a9402f831703e6055c17a82910602446a01ac033018e0f3401a88750816103c3a29121052a253c462842d225219e4232403f807e448c09d81670916407201fc131007e12a425784ad223e44942248086807f059c030874d007d0186900852b016100d643a80c70b35001601a9125006e04848568005085e11148904005806a449409b9123000a12a4257911f001711248f64005800a447c0058183013900962079084800b00d48928195016a4474012803707a6112489380050185002e09b9123004a0ebc903800b0e7604cc030901c80174a0495283890016045a032c0bb08bd00d609b9123016a44740128121215a02fc05b84ad075e00d4032911f07a6449a05fd2a5112a0272032c0cf086615cc39d87db0fe60194232860309dd00d6067818b240e00d425a40bb8fbe4c349fc90e2816b027405a9125026e448c09090ad112a48043a0892f016f04cc80e40b582660484856901d125e1cec9529321037e4312012c137004901e601b840b009a10548424025821600947049122804b01e42b18079004a447401b84a90fa61c5c05a901d125e1cec94092a50592447c26590ad032a14ac0dd80b182ea431203cc6d9006e449403c80b1121e4072058d125224615cc89184a9004a44741e384ef02421fcc85692a5016101e68918025223a01e480e83c7017d01e6012911d024642b425683c11b29009609b80792246009488f83b71b2a022e257813080f312a4012911f00f240741ff9201006e02dc045407980a200dc03440258216006600c805101890066028833506f212cc0128079004602ec002899722160694893860b001e00642f1800d01fd031619a81cc816f05d40078792816b00dc48740b18a56027699090c481174314090852b215901ce21a843322521d648924037806e02dc05a866301ba421488a8073043e089488581d1038901ce039874b016a02dc331908501b2407401980c50bae2444045911d025e4482039c0b5016e198c84280d90256407201bc12d00e602c405b80370e56445406c901d013a03240cd40d5885e4482039c40b006e103c89084151f1e447201bc0b7016a3d94892843301aa15cc89180d90cc6037480e9085222a00dc88f807301c20f5c07b811b0362142c2e640f787ae131425f833e81c302740629127024a19fc230407381aa00dc88f80b5016e198c0599084806f02d405b91250cc642140709121027e02d405b8663210a037488a80c9016a02dc331908501b2407406e80730e964c3401b40e181ba445405a80b70cc6421406c901d08660274197840f019224443a5874725ae0c347b9855307e9035689280d5210a036406e80e101ee4482070c0d9203a00cc06e8433013a038409fc0b7081610544a7911c82630484856412f8816253a095c09d039500de80e8863006e438a092c7b110dd03de80e80330866027420780e190c61dea064c22d21c5027604e91230796049204ec09d224e0f3409240b38816103c2009120813b02cc05b80c90b92036404e40c9816602dc7b280e1025644742cf83d101ee131c85680d90192037488a40c9819204b606a9084819344a433e8253224a062c21a88652216218c064412b878a049606c901c81c302cc2bf911d078a050480e40b381b2012a057c59921c5027680e804b078a167c88e4093858e455a03fc713102501c64718382807b1b34373400987961dea001c6ad1f7e01fc9b880b3033201c435886ad0d4a1abc2058659043e03841b3836102da0494096812f001208f4095819f007a50240018165030e0272004d371025e01e4205821f0716024c119800902aa04c421780d103ee0904057816503b615740a8815b065e085c0c38332815f197433e883b0d222cd40a98ae480ff1ab443080b30cb208ec0cb80af071601fa088cf8d1f9503862d587070d7101168b59165095645a2009c7190b02004c02280e1030248dc0078d130a8e296c5848c351b3e36cc0a38cb081c3011400981cf1b7d0116013804501c21a143dd83e507ce112c38c85810a8e203440c80dd0e1e06ac37a823a81c3) (q (ReplayFast.packedGroup 6 0x1c730404f800e3a32024c007191100f60038e408053001c5bb401d800e2aba00dc0071c7900560038eae801b2fec003c0490c66001c0dc800c800f021c003804f1cfe38c427483ab108e0b4c00087671cae18cc04180150372007402d40158106005400e8085008600a400d8c3e8053247c01440158106007473f8083010a1404032803d058600540d4801d1c620074274800102be435c551814f19e5019600e830b00b500de14880371d51018604d854d1ada040c351817f191205240b88d0080bb2abc0008d6d1a02053c0b886331911016e0148c7a80ab11540134051869e009a021c10b117900f600e8d5c80530a440064027807a009c0148715058e145437586cd1b6500a6319800f1a26014401386cd031e010c0148daf0d7a2c2461a8dbd04be19147e68cb0805301440148443004d014e72282ff00cd010e0218eb280a336cc01ec5af0c662c2461a81e10c6602740134029961200a401387070e1e1dbc6de800f007a097c689403d805219640078633092e36bc35e865b0c7600f46be8cb11f9614cc000403d801e344a014c029001e344c5d78db9161200f46d78cb1004e13240ce8db2808700bc0134029801e00a201ec00f0e1e1c1c0138f03005309cc0148633001e009c24b806c804f01446df86330195000e0018026805b2d7c0ea8e9e804f25e407d85a70b1603e200fc01f0c2a010a00fc6150e26009c328801f00e6074a013c6150ca21c4c34a401f8e26000c0138fbf0007007c32c8003047607442aa401f90a2000e31986170c0a007c0018659005a1a2c4948052805b18240e48615007a003400f80130c2e00b402d813d00b900b600688bf1c1200b45af401f83ae24ac00f868b03223dd200fc0130c2a185c00f81d71256014c02a826d0cc21c842a78c0c80ab014c30a8617003e20644b0405380aa162c083884f01f21a7201ec00f0c2e1b8201ac7af039900964a181a0802b0054012402b821e1c2c22140218e263662000c0211cee029c59b8c6b004239dc0008d9f058e1f540494021809239a436c807080030084734800100e1008600080491ced000600086cd031e00ac28a802080570004366802b058e06da015c0010302008673a845b1cc900060158001075e187c010803518d5008673482bf1a9a00840d18e1c800300ac7348e6f166e0004389803518d610943ba86811d66391c70e86c7070a01844394035966e39bc0f08291013900ae7378b37075e00ac73a87130ca2185403b80a9039231ac723810102c100ae59b8e6f08b6399428a8425058a31ac6a6802b1ce500060008e7709d613b42728e1d1cca26a4723400189b20b146a680011cd2008470e802f858e2c42000c0011c3a139c26e8e65036a391a000cb3709b20b146a6800118d6019472384e11cca1c5400981af007a39d45498e6f04be0b9c2cb8ce6800313644c884250da20b0401a8e650dd6139c27087050e1a38740008e4680432cdc038806900422a4c17380110d7a00bc73b80a718d6384c739819d0b0a18fc73782510bd2037c40d80531bc6170c6cf865d1059027616380328023120c0088099835e3aca010c02100e3013c73b40219c2639d459b85f90c8a120c7398021152600441738ea500a620bc6cf8ef50cbe0b1c3ea8e6e804339d459b85f91ce6161412f80990c8a0c2c010870119ce01ac5ec8071102e0bfc9a180a70295008673a8b370bf239cc2c28099013a05bc0108bd8813b0b7c67340999cea2cdc12f8ec30c8a1af40538c6b1f9a339a049c0371cdd024673c8b3903c231b201fc2e3007d01e604e802280eb1c5428a807880cb1b3c03240678d7a214a027c633013100be319801c8047042c27b84f1244a00c423c8755005e008c498804e80474894278893102521d5401884790f5a008c4568127029a024c05e833500ce0b6a027c4cf01ce1342017c19509e2483491281ba8047042c912826300ea00c43d6847909e213dc0bb80910046135c027920d005e0cd446a82db0c420c4a04ec031001d024e27b847910161f1a048c11302ed00c623c87a9100e0d6c23c87fd0e1e12740188734811704247304089890203b2011c0231ef1018603087ea810f042c48f88e7001900a65848dbd04b23cf2011c02900460d7c071402b8c7a17b4015407f8a62033203dc50322d101e6163878880e7182c42e40038e0a000a036c303012500de079803680d30b1c6884065858e03c2030c34f054d006e205801a80bf18640ae403d8c1600f2009c0130f1a185438c80278d4e05a2009c1b903561c64034805f0a8a15f42bb80130ca21a3430b802700923c841828dbf00ca01b40948135051a10ec03081b080bf194402f814102860244051405f8e3219440348f21009206e40d58581060a272c3d386171b7e01b4224805e80db04540c480a080d301240dc863312e9019681c9169079636fa030c1e9089e02940de85aa80bf070c2cf83410b5501460248dbe809b242c81c404b83f218b201fc6bd04c2124416887d8806f078400240358da23caa019c0f3000900ae32f825f05450096161802b004600a43af40198c1e01fa002c28f0262009488e8033000a00dc7b28019224a15ec03c8133203a017c01f9084803300d48628019224622549008741016e0094497911c807f3bcc8e3804c806b009488e8035224a04cc80e8433007d00d601980e8804b) (ReplayFast.packedGroup 6 0x6340068007004e40e2000c00d0b5e0004003818d2072002c00480159ed6031c8b1400b8002063400385af03920034005916f003a070400a401d8ee6000a005c0030b5e002422587730cdd00260068007003640e2000c0030b5e0724002800d002200043ff81ef001248ac0ca85291e920e5c2b44009800600043ff8303000616bc000800b09fe24d402f802303920014006801122de45a47a4916b072e0f642cf84412072458c01c85731c5202441a881c10011002e001882b0e0a07bc27f87ff0d9e12a40e48005001a3ddc33780c112860e5c223916922ce45ac8ab88d30ae603441208089008249248694001800616bc006802b00520b1472f80010cde250c226844b00890006014802b0022007400580030b5e00ac014801d067a0b14006801f01d60564869916722d6148c000401f805600a4006801f22d242dc256916a803b000c16285af0392001400680111e920564012801c8057000c2d7802d0a2e000c0068011058a397c3378e5312861134015402d800600b428b80030b5e0724002800d00220b14012800b1e9100b600880291ca6003400f802ba2d615cc8b440298a2e000a00fc003058a064c183401d800a016460784ad11e9006e0139164802f001c0639038802700ec001400d800600ec3198003001a00ac00180170026003400f8bd304ea006c39182731eee00d4599809d066a012a00dcbd3002e03cc4314017800600bc069800d003e2f4c008810d000e0d7447086190036145c13980b901e6136c00280172309006e001810f0e16216a009c00d00262ccc1ae8289109e046400d40138006003400f8bd304e6081c00990348037000c006801f00350036001802f0019006e008810d010a030c702400d849200340698051003602e4008810d012e3acc4b187e7100a000404b87668037000c00682490022043401180d3011e014400d850322ea02ac259802722f1006e001800d0046034c008810d011e001c2819040801b000c1248bd300220034309861b04ea006c05c80231d6600cc0f08c131842321c37b82df00a5006e0018011021a00bc06984db0a2e0034309861b17a643ec04e81f708ea456a006c003126a02e4008810d001a00bc28b80d309b64612006c003001a1f5413a401585362d4a009c2591219004603a8002800f001c06c8046801b09242f48bd2800f0b1c001c0070006173c0a182b0800f017448f800380e6001c00685ed0176000c2fc80bd0022004c00d400d800e000c007800d002a22bc03381b908b2013a00ac013009201cc0218002801b004405e8073000e003412c806500d6005200dc00f010203d43d9401180e6000c1d680070006006c09c80bd0bf2004401e8067015a14f401e800300f20b0c33b80a300ca00fc00e401b80e2000a008c031002201e4032801d007a028c171802900360002014c00300ca004400e82e30146021c03c83e90372013c12187f70002028401e800300ca003c03c807f03e203bc02d82c3006a0e4c145835900f9004633b8002800f01a400880730006003c01b83ad01020a240d680bd04f6028c016808b000e0154037400780f202ec00385e900ee026c01480b5013d0156308817c805b000c0078501006e0eb4040875d0f6601bc1c9812100ad004e1d6800280230b0c001c00300d200f4008801d002601b200dc14f0195004e1738079014615b43da8633014e4d0c03940118d460194036801101320c0c053800300f2019c009810300f200b435f889d003603f402a402d85be1bdc24940118606029c001807900220184009c0af04e60442008c0110079000e032802d0d4600b400080130006227403c801d0f060512016c0010026000c44e8079014e00b404380630092023400e402d8026000c44e81af00da3acc03c80a701460b7c24940038caa000a009c06d0162020c009889d001a01cc0168257007a028c03c8011014a1e42041c00d014601b40588eb300f200f403986bf04a21ed49ac407980f2020c03340038142000a041c641002901e603c8083006e018402e4083810602f4326800c810718ec00a864300f20284001800c80f301a431e801480e30124021c2c3000d00c635f803c804700c401787ad001e029c051802f008602f4018800f0d7a489408f89a9010e018c0118079016e020c132808505fe01c46d180928047010c01780b3004602a2021c10b005e028406d40318ea611e427980310fea210a018c02f0062032401780bd0176160c0218031015211e448f80cd068a1ea2066c3fb102e0bfc039800d26b201b2065c53107690326016800c811b053c0464023806e008a013c3bb004d031e1e28026818b0f3401340c388b6009a05fc3cb004d025e2708026811f139c013408d8dee2002043c01d0a6a0002042c453004d020e043808502e6020a01bc00f006e03040478096806f0234135871b0caa19c43484007800e00da05ec0071d3d0186003806080bb001c02e402d800e00b2045c007011502ee0038ea8816f001c58a40b5800e0472056c0070159018e00380628167001c06b40b1800e0412057c00702d502a600388c6814f001c4ba40a5800e2302051c00712e1028600389ca8137001c6304093800e3552043c0071a4902160038dec8107001c5354077800e314a039c00716bd01c60038be080db001c6b64069800e3ac2033c0071c0d01960038d0080b7))) (q (ReplayFast.packedGroup 2 0x1e00187d5000b3f24001800b001200640c6800d000e40e40078005002e458c00a804d0cca0bbc00d4017831a003400b4015800600645ae800d000e40e400780bf018a009c8b4916d22ca046c1e886651121002e001818d001a001c00590388013000c006818d000e40e40049165002a002e05f807a8013) (q (ReplayFast.packedGroup 1 0x16e494d8003000a000400680111f3e3e8400381c9001200bc00985171a223acc36b800b012a0c840e0400b96ba2bc40b184b91685002600180210009) (ReplayFast.packedGroup 0 0x3058e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36427 : (runProg 6 (evenMask 217) (s36427,get4 s36427 0) p36427).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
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
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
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
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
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
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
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
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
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
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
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
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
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
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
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
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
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
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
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
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [27] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h3 h28 h40 h63 h64 h76 h80 h82 h84 h87 h90 h93 h94 h104 h109 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s36427 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3754,Z6761,(R u1 Z4 1)⟩,⟨Z980,(R Z4952 u93 93),Z980,Z980⟩,⟨(R Z1919 u109 109),(R Z5420 u93 93),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2683,(R (R (R Z5749 u63 63) u117 117) u127 127),Z2683,Z2683⟩⟩,⟨⟨Z261,(R Z4108 u117 117),(R Z6950 u82 82),Z261⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5022,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u121 Z2125 121),(R (R Z5502 u63 63) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2900 u64 64),Z5844,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4392 u93 93) u109 109),(R (R Z7530 u28 28) u82 82),(R u90 Z476 90)⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z5132 u84 84),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u76 Z2277 76),(R (R (R Z5586 u63 63) u93 93) u127 127),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u62 Z3193 62),Z6104,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z705,(R (R Z4620 u63 63) u127 127),(R Z7757 u28 28),Z705⟩,⟨Z1764,(R Z5226 u93 93),Z1764,Z1764⟩,⟨(R Z2501 u104 104),(R Z5664 u109 109),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3501,Z6472,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3801,Z6811,(R u65 Z27 65)⟩,⟨Z1077,(R (R Z4971 u93 93) u109 109),Z1077,Z1077⟩,⟨(R Z1971 u104 104),(R (R Z5442 u63 63) u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2716 u84 84),Z5769,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨Z296,(R (R Z4160 u84 84) u109 109),Z7145,Z296⟩,⟨(R Z1364 u28 28),Z5044,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2185 u122 122),(R (R (R Z5520 u63 63) u93 93) u127 127),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 Z2945 57),(R Z5863 u117 117),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z4464,(R Z7591 u28 28),(R u80 (R u76 Z573 76) 80)⟩,⟨(R u80 Z1651 80),(R (R Z5153 u84 84) u117 117),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2308,(R Z5604 u117 117),Z2308,Z2308⟩,⟨Z3319,Z6204,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4672 u63 63) u127 127),Z7819,(R u71 Z751 71)⟩,⟨Z1805,(R Z5243 u117 117),Z1805,Z1805⟩,⟨Z2589,(R Z5689 u117 117),Z2589,Z2589⟩,⟨Z3579,(R Z6535 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3860,(R Z6844 u28 28),(R u1 Z43 1)⟩,⟨(R u7 Z1135 7),(R Z4987 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1997 7),Z5459,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2780 62),(R (R Z5788 u63 63) u127 127),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z331 71),Z4206,Z7274,(R u71 Z331 71)⟩,⟨(R u76 Z1430 76),(R Z5070 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2220,(R Z5539 u93 93),Z2220,Z2220⟩,⟨(R u57 Z3020 57),Z5930,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z4508,(R Z7633 u28 28),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u65 Z1701 65),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2368 62),Z5620,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3355,Z6280,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u40 Z1829 40),(R (R Z5267 u63 63) u127 127),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2634,Z5708,Z2634,Z2634⟩,⟨Z3642,Z6628,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z3915,Z6866,(R (R Z163 u3 3) u12 12)⟩,⟨Z1203,(R Z5004 u109 109),Z1203,Z1203⟩,⟨(R u40 Z2053 40),Z5479,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R Z2849 u63 63),(R (R Z5816 u63 63) u127 127),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4340 u109 109),(R Z7489 u82 82),(R u1 Z389 1)⟩,⟨(R u62 Z1509 62),(R (R (R Z5107 u84 84) u93 93) u109 109),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2247,(R (R Z5560 u93 93) u109 109),Z2247,Z2247⟩,⟨(R (R Z3097 u28 28) u64 64),Z6024,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z4564,Z7728,(R (R Z649 u93 93) u109 109)⟩,⟨Z1744,(R Z5208 u93 93),Z1744,Z1744⟩,⟨Z2432,Z5644,Z2432,Z2432⟩,⟨Z3422,Z6404,Z3422,Z3422⟩⟩,⟨⟨Z926,(R Z4918 u84 84),Z926,Z926⟩,⟨(R Z1866 u104 104),Z5296,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2666,(R Z5729 u109 109),Z2666,Z2666⟩,⟨Z3696,(R Z6721 u28 28),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3762,Z6772,(R u1 Z15 1)⟩,⟨Z1023,Z4956,Z1023,Z1023⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5424 u93 93),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2693,Z5754,Z2693,Z2693⟩⟩,⟨⟨Z269,(R (R Z4120 u63 63) u127 127),Z6964,Z269⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R Z5028 u63 63) u127 127),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨Z2151,(R (R Z5508 u63 63) u127 127),Z2151,Z2151⟩,⟨Z2917,Z5850,Z2917,Z2917⟩⟩,⟨⟨(R u76 Z481 76),(R Z4416 u93 93),(R Z7563 u82 82),(R u76 Z481 76)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z5137 u63 63) u84 84) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R u76 Z2281 76),(R Z5590 u109 109),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 Z3198 126),Z6136,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4636 u109 109) u117 117),(R Z7766 u28 28),(R u7 Z722 7)⟩,⟨(R Z1787 u3 3),(R Z5230 u93 93),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u121 Z2535 121),Z5670,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3519,Z6492,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,(R Z6819 u28 28),(R u65 Z31 65)⟩,⟨Z1082,(R (R Z4975 u93 93) u117 117),Z1082,Z1082⟩,⟨Z1975,(R Z5446 u109 109),Z1975,Z1975⟩,⟨Z2723,(R (R Z5773 u63 63) u127 127),Z2723,Z2723⟩⟩,⟨⟨(R u7 Z314 7),(R Z4172 u84 84),Z7179,(R u7 Z314 7)⟩,⟨Z1384,(R Z5052 u117 117),Z1384,Z1384⟩,⟨Z2189,(R Z5525 u93 93),Z2189,Z2189⟩,⟨(R u121 Z2956 121),(R (R Z5868 u63 63) u127 127),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),Z4474,(R Z7596 u28 28),(R u80 (R u76 Z578 76) 80)⟩,⟨(R u1 Z1663 1),(R Z5158 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2318,Z5608,Z2318,Z2318⟩,⟨Z3324,Z6228,Z3324,Z3324⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),Z4684,Z7830,(R u80 (R u76 Z790 76) 80)⟩,⟨Z1815,Z5247,Z1815,Z1815⟩,⟨(R (R Z2610 u82 82) u122 122),(R Z5694 u117 117),(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩,⟨Z3595,(R Z6560 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3864,Z6848,(R u65 Z63 65)⟩,⟨(R u7 Z1143 7),Z4991,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2021 71),(R Z5465 u109 109),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z2787 62),Z5796,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4244,Z7325,(R u7 Z337 7)⟩,⟨(R u76 Z1439 76),(R Z5091 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2226,(R Z5544 u93 93),Z2226,Z2226⟩,⟨(R u57 Z3033 57),Z5964,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z599,Z4526,(R Z7645 u28 28),Z599⟩,⟨Z1720,(R Z5181 u84 84),Z1720,Z1720⟩,⟨(R u126 Z2391 126),(R Z5626 u109 109),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3373,(R Z6352 u82 82),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4730 u63 63) u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u40 Z1835 40),(R Z5273 u117 117),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2645,Z5712,Z2645,Z2645⟩,⟨Z3649,Z6648,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4056,Z6871,(R Z190 u84 84)⟩,⟨Z1208,Z5009,Z1208,Z1208⟩,⟨Z2083,(R Z5483 u109 109),Z2083,Z2083⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z5827 u63 63) u109 109) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4356 u117 117),(R Z7497 u82 82),(R u65 Z418 65)⟩,⟨(R u62 Z1520 62),(R Z5116 u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2254,(R Z5566 u93 93),Z2254,Z2254⟩,⟨(R Z3119 u122 122),(R Z6048 u82 82),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z657,Z4580,(R Z7737 u28 28),Z657⟩,⟨Z1752,Z5212,Z1752,Z1752⟩,⟨(R (R Z2451 u109 109) u127 127),Z5650,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3428,Z6420,Z3428,Z3428⟩⟩,⟨⟨(R Z942 u3 3),Z4924,(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z1871,Z5301,Z1871,Z1871⟩,⟨Z2670,(R Z5734 u117 117),Z2670,Z2670⟩,⟨Z3710,Z6727,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3778,(R (R Z6796 u28 28) u82 82),(R u65 Z19 65)⟩,⟨Z1044,Z4960,Z1044,Z1044⟩,⟨Z1931,(R Z5428 u93 93),Z1931,Z1931⟩,⟨Z2698,Z5758,Z2698,Z2698⟩⟩,⟨⟨Z288,(R Z4140 u84 84),Z6978,Z288⟩,⟨Z1341,(R Z5033 u109 109),Z1341,Z1341⟩,⟨Z2161,(R Z5512 u93 93),Z2161,Z2161⟩,⟨(R Z2928 u104 104),Z5855,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u90 Z486 90),Z4428,Z7576,(R u90 Z486 90)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z5144 u84 84) u117 117),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2285,Z5596,Z2285,Z2285⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6168,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R (R Z4648 u63 63) u109 109) u127 127),Z7772,(R u80 (R u71 Z736 71) 80)⟩,⟨Z1792,(R (R (R Z5234 u63 63) u93 93) u127 127),Z1792,Z1792⟩,⟨(R u121 Z2548 121),(R Z5676 u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3531,Z6504,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z35,Z3829,Z6826,Z35⟩,⟨Z1098,Z4979,Z1098,Z1098⟩,⟨(R u40 (R u7 Z1984 7) 40),Z5451,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨Z2735,(R (R Z5778 u63 63) u127 127),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z318 71),(R Z4180 u84 84),Z7227,(R u71 Z318 71)⟩,⟨Z1391,(R Z5058 u84 84),Z1391,Z1391⟩,⟨Z2200,(R (R (R Z5531 u63 63) u93 93) u127 127),Z2200,Z2200⟩,⟨(R u121 Z2960 121),(R (R Z5872 u63 63) u127 127),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z582 76),Z4488,Z7603,(R u76 Z582 76)⟩,⟨(R u1 Z1674 1),(R (R (R Z5164 u63 63) u84 84) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u62 Z2354 62),Z5612,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3333,Z6245,Z3333,Z3333⟩⟩,⟨⟨(R u80 Z798 80),(R Z4696 u117 117),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u40 Z1819 40),Z5258,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2619,Z5700,Z2619,Z2619⟩,⟨Z3613,Z6580,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,Z6853,(R u65 Z70 65)⟩,⟨(R u7 Z1149 7),Z4995,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u40 Z2035 40),Z5470,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u126 Z2809 126),Z5800,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z4320,Z7339,(R u40 (R u7 Z344 7) 40)⟩,⟨Z1458,(R Z5096 u84 84),Z1458,Z1458⟩,⟨Z2238,(R Z5548 u93 93),Z2238,Z2238⟩,⟨(R u121 Z3048 121),Z5984,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z612,Z4544,Z7654,Z612⟩,⟨Z1729,(R Z5185 u84 84),Z1729,Z1729⟩,⟨Z2401,Z5633,Z2401,Z2401⟩,⟨Z3382,(R Z6367 u82 82),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4907 u84 84) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1846,Z5279,Z1846,Z1846⟩,⟨Z2656,(R Z5717 u109 109),Z2656,Z2656⟩,⟨Z3663,Z6672,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4072,Z6880,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5013 u109 109),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u57 Z2095 57),Z5491,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R Z5832 u109 109) u117 117),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z447,(R (R Z4366 u63 63) u127 127),(R Z7508 u82 82),Z447⟩,⟨Z1558,(R Z5122 u84 84),Z1558,Z1558⟩,⟨Z2269,(R (R Z5573 u93 93) u117 117),Z2269,Z2269⟩,⟨Z3124,Z6068,Z3124,Z3124⟩⟩,⟨⟨(R Z676 u16 16),Z4594,(R Z7741 u28 28),(R Z676 u16 16)⟩,⟨Z1756,Z5216,Z1756,Z1756⟩,⟨(R u40 Z2456 40),Z5654,(R u40 Z2456 40),(R u40 Z2456 40)⟩,⟨Z3445,Z6440,Z3445,Z3445⟩⟩,⟨⟨(R Z967 u84 84),Z4928,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1885,(R (R Z5306 u63 63) u127 127),Z1885,Z1885⟩,⟨Z2675,(R Z5739 u117 117),Z2675,Z2675⟩,⟨Z3719,Z6741,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3784,(R Z6803 u82 82),(R u65 Z23 65)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z4967 u93 93),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z1955,Z5433,Z1955,Z1955⟩,⟨Z2706,(R (R Z5764 u109 109) u117 117),Z2706,Z2706⟩⟩,⟨⟨Z292,(R Z4148 u84 84),Z7018,Z292⟩,⟨Z1358,(R Z5038 u117 117),Z1358,Z1358⟩,⟨Z2175,(R Z5516 u93 93),Z2175,Z2175⟩,⟨(R u57 Z2939 57),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z519 u3 3),Z4448,Z7584,(R Z519 u3 3)⟩,⟨(R u80 Z1638 80),(R Z5148 u84 84),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2289,(R Z5600 u109 109),Z2289,Z2289⟩,⟨(R u126 Z3304 126),Z6188,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u71 Z745 71),Z4662,Z7801,(R u71 Z745 71)⟩,⟨Z1797,Z5238,Z1797,Z1797⟩,⟨Z2582,(R (R Z5683 u109 109) u117 117),Z2582,Z2582⟩,⟨Z3550,Z6524,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3839,(R Z6839 u28 28),(R u1 Z39 1)⟩,⟨(R Z1126 u94 94),(R Z4983 u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1992 7),Z5455,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2744,(R Z5784 u117 117),Z2744,Z2744⟩⟩,⟨⟨(R u71 Z324 71),Z4195,(R Z7250 u28 28),(R u71 Z324 71)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5064 u84 84),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2208,(R Z5535 u93 93),Z2208,Z2208⟩,⟨(R (R u121 Z2964 121) u122 122),Z5910,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4500 u117 117),Z7616,(R u76 Z586 76)⟩,⟨(R u65 Z1694 65),(R Z5172 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2362 62),(R (R Z5616 u63 63) u127 127),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3341,Z6260,Z3341,Z3341⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R (R Z4707 u63 63) u127 127),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R u40 Z1824 40),Z5263,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2626,(R (R (R Z5704 u63 63) u117 117) u127 127),Z2626,Z2626⟩,⟨Z3619,Z6600,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3878,Z6860,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1195,Z5000,Z1195,Z1195⟩,⟨(R u40 Z2044 40),Z5474,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u126 Z2816 126),Z5808,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4330,(R Z7359 u28 28),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1469,(R Z5100 u84 84),Z1469,Z1469⟩,⟨Z2242,(R Z5553 u93 93),Z2242,Z2242⟩,⟨Z3071,Z6004,Z3071,Z3071⟩⟩,⟨⟨Z621,Z4554,(R Z7690 u28 28),Z621⟩,⟨Z1739,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),Z1739,Z1739⟩,⟨Z2412,(R Z5639 u117 117),Z2412,Z2412⟩,⟨Z3388,(R Z6380 u82 82),Z3388,Z3388⟩⟩,⟨⟨(R Z885 u26 26),(R Z4912 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1854,(R (R (R Z5291 u63 63) u109 109) u127 127),Z1854,Z1854⟩,⟨Z2662,(R (R Z5724 u63 63) u127 127),Z2662,Z2662⟩,⟨Z3677,Z6708,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4084,Z6919,(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1233 u84 84) u87 87),(R Z5017 u117 117),(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨(R u121 Z2112 121),Z5496,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u40 Z2884 40),Z5838,(R u40 Z2884 40),(R u40 Z2884 40)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z4380 u93 93),(R (R Z7524 u28 28) u82 82),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1574,(R Z5127 u84 84),Z1574,Z1574⟩,⟨Z2273,(R (R (R Z5580 u63 63) u93 93) u127 127),Z2273,Z2273⟩,⟨(R u62 Z3181 62),Z6088,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z683,(R Z4608 u117 117),(R Z7750 u28 28),Z683⟩,⟨Z1760,(R (R Z5221 u63 63) u127 127),Z1760,Z1760⟩,⟨(R u80 Z2487 80),(R Z5659 u117 117),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3458,(R Z6456 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z973,(R Z4933 u117 117),Z973,Z973⟩,⟨Z1895,(R (R Z5311 u63 63) u127 127),Z1895,Z1895⟩,⟨Z2679,(R Z5743 u117 117),Z2679,Z2679⟩,⟨Z3735,Z6755,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,Z6766,(R u1 Z5 1)⟩,⟨Z982,Z4953,Z982,Z982⟩,⟨(R Z1920 u117 117),(R Z5421 u93 93),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2684,Z5750,Z2684,Z2684⟩⟩,⟨⟨Z263,Z4112,(R Z6955 u82 82),Z263⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5023,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2136,(R Z5503 u117 117),Z2136,Z2136⟩,⟨Z2909,(R (R Z5846 u63 63) u127 127),Z2909,Z2909⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R Z4400 u93 93),(R Z7531 u82 82),(R u90 (R u76 Z478 76) 90)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z5133 u84 84),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R u76 Z2278 76),Z5587,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R (R u62 Z3194 62) u64 64),Z6120,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4624 u109 109),(R Z7763 u28 28),(R u7 Z716 7)⟩,⟨Z1765,(R (R Z5227 u93 93) u109 109),Z1765,Z1765⟩,⟨(R u57 Z2509 57),Z5665,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3503,Z6480,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3803,Z6814,(R u65 Z28 65)⟩,⟨Z1078,(R Z4972 u93 93),Z1078,Z1078⟩,⟨(R Z1972 u104 104),Z5443,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2717 u84 84),(R Z5770 u117 117),(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨Z297,(R Z4162 u84 84),Z7154,Z297⟩,⟨Z1372,(R (R Z5046 u63 63) u127 127),Z1372,Z1372⟩,⟨(R Z2186 u122 122),(R Z5521 u93 93),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z2948 57),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4466 u63 63) u127 127),(R Z7593 u28 28),(R u76 Z574 76)⟩,⟨(R u80 Z1652 80),(R Z5154 u84 84),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2310,Z5605,Z2310,Z2310⟩,⟨Z3321,Z6208,Z3321,Z3321⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),Z4674,Z7822,(R u80 (R u76 Z785 76) 80)⟩,⟨Z1808,Z5244,Z1808,Z1808⟩,⟨Z2598,Z5691,Z2598,Z2598⟩,⟨Z3589,(R Z6536 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R Z6845 u28 28),(R u1 Z44 1)⟩,⟨(R u7 Z1137 7),Z4988,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2016 71),Z5461,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z2781 62),(R Z5791 u109 109),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4212,(R Z7316 u82 82),(R (R u71 Z333 71) u87 87)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5071 u84 84),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2222,(R (R (R Z5541 u63 63) u93 93) u127 127),Z2222,Z2222⟩,⟨(R u57 Z3021 57),Z5942,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R (R Z4510 u63 63) u127 127),Z7634,(R u80 (R u76 Z591 76) 80)⟩,⟨Z1706,(R Z5178 u84 84),Z1706,Z1706⟩,⟨(R u126 Z2386 126),Z5622,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3357,Z6284,Z3357,Z3357⟩⟩,⟨⟨(R u1 Z823 1),Z4724,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u40 Z1830 40),Z5268,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2635,(R Z5709 u109 109),Z2635,Z2635⟩,⟨Z3644,Z6632,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3927,Z6867,(R Z164 u3 3)⟩,⟨Z1205,Z5005,Z1205,Z1205⟩,⟨(R u40 Z2054 40),(R (R Z5480 u63 63) u127 127),(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R Z2850 u63 63),(R (R Z5819 u109 109) u117 117),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u1 Z392 1),Z4342,(R (R Z7491 u28 28) u82 82),(R u1 Z392 1)⟩,⟨(R u62 Z1510 62),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2248,(R (R (R Z5562 u93 93) u109 109) u117 117),Z2248,Z2248⟩,⟨Z3105,Z6028,Z3105,Z3105⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4570,(R Z7733 u28 28),(R (R Z650 u93 93) u109 109)⟩,⟨Z1746,Z5209,Z1746,Z1746⟩,⟨(R (R Z2448 u109 109) u127 127),(R (R Z5646 u63 63) u127 127),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3424,Z6408,Z3424,Z3424⟩⟩,⟨⟨Z932,(R (R (R Z4920 u63 63) u84 84) u127 127),Z932,Z932⟩,⟨(R Z1867 u104 104),(R (R Z5297 u63 63) u127 127),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2667,(R (R (R Z5731 u63 63) u109 109) u127 127),Z2667,Z2667⟩,⟨Z3706,Z6722,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3763,Z6773,(R u1 Z16 1)⟩,⟨Z1032,Z4957,Z1032,Z1032⟩,⟨Z1924,(R Z5425 u93 93),Z1924,Z1924⟩,⟨Z2694,Z5755,Z2694,Z2694⟩⟩,⟨⟨Z270,(R Z4124 u84 84),Z6971,Z270⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5029 u109 109),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2157,(R Z5509 u93 93),Z2157,Z2157⟩,⟨Z2922,(R (R Z5851 u63 63) u127 127),Z2922,Z2922⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R (R (R Z4418 u63 63) u93 93) u127 127),(R Z7568 u28 28),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1606,(R Z5138 u84 84),Z1606,Z1606⟩,⟨Z2282,Z5591,Z2282,Z2282⟩,⟨(R u126 Z3201 126),Z6144,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4640 u109 109),(R Z7767 u28 28),(R u7 Z723 7)⟩,⟨(R Z1788 u3 3),(R (R Z5231 u93 93) u117 117),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u121 Z2541 121),(R (R Z5671 u63 63) u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3521,(R Z6496 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3824,Z6822,(R u65 Z32 65)⟩,⟨Z1086,(R Z4976 u93 93),Z1086,Z1086⟩,⟨(R Z1976 u104 104),Z5447,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2726,(R Z5775 u117 117),Z2726,Z2726⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4174 u84 84) u117 117),Z7185,(R u7 Z315 7)⟩,⟨Z1388,(R (R (R Z5053 u63 63) u117 117) u127 127),Z1388,Z1388⟩,⟨Z2194,(R Z5526 u93 93),Z2194,Z2194⟩,⟨(R u121 Z2957 121),(R Z5869 u117 117),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),Z4478,Z7598,(R u80 (R u76 Z579 76) 80)⟩,⟨(R u1 Z1666 1),(R Z5160 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2320,(R Z5609 u109 109),Z2320,Z2320⟩,⟨Z3326,Z6232,Z3326,Z3326⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),Z4688,Z7838,(R u80 (R u76 Z791 76) 80)⟩,⟨Z1816,Z5252,Z1816,Z1816⟩,⟨(R (R Z2611 u82 82) u122 122),Z5695,(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,⟨Z3596,(R Z6568 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,Z6849,(R u65 Z65 65)⟩,⟨(R u7 Z1145 7),Z4992,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2022 71),Z5466,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z2789 62),Z5797,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4248,Z7330,(R u40 (R u7 Z338 7) 40)⟩,⟨Z1449,(R Z5092 u84 84),Z1449,Z1449⟩,⟨Z2233,(R Z5545 u93 93),Z2233,Z2233⟩,⟨(R u57 Z3034 57),Z5968,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z603,Z4528,(R Z7646 u28 28),Z603⟩,⟨Z1723,(R (R (R Z5182 u63 63) u84 84) u127 127),Z1723,Z1723⟩,⟨(R u126 Z2393 126),(R (R Z5628 u109 109) u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3375,(R Z6356 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4732 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u40 Z1836 40),Z5274,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2646,(R Z5713 u117 117),Z2646,Z2646⟩,⟨Z3651,Z6652,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z194,Z4062,Z6872,Z194⟩,⟨Z1223,Z5010,Z1223,Z1223⟩,⟨(R u57 Z2086 57),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2874 u87 87) u117 117),(R (R Z5828 u109 109) u117 117),(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4358,(R Z7501 u82 82),(R u65 Z424 65)⟩,⟨Z1553,(R Z5117 u84 84),Z1553,Z1553⟩,⟨Z2256,(R (R Z5568 u93 93) u117 117),Z2256,Z2256⟩,⟨(R Z3120 u122 122),Z6052,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z660,Z4582,(R Z7738 u28 28),Z660⟩,⟨Z1753,Z5213,Z1753,Z1753⟩,⟨(R Z2452 u127 127),(R (R Z5651 u63 63) u127 127),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3430,Z6424,Z3430,Z3430⟩⟩,⟨⟨(R Z943 u3 3),Z4925,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1874,(R (R Z5302 u63 63) u127 127),Z1874,Z1874⟩,⟨Z2671,Z5735,Z2671,Z2671⟩,⟨Z3712,Z6728,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3780,(R Z6799 u82 82),(R u65 Z20 65)⟩,⟨Z1046,Z4963,Z1046,Z1046⟩,⟨(R u40 Z1936 40),(R (R (R Z5430 u63 63) u93 93) u127 127),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2700,Z5759,Z2700,Z2700⟩⟩,⟨⟨Z289,(R Z4142 u84 84),Z6988,Z289⟩,⟨Z1352,(R (R (R Z5035 u63 63) u109 109) u127 127),Z1352,Z1352⟩,⟨Z2162,(R (R Z5513 u93 93) u109 109),Z2162,Z2162⟩,⟨(R Z2929 u104 104),(R (R Z5856 u63 63) u127 127),(R Z2929 u104 104),(R Z2929 u104 104)⟩⟩,⟨⟨Z493,Z4432,Z7577,Z493⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5145 u84 84),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u76 Z2286 76),(R (R Z5597 u63 63) u127 127),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u126 Z3301 126),Z6172,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4654,Z7778,(R u80 (R u71 Z739 71) 80)⟩,⟨Z1793,Z5235,Z1793,Z1793⟩,⟨Z2560,Z5678,Z2560,Z2560⟩,⟨Z3534,Z6508,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,Z6827,(R u1 Z36 1)⟩,⟨Z1105,Z4980,Z1105,Z1105⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5452,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨Z2740,Z5780,Z2740,Z2740⟩⟩,⟨⟨(R u71 Z319 71),(R Z4184 u84 84),(R Z7228 u28 28),(R u71 Z319 71)⟩,⟨Z1392,(R (R Z5059 u84 84) u93 93),Z1392,Z1392⟩,⟨Z2202,(R Z5532 u93 93),Z2202,Z2202⟩,⟨(R u121 Z2961 121),Z5890,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z4490,Z7604,(R u80 (R u76 Z583 76) 80)⟩,⟨(R u1 Z1675 1),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u62 Z2356 62),(R Z5613 u117 117),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3335,Z6248,Z3335,Z3335⟩⟩,⟨⟨(R u80 Z800 80),Z4698,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1821,Z5259,Z1821,Z1821⟩,⟨Z2620,(R (R Z5701 u63 63) u127 127),Z2620,Z2620⟩,⟨Z3614,Z6588,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3875,Z6856,(R Z87 u82 82)⟩,⟨Z1182,Z4996,Z1182,Z1182⟩,⟨(R u40 Z2041 40),Z5471,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u126 Z2812 126),(R (R Z5801 u63 63) u127 127),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4322,(R Z7353 u28 28),(R u71 Z361 71)⟩,⟨Z1459,(R Z5097 u84 84),Z1459,Z1459⟩,⟨Z2239,(R (R (R Z5550 u63 63) u93 93) u127 127),Z2239,Z2239⟩,⟨(R u121 Z3058 121),Z5988,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z615,Z4546,Z7665,Z615⟩,⟨Z1732,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1732,Z1732⟩,⟨Z2402,Z5635,Z2402,Z2402⟩,⟨Z3384,(R Z6368 u82 82),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z856 65),(R Z4908 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1847,(R (R Z5284 u63 63) u127 127),Z1847,Z1847⟩,⟨Z2658,Z5718,Z2658,Z2658⟩,⟨Z3665,Z6692,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4074,Z6881,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1230 u84 84) u87 87),Z5014,(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨(R u57 Z2099 57),Z5492,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2878,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),Z2878,Z2878⟩⟩,⟨⟨Z458,(R (R Z4367 u63 63) u127 127),(R (R Z7512 u28 28) u82 82),Z458⟩,⟨Z1559,(R (R Z5123 u84 84) u117 117),Z1559,Z1559⟩,⟨Z2270,(R (R (R Z5576 u63 63) u93 93) u127 127),Z2270,Z2270⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6072,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z678 u16 16),Z4596,(R Z7742 u28 28),(R Z678 u16 16)⟩,⟨Z1757,Z5217,Z1757,Z1757⟩,⟨(R u40 Z2459 40),(R Z5655 u109 109),(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3447,Z6444,Z3447,Z3447⟩⟩,⟨⟨(R (R Z968 u84 84) u87 87),Z4930,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1888,(R Z5307 u117 117),Z1888,Z1888⟩,⟨Z2676,Z5740,Z2676,Z2676⟩,⟨Z3725,Z6744,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3786,Z6806,(R u65 Z24 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4968 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1957,Z5434,Z1957,Z1957⟩,⟨Z2709,(R Z5765 u109 109),Z2709,Z2709⟩⟩,⟨⟨Z293,(R Z4150 u84 84),Z7032,Z293⟩,⟨Z1359,Z5039,Z1359,Z1359⟩,⟨Z2177,(R (R Z5517 u93 93) u117 117),Z2177,Z2177⟩,⟨(R u57 Z2940 57),Z5860,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z523 76),Z4452,(R Z7588 u28 28),(R u76 Z523 76)⟩,⟨(R u80 Z1640 80),(R Z5150 u84 84),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2299,Z5601,Z2299,Z2299⟩,⟨(R u126 Z3305 126),Z6192,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u71 Z746 71),Z4666,Z7806,(R u71 Z746 71)⟩,⟨Z1799,Z5240,Z1799,Z1799⟩,⟨Z2584,(R Z5684 u109 109),Z2584,Z2584⟩,⟨Z3572,Z6528,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,(R Z6840 u28 28),(R u1 Z40 1)⟩,⟨(R (R Z1127 u82 82) u94 94),Z4984,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u7 Z1993 7),(R Z5456 u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2772,(R (R (R Z5785 u63 63) u117 117) u127 127),Z2772,Z2772⟩⟩,⟨⟨(R u71 Z326 71),Z4196,(R Z7253 u28 28),(R u71 Z326 71)⟩,⟨(R u90 Z1424 90),(R Z5066 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2210,(R Z5536 u93 93),Z2210,Z2210⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z5914 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u76 Z587 76),Z4502,Z7617,(R u76 Z587 76)⟩,⟨(R u65 Z1695 65),(R Z5173 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2364 62),(R Z5617 u109 109),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3351,Z6264,Z3351,Z3351⟩⟩,⟨⟨(R u80 Z808 80),(R (R Z4708 u63 63) u127 127),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u40 Z1825 40),(R Z5264 u117 117),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2630,Z5705,Z2630,Z2630⟩,⟨Z3620,Z6604,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3879,Z6861,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1197,(R (R Z5001 u63 63) u127 127),Z1197,Z1197⟩,⟨(R u40 Z2047 40),Z5475,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u126 Z2818 126),(R Z5812 u117 117),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4332,Z7364,(R u71 Z366 71)⟩,⟨Z1470,(R (R (R Z5101 u63 63) u84 84) u127 127),Z1470,Z1470⟩,⟨Z2243,(R (R Z5555 u93 93) u117 117),Z2243,Z2243⟩,⟨(R Z3092 u64 64),Z6008,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z623,Z4556,(R Z7693 u28 28),Z623⟩,⟨Z1740,(R Z5190 u84 84),Z1740,Z1740⟩,⟨Z2423,Z5640,Z2423,Z2423⟩,⟨Z3390,(R Z6392 u82 82),Z3390,Z3390⟩⟩,⟨⟨Z887,(R Z4914 u84 84),Z887,Z887⟩,⟨Z1858,Z5292,Z1858,Z1858⟩,⟨Z2663,(R Z5725 u109 109),Z2663,Z2663⟩,⟨Z3689,Z6712,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4086,Z6920,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1235,Z5018,Z1235,Z1235⟩,⟨(R u121 Z2117 121),(R (R Z5498 u63 63) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2885,(R Z5839 u117 117),Z2885,Z2885⟩⟩,⟨⟨(R u76 Z470 76),(R Z4382 u93 93),(R (R Z7527 u28 28) u82 82),(R u76 Z470 76)⟩,⟨(R Z1577 u63 63),(R Z5128 u84 84),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2274,(R (R Z5581 u93 93) u117 117),Z2274,Z2274⟩,⟨(R u62 Z3182 62),Z6092,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u80 Z689 80),Z4610,(R Z7751 u28 28),(R u80 Z689 80)⟩,⟨Z1761,(R Z5222 u93 93),Z1761,Z1761⟩,⟨(R u80 Z2490 80),Z5660,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3488,Z6460,Z3488,Z3488⟩⟩,⟨⟨Z974,Z4934,Z974,Z974⟩,⟨Z1897,(R (R Z5312 u63 63) u127 127),Z1897,Z1897⟩,⟨Z2680,Z5744,Z2680,Z2680⟩,⟨Z3737,Z6757,Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3759,Z6767,(R u1 Z6 1)⟩,⟨Z986,Z4954,Z986,Z986⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5422 u93 93),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2685,(R (R Z5751 u63 63) u127 127),Z2685,Z2685⟩⟩,⟨⟨Z267,Z4116,(R Z6961 u28 28),Z267⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5024,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2141,(R (R (R Z5505 u63 63) u117 117) u127 127),Z2141,Z2141⟩,⟨Z2911,(R Z5847 u117 117),Z2911,Z2911⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4408 u93 93) u117 117),(R Z7548 u82 82),(R u76 Z479 76)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R Z5135 u84 84),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨Z2279,Z5588,Z2279,Z2279⟩,⟨(R u126 Z3195 126),Z6124,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4628 u109 109),(R Z7764 u28 28),(R u7 Z719 7)⟩,⟨Z1773,(R Z5228 u93 93),Z1773,Z1773⟩,⟨(R u57 Z2512 57),Z5666,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3505,Z6484,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3805,Z6817,(R u65 Z29 65)⟩,⟨Z1079,(R Z4973 u93 93),Z1079,Z1079⟩,⟨(R Z1973 u104 104),Z5444,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2718 u84 84),Z5771,(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨Z298,(R Z4168 u84 84),Z7175,Z298⟩,⟨Z1373,Z5048,Z1373,Z1373⟩,⟨(R Z2187 u122 122),(R Z5522 u93 93),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u121 Z2954 121),Z5866,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4468 u63 63) u127 127),(R Z7594 u28 28),(R u76 Z576 76)⟩,⟨(R Z1654 u94 94),(R (R (R Z5156 u63 63) u84 84) u127 127),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2313,Z5606,Z2313,Z2313⟩,⟨Z3322,Z6212,Z3322,Z3322⟩⟩,⟨⟨(R u80 Z787 80),Z4676,Z7827,(R u80 Z787 80)⟩,⟨Z1813,Z5245,Z1813,Z1813⟩,⟨(R Z2607 u122 122),(R (R Z5692 u63 63) u127 127),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3591,(R Z6544 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3862,(R Z6846 u28 28),(R u1 Z45 1)⟩,⟨(R u7 Z1139 7),Z4989,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2018 71),(R (R Z5463 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2783 62),(R (R Z5792 u109 109) u117 117),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z334,(R Z4224 u109 109),(R Z7322 u28 28),Z334⟩,⟨(R u90 Z1433 90),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2223,(R Z5542 u93 93),Z2223,Z2223⟩,⟨(R u57 Z3022 57),Z5956,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z592 76),Z4516,Z7637,(R u76 Z592 76)⟩,⟨Z1712,(R (R Z5179 u84 84) u117 117),Z1712,Z1712⟩,⟨(R u126 Z2388 126),(R (R Z5624 u63 63) u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3359,Z6288,Z3359,Z3359⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4726 u63 63) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u40 Z1831 40),Z5270,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2637,Z5710,Z2637,Z2637⟩,⟨Z3645,Z6640,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u12 12),Z3931,Z6868,(R (R Z166 u3 3) u12 12)⟩,⟨Z1206,Z5006,Z1206,Z1206⟩,⟨(R u40 Z2055 40),(R Z5481 u109 109),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R Z2851 u63 63),(R (R (R Z5822 u63 63) u109 109) u127 127),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u1 Z398 1),Z4348,(R Z7494 u82 82),(R u1 Z398 1)⟩,⟨(R u62 Z1515 62),(R (R Z5112 u84 84) u93 93),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2250,(R (R Z5563 u93 93) u109 109),Z2250,Z2250⟩,⟨Z3117,Z6036,Z3117,Z3117⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4576 u117 117),(R Z7734 u28 28),(R (R Z651 u93 93) u109 109)⟩,⟨Z1749,Z5210,Z1749,Z1749⟩,⟨(R Z2449 u109 109),(R Z5647 u117 117),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3425,(R Z6412 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R Z938 u3 3),Z4922,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R Z1869 u104 104),(R Z5299 u117 117),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2668,Z5732,Z2668,Z2668⟩,⟨Z3707,Z6724,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3775,Z6775,(R u1 Z17 1)⟩,⟨Z1038,(R Z4958 u109 109),Z1038,Z1038⟩,⟨(R u40 Z1925 40),(R Z5426 u93 93),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2695,Z5756,Z2695,Z2695⟩⟩,⟨⟨Z271,(R Z4132 u84 84),(R Z6972 u28 28),Z271⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R Z5030 u109 109),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨Z2159,(R Z5510 u93 93),Z2159,Z2159⟩,⟨(R Z2925 u104 104),(R (R Z5852 u63 63) u127 127),(R Z2925 u104 104),(R Z2925 u104 104)⟩⟩,⟨⟨(R u90 Z483 90),(R (R (R Z4420 u63 63) u93 93) u127 127),Z7569,(R u90 Z483 90)⟩,⟨Z1608,(R (R Z5140 u84 84) u109 109),Z1608,Z1608⟩,⟨(R u76 Z2283 76),Z5592,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u126 Z3202 126),Z6148,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4644 u109 109),(R Z7768 u28 28),(R u7 Z725 7)⟩,⟨(R Z1790 u3 3),(R Z5232 u93 93),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R u121 Z2542 121),Z5673,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3522,Z6497,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3826,Z6823,(R u65 Z33 65)⟩,⟨Z1088,(R Z4977 u93 93),Z1088,Z1088⟩,⟨Z1977,Z5448,Z1977,Z1977⟩,⟨Z2731,Z5776,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4176 u84 84) u117 117),(R Z7217 u28 28),(R u7 Z316 7)⟩,⟨Z1389,(R (R Z5055 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2196,(R Z5529 u93 93),Z2196,Z2196⟩,⟨(R u121 Z2958 121),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4484 u109 109),Z7599,(R u76 Z580 76)⟩,⟨(R u1 Z1668 1),(R (R Z5161 u84 84) u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2348,Z5610,Z2348,Z2348⟩,⟨Z3327,(R Z6240 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R (R Z4692 u63 63) u127 127),Z7849,(R u80 (R u76 Z796 76) 80)⟩,⟨Z1817,(R Z5254 u117 117),Z1817,Z1817⟩,⟨(R (R Z2612 u82 82) u122 122),Z5696,(R (R Z2612 u82 82) u122 122),(R (R Z2612 u82 82) u122 122)⟩,⟨Z3609,Z6572,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,Z6850,(R u65 Z66 65)⟩,⟨(R u7 Z1146 7),Z4993,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2023 71),Z5467,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2790 62),(R Z5798 u117 117),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4252 u63 63) u127 127),Z7332,(R u7 Z340 7)⟩,⟨Z1450,(R Z5093 u84 84),Z1450,Z1450⟩,⟨Z2236,(R Z5546 u93 93),Z2236,Z2236⟩,⟨(R u121 Z3046 121),(R Z5976 u82 82),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z606,Z4536,(R Z7648 u28 28),Z606⟩,⟨Z1724,(R (R Z5183 u84 84) u117 117),Z1724,Z1724⟩,⟨(R u126 Z2394 126),(R (R (R Z5631 u63 63) u109 109) u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3376,(R Z6360 u82 82),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z851 65),(R Z4904 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u40 Z1837 40),(R (R Z5276 u63 63) u127 127),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2647,Z5714,Z2647,Z2647⟩,⟨Z3656,Z6664,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4066 u93 93),Z6878,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1224,(R (R Z5011 u63 63) u127 127),Z1224,Z1224⟩,⟨(R u57 Z2089 57),Z5488,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),(R Z5829 u109 109),(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z427 65),Z4360,(R (R Z7502 u28 28) u82 82),(R u65 Z427 65)⟩,⟨Z1554,(R Z5118 u84 84),Z1554,Z1554⟩,⟨Z2259,(R Z5569 u93 93),Z2259,Z2259⟩,⟨(R Z3121 u122 122),Z6056,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z669,(R (R Z4586 u63 63) u127 127),(R Z7739 u28 28),Z669⟩,⟨Z1754,(R Z5214 u109 109),Z1754,Z1754⟩,⟨(R (R Z2453 u109 109) u127 127),(R (R Z5652 u63 63) u127 127),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3441,Z6428,Z3441,Z3441⟩⟩,⟨⟨(R (R Z964 u84 84) u87 87),Z4926,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1876,(R Z5303 u117 117),Z1876,Z1876⟩,⟨Z2673,Z5736,Z2673,Z2673⟩,⟨Z3713,(R Z6738 u28 28),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3782,(R Z6800 u82 82),(R u65 Z21 65)⟩,⟨Z1047,(R (R Z4965 u63 63) u127 127),Z1047,Z1047⟩,⟨(R u40 Z1937 40),Z5431,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2703,(R (R Z5760 u63 63) u127 127),Z2703,Z2703⟩⟩,⟨⟨Z290,(R Z4144 u84 84),(R Z6994 u28 28),Z290⟩,⟨Z1353,Z5036,Z1353,Z1353⟩,⟨Z2171,(R Z5514 u93 93),Z2171,Z2171⟩,⟨(R Z2930 u104 104),(R Z5857 u117 117),(R Z2930 u104 104),(R Z2930 u104 104)⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R Z4440 u109 109),(R Z7578 u28 28),(R (R Z514 u3 3) u12 12)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5146 u84 84),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u76 Z2287 76),Z5598,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3302 126),(R Z6180 u82 82),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4656,Z7792,(R u80 (R u71 Z740 71) 80)⟩,⟨Z1794,Z5236,Z1794,Z1794⟩,⟨Z2566,(R (R Z5679 u63 63) u127 127),Z2566,Z2566⟩,⟨Z3545,Z6512,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3833,(R Z6829 u28 28),(R u1 Z37 1)⟩,⟨(R (R Z1123 u82 82) u94 94),Z4981,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R u40 (R u7 Z1987 7) 40),(R (R Z5453 u63 63) u127 127),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨Z2741,(R (R Z5782 u63 63) u127 127),Z2741,Z2741⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4186 u63 63) u84 84) u127 127),(R Z7238 u28 28),(R u71 Z320 71)⟩,⟨Z1393,(R Z5060 u84 84),Z1393,Z1393⟩,⟨Z2206,(R Z5533 u93 93),Z2206,Z2206⟩,⟨(R u121 Z2962 121),Z5902,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),Z4494,Z7612,(R u80 (R u76 Z584 76) 80)⟩,⟨(R u65 Z1689 65),(R (R Z5169 u84 84) u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2358 62),Z5614,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3337,Z6252,Z3337,Z3337⟩⟩,⟨⟨(R u80 (R u76 Z801 76) 80),Z4700,(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨Z1822,Z5261,Z1822,Z1822⟩,⟨Z2623,(R Z5702 u117 117),Z2623,Z2623⟩,⟨Z3615,Z6592,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3876,Z6857,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1187,(R Z4998 u117 117),Z1187,Z1187⟩,⟨(R u40 Z2042 40),(R (R Z5472 u63 63) u127 127),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u126 Z2813 126),Z5804,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4324,(R Z7355 u28 28),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1461,(R (R Z5098 u84 84) u117 117),Z1461,Z1461⟩,⟨Z2240,(R (R Z5551 u93 93) u109 109),Z2240,Z2240⟩,⟨(R u121 Z3059 121),(R Z5992 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z618,(R (R Z4550 u63 63) u127 127),Z7672,Z618⟩,⟨Z1734,(R (R Z5187 u84 84) u117 117),Z1734,Z1734⟩,⟨Z2406,Z5636,Z2406,Z2406⟩,⟨Z3385,(R Z6372 u82 82),Z3385,Z3385⟩⟩,⟨⟨Z877,(R Z4910 u84 84),Z877,Z877⟩,⟨Z1848,(R (R Z5288 u109 109) u117 117),Z1848,Z1848⟩,⟨Z2660,Z5719,Z2660,Z2660⟩,⟨Z3668,Z6700,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4080,Z6883,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1231 u84 84) u87 87),Z5015,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R u57 Z2102 57),(R (R Z5493 u63 63) u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u40 Z2881 40),(R (R (R Z5836 u63 63) u109 109) u127 127),(R u40 Z2881 40),(R u40 Z2881 40)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z4368 u63 63) u127 127),(R Z7518 u82 82),(R (R Z461 u12 12) u26 26)⟩,⟨Z1564,(R Z5125 u84 84),Z1564,Z1564⟩,⟨Z2271,(R (R Z5577 u93 93) u117 117),Z2271,Z2271⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6076,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u80 Z679 80),Z4602,(R Z7744 u28 28),(R u80 Z679 80)⟩,⟨Z1758,Z5219,Z1758,Z1758⟩,⟨(R (R Z2477 u16 16) u64 64),Z5656,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3452,Z6448,Z3452,Z3452⟩⟩,⟨⟨(R Z969 u87 87),Z4931,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1893,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1893,Z1893⟩,⟨Z2677,Z5741,Z2677,Z2677⟩,⟨Z3729,Z6752,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3789,(R Z6808 u28 28),(R u65 Z25 65)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z4969 u93 93),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z1968,Z5436,Z1968,Z1968⟩,⟨(R Z2714 u84 84),(R (R (R Z5767 u63 63) u109 109) u127 127),(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨Z294,(R Z4154 u84 84),(R Z7130 u28 28),Z294⟩,⟨Z1360,(R (R Z5041 u63 63) u127 127),Z1360,Z1360⟩,⟨Z2180,(R Z5518 u93 93),Z2180,Z2180⟩,⟨(R u57 Z2941 57),(R (R Z5861 u63 63) u127 127),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4456 u117 117),(R Z7589 u28 28),(R u76 Z529 76)⟩,⟨(R u80 Z1649 80),(R Z5151 u84 84),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2302,Z5602,Z2302,Z2302⟩,⟨Z3317,(R Z6196 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z748 71),Z4668,Z7813,(R u71 Z748 71)⟩,⟨Z1802,Z5241,Z1802,Z1802⟩,⟨Z2585,(R Z5685 u109 109),Z2585,Z2585⟩,⟨Z3574,Z6532,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3858,(R Z6841 u28 28),(R u1 Z41 1)⟩,⟨(R (R Z1128 u82 82) u94 94),Z4985,(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R u7 Z1995 7),Z5457,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2774 62),Z5786,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4200 u93 93),(R Z7254 u28 28),(R u71 Z327 71)⟩,⟨(R u76 Z1426 76),(R Z5068 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2213,(R Z5537 u93 93),Z2213,Z2213⟩,⟨(R u62 (R u57 Z2970 57) 62),Z5918,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 Z588 76),Z4504,Z7622,(R u76 Z588 76)⟩,⟨(R u65 Z1698 65),(R Z5175 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2365 62),Z5618,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3352,Z6268,Z3352,Z3352⟩⟩,⟨⟨Z811,(R Z4712 u117 117),Z811,Z811⟩,⟨Z1827,Z5265,Z1827,Z1827⟩,⟨Z2631,(R (R Z5706 u63 63) u127 127),Z2631,Z2631⟩,⟨Z3632,Z6616,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z141,Z3881,Z6863,Z141⟩,⟨Z1199,Z5002,Z1199,Z1199⟩,⟨(R u40 Z2048 40),Z5476,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z2825,Z5814,Z2825,Z2825⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4334,Z7367,(R u80 (R u71 Z368 71) 80)⟩,⟨Z1472,(R (R Z5102 u84 84) u93 93),Z1472,Z1472⟩,⟨Z2244,(R Z5556 u93 93),Z2244,Z2244⟩,⟨(R (R Z3093 u28 28) u64 64),Z6016,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z625,(R Z4560 u109 109),(R Z7695 u28 28),Z625⟩,⟨Z1741,(R (R (R Z5191 u63 63) u84 84) u127 127),Z1741,Z1741⟩,⟨(R Z2425 u63 63),(R (R Z5642 u63 63) u127 127),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3412,(R Z6396 u82 82),Z3412,Z3412⟩⟩,⟨⟨(R Z888 u26 26),(R Z4916 u84 84),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1860,(R Z5294 u117 117),Z1860,Z1860⟩,⟨Z2664,(R Z5726 u109 109),Z2664,Z2664⟩,⟨Z3690,Z6714,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z247,(R Z4092 u109 109),(R Z6922 u28 28),Z247⟩,⟨(R u57 Z1248 57),(R (R Z5020 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2119 121),(R Z5499 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u40 Z2888 40),Z5840,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4384 u93 93),(R (R Z7528 u28 28) u82 82),(R u90 Z472 90)⟩,⟨(R Z1578 u63 63),(R (R Z5130 u84 84) u109 109),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u76 Z2275 76),(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u62 Z3191 62),Z6096,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z696,Z4614,(R Z7752 u28 28),Z696⟩,⟨Z1762,(R Z5224 u93 93),Z1762,Z1762⟩,⟨(R u80 Z2493 80),(R (R Z5662 u63 63) u127 127),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3489,Z6464,Z3489,Z3489⟩⟩,⟨⟨Z976,Z4935,Z976,Z976⟩,⟨Z1898,(R Z5418 u93 93),Z1898,Z1898⟩,⟨Z2681,(R (R Z5746 u63 63) u127 127),Z2681,Z2681⟩,⟨Z3738,Z6758,Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3760,Z6770,(R u1 Z7 1)⟩,⟨Z989,Z4955,Z989,Z989⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R Z5423 u93 93) u109 109),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2686,(R (R Z5752 u63 63) u127 127),Z2686,Z2686⟩⟩,⟨⟨Z268,(R (R Z4118 u63 63) u127 127),Z6962,Z268⟩,⟨(R u121 Z1276 121),Z5026,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2147,(R (R Z5507 u63 63) u127 127),Z2147,Z2147⟩,⟨Z2913,(R (R (R Z5849 u63 63) u117 117) u127 127),Z2913,Z2913⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z4412 u93 93),(R Z7553 u82 82),(R u90 (R u76 Z480 76) 90)⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5136 u84 84),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2280,Z5589,Z2280,Z2280⟩,⟨(R u126 Z3197 126),Z6128,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4632 u109 109),(R Z7765 u28 28),(R u7 Z720 7)⟩,⟨Z1779,(R Z5229 u93 93),Z1779,Z1779⟩,⟨(R u57 Z2518 57),(R Z5668 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3517,Z6488,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3806,Z6818,(R u65 Z30 65)⟩,⟨Z1080,(R Z4974 u93 93),Z1080,Z1080⟩,⟨(R Z1974 u104 104),Z5445,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2722,Z5772,Z2722,Z2722⟩⟩,⟨⟨(R u7 Z304 7),(R Z4171 u84 84),(R Z7178 u28 28),(R u7 Z304 7)⟩,⟨Z1375,(R (R Z5050 u63 63) u127 127),Z1375,Z1375⟩,⟨(R Z2188 u122 122),(R (R Z5524 u93 93) u109 109),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u121 Z2955 121),(R (R Z5867 u63 63) u127 127),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z4472,(R Z7595 u28 28),(R u80 (R u76 Z577 76) 80)⟩,⟨Z1659,(R (R Z5157 u84 84) u109 109),Z1659,Z1659⟩,⟨Z2316,(R (R Z5607 u63 63) u127 127),Z2316,Z2316⟩,⟨Z3323,Z6224,Z3323,Z3323⟩⟩,⟨⟨(R u80 Z788 80),Z4683,Z7828,(R u80 Z788 80)⟩,⟨Z1814,(R (R Z5246 u63 63) u127 127),Z1814,Z1814⟩,⟨(R (R Z2608 u82 82) u122 122),Z5693,(R (R Z2608 u82 82) u122 122),(R (R Z2608 u82 82) u122 122)⟩,⟨Z3593,(R Z6548 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3863,(R Z6847 u28 28),(R u65 Z62 65)⟩,⟨(R u7 Z1141 7),(R (R Z4990 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2019 71),Z5464,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z2786 62),(R (R (R Z5795 u63 63) u109 109) u127 127),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4240 u117 117),Z7323,(R u7 Z335 7)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R (R Z5088 u84 84) u93 93),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2224,(R (R Z5543 u93 93) u109 109),Z2224,Z2224⟩,⟨(R u57 Z3032 57),Z5960,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4524 u109 109),Z7639,(R u76 Z596 76)⟩,⟨Z1718,(R Z5180 u84 84),Z1718,Z1718⟩,⟨(R u126 Z2390 126),(R Z5625 u109 109),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3372,Z6292,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4728 u63 63) u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1833,Z5271,Z1833,Z1833⟩,⟨Z2642,Z5711,Z2642,Z2642⟩,⟨Z3647,Z6644,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3939,Z6870,(R u76 Z182 76)⟩,⟨Z1207,(R Z5008 u117 117),Z1207,Z1207⟩,⟨(R u40 Z2056 40),(R Z5482 u109 109),(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨Z2857,(R (R Z5824 u109 109) u117 117),Z2857,Z2857⟩⟩,⟨⟨(R u1 Z405 1),Z4352,(R Z7495 u82 82),(R u1 Z405 1)⟩,⟨(R u62 Z1516 62),(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2253,(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),Z2253,Z2253⟩,⟨(R Z3118 u122 122),Z6040,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z652,Z4578,(R Z7735 u28 28),Z652⟩,⟨Z1750,Z5211,Z1750,Z1750⟩,⟨(R (R Z2450 u109 109) u127 127),(R (R (R Z5649 u63 63) u117 117) u127 127),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3427,Z6416,Z3427,Z3427⟩⟩,⟨⟨(R Z940 u3 3),(R Z4923 u93 93),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R Z1870 u104 104),Z5300,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2669,Z5733,Z2669,Z2669⟩,⟨Z3708,Z6725,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3776,Z6776,(R (R u1 Z18 1) u3 3)⟩,⟨Z1041,Z4959,Z1041,Z1041⟩,⟨(R u40 Z1928 40),(R (R Z5427 u93 93) u117 117),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2697,(R Z5757 u117 117),Z2697,Z2697⟩⟩,⟨⟨Z287,(R (R Z4136 u84 84) u93 93),Z6976,Z287⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R Z5032 u109 109) u117 117),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨Z2160,(R Z5511 u93 93),Z2160,Z2160⟩,⟨(R Z2927 u104 104),Z5854,(R Z2927 u104 104),(R Z2927 u104 104)⟩⟩,⟨⟨(R u90 Z485 90),Z4424,Z7571,(R u90 Z485 90)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5141 u84 84),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u76 Z2284 76),Z5595,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 Z3207 126),Z6160,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R (R Z4646 u63 63) u109 109) u127 127),Z7769,(R u80 (R u71 Z733 71) 80)⟩,⟨(R Z1791 u3 3),(R Z5233 u93 93),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u121 Z2547 121),Z5674,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3524,Z6500,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3827,Z6825,(R u65 Z34 65)⟩,⟨Z1089,(R (R (R Z4978 u63 63) u93 93) u127 127),Z1089,Z1089⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z5450 u117 117),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z2732,Z5777,Z2732,Z2732⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z4178 u84 84),Z7218,(R u7 (R Z317 u3 3) 7)⟩,⟨Z1390,(R (R Z5056 u63 63) u127 127),Z1390,Z1390⟩,⟨Z2198,(R Z5530 u93 93),Z2198,Z2198⟩,⟨(R u121 Z2959 121),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z581 76),Z4486,Z7601,(R u76 Z581 76)⟩,⟨(R u1 Z1672 1),(R Z5162 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2351 62),Z5611,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3328,Z6244,Z3328,Z3328⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R Z4694 u117 117),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1818,(R (R Z5257 u63 63) u127 127),Z1818,Z1818⟩,⟨Z2613,(R (R Z5697 u63 63) u127 127),Z2613,Z2613⟩,⟨Z3610,Z6576,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3873,Z6852,(R u65 Z68 65)⟩,⟨(R u7 Z1148 7),(R Z4994 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2024 u104 104),Z5468,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u62 Z2792 62),Z5799,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z4316 u93 93),(R Z7333 u28 28),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1455,(R Z5095 u84 84),Z1455,Z1455⟩,⟨Z2237,(R (R Z5547 u93 93) u117 117),Z2237,Z2237⟩,⟨(R u121 Z3047 121),Z5980,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z609,(R Z4540 u117 117),(R Z7650 u28 28),Z609⟩,⟨Z1726,(R Z5184 u84 84),Z1726,Z1726⟩,⟨(R Z2396 u109 109),Z5632,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3380,(R (R Z6364 u28 28) u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z853 65),(R Z4906 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1842,Z5278,Z1842,Z1842⟩,⟨Z2649,(R (R Z5716 u63 63) u127 127),Z2649,Z2649⟩,⟨Z3661,Z6668,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4068 u93 93),Z6879,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1228,Z5012,Z1228,Z1228⟩,⟨(R u57 Z2093 57),Z5489,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z2876 u87 87) u127 127),(R (R (R Z5831 u63 63) u109 109) u127 127),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨Z440,Z4364,(R Z7505 u82 82),Z440⟩,⟨Z1555,(R Z5120 u84 84),Z1555,Z1555⟩,⟨(R Z2267 u12 12),(R (R (R Z5571 u63 63) u93 93) u127 127),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R Z3123 u122 122),Z6060,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R Z675 u16 16),(R Z4590 u109 109),(R Z7740 u28 28),(R Z675 u16 16)⟩,⟨Z1755,Z5215,Z1755,Z1755⟩,⟨Z2454,Z5653,Z2454,Z2454⟩,⟨Z3443,Z6436,Z3443,Z3443⟩⟩,⟨⟨(R (R Z966 u84 84) u87 87),Z4927,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1879,Z5304,Z1879,Z1879⟩,⟨Z2674,(R (R Z5737 u63 63) u127 127),Z2674,Z2674⟩,⟨Z3716,Z6740,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3783,(R Z6802 u82 82),(R u65 Z22 65)⟩,⟨Z1049,(R Z4966 u93 93),Z1049,Z1049⟩,⟨Z1949,Z5432,Z1949,Z1949⟩,⟨Z2704,(R Z5761 u109 109),Z2704,Z2704⟩⟩,⟨⟨Z291,(R Z4146 u84 84),(R Z6997 u28 28),Z291⟩,⟨Z1355,Z5037,Z1355,Z1355⟩,⟨Z2173,(R Z5515 u93 93),Z2173,Z2173⟩,⟨(R u57 Z2938 57),(R Z5858 u117 117),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),Z4442,Z7581,(R (R Z515 u3 3) u12 12)⟩,⟨Z1637,(R (R (R Z5147 u63 63) u84 84) u127 127),Z1637,Z1637⟩,⟨(R u76 Z2288 76),Z5599,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 Z3303 126),Z6184,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4660 u117 117),Z7799,(R u71 Z742 71)⟩,⟨Z1796,Z5237,Z1796,Z1796⟩,⟨Z2581,(R Z5681 u109 109),Z2581,Z2581⟩,⟨Z3547,Z6520,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3835,Z6835,(R u1 Z38 1)⟩,⟨(R (R Z1124 u82 82) u94 94),Z4982,(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨(R u7 Z1990 7),Z5454,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2743,(R Z5783 u117 117),Z2743,Z2743⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4188 u63 63) u84 84) u127 127),(R Z7248 u28 28),(R u71 Z322 71)⟩,⟨(R u90 Z1421 90),(R Z5063 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2207,(R (R Z5534 u93 93) u109 109),Z2207,Z2207⟩,⟨(R u121 Z2963 121),Z5906,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z4496,Z7614,(R u80 (R u76 Z585 76) 80)⟩,⟨(R u65 Z1692 65),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2360 62),Z5615,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3339,(R Z6256 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z4704,(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R u40 Z1823 40),Z5262,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2625,(R Z5703 u117 117),Z2625,Z2625⟩,⟨Z3616,Z6596,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3877,Z6859,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1193,Z4999,Z1193,Z1193⟩,⟨(R u40 Z2043 40),(R Z5473 u109 109),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u126 Z2815 126),(R (R Z5806 u63 63) u127 127),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4328,(R Z7358 u28 28),(R u71 Z363 71)⟩,⟨Z1464,(R Z5099 u84 84),Z1464,Z1464⟩,⟨Z2241,(R Z5552 u93 93),Z2241,Z2241⟩,⟨(R u121 Z3060 121),Z5996,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z620,(R (R Z4552 u63 63) u127 127),(R Z7688 u28 28),Z620⟩,⟨Z1735,(R (R Z5188 u84 84) u117 117),Z1735,Z1735⟩,⟨Z2408,(R (R Z5637 u63 63) u127 127),Z2408,Z2408⟩,⟨Z3386,(R Z6376 u82 82),Z3386,Z3386⟩⟩,⟨⟨Z880,(R Z4911 u84 84),Z880,Z880⟩,⟨Z1852,(R Z5289 u109 109),Z1852,Z1852⟩,⟨Z2661,Z5722,Z2661,Z2661⟩,⟨Z3672,Z6704,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4082,(R Z6907 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1232 u87 87),Z5016,(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2105,(R Z5495 u117 117),Z2105,Z2105⟩,⟨Z2882,(R (R (R Z5837 u63 63) u109 109) u127 127),Z2882,Z2882⟩⟩,⟨⟨(R Z462 u12 12),(R Z4372 u93 93),(R (R Z7522 u28 28) u82 82),(R Z462 u12 12)⟩,⟨Z1565,(R (R (R Z5126 u63 63) u84 84) u127 127),Z1565,Z1565⟩,⟨(R u76 Z2272 76),(R Z5578 u93 93),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6080,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u80 Z680 80),Z4603,(R Z7748 u28 28),(R u80 Z680 80)⟩,⟨Z1759,Z5220,Z1759,Z1759⟩,⟨(R u80 Z2484 80),Z5657,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3456,Z6452,Z3456,Z3456⟩⟩,⟨⟨Z971,Z4932,Z971,Z971⟩,⟨Z1894,Z5310,Z1894,Z1894⟩,⟨Z2678,(R (R Z5742 u63 63) u127 127),Z2678,Z2678⟩,⟨Z3733,(R Z6754 u28 28),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3792,Z6809,(R u65 Z26 65)⟩,⟨Z1076,(R Z4970 u93 93),Z1076,Z1076⟩,⟨Z1969,Z5437,Z1969,Z1969⟩,⟨(R Z2715 u84 84),Z5768,(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨Z295,(R (R Z4158 u84 84) u109 109),(R Z7133 u28 28),Z295⟩,⟨(R Z1363 u28 28),(R Z5043 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2183 u122 122),(R Z5519 u93 93),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z2942 57),(R (R Z5862 u63 63) u127 127),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z545,Z4460,(R Z7590 u28 28),Z545⟩,⟨Z1650,(R Z5152 u84 84),Z1650,Z1650⟩,⟨Z2304,Z5603,Z2304,Z2304⟩,⟨Z3318,Z6200,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4670 u63 63) u127 127),Z7817,(R u71 Z749 71)⟩,⟨Z1803,Z5242,Z1803,Z1803⟩,⟨Z2586,(R (R (R Z5686 u63 63) u109 109) u127 127),Z2586,Z2586⟩,⟨Z3575,(R Z6533 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3859,(R Z6842 u28 28),(R u1 Z42 1)⟩,⟨(R u7 Z1132 7),Z4986,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1996 7),Z5458,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2777 62),(R (R Z5787 u63 63) u127 127),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4204,Z7262,(R u71 Z329 71)⟩,⟨Z1427,(R (R Z5069 u84 84) u117 117),Z1427,Z1427⟩,⟨Z2217,(R (R Z5538 u93 93) u117 117),Z2217,Z2217⟩,⟨(R u62 (R u57 Z2971 57) 62),Z5926,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),Z4506,Z7628,(R u80 (R u76 Z589 76) 80)⟩,⟨(R u65 Z1700 65),(R Z5176 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2367 62),Z5619,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3353,Z6272,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z814 1),(R Z4716 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1828,Z5266,Z1828,Z1828⟩,⟨Z2632,(R (R Z5707 u63 63) u127 127),Z2632,Z2632⟩,⟨Z3633,Z6620,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u12 12),(R Z3903 u84 84),Z6865,(R (R Z162 u3 3) u12 12)⟩,⟨Z1200,Z5003,Z1200,Z1200⟩,⟨(R u40 Z2052 40),Z5478,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z2826,(R (R Z5815 u63 63) u127 127),Z2826,Z2826⟩⟩,⟨⟨Z387,Z4336,Z7379,Z387⟩,⟨(R u62 Z1504 62),(R (R Z5105 u84 84) u93 93),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2245,(R (R (R Z5558 u63 63) u93 93) u127 127),Z2245,Z2245⟩,⟨(R (R Z3094 u28 28) u64 64),Z6020,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z646 u93 93),Z4562,Z7714,(R Z646 u93 93)⟩,⟨Z1743,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1743,Z1743⟩,⟨(R Z2427 u63 63),(R Z5643 u117 117),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3413,(R Z6400 u82 82),Z3413,Z3413⟩⟩,⟨⟨Z919,(R (R Z4917 u84 84) u117 117),Z919,Z919⟩,⟨(R Z1865 u104 104),Z5295,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2665,(R (R Z5728 u109 109) u117 117),Z2665,Z2665⟩,⟨Z3691,Z6715,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z259,Z4096,Z6928,Z259⟩,⟨(R u57 Z1251 57),(R Z5021 u109 109),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2123 121),Z5500,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u40 Z2897 40),(R (R Z5842 u63 63) u127 127),(R u40 Z2897 40),(R u40 Z2897 40)⟩⟩,⟨⟨Z473,(R Z4386 u93 93),(R (R Z7529 u28 28) u82 82),Z473⟩,⟨(R Z1579 u63 63),(R Z5131 u84 84),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2276,(R (R (R Z5585 u63 63) u93 93) u127 127),Z2276,Z2276⟩,⟨(R u62 Z3192 62),Z6100,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4618 u63 63) u127 127),(R Z7755 u28 28),(R Z703 u94 94)⟩,⟨Z1763,(R Z5225 u93 93),Z1763,Z1763⟩,⟨(R u80 Z2499 80),Z5663,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3498,Z6468,Z3498,Z3498⟩⟩,⟨⟨Z977,(R (R Z4936 u63 63) u127 127),Z977,Z977⟩,⟨(R (R Z1918 u109 109) u117 117),(R Z5419 u93 93),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨Z2682,(R Z5747 u117 117),Z2682,Z2682⟩,⟨Z3739,Z6760,Z3739,Z3739⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36427 ok36427)
