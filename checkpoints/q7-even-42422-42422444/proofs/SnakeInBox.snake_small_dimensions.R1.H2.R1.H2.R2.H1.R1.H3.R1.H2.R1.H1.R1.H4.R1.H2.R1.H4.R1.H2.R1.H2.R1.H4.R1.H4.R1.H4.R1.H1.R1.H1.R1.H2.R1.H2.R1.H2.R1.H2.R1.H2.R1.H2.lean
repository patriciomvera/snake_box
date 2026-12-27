import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s26535 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080963973643681803) (lf 57349) (lf 57349)) (node (lf 26940786663433) (lf 1053968763756265512) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027415693) (lf 1080981565830070358) (lf 14027415693) (lf 14027415693)) (node (lf 16712122600) (lf 122059079008326) (lf 16712122600) (lf 16712122600))) (node (node (lf 352267) (lf 1026938371845161046) (lf 352267) (lf 352267)) (node (lf 26941189365801) (lf 1053936877919010860) (lf 26941189365801) (lf 26941189365801)) (node (lf 47834326425623) (lf 104462731952136) (lf 47834326425623) (lf 47834326425623)) (lf 3309861)) (node (node (lf 10403094675) (lf 1116987273641295900) (lf 10403094675) (lf 10403094675)) (node (lf 1414162721943142426) (lf 7896107285733515526202) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1044961022799544484) (lf 7674728321559367811092) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3490133)) (node (node (lf 4228112407) (lf 837764092583575592) (lf 4228112407) (lf 4228112407)) (node (lf 13490495683) (lf 8634103152771341254720) (lf 13490495683) (lf 13490495683)) (node (lf 110620845065368920025317422) (lf 93469494558756) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 9328918556))) (node (node (node (lf 1204359) (lf 1116994971229945914) (lf 1204359) (lf 1204359)) (node (lf 129205167038635) (lf 7084387488397454164012) (lf 129205167038635) (lf 129205167038635)) (node (lf 7449731147) (lf 1080990361923141722) (lf 7449731147) (lf 7449731147)) (node (lf 3260675) (lf 1044943978355015748) (lf 3260675) (lf 3260675))) (node (node (lf 647199) (lf 128649974775815) (lf 647199) (lf 647199)) (node (lf 106114751766673) (lf 8855274924974350483510) (lf 106114751766673) (lf 106114751766673)) (node (lf 1761481) (lf 8781559980984648679432) (lf 1761481) (lf 1761481)) (lf 3309873)) (node (node (lf 47832446984211) (lf 1053944574500093980) (lf 47832446984211) (lf 47832446984211)) (node (lf 96111964126363120197550110) (lf 963872581281824826) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 131407143526599) (lf 7453250300183650320406) (lf 131407143526599) (lf 131407143526599)) (lf 3514795)) (node (node (lf 10625612834976808796176) (lf 1116992771199516712) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 98531217821735768159698950) (lf 963880277863219272) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911055) (lf 1044946175230820388) (lf 16040911055) (lf 16040911055)) (lf 126452897726504))) (node (node (node (lf 4630618117) (lf 1053947875249963072) (lf 4630618117) (lf 4630618117)) (node (lf 3288702989) (lf 8486367059599694495788) (lf 3288702989) (lf 3288702989)) (node (lf 62127843434569) (lf 9150621013826612281444) (lf 62127843434569) (lf 62127843434569)) (lf 3244301)) (node (node (lf 7600842271574581133446) (lf 1117019160754192486) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1466531) (lf 1026920777310175286) (lf 1466531) (lf 1466531)) (node (lf 12913148743045081579550) (lf 104463000387596) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3440961)) (node (node (lf 1220745) (lf 1053952271081603100) (lf 1220745) (lf 1220745)) (node (lf 1581121) (lf 8855491099955487916090) (lf 1581121) (lf 1581121)) (node (lf 136905372803301) (lf 91269800181786) (lf 136905372803301) (lf 136905372803301)) (lf 3473779)) (node (node (lf 12013854883) (lf 1035933474257109032) (lf 12013854883) (lf 12013854883)) (node (lf 44535120437257) (lf 8634103157169387765832) (lf 44535120437257) (lf 44535120437257)) (node (lf 974931) (lf 15570616358) (lf 974931) (lf 974931)) (lf 963864884028997639))) (node (node (node (lf 581639) (lf 1080973870792310856) (lf 581639) (lf 581639)) (node (lf 4228243499) (lf 1035922479140995116) (lf 4228243499) (lf 4228243499)) (node (lf 132505178546321) (lf 7305586267904576503816) (lf 132505178546321) (lf 132505178546321)) (lf 3227927)) (node (node (lf 10805715081) (lf 126450682626076) (lf 10805715081) (lf 10805715081)) (node (lf 11437512780695877238806) (lf 1116992771199860790) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15369789603) (lf 87970862596116) (lf 15369789603) (lf 15369789603)) (lf 3162443)) (node (node (lf 837756402512576650) (lf 126450683035676) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 5033746499) (lf 1080969471202066496) (lf 5033746499) (lf 5033746499)) (node (lf 130857656139978) (lf 96767761055776) (lf 130857656139978) (lf 130857656139978)) (lf 100064618266635)) (node (node (lf 15369281669) (lf 1026938369496236072) (lf 15369281669) (lf 15369281669)) (node (lf 13490495625) (lf 128649974775892) (lf 13490495625) (lf 13490495625)) (node (lf 7986667575) (lf 114361021104176) (lf 7986667575) (lf 7986667575)) (lf 864791193073483830)))) (node (node (node (node (lf 548869) (lf 864793392365174842) (lf 548869) (lf 548869)) (node (lf 1400875) (lf 1117024657037197352) (lf 1400875) (lf 1400875)) (node (lf 1712325) (lf 9150611998930776129622) (lf 1712325) (lf 1712325)) (node (lf 16040845503) (lf 122059347443786) (lf 16040845503) (lf 16040845503))) (node (node (lf 1400971) (lf 1117010364392734806) (lf 1400971) (lf 1400971)) (node (lf 62126769446959) (lf 8634103141776224976940) (lf 62126769446959) (lf 62126769446959)) (node (lf 12618104422856248672278) (lf 114358336749576) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3309863)) (node (node (lf 12013723795) (lf 100061598367772) (lf 12013723795) (lf 12013723795)) (node (lf 102816351084699) (lf 8486403096093294919738) (lf 102816351084699) (lf 102816351084699)) (node (lf 61029808365639) (lf 8191264177221939052564) (lf 61029808365639) (lf 61029808365639)) (lf 3359067)) (node (node (lf 10805829783) (lf 963864884028997672) (lf 10805829783) (lf 10805829783)) (node (lf 125907571875973) (lf 8855473088855513284672) (lf 125907571875973) (lf 125907571875973)) (node (lf 16175194347) (lf 111061680865316) (lf 16175194347) (lf 16175194347)) (lf 136348770959388))) (node (node (node (lf 1335435) (lf 105562176651328) (lf 1335435) (lf 1335435)) (node (lf 8633859947400709554314) (lf 837764094731173932) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027448523) (lf 1117024657037197402) (lf 14027448523) (lf 14027448523)) (node (lf 3482023) (lf 7674755370644922777670) (lf 3482023) (lf 3482023))) (node (node (lf 1302673) (lf 131948912312331) (lf 1302673) (lf 1302673)) (node (lf 864788446912544912) (lf 8633941017687197483062) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232909840411) (lf 81373255860236) (lf 52232909840411) (lf 52232909840411)) (lf 3522871)) (node (node (lf 10256777044239291965446) (lf 963875879145439260) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 106115691405487) (lf 8855401027962940342330) (lf 106115691405487) (lf 106115691405487)) (node (lf 9076870068535266394310) (lf 108861718052886) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3408231)) (node (node (lf 12953329809) (lf 963872580610506792) (lf 12953329809) (lf 12953329809)) (node (lf 118211393151171) (lf 8855401035659521736776) (lf 118211393151171) (lf 118211393151171)) (node (lf 7584211025) (lf 7453250308979743342630) (lf 7584211025) (lf 7584211025)) (lf 131950455947304))) (node (node (node (lf 11074084997) (lf 109960491597896) (lf 11074084997) (lf 11074084997)) (node (lf 95119232770189) (lf 900814489111822380) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843385361) (lf 8855491124144743727206) (lf 62127843385361) (lf 62127843385361)) (lf 3162383)) (node (node (lf 3288473613) (lf 1117021359777448042) (lf 3288473613) (lf 3288473613)) (node (lf 12550824083) (lf 1116992771199762486) (lf 12550824083) (lf 12550824083)) (node (lf 53332689952801) (lf 114358605185036) (lf 53332689952801) (lf 53332689952801)) (lf 3178821)) (node (node (lf 32437673631771) (lf 6040485916) (lf 32437673631771) (lf 32437673631771)) (node (lf 1441187619047604256) (lf 7896107289032050409536) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1117024664621465828) (lf 104463939911706) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3375481)) (node (node (lf 8338730055520019054755) (lf 109956800512040) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13490512069) (lf 8855473093253559795784) (lf 13490512069) (lf 13490512069)) (node (lf 2023635) (lf 107763548586026) (lf 2023635) (lf 2023635)) (lf 94567328858156))) (node (node (node (lf 1630343) (lf 9328869460) (lf 1630343) (lf 1630343)) (node (lf 7449600047) (lf 963864884700430380) (lf 7449600047) (lf 7449600047)) (node (lf 6107603027) (lf 7453178234893030866952) (lf 6107603027) (lf 6107603027)) (lf 3162395)) (node (node (lf 14027071633) (lf 819749693805658140) (lf 14027071633) (lf 14027071633)) (node (lf 135802505322647) (lf 9150611981338590085174) (lf 135802505322647) (lf 135802505322647)) (node (lf 15772442819) (lf 7231871355800711905300) (lf 15772442819) (lf 15772442819)) (lf 3293515)) (node (node (lf 18143888187405) (lf 128649974775836) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161584323) (lf 8634040102376557953088) (lf 14161584323) (lf 14161584323)) (node (lf 1071985919098699946) (lf 107762877497376) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 136348502523915)) (node (node (lf 56628540153895) (lf 6443188264) (lf 56628540153895) (lf 56628540153895)) (node (lf 128107132035209) (lf 1080989262411497556) (lf 128107132035209) (lf 128107132035209)) (node (lf 16712130743) (lf 1044943977012838448) (lf 16712130743) (lf 16712130743)) (lf 963870384875814966)))) (node (node (node (node (lf 548875) (lf 963872583899070522) (lf 548875) (lf 548875)) (node (lf 90067113590792198824411146) (lf 819749695819005996) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114362766885004) (lf 9150639020528540401750) (lf 114362766885004) (lf 114362766885004)) (node (lf 15973728446) (lf 15570960464) (lf 15973728446) (lf 15973728446))) (node (node (lf 9887580933094851559428) (lf 125351037190155) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 35737416572945) (lf 9150620983040286703660) (lf 35737416572945) (lf 35737416572945)) (node (lf 14967038151) (lf 7453340364479616499720) (lf 14967038151) (lf 14967038151)) (lf 3195179)) (node (node (lf 1220629) (lf 1080963973643681820) (lf 1220629) (lf 1220629)) (node (lf 102816283967642) (lf 963872580610719802) (lf 102816283967642) (lf 102816283967642)) (node (lf 13208400238163494748198) (lf 6493974572352735019030) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3539291)) (node (node (lf 12819095707) (lf 1035922479140667432) (lf 12819095707) (lf 12819095707)) (node (lf 56630151028807) (lf 9150666030031676768320) (lf 56630151028807) (lf 56630151028807)) (node (lf 132507192058063) (lf 130852890460196) (lf 132507192058063) (lf 132507192058063)) (lf 105562176487464))) (node (node (node (lf 1597603) (lf 105562176749632) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 8855274919476792344620) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 1117018059967332448) (lf 13893198023) (lf 13893198023)) (lf 3178761)) (node (node (lf 1433739) (lf 1053967666459263076) (lf 1433739) (lf 1433739)) (node (lf 1080969475564863632) (lf 7896107283534492270646) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1826911) (lf 84671790792716) (lf 1826911) (lf 1826911)) (lf 3506491)) (node (node (lf 10805764245) (lf 1035933474257109020) (lf 10805764245) (lf 10805764245)) (node (lf 12953575599) (lf 1035930175722487866) (lf 12953575599) (lf 12953575599)) (node (lf 9076870068535266164902) (lf 15570485270) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3244399)) (node (node (lf 2885984291) (lf 1080966172666970152) (lf 2885984291) (lf 2885984291)) (node (lf 8486430125394151096454) (lf 1053952271081750600) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132507192074417) (lf 1044931881713664038) (lf 132507192074417) (lf 132507192074417)) (lf 819749693805658123))) (node (node (node (lf 13221601413) (lf 109960491647048) (lf 13221601413) (lf 13221601413)) (node (lf 95119165653132) (lf 8412616112101741101100) (lf 95119165653132) (lf 95119165653132)) (node (lf 12396716473473078771728) (lf 76974940848136) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3293455)) (node (node (lf 5435957257) (lf 100059182333980) (lf 5435957257) (lf 5435957257)) (node (lf 11946721428) (lf 8855401025763917086774) (lf 11946721428) (lf 11946721428)) (node (lf 1859683) (lf 7453367388276404027404) (lf 1859683) (lf 1859683)) (lf 3162439)) (node (node (lf 50031738707987) (lf 131948912214044) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115624206496) (lf 8486403099391829803072) (lf 106115624206496) (lf 106115624206496)) (node (lf 1117024664621449416) (lf 122056126218266) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3473785)) (node (node (lf 88255274378863047984037892) (lf 1035937872303685672) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107132035271) (lf 1026938369496236116) (lf 128107132035271) (lf 128107132035271)) (node (lf 1728691) (lf 15570649130) (lf 1728691) (lf 1728691)) (lf 1026915279751708683))) (node (node (node (lf 79791760605864921497911300) (lf 126452897726548) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040468655) (lf 9150548925446248644652) (lf 16040468655) (lf 16040468655)) (node (lf 14430134467) (lf 7305649318299359805448) (lf 14430134467) (lf 14430134467)) (lf 3293467)) (node (node (lf 1812111379) (lf 94563637493788) (lf 1812111379) (lf 1812111379)) (node (lf 1107986125593821334) (lf 9150639002936354357302) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6778806341) (lf 7231916391796985692180) (lf 6778806341) (lf 6778806341)) (lf 3244369)) (node (node (lf 1302559) (lf 1117018059967332380) (lf 1302559) (lf 1302559)) (node (lf 15235342531) (lf 1053947873035239488) (lf 15235342531) (lf 15235342531)) (node (lf 925797) (lf 122056528871456) (lf 925797) (lf 925797)) (lf 105562444922908)) (node (node (lf 127005875298467) (lf 136347495645224) (lf 127005875298467) (lf 127005875298467)) (node (lf 12175256455500754599946) (lf 1080992560946430036) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577781975) (lf 114361960628286) (lf 16577781975) (lf 16577781975)) (lf 1026920777309929479)))) (node (node (node (node (lf 1106053) (lf 1026922978950807610) (lf 1106053) (lf 1106053)) (node (lf 102816082665643) (lf 8486322023603420708908) (lf 102816082665643) (lf 102816082665643)) (node (lf 6376005711) (lf 1035953265466703962) (lf 6376005711) (lf 6376005711)) (node (lf 3195139) (lf 7674755366246876266558) (lf 3195139) (lf 3195139))) (node (node (lf 774698310208405636) (lf 136348502523994) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 91882494649641645491159056) (lf 7379535399074901999670) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 122609976631495) (lf 1044943974328483848) (lf 122609976631495) (lf 122609976631495)) (lf 3391789)) (node (node (lf 10182981046450943836164) (lf 102260621656092) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35738356244511) (lf 1053944574500307002) (lf 35738356244511) (lf 35738356244511)) (node (lf 131407277777095) (lf 90170020102166) (lf 131407277777095) (lf 131407277777095)) (lf 3375457)) (node (node (lf 14966841503) (lf 100062001020968) (lf 14966841503) (lf 14966841503)) (node (lf 56630687948871) (lf 1026930672914825288) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407411994831) (lf 7453376408669798318116) (lf 131407411994831) (lf 131407411994831)) (lf 117656804573224))) (node (node (node (lf 2483101701) (lf 1035933476472012864) (lf 2483101701) (lf 2483101701)) (node (lf 24741897609229) (lf 7896071249239915102252) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714439) (lf 1080992560946430048) (lf 16040714439) (lf 16040714439)) (lf 3293449)) (node (node (lf 1695879) (lf 1117018061242564708) (lf 1695879) (lf 1695879)) (node (lf 3959840803) (lf 8486403093894271664182) (lf 3959840803) (lf 3959840803)) (node (lf 53332690001999) (lf 91268860657676) (lf 53332690001999) (lf 53332690001999)) (lf 3277119)) (node (node (lf 1319063) (lf 963880277192015900) (lf 1319063) (lf 1319063)) (node (lf 12819325087) (lf 8634103149472806371386) (lf 12819325087) (lf 12819325087)) (node (lf 128108608659657) (lf 7674755344256643710998) (lf 128108608659657) (lf 128108608659657)) (lf 3482023)) (node (node (lf 11476967587) (lf 963875879145439272) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 1053952271081799752) (lf 1646665) (lf 1646665)) (node (lf 132507124957360) (lf 108862791794726) (lf 132507124957360) (lf 132507124957360)) (lf 864785690750451723))) (node (node (node (lf 1105927) (lf 1026930672914726923) (lf 1105927) (lf 1105927)) (node (lf 3288719399) (lf 963864884029325356) (lf 3288719399) (lf 3288719399)) (node (lf 132505178595529) (lf 7305577260705321746440) (lf 132505178595529) (lf 132505178595529)) (lf 3227925)) (node (node (lf 9731940489) (lf 117653515862044) (lf 9731940489) (lf 9731940489)) (node (lf 30239992635415) (lf 1116992771199811638) (lf 30239992635415) (lf 30239992635415)) (node (lf 6913024035) (lf 7231799298206673846292) (lf 6913024035) (lf 6913024035)) (lf 3293511)) (node (node (lf 85232590957989897410068490) (lf 1035945568885194780) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1597507) (lf 105559559405632) (lf 1597507) (lf 1597507)) (node (lf 7181459499) (lf 91270202834976) (lf 7181459499) (lf 7181459499)) (lf 3219847)) (node (node (lf 15369281699) (lf 6443139112) (lf 15369281699) (lf 15369281699)) (node (lf 128106595147913) (lf 131948912263252) (lf 128106595147913) (lf 128106595147913)) (node (lf 8121147479) (lf 104465416306736) (lf 8121147479) (lf 8121147479)) (lf 1080958477897957420))) (node (node (node (lf 13490069641) (lf 117656804606038) (lf 13490069641) (lf 13490069641)) (node (lf 12819226791) (lf 1080958476085837868) (lf 12819226791) (lf 12819226791)) (node (lf 186922681647124) (lf 7453250292487068925960) (lf 186922681647124) (lf 186922681647124)) (lf 3211553)) (node (node (lf 3422740499) (lf 1026915279751708700) (lf 3422740499) (lf 3422740499)) (node (lf 34638576050203) (lf 8412580091001303466042) (lf 34638576050203) (lf 34638576050203)) (node (lf 125909316706469) (lf 114359142055956) (lf 125909316706469) (lf 125909316706469)) (lf 3375445)) (node (node (lf 6375612447) (lf 1080992560946429980) (lf 6375612447) (lf 6375612447)) (node (lf 1613893) (lf 1053947873035288640) (lf 1613893) (lf 1613893)) (node (lf 62129856929895) (lf 8191264183819008819232) (lf 62129856929895) (lf 62129856929895)) (lf 9328820252)) (node (node (lf 1035927981061849222) (lf 136347495694376) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15772246211) (lf 1080981565830021206) (lf 15772246211) (lf 15772246211)) (node (lf 25233924214) (lf 15570862148) (lf 25233924214) (lf 25233924214)) (lf 1053942375476805643))))) (node (node (node (node (node (lf 90117) (lf 1080963975456096310) (lf 90117) (lf 90117)) (node (lf 26940786647049) (lf 1117019159478976552) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663173) (lf 1117010363385905238) (lf 1663173) (lf 1663173)) (node (lf 16577847519) (lf 15570878534) (lf 16577847519) (lf 16577847519))) (node (node (lf 614411) (lf 1026938369496236043) (lf 614411) (lf 614411)) (node (lf 35737416622125) (lf 1080958476085887020) (lf 35737416622125) (lf 35737416622125)) (node (lf 52232641372183) (lf 107761266884616) (lf 52232641372183) (lf 52232641372183)) (lf 3162407)) (node (node (lf 12013707411) (lf 900819985864507420) (lf 12013707411) (lf 12013707411)) (node (lf 105015911276715) (lf 900822186095870010) (lf 105015911276715) (lf 105015911276715)) (node (lf 125909249589412) (lf 1044942875622146068) (lf 125909249589412) (lf 125909249589412)) (lf 3539285)) (node (node (lf 6375596055) (lf 864785690750451752) (lf 6375596055) (lf 6375596055)) (node (lf 125907571876035) (lf 8855464081656258527296) (lf 125907571876035) (lf 125907571876035)) (node (lf 13503521126143666798638) (lf 96768029491236) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 128652189450268))) (node (node (node (lf 1335431) (lf 1116994971498381370) (lf 1335431) (lf 1335431)) (node (lf 129205167055019) (lf 7379535393577343860780) (lf 129205167055019) (lf 129205167055019)) (node (lf 6375989319) (lf 1117019159478976602) (lf 6375989319) (lf 6375989319)) (node (lf 3318163) (lf 1044946177378304068) (lf 3318163) (lf 3318163))) (node (node (lf 81605370723245044590002182) (lf 128651921014880) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 132504104607917) (lf 7379562420672666271798) (lf 132504104607917) (lf 132504104607917)) (node (lf 2040023) (lf 1044949471886704648) (lf 2040023) (lf 2040023)) (lf 3359031)) (node (node (lf 47832447049751) (lf 1080966172666970140) (lf 47832447049751) (lf 47832447049751)) (node (lf 11732417495893935505438) (lf 8412679170193105797178) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 127008828350631) (lf 96767089967126) (lf 127008828350631) (lf 127008828350631)) (lf 3539297)) (node (node (lf 10625756950164884652048) (lf 864793387331960872) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 127007083520195) (lf 8412679177889687191624) (lf 127007083520195) (lf 127007083520195)) (node (lf 16040911023) (lf 8781559996377811468324) (lf 16040911023) (lf 16040911023)) (lf 126453166161960))) (node (node (node (lf 2483200005) (lf 1080969472745799744) (lf 2483200005) (lf 2483200005)) (node (lf 11068262641749675245580) (lf 8633941012189639344172) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 62128917192783) (lf 8855491123045232099428) (lf 62128917192783) (lf 62128917192783)) (lf 3260685)) (node (node (lf 1187857) (lf 1080992560946429959) (lf 1187857) (lf 1187857)) (node (lf 1466515) (lf 1035927976699134006) (lf 1466515) (lf 1466515)) (node (lf 14967038159) (lf 107761535320076) (lf 14967038159) (lf 14967038159)) (lf 3506497)) (node (node (lf 1319049) (lf 1080973869248479260) (lf 1319049) (lf 1319049)) (node (lf 35738356162593) (lf 9150639005135377612858) (lf 35738356162593) (lf 35738356162593)) (node (lf 132506789388489) (lf 7453232287984164061210) (lf 132506789388489) (lf 132506789388489)) (lf 3506547)) (node (node (lf 15235080355) (lf 1053947873035026472) (lf 15235080355) (lf 15235080355)) (node (lf 1477224663142154308) (lf 8855464086054305038408) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 811059) (lf 130853024677926) (lf 811059) (lf 811059)) (lf 963864887317676076))) (node (node (node (lf 1122439) (lf 1080973871060746312) (lf 1122439) (lf 1122439)) (node (lf 7449468971) (lf 1053936877918912556) (lf 7449468971) (lf 7449468971)) (node (lf 1080978823360086160) (lf 7453160220494521352200) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3277079)) (node (node (lf 11879456905) (lf 128649974317084) (lf 11879456905) (lf 11879456905)) (node (lf 105015642841255) (lf 8486529194683838267446) (lf 105015642841255) (lf 105015642841255)) (node (lf 15772475619) (lf 7453205263087864905748) (lf 15772475619) (lf 15772475619)) (lf 3195211)) (node (node (lf 18143888236565) (lf 128649974726684) (lf 18143888236565) (lf 18143888236565)) (node (lf 6644392003) (lf 1116998268757901376) (lf 6644392003) (lf 6644392003)) (node (lf 130857656139946) (lf 7305703374689027883040) (lf 130857656139946) (lf 130857656139946)) (lf 109960223064075)) (node (node (lf 1026915284114751620) (lf 1053959967663112232) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128106595131529) (lf 131948912312404) (lf 128106595131529) (lf 128106595131529)) (node (lf 2040055) (lf 122057602613296) (lf 2040055) (lf 2040055)) (lf 864791193341919286)))) (node (node (node (node (lf 548871) (lf 900822189115768890) (lf 548871) (lf 548871)) (node (lf 32438747504683) (lf 6863008545114027376684) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027366541) (lf 8634112172065223917654) (lf 14027366541) (lf 14027366541)) (node (lf 16510730462) (lf 15570911306) (lf 16510730462) (lf 16510730462))) (node (node (lf 1663115) (lf 9060483162) (lf 1663115) (lf 1663115)) (node (lf 35737416605737) (lf 8855464070661142249516) (lf 35737416605737) (lf 35737416605737)) (node (lf 12618104419007622332438) (lf 122054918258696) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3408169)) (node (node (lf 14161207443) (lf 100062001020956) (lf 14161207443) (lf 14161207443)) (node (lf 104466155454634) (lf 8633977048683239768122) (lf 104466155454634) (lf 104466155454634)) (node (lf 61029808136231) (lf 1044949472692011028) (lf 61029808136231) (lf 61029808136231)) (lf 3391835)) (node (node (lf 12819112095) (lf 94564040146984) (lf 12819112095) (lf 12819112095)) (node (lf 15369543813) (lf 9150620994035402981440) (lf 15369543813) (lf 15369543813)) (node (lf 132507192090831) (lf 114360215797796) (lf 132507192090831) (lf 132507192090831)) (lf 94567060045864))) (node (node (node (lf 1597579) (lf 105562445086784) (lf 1597579) (lf 1597579)) (node (lf 8633913991695816810634) (lf 837764095133827116) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14027448519) (lf 1035953265466703968) (lf 14027448519) (lf 14027448519)) (node (lf 3514795) (lf 1044946177512521798) (lf 3514795) (lf 3514795))) (node (node (lf 1433745) (lf 136348502524000) (lf 1433745) (lf 1433745)) (node (lf 1080969475564880044) (lf 8855301946572114755638) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1558297154224275530) (lf 7010429357724455305228) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3359035)) (node (node (lf 12282224791) (lf 105559156588572) (lf 12282224791) (lf 12282224791)) (node (lf 106115691405471) (lf 1026922976333479994) (lf 106115691405471) (lf 106115691405471)) (node (lf 9076870068535266394278) (lf 111060741341206) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424615)) (node (node (lf 105563922088080) (lf 102261024309288) (lf 105563922088080) (lf 105563922088080)) (node (lf 127008023044291) (lf 109957605965896) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129856716849) (lf 96768163708966) (lf 62129856716849) (lf 62129856716849)) (lf 131950724382760))) (node (node (node (lf 13221568645) (lf 963880277192015879) (lf 13221568645) (lf 13221568645)) (node (lf 97318390243469) (lf 7896107278036934131756) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192721) (lf 9150639029324633423974) (lf 62128917192721) (lf 62128917192721)) (lf 3211535)) (node (node (lf 5435957261) (lf 1117024658043895920) (lf 5435957261) (lf 5435957261)) (node (lf 12013838485) (lf 8412679167994082541622) (lf 12013838485) (lf 12013838485)) (node (lf 193520556818512) (lf 122055186694156) (lf 193520556818512) (lf 193520556818512)) (lf 3195205)) (node (node (lf 32437539397651) (lf 125351037141020) (lf 32437539397651) (lf 32437539397651)) (node (lf 1441187619047604256) (lf 900825484630753344) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1080992019110461640) (lf 108861986488346) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3408249)) (node (node (lf 1351717) (lf 963880277192015912) (lf 1351717) (lf 1351717)) (node (lf 128106595147973) (lf 8855491107652069310536) (lf 128106595147973) (lf 128106595147973)) (node (lf 2023603) (lf 111062083518506) (lf 2023603) (lf 2023603)) (lf 94567060471852))) (node (node (node (lf 1122313) (lf 9060483156) (lf 1122313) (lf 1122313)) (node (lf 11879702699) (lf 8412679162496524402732) (lf 11879702699) (lf 11879702699)) (node (lf 5704933443) (lf 87970057289736) (lf 5704933443) (lf 5704933443)) (lf 3195163)) (node (node (lf 14027202705) (lf 837764092583575580) (lf 14027202705) (lf 14027202705)) (node (lf 855784546461073558) (lf 8855473083357955145782) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15772442787) (lf 7453232284685629177876) (lf 15772442787) (lf 15772442787)) (lf 3342667)) (node (node (lf 1279039888305635348) (lf 1035953265466703900) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 15235326147) (lf 8855401031261475225664) (lf 15235326147) (lf 15235326147)) (node (lf 925803) (lf 108862389141536) (lf 925803) (lf 925803)) (lf 9060024348)) (node (node (lf 56628540203047) (lf 125351037190184) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638012041) (lf 1117018059967332436) (lf 15638012041) (lf 15638012041)) (node (lf 2023655) (lf 1071984266475061296) (lf 2023655) (lf 2023655)) (lf 100064618561590)))) (node (node (node (node (lf 286739) (lf 102263641817146) (lf 286739) (lf 286739)) (node (lf 90068884478223274941366282) (lf 819749696221659180) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 9150666042126304673878) (lf 1695823) (lf 1695823)) (node (lf 135255903944894) (lf 130855843250256) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 9887652990688889487364) (lf 128652189450330) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 62126769446953) (lf 8855491092258906521644) (lf 62126769446953) (lf 62126769446953)) (node (lf 14967038103) (lf 8191237149027105013768) (lf 14967038103) (lf 14967038103)) (lf 3244331)) (node (node (lf 46731190509587) (lf 864793387331960860) (lf 46731190509587) (lf 46731190509587)) (node (lf 1564735) (lf 102261024522298) (lf 1564735) (lf 1564735)) (node (lf 131407277777123) (lf 87970996813846) (lf 131407277777123) (lf 131407277777123)) (lf 3162463)) (node (node (lf 14966579355) (lf 1116987273641295912) (lf 14966579355) (lf 14966579355)) (node (lf 56630687899719) (lf 963880277192114248) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175194319) (lf 7453340379872779288612) (lf 16175194319) (lf 16175194319)) (lf 109960223064104))) (node (node (node (lf 7158066364012550996100) (lf 1026926277217255488) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 9150422824656682041388) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 1053968763756265568) (lf 14966972619) (lf 14966972619)) (lf 3211529)) (node (node (lf 1695883) (lf 1080989262411497479) (lf 1695883) (lf 1695883)) (node (lf 1466419) (lf 900819987072614454) (lf 1466419) (lf 1466419)) (node (lf 53332690034775) (lf 87970325725196) (lf 53332690034775) (lf 53332690034775)) (lf 3522875)) (node (node (lf 10134659209) (lf 1053947873035026460) (lf 10134659209) (lf 10134659209)) (node (lf 12953575583) (lf 1053944574500405306) (lf 12953575583) (lf 12953575583)) (node (lf 9076870067985174806694) (lf 7453340372176197894166) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3285391)) (node (node (lf 2886000675) (lf 1116994970222805032) (lf 2886000675) (lf 2886000675)) (node (lf 8486466154191170060422) (lf 1080973869248626760) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132507191877809) (lf 8781442903887011250214) (lf 132507191877809) (lf 132507191877809)) (lf 819749699509993516))) (node (node (node (lf 11074183301) (lf 109960223260744) (lf 11074183301) (lf 11074183301)) (node (lf 96768634421388) (lf 8633977040986658373676) (lf 96768634421388) (lf 96768634421388)) (node (lf 101553901350691461298454544) (lf 7453115184498247565320) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3326223)) (node (node (lf 3288604689) (lf 105557411561500) (lf 3288604689) (lf 3288604689)) (node (lf 11946721428) (lf 9150548930943806783542) (lf 11946721428) (lf 11946721428)) (node (lf 6913040483) (lf 7453376395475658784780) (lf 6913040483) (lf 6913040483)) (lf 3211591)) (node (node (lf 85231410240267290920763402) (lf 136347495596060) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953567408) (lf 8633977051981774651456) (lf 12953567408) (lf 12953567408)) (node (lf 1925227) (lf 15570518042) (lf 1925227) (lf 1925227)) (lf 3506553)) (node (node (lf 10773348921001831055364) (lf 1053952271081603112) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114912455614601) (lf 1080981565829988436) (lf 114912455614601) (lf 114912455614601)) (node (lf 135255098540210) (lf 1044942877098541098) (lf 135255098540210) (lf 135255098540210)) (lf 1035922481355735084))) (node (node (node (lf 9740205152082650513412) (lf 128651921014868) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11745452199) (lf 1026915279752085548) (lf 11745452199) (lf 11745452199)) (node (lf 14430134419) (lf 91268592222216) (lf 14430134419) (lf 14430134419)) (lf 3391773)) (node (node (lf 3422724115) (lf 963864884028997660) (lf 3422724115) (lf 3422724115)) (node (lf 1107989974220062870) (lf 9150666024534118629430) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1603336999258325028) (lf 107762072190996) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3260753)) (node (node (lf 2214846491) (lf 1053968763756265500) (lf 2214846491) (lf 2214846491)) (node (lf 14161633475) (lf 1080969471202115648) (lf 14161633475) (lf 14161633475)) (node (lf 925741) (lf 130852622024736) (lf 925741) (lf 925741)) (lf 109960223064092)) (node (node (lf 127005875364007) (lf 125351037239336) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175328513094792527882) (lf 1117021358502264916) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577781943) (lf 108864805060676) (lf 16577781943) (lf 16577781943)) (lf 1026920777309929483)))) (node (node (node (node (lf 1138821) (lf 1053944574500093959) (lf 1138821) (lf 1138821)) (node (lf 129204361732267) (lf 8633895976193365557292) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449747535) (lf 1053967664244621402) (lf 7449747535) (lf 7449747535)) (node (lf 3219847) (lf 8781560010671462629438) (lf 3219847) (lf 3219847))) (node (node (lf 139275) (lf 136348770959450) (lf 139275) (lf 139275)) (node (lf 106114751783085) (lf 837769592691966006) (lf 106114751783085) (lf 106114751783085)) (node (lf 122609976631447) (lf 7674755336560062316552) (lf 122609976631447) (lf 122609976631447)) (lf 3178801)) (node (node (lf 1220755) (lf 102261024309276) (lf 1220755) (lf 1220755)) (node (lf 35738356211759) (lf 1080966172667183162) (lf 35738356211759) (lf 35738356211759)) (node (lf 131407277777063) (lf 7453223278585886048278) (lf 131407277777063) (lf 131407277777063)) (lf 3408225)) (node (node (lf 1318945) (lf 1026920777309929512) (lf 1318945) (lf 1318945)) (node (lf 98530627489893313900199942) (lf 1035937872303784008) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407411994799) (lf 7674737337554715590692) (lf 131407411994799) (lf 131407411994799)) (lf 9060483112))) (node (node (node (lf 4630585349) (lf 1053947873035026439) (lf 4630585349) (lf 4630585349)) (node (lf 3020251173) (lf 864785692495446060) (lf 3020251173) (lf 3020251173)) (node (lf 16040845519) (lf 1117021358502264928) (lf 16040845519) (lf 16040845519)) (lf 3326217)) (node (node (lf 1433759) (lf 1053968765970890854) (lf 1433759) (lf 1433759)) (node (lf 3959840787) (lf 8633977046484216512566) (lf 3959840787) (lf 3959840787)) (node (lf 53332690001951) (lf 7453232280287582666764) (lf 53332690001951) (lf 53332690001951)) (lf 3350935)) (node (node (lf 1237129) (lf 109957203165212) (lf 1237129) (lf 1237129)) (node (lf 12819292335) (lf 8855464078357723643962) (lf 12819292335) (lf 12819292335)) (node (lf 136905372803303) (lf 1044946174291296278) (lf 136905372803303) (lf 136905372803303)) (lf 3359091)) (node (node (lf 12013838499) (lf 105559156588584) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453701) (lf 1080973869248675912) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507124760752) (lf 111061815083046) (lf 132507124760752) (lf 132507124760752)) (lf 900814492534374444))) (node (node (node (lf 73735) (lf 1026930675532202056) (lf 73735) (lf 73735)) (node (lf 4228259887) (lf 94564040474668) (lf 4228259887) (lf 4228259887)) (node (lf 16174948553) (lf 7453151213295266594824) (lf 16174948553) (lf 16174948553)) (lf 3277077)) (node (node (lf 10805715085) (lf 6040125468) (lf 10805715085) (lf 10805715085)) (node (lf 34638307581975) (lf 1026920777310273590) (lf 34638307581975) (lf 34638307581975)) (node (lf 15504023779) (lf 7453160227091591118868) (lf 15504023779) (lf 15504023779)) (lf 3342663)) (node (node (lf 86871821664394) (lf 1053959967663112220) (lf 86871821664394) (lf 86871821664394)) (node (lf 4765294659) (lf 1026926274868314176) (lf 4765294659) (lf 4765294659)) (node (lf 61030076604459) (lf 7453232291282698944544) (lf 61030076604459) (lf 61030076604459)) (lf 3416479)) (node (node (lf 11611185285) (lf 125351037141032) (lf 11611185285) (lf 11611185285)) (node (lf 14027399365) (lf 136347495645268) (lf 14027399365) (lf 14027399365)) (node (lf 8121147447) (lf 107763951239216) (lf 8121147447) (lf 8121147447)) (lf 1116987274916986924))) (node (node (node (lf 900799099506311300) (lf 117657073041494) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040452263) (lf 1116987273641672748) (lf 16040452263) (lf 16040452263)) (node (lf 186922681532436) (lf 1044928581165465608) (lf 186922681532436) (lf 186922681532436)) (lf 3244321)) (node (node (lf 5570224147) (lf 1035922479140667420) (lf 5570224147) (lf 5570224147)) (node (lf 32439015923739) (lf 8633941019886220738618) (lf 32439015923739) (lf 32439015923739)) (node (lf 128108474179749) (lf 7453340371076686266388) (lf 128108474179749) (lf 128108474179749)) (lf 3391829)) (node (node (lf 2080595991) (lf 1117021358502264860) (lf 2080595991) (lf 2080595991)) (node (lf 55531042021443) (lf 1080969471202164800) (lf 55531042021443) (lf 55531042021443)) (node (lf 62129856897103) (lf 1044946174962384928) (lf 62129856897103) (lf 62129856897103)) (lf 117656804573212)) (node (node (lf 1035927981531652230) (lf 1053967664244621352) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1053955576127045770) (lf 1117010363385856086) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 25233924214) (lf 130855037943876) (lf 25233924214) (lf 25233924214)) (lf 1053942377691824182))))) (node (node (node (node (node (lf 155653) (lf 1116992772206690358) (lf 155653) (lf 155653)) (node (lf 1333091880732508196) (lf 1080992560946429992) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 13624713357) (lf 8634103164865969160278) (lf 13624713357) (lf 13624713357)) (node (lf 16577847487) (lf 130855172161606) (lf 16577847487) (lf 16577847487))) (node (node (lf 1155211) (lf 1053959969877868630) (lf 1155211) (lf 1155211)) (node (lf 35737416622121) (lf 1116987273641721900) (lf 35737416622121) (lf 35737416622121)) (node (lf 65426780905495) (lf 108860778528776) (lf 65426780905495) (lf 65426780905495)) (lf 3211559)) (node (node (lf 14161191059) (lf 100061195714588) (lf 14161191059) (lf 14161191059)) (node (lf 105015911276699) (lf 900822186498523194) (lf 105015911276699) (lf 105015911276699)) (node (lf 127558718357668) (lf 8781532965983954173972) (lf 127558718357668) (lf 127558718357668)) (lf 3359063)) (node (node (lf 6375858207) (lf 900814488306286632) (lf 6375858207) (lf 6375858207)) (node (lf 15369543875) (lf 9150611986836148224064) (lf 15369543875) (lf 15369543875)) (node (lf 13503521126143398363182) (lf 104464611000356) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 131948911755275))) (node (node (node (lf 1597575) (lf 900825487650652224) (lf 1597575) (lf 1597575)) (node (lf 129205167022243) (lf 837764094328520748) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449731143) (lf 1080992560946430042) (lf 7449731143) (lf 7449731143)) (node (lf 3350935) (lf 1044949475913236548) (lf 3350935) (lf 3350935))) (node (node (lf 1187979) (lf 128649974775819) (lf 1187979) (lf 1187979)) (node (lf 132503030833297) (lf 864791189650931766) (lf 132503030833297) (lf 132503030833297)) (node (lf 2040009) (lf 1044957168468213768) (lf 2040009) (lf 2040009)) (lf 3408183)) (node (node (lf 10256632915856606773254) (lf 900825483422728220) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11732412989545260630046) (lf 8486466146488078221370) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 135805726941383) (lf 7453277321781414592534) (lf 135805726941383) (lf 135805726941383)) (lf 3457381)) (node (node (lf 10625756967207516225552) (lf 900822184887795752) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 127007486189767) (lf 8486466154184659615816) (lf 127007486189767) (lf 127007486189767)) (node (lf 8855513644349823500462) (lf 8781587017975575740452) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 128651921014824))) (node (node (node (lf 4630683653) (lf 1116998269764829248) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292645) (lf 8855301941074556616748) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192777) (lf 9150639028225121796196) (lf 62128917192777) (lf 62128917192777)) (lf 3293453)) (node (node (lf 1140957193) (lf 1080992560946429963) (lf 1140957193) (lf 1140957193)) (node (lf 12550856883) (lf 1053942375477051446) (lf 12550856883) (lf 12550856883)) (node (lf 14967038111) (lf 108861046964236) (lf 14967038111) (lf 14967038111)) (lf 3522881)) (node (node (lf 87970997764232) (lf 1117002666804314140) (lf 87970997764232) (lf 87970997764232)) (node (lf 175926223028272) (lf 9150666026733141884986) (lf 175926223028272) (lf 175926223028272)) (node (lf 136904835899593) (lf 93468823470106) (lf 136904835899593) (lf 136904835899593)) (lf 3539315)) (node (node (lf 12013887651) (lf 1080969471201902632) (lf 12013887651) (lf 12013887651)) (node (lf 1477220814650114056) (lf 9150611991234194735176) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1666396739890462770) (lf 96768432144426) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 963864887586111532))) (node (node (node (lf 1237127) (lf 1117002667811340360) (lf 1237127) (lf 1237127)) (node (lf 4228243495) (lf 1080958476085788716) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 1044917586049024008) (lf 1728595) (lf 1728595)) (lf 3293463)) (node (node (lf 14026940553) (lf 131948911853596) (lf 14026940553) (lf 14026940553)) (node (lf 105015642841239) (lf 8634103147273783115830) (lf 105015642841239) (lf 105015642841239)) (node (lf 15504007363) (lf 7674584206371291693076) (lf 15504007363) (lf 15504007363)) (lf 3244363)) (node (node (lf 18143888236557) (lf 125351037239324) (lf 18143888236557) (lf 18143888236557)) (node (lf 13356277955) (lf 8412679173491640680512) (lf 13356277955) (lf 13356277955)) (node (lf 130857655943338) (lf 8191147090228696973344) (lf 130857655943338) (lf 130857655943338)) (lf 117656804573195)) (node (node (lf 30239724216359) (lf 1080981565829988392) (lf 30239724216359) (lf 30239724216359)) (node (lf 15638077641) (lf 136347495694420) (lf 15638077641) (lf 15638077641)) (node (lf 16712130791) (lf 15570698288) (lf 16712130791) (lf 16712130791)) (lf 900819990092513334)))) (node (node (node (node (lf 155659) (lf 900822189384204346) (lf 155659) (lf 155659)) (node (lf 32438613270563) (lf 7084369473998944649260) (lf 32438613270563) (lf 32438613270563)) (node (lf 1712269) (lf 9150621006130030886998) (lf 1712269) (lf 1712269)) (node (lf 16510730430) (lf 130855440597066) (lf 16510730430) (lf 16510730430))) (node (node (lf 1155085) (lf 9328918618) (lf 1155085) (lf 1155085)) (node (lf 62125695672361) (lf 9150611975841031946284) (lf 62125695672361) (lf 62125695672361)) (node (lf 14967038163) (lf 15570370568) (lf 14967038163) (lf 14967038163)) (lf 3457321)) (node (node (lf 12013756563) (lf 1026920777309929500) (lf 12013756563) (lf 12013756563)) (node (lf 104466155454618) (lf 8855337977568157040698) (lf 104466155454618) (lf 104466155454618)) (node (lf 13208400242012121219142) (lf 84672461881366) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3440987)) (node (node (lf 14966595743) (lf 94564442800168) (lf 14966595743) (lf 14966595743)) (node (lf 1026930679425286276) (lf 8855491103254022799424) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132507192090799) (lf 122056797306916) (lf 132507192090799) (lf 132507192090799)) (lf 100064618266664))) (node (node (node (lf 1335443) (lf 105562176700480) (lf 1335443) (lf 1335443)) (node (lf 8633913990596238000266) (lf 8412553061706957799468) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14966989007) (lf 1053967664244621408) (lf 14966989007) (lf 14966989007)) (node (lf 3547567) (lf 1044949476047454278) (lf 3547567) (lf 3547567))) (node (node (lf 1695889) (lf 1035953267681312868) (lf 1695889) (lf 1695889)) (node (lf 1080961229026328720) (lf 9150449851752004452406) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1558297154224275482) (lf 7453151215494289850380) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3391803)) (node (node (lf 14429905047) (lf 105559559241756) (lf 14429905047) (lf 14429905047)) (node (lf 12953575611) (lf 1080966172667232314) (lf 12953575611) (lf 12953575611)) (node (lf 8781695141208057757862) (lf 114359276273686) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3457383)) (node (node (lf 1335331) (lf 1026922976333217832) (lf 1335331) (lf 1335331)) (node (lf 127008023109831) (lf 1026930672914874440) (lf 127008023109831) (lf 127008023109831)) (node (lf 1657386792661942320) (lf 7453277330577507614758) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 136348502523944))) (node (node (node (lf 10000375941) (lf 963880280480464968) (lf 10000375941) (lf 10000375941)) (node (lf 96768634470564) (lf 900814489514475564) (lf 96768634470564) (lf 96768634470564)) (node (lf 12396644407632502259728) (lf 9150666050922397696102) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3244303)) (node (node (lf 2214731785) (lf 1117024658312331376) (lf 2214731785) (lf 2214731785)) (node (lf 1458340) (lf 8486466144289054965814) (lf 1458340) (lf 1458340)) (node (lf 193520556818464) (lf 15570403340) (lf 193520556818464) (lf 193520556818464)) (lf 3227973)) (node (node (lf 50031738724379) (lf 126450682986524) (lf 50031738724379) (lf 50031738724379)) (node (lf 175926222913568) (lf 900825485033406528) (lf 175926222913568) (lf 175926222913568)) (node (lf 1117020816129425608) (lf 111061009776666) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3424633)) (node (node (lf 55528357437477) (lf 109957203165224) (lf 55528357437477) (lf 55528357437477)) (node (lf 110514274869385) (lf 9150639012831959007304) (lf 110514274869385) (lf 110514274869385)) (node (lf 1859795) (lf 114360618450986) (lf 1859795) (lf 1859795)) (lf 94567328907308))) (node (node (node (lf 9740061023700435124228) (lf 9328918612) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11879702695) (lf 8634040091381441675308) (lf 11879702695) (lf 11879702695)) (node (lf 6107619411) (lf 7453205256490795139080) (lf 6107619411) (lf 6107619411)) (lf 3244315)) (node (node (lf 1204243) (lf 864785690750451740) (lf 1204243) (lf 1204243)) (node (lf 1107989974220161190) (lf 9150620988537844842550) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8634112179769926238370) (lf 7674593213570546450452) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3178833)) (node (node (lf 1279039888305635340) (lf 1053967664244621340) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 13624729795) (lf 9150548936441364922432) (lf 13624729795) (lf 13624729795)) (node (lf 876645) (lf 111061412429856) (lf 876645) (lf 876645)) (lf 94567328481308)) (node (node (lf 88858040197222780681601030) (lf 128649974726696) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8560226109437932765320) (lf 1053968763756265556) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 2023639) (lf 108864402407486) (lf 2023639) (lf 2023639)) (lf 100064886997046)))) (node (node (node (node (lf 548883) (lf 102263641866298) (lf 548883) (lf 548883)) (node (lf 90068884532267570048622602) (lf 819749696624312364) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436465227) (lf 125351037239386) (lf 5436465227) (lf 5436465227)) (node (lf 3162371) (lf 15973810286) (lf 3162371) (lf 3162371))) (node (node (lf 9887652997286160605194) (lf 131950455947354) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 91880723694654925561987088) (lf 9150638997438796218412) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16577650887) (lf 1044942874816839688) (lf 16577650887) (lf 16577650887)) (lf 3260715)) (node (node (lf 46731190509573) (lf 900822184887795740) (lf 46731190509573) (lf 46731190509573)) (node (lf 35738356244535) (lf 1026922976333430842) (lf 35738356244535) (lf 35738356244535)) (node (lf 128108608643271) (lf 7305631311597431685142) (lf 128108608643271) (lf 128108608643271)) (lf 3318163)) (node (node (lf 12819095703) (lf 864791188308672552) (lf 12819095703) (lf 12819095703)) (node (lf 47834057990211) (lf 109957203263560) (lf 47834057990211) (lf 47834057990211)) (node (lf 16175194287) (lf 7305793448880598712356) (lf 16175194287) (lf 16175194287)) (lf 109960491499560))) (node (node (node (lf 872488965) (lf 1026926274868150283) (lf 872488965) (lf 872488965)) (node (lf 26941055131661) (lf 7379562415175108132908) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 1080990361923141728) (lf 16040714443) (lf 16040714443)) (lf 3227913)) (node (node (lf 1302663) (lf 1080989263955099748) (lf 1302663) (lf 1302663)) (node (lf 3959873587) (lf 900819987475267638) (lf 3959873587) (lf 3959873587)) (node (lf 53332690034767) (lf 7453205258689818394636) (lf 53332690034767) (lf 53332690034767)) (lf 3211583)) (node (node (lf 1237141) (lf 1080969471201902620) (lf 1237141) (lf 1237141)) (node (lf 12819325111) (lf 1080966172667281466) (lf 12819325111) (lf 12819325111)) (node (lf 132506789404901) (lf 7453367393773962166294) (lf 132506789404901) (lf 132506789404901)) (lf 3309935)) (node (node (lf 6644129827) (lf 900825483422728232) (lf 6644129827) (lf 6644129827)) (node (lf 8486466157489772093574) (lf 1026930672914923592) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 132506789224625) (lf 104464745218086) (lf 132506789224625) (lf 132506789224625)) (lf 837764098019508268))) (node (node (node (lf 13221666949) (lf 1026930672914726919) (lf 13221666949) (lf 13221666949)) (node (lf 1433647) (lf 8855337969871575646252) (lf 1433647) (lf 1433647)) (node (lf 14027448521) (lf 81372987424776) (lf 14027448521) (lf 14027448521)) (lf 3178773)) (node (node (lf 5436088337) (lf 109955994943516) (lf 5436088337) (lf 5436088337)) (node (lf 1343636) (lf 1026920777310224438) (lf 1343636) (lf 1343636)) (node (lf 7181492323) (lf 7674755338759085572108) (lf 7181492323) (lf 7181492323)) (lf 3227975)) (node (node (lf 85232590831888008332066826) (lf 117653784674332) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953567392) (lf 8855337980866691924032) (lf 12953567392) (lf 12953567392)) (node (lf 7449960523) (lf 7674737332057157451802) (lf 7449960523) (lf 7449960523)) (lf 3539321)) (node (node (lf 11611185315) (lf 1080973869248479272) (lf 11611185315) (lf 11611185315)) (node (lf 15638012103) (lf 1117010363385823316) (lf 15638012103) (lf 15638012103)) (node (lf 2023543) (lf 1044943976610185258) (lf 2023543) (lf 2023543)) (lf 1053936877918584839))) (node (node (node (lf 9740205152083120300038) (lf 131950455947348) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 12819226795) (lf 1035922479141044268) (lf 12819226795) (lf 12819226795)) (node (lf 117661905731730) (lf 7453232278088559411208) (lf 117661905731730) (lf 117661905731730)) (lf 3522845)) (node (node (lf 5570207763) (lf 94564040146972) (lf 5570207763) (lf 5570207763)) (node (lf 9076653868811560468630) (lf 7379562422871689527354) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 128108474425541) (lf 108861583835156) (lf 128108474425541) (lf 128108474425541)) (lf 3293521)) (node (node (lf 2214846487) (lf 1080990361923141660) (lf 2214846487) (lf 2214846487)) (node (lf 15235375299) (lf 1116998268757950528) (lf 15235375299) (lf 15235375299)) (node (lf 827437) (lf 7453340377673756033056) (lf 827437) (lf 827437)) (lf 109960491499548)) (node (node (lf 819750800901554310) (lf 128649974775848) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12175328519692063694858) (lf 117654187360342) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16577650871) (lf 111063828348996) (lf 16577650871) (lf 16577650871)) (lf 1026920779927552054)))) (node (node (node (node (lf 1204357) (lf 1053944576715079738) (lf 1204357) (lf 1204357)) (node (lf 102815948431523) (lf 8855256905078282829868) (lf 102815948431523) (lf 102815948431523)) (node (lf 5302214727) (lf 1080989262411497562) (lf 5302214727) (lf 5302214727)) (node (lf 3227907) (lf 7453376426261984362564) (lf 3227907) (lf 3227907))) (node (node (lf 253969) (lf 125353386082400) (lf 253969) (lf 253969)) (node (lf 132503030849709) (lf 8412553067204515938358) (lf 132503030849709) (lf 132503030849709)) (node (lf 122609976533143) (lf 8191264170624869285896) (lf 122609976533143) (lf 122609976533143)) (lf 3211569)) (node (node (lf 1220741) (lf 1026922976333217820) (lf 1220741) (lf 1220741)) (node (lf 35738356211743) (lf 1116994970223018042) (lf 35738356211743) (lf 35738356211743)) (node (lf 135805324288199) (lf 91269531746326) (lf 135805324288199) (lf 135805324288199)) (lf 3440993)) (node (node (lf 53330676293663) (lf 1053942375476805672) (lf 53330676293663) (lf 53330676293663)) (node (lf 98531217785703672605851654) (lf 1053952271081701448) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943823) (lf 8781541981979301953572) (lf 16040943823) (lf 16040943823)) (lf 125353386082344))) (node (node (node (lf 1409392645) (lf 1053947874981527616) (lf 1409392645) (lf 1409392645)) (node (lf 3020251149) (lf 864785692898099244) (lf 3020251149) (lf 3020251149)) (node (lf 1712209) (lf 1117024657037197408) (lf 1712209) (lf 1712209)) (lf 3178765)) (node (node (lf 1695903) (lf 1080990363466727526) (lf 1695903) (lf 1695903)) (node (lf 1499315) (lf 8855337975369133785142) (lf 1499315) (lf 1499315)) (node (lf 52232909938767) (lf 93467883945996) (lf 52232909938767) (lf 52232909938767)) (lf 3375425)) (node (node (lf 10805747849) (lf 1026930672914726940) (lf 10805747849) (lf 10805747849)) (node (lf 12819292319) (lf 9150611983537613340730) (lf 12819292319) (lf 12819292319)) (node (lf 132506789404873) (lf 87971265249306) (lf 132506789404873) (lf 132506789404873)) (lf 3391859)) (node (node (lf 15235063971) (lf 105559559241768) (lf 15235063971) (lf 15235063971)) (node (lf 40136939708425) (lf 1117002666804510792) (lf 40136939708425) (lf 40136939708425)) (node (lf 1085498367650955440) (lf 114360350015526) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 94567060373548))) (node (node (node (lf 188423) (lf 1035937874518523976) (lf 188423) (lf 188423)) (node (lf 7449485359) (lf 94564443127852) (lf 7449485359) (lf 7449485359)) (node (lf 14027399313) (lf 5903633718300100444168) (lf 14027399313) (lf 14027399313)) (lf 3162391)) (node (node (lf 11879456909) (lf 6442778652) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503578662) (lf 1053942375477149750) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15772459235) (lf 84672327663636) (lf 15772459235) (lf 15772459235)) (lf 3408201)) (node (node (lf 102265185853578) (lf 1080981565829988380) (lf 102265185853578) (lf 102265185853578)) (node (lf 5033730115) (lf 1035933474257272896) (lf 5033730115) (lf 5033730115)) (node (lf 131407411962027) (lf 7674593220167616217120) (lf 131407411962027) (lf 131407411962027)) (lf 3383707)) (node (node (lf 15369347237) (lf 128649974677544) (lf 15369347237) (lf 15369347237)) (node (lf 114912455598217) (lf 125351037239380) (lf 114912455598217) (lf 114912455598217)) (node (lf 7986798679) (lf 108863462883376) (lf 7986798679) (lf 7986798679)) (lf 837769595309211702))) (node (node (node (lf 106507) (lf 117656804655190) (lf 106507) (lf 106507)) (node (lf 16040583343) (lf 1026915279752134700) (lf 16040583343) (lf 16040583343)) (node (lf 1761367) (lf 96766150443016) (lf 1761367) (lf 1761367)) (lf 3277089)) (node (node (lf 5570256915) (lf 1053936877918584860) (lf 5570256915) (lf 5570256915)) (node (lf 1414164371814629418) (lf 8855301948771138011194) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 127558718603460) (lf 7305793440084505690132) (lf 127558718603460) (lf 127558718603460)) (lf 3424597)) (node (node (lf 4228112411) (lf 1117024657037197340) (lf 4228112411) (lf 4228112411)) (node (lf 55531042054213) (lf 1116998268757999680) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129856897071) (lf 91270471270436) (lf 62129856897071) (lf 62129856897071)) (lf 117657073008668)) (node (node (lf 26940786663461) (lf 1080989262411497512) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027415749) (lf 1026938369496318038) (lf 14027415749) (lf 14027415749)) (node (lf 3080313) (lf 111063962566726) (lf 3080313) (lf 3080313)) (lf 1080963973643681799))))) (node (node (node (node (node (lf 286725) (lf 1116992772475125814) (lf 286725) (lf 286725)) (node (lf 1333088032240467976) (lf 1117021358502264872) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1663117) (lf 8855464093750886432854) (lf 1663117) (lf 1663117)) (node (lf 16577716415) (lf 114362765934666) (lf 16577716415) (lf 16577716415))) (node (node (lf 1269899) (lf 1080981567373705302) (lf 1269899) (lf 1269899)) (node (lf 62125695688745) (lf 8486529189186280128556) (lf 62125695688745) (lf 62125695688745)) (node (lf 12618104422856248672326) (lf 111059801817096) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3227943)) (node (node (lf 10403111059) (lf 963870381587218460) (lf 10403111059) (lf 10403111059)) (node (lf 105015911211163) (lf 8412616119798322495546) (lf 105015911211163) (lf 105015911211163)) (node (lf 1892455) (lf 7674755343157132083220) (lf 1892455) (lf 1892455)) (lf 3490135)) (node (node (lf 10805829787) (lf 94563637493800) (lf 10805829787) (lf 10805829787)) (node (lf 15369576645) (lf 8634112159970596012096) (lf 15369576645) (lf 15369576645)) (node (lf 132507192090855) (lf 108862657576996) (lf 132507192090855) (lf 132507192090855)) (lf 136348502523932))) (node (node (node (lf 1204363) (lf 900825483422728203) (lf 1204363) (lf 1204363)) (node (lf 6862972516324592599178) (lf 7896044227642150830124) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449862223) (lf 1117021358502264922) (lf 7449862223) (lf 7449862223)) (node (lf 3449251) (lf 1071984267817238596) (lf 3449251) (lf 3449251))) (node (node (lf 1187975) (lf 131950455947360) (lf 1187975) (lf 1187975)) (node (lf 132504104607889) (lf 8412580088802280210486) (lf 132504104607889) (lf 132504104607889)) (node (lf 16644751560) (lf 1071984263790706696) (lf 16644751560) (lf 16644751560)) (lf 3424567)) (node (node (lf 10256777031044682629126) (lf 105558753935388) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106115691405495) (lf 8634040099078023069754) (lf 106115691405495) (lf 106115691405495)) (node (lf 135805189808295) (lf 107762206408726) (lf 135805189808295) (lf 135805189808295)) (lf 3359079)) (node (node (lf 12953329823) (lf 102260219002920) (lf 12953329823) (lf 12953329823)) (node (lf 127008023060679) (lf 8634040106774604464200) (lf 127008023060679) (lf 127008023060679)) (node (lf 1974385) (lf 93469628776486) (lf 1974385) (lf 1974385)) (lf 128652189450280))) (node (node (node (lf 9463472261) (lf 109960223162440) (lf 9463472261) (lf 9463472261)) (node (lf 97318390292621) (lf 9150449846254446313516) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750363153) (lf 9150666049822886068324) (lf 53331750363153) (lf 53331750363153)) (lf 3326221)) (node (node (lf 2214731789) (lf 1080992562758418538) (lf 2214731789) (lf 2214731789)) (node (lf 12550824099) (lf 1080963973643927606) (lf 12550824099) (lf 12550824099)) (node (lf 122609909481630) (lf 111060070252556) (lf 122609909481630) (lf 122609909481630)) (lf 3547567)) (node (node (lf 1269787) (lf 117653516222492) (lf 1269787) (lf 1269787)) (node (lf 175926223028256) (lf 900825484228100160) (lf 175926223028256) (lf 175926223028256)) (node (lf 136905372803273) (lf 7453277323980437848090) (lf 136905372803273) (lf 136905372803273)) (lf 3252619)) (node (node (lf 15235113123) (lf 1116998268757737512) (lf 15235113123) (lf 15235113123)) (node (lf 114912455614661) (lf 8634112164368642523208) (lf 114912455614661) (lf 114912455614661)) (node (lf 2023651) (lf 7453277332776530870314) (lf 2023651) (lf 2023651)) (lf 94564040146951))) (node (node (node (lf 1368199) (lf 117656804573268) (lf 1368199) (lf 1368199)) (node (lf 7449468967) (lf 1116987273641623596) (lf 7449468967) (lf 7449468967)) (node (lf 5839167571) (lf 84671522357256) (lf 5839167571) (lf 5839167571)) (lf 3326231)) (node (node (lf 11879587985) (lf 136347495235612) (lf 11879587985) (lf 11879587985)) (node (lf 105015642742935) (lf 8855464076158700388406) (lf 105015642742935) (lf 105015642742935)) (node (lf 15504007331) (lf 91269397528596) (lf 15504007331) (lf 15504007331)) (lf 3260747)) (node (node (lf 15944730714125) (lf 126450683084828) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624713411) (lf 8486466149786613104704) (lf 13624713411) (lf 13624713411)) (node (lf 129207784521898) (lf 104464342564896) (lf 129207784521898) (lf 129207784521898)) (lf 9060483083)) (node (node (lf 56628003282983) (lf 1117010363385823272) (lf 56628003282983) (lf 56628003282983)) (node (lf 14027399305) (lf 1053967664244621396) (lf 14027399305) (lf 14027399305)) (node (lf 16712130775) (lf 8781532981377116962864) (lf 16712130775) (lf 16712130775)) (lf 100064618512438)))) (node (node (node (node (lf 286731) (lf 102263641767994) (lf 286731) (lf 286731)) (node (lf 58827831877675) (lf 7379517379178834346028) (lf 58827831877675) (lf 58827831877675)) (node (lf 1613965) (lf 8855491115348650704982) (lf 1613965) (lf 1613965)) (node (lf 16510599358) (lf 122059750096976) (lf 16510599358) (lf 16510599358))) (node (node (lf 80999653353768227677749252) (lf 125351037190151) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62126769446957) (lf 8855473077860397006892) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430134471) (lf 130851011411976) (lf 14430134471) (lf 14430134471)) (lf 3162411)) (node (node (lf 14161240211) (lf 1053942375476805660) (lf 14161240211) (lf 14161240211)) (node (lf 104466155389082) (lf 9150485882748046737466) (lf 104466155389082) (lf 104466155389082)) (node (lf 13208400242012121219110) (lf 7453178242589612261398) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3490139)) (node (node (lf 10671579287) (lf 1026915279751708712) (lf 10671579287) (lf 10671579287)) (node (lf 56629748359235) (lf 9150639008433912496192) (lf 56629748359235) (lf 56629748359235)) (node (lf 16175194343) (lf 15570599972) (lf 16175194343) (lf 16175194343)) (lf 102263641554984))) (node (node (node (lf 1597587) (lf 105562445135936) (lf 1597587) (lf 1597587)) (node (lf 8633913991695749628042) (lf 8633913990591875072044) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040730831) (lf 1080989262411497568) (lf 16040730831) (lf 16040730831)) (node (lf 3383707) (lf 1071984267951456326) (lf 3383707) (lf 3383707))) (node (node (lf 1302667) (lf 1035953267949748324) (lf 1302667) (lf 1302667)) (node (lf 1080969475564880016) (lf 900819986669961270) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1558295504352788506) (lf 7453160222693544607756) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3440955)) (node (node (lf 7896026205551422750854) (lf 1026926274868150300) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953575607) (lf 1026922976333529146) (lf 12953575607) (lf 12953575607)) (node (lf 9076843046387410583718) (lf 122055857782806) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3162479)) (node (node (lf 2617548835) (lf 1053944574500093992) (lf 2617548835) (lf 2617548835)) (node (lf 7896134315035445444742) (lf 1035937872303833160) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132507192074449) (lf 8191147093527231856678) (lf 132507192074449) (lf 132507192074449)) (lf 819749693805658119))) (node (node (node (lf 11074117765) (lf 109960223211592) (lf 11074117765) (lf 11074117765)) (node (lf 96768634470540) (lf 900814489917128748) (lf 96768634470540) (lf 96768634470540)) (node (lf 12396716465226540187664) (lf 9150666053121420951658) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3260687)) (node (node (lf 3288473609) (lf 94560953106460) (lf 3288473609) (lf 3288473609)) (node (lf 1458324) (lf 8634040096878999814198) (lf 1458324) (lf 1458324)) (node (lf 193520556703776) (lf 7453340366678639755276) (lf 193520556703776) (lf 193520556703776)) (lf 3293509)) (node (node (lf 50031738740763) (lf 128649974677532) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691323553) (lf 8412616123096857378880) (lf 106115691323553) (lf 106115691323553)) (node (lf 1117024664621465800) (lf 114359544709146) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3449251)) (node (node (lf 10773096719422698307588) (lf 109957605818408) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14027399367) (lf 9150666034429723279432) (lf 14027399367) (lf 14027399367)) (node (lf 1859763) (lf 122057199960106) (lf 1859763) (lf 1859763)) (lf 1026915279751708679))) (node (node (node (lf 9740205138888510980100) (lf 125353386082388) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12819243183) (lf 8855401020266358947884) (lf 12819243183) (lf 12819243183)) (node (lf 5839151123) (lf 90169080578056) (lf 5839151123) (lf 5839151123)) (lf 3277083)) (node (node (lf 1543675923) (lf 900814488306286620) (lf 1543675923) (lf 1543675923)) (node (lf 1107989974220161174) (lf 8855491097756464660534) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1876069) (lf 7231889370199221420052) (lf 1876069) (lf 1876069)) (lf 3211601)) (node (node (lf 1279039888305586188) (lf 1080989262411497500) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 14161600707) (lf 1026926274868363328) (lf 14161600707) (lf 14161600707)) (node (lf 876589) (lf 114359947362336) (lf 876589) (lf 876589)) (lf 102263909990428)) (node (node (lf 88859811084653856798556166) (lf 131948912263208) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 1117019159478976596) (lf 1663051) (lf 1663051)) (node (lf 2023607) (lf 111063425695806) (lf 2023607) (lf 2023607)) (lf 100064618610742)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102263910301754) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884532267569981440010) (lf 8412535047308448284716) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465223) (lf 128649974775898) (lf 5436465223) (lf 5436465223)) (node (lf 3187075) (lf 7453376422963449479230) (lf 3187075) (lf 3187075))) (node (node (lf 11611021453) (lf 131950724382810) (lf 11611021453) (lf 11611021453)) (node (lf 91882494582086001678942224) (lf 9150666019036560490540) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430036119) (lf 7453376393276635529224) (lf 14430036119) (lf 14430036119)) (lf 3309867)) (node (node (lf 1243008891726479364) (lf 963872580610506780) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 35738356244527) (lf 1035930175722389562) (lf 35738356244527) (lf 35738356244527)) (node (lf 128108608643239) (lf 7453205264187376533526) (lf 128108608643239) (lf 128108608643239)) (lf 3342687)) (node (node (lf 14966579351) (lf 900819985864507432) (lf 14966579351) (lf 14966579351)) (node (lf 56630687883331) (lf 109957605916744) (lf 56630687883331) (lf 56630687883331)) (node (lf 16040943847) (lf 7453367401470543560740) (lf 16040943847) (lf 16040943847)) (lf 9060384808))) (node (node (node (lf 1409359877) (lf 1026926277485690944) (lf 1409359877) (lf 1409359877)) (node (lf 3288703019) (lf 864785692092792876) (lf 3288703019) (lf 3288703019)) (node (lf 14966972615) (lf 1117019159478976608) (lf 14966972615) (lf 14966972615)) (lf 3260681)) (node (node (lf 1433735) (lf 1080989264223535204) (lf 1433735) (lf 1433735)) (node (lf 3691405347) (lf 8412616117599299239990) (lf 3691405347) (lf 3691405347)) (node (lf 53332690034719) (lf 90169349013516) (lf 53332690034719) (lf 53332690034719)) (lf 3244351)) (node (node (lf 10805764233) (lf 109956800512028) (lf 10805764233) (lf 10805764233)) (node (lf 12819325103) (lf 1116994970223116346) (lf 12819325103) (lf 12819325103)) (node (lf 136904835916005) (lf 7453376400973216923670) (lf 136904835916005) (lf 136904835916005)) (lf 3457393)) (node (node (lf 11208532131) (lf 105558753935400) (lf 11208532131) (lf 11208532131)) (node (lf 8486466157489704943750) (lf 1035937872303882312) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132507124957392) (lf 107763280150566) (lf 132507124957392) (lf 132507124957392)) (lf 864785695515344940))) (node (node (node (lf 13221798021) (lf 1026930675263766600) (lf 13221798021) (lf 13221798021)) (node (lf 3288719403) (lf 9150485875051465343020) (lf 3288719403) (lf 3288719403)) (node (lf 16174948559) (lf 7231790284410349322248) (lf 16174948559) (lf 16174948559)) (lf 3195157)) (node (node (lf 5436219409) (lf 5637472284) (lf 5436219409) (lf 5436219409)) (node (lf 1499191) (lf 1080963973643976758) (lf 1499191) (lf 1499191)) (node (lf 6913024067) (lf 8781559983183671934988) (lf 6913024067) (lf 6913024067)) (lf 3260743)) (node (node (lf 85232590957989897477251082) (lf 1026938369496236060) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953452704) (lf 9150485886046581620800) (lf 12953452704) (lf 12953452704)) (node (lf 7181459531) (lf 90170691190816) (lf 7181459531) (lf 7181459531)) (lf 3187075)) (node (node (lf 125905692565667) (lf 1117002666804314152) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490512009) (lf 125351037190228) (lf 13490512009) (lf 13490512009)) (node (lf 8121147495) (lf 8781541985277836836906) (lf 8121147495) (lf 8121147495)) (lf 1053936880133685292))) (node (node (node (lf 13490004101) (lf 136348502523988) (lf 13490004101) (lf 13490004101)) (node (lf 16040452267) (lf 1053936877918961708) (lf 16040452267) (lf 16040452267)) (node (lf 186922681647172) (lf 93467615510536) (lf 186922681647172) (lf 186922681647172)) (lf 3178785)) (node (node (lf 1812127763) (lf 94564442800156) (lf 1812127763) (lf 1812127763)) (node (lf 1531963) (lf 864793388674187322) (lf 1531963) (lf 1531963)) (node (lf 128108474425509) (lf 111060607123476) (lf 128108474425509) (lf 128108474425509)) (lf 3342673)) (node (node (lf 4228128799) (lf 1117019159478976540) (lf 4228128799) (lf 4228128799)) (node (lf 8338874188302428700867) (lf 1026926274868412480) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1957999) (lf 7674755349754201849888) (lf 1957999) (lf 1957999)) (lf 9060384796)) (node (node (lf 1035923583015338118) (lf 131948912312360) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893198019) (lf 1026938369496268886) (lf 13893198019) (lf 13893198019)) (node (lf 2039929) (lf 114362363281476) (lf 2039929) (lf 2039929)) (lf 1053942375476805639)))) (node (node (node (node (lf 1597573) (lf 1080966172666970119) (lf 1597573) (lf 1597573)) (node (lf 129204227498147) (lf 9150404810258172526636) (lf 129204227498147) (lf 129204227498147)) (node (lf 6375989323) (lf 1117018059967332442) (lf 6375989323) (lf 6375989323)) (node (lf 3252619) (lf 8191246189211708604484) (lf 3252619) (lf 3252619))) (node (node (lf 385041) (lf 126452897726560) (lf 385041) (lf 385041)) (node (lf 132504104607919) (lf 8633913996089433210934) (lf 132504104607919) (lf 132504104607919)) (node (lf 9076798001593970114710) (lf 1044946173351772168) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260721)) (node (node (lf 1237015) (lf 1035930175722176540) (lf 1237015) (lf 1237015)) (node (lf 34638576148527) (lf 963872580879171642) (lf 34638576148527) (lf 34638576148527)) (node (lf 128108608413863) (lf 7453232285785140805654) (lf 128108608413863) (lf 128108608413863)) (lf 3490145)) (node (node (lf 53330676293661) (lf 1080963973643681832) (lf 53330676293661) (lf 53330676293661)) (node (lf 98531217821735768226848774) (lf 1080973869248577608) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16040943791) (lf 7674755351953225105444) (lf 16040943791) (lf 16040943791)) (lf 125353654517800))) (node (node (node (lf 2483134469) (lf 1053947873035026443) (lf 2483134469) (lf 2483134469)) (node (lf 26941055082509) (lf 8412580083304722071596) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412361) (lf 8855473108646722584676) (lf 53331750412361) (lf 53331750412361)) (lf 3195149)) (node (node (lf 1695919) (lf 1080990363735162982) (lf 1695919) (lf 1695919)) (node (lf 1532083) (lf 100062001266742) (lf 1532083) (lf 1532083)) (node (lf 12913153249393488019486) (lf 96766418878476) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3408193)) (node (node (lf 1319061) (lf 1035937872303685660) (lf 1319061) (lf 1319061)) (node (lf 7084410014100092207262) (lf 8855473085556978401338) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 136904835915977) (lf 90170288537626) (lf 136904835915977) (lf 136904835915977)) (lf 3424627)) (node (node (lf 11476983971) (lf 1026926274868150312) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453641) (lf 8486529204579442917448) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506722107568) (lf 122056931524646) (lf 132506722107568) (lf 132506722107568)) (lf 94567328809004))) (node (node (node (lf 319495) (lf 1053952273028038728) (lf 319495) (lf 319495)) (node (lf 3154468903) (lf 1026915279752036396) (lf 3154468903) (lf 3154468903)) (node (lf 16174948497) (lf 82472499068936) (lf 16174948497) (lf 16174948497)) (lf 3211543)) (node (node (lf 14026940557) (lf 125351036780572) (lf 14026940557) (lf 14026940557)) (node (lf 11437512784544503578646) (lf 1080963973644025910) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15369789635) (lf 7231817312605183361044) (lf 15369789635) (lf 15369789635)) (lf 3457353)) (node (node (lf 102264984453258) (lf 125351037190172) (lf 102264984453258) (lf 102264984453258)) (node (lf 6644342851) (lf 1053947873035190336) (lf 6644342851) (lf 6644342851)) (node (lf 131407411765419) (lf 93469226123296) (lf 131407411765419) (lf 131407411765419)) (lf 9060024331)) (node (node (lf 125905692565637) (lf 136347495596072) (lf 125905692565637) (lf 125905692565637)) (node (lf 15638012101) (lf 126450683084884) (lf 15638012101) (lf 15638012101)) (node (lf 7986798647) (lf 111062486171696) (lf 7986798647) (lf 7986798647)) (lf 837769595577647158))) (node (node (node (lf 221195) (lf 1026938369496236039) (lf 221195) (lf 221195)) (node (lf 1450033) (lf 1035922479141093420) (lf 1450033) (lf 1450033)) (node (lf 52232641470487) (lf 8781442887394336833544) (lf 52232641470487) (lf 52232641470487)) (lf 3195173)) (node (node (lf 10134659219) (lf 1080958476085461020) (lf 10134659219) (lf 10134659219)) (node (lf 1414164371814629402) (lf 900822185693216826) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 127558718603428) (lf 7453367392674450538516) (lf 127558718603428) (lf 127558718603428)) (lf 3473749)) (node (node (lf 6375596059) (lf 819749693805658152) (lf 6375596059) (lf 6375596059)) (node (lf 11953940559313576148996) (lf 8486529200181396406336) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 61030076833839) (lf 7453232293481722200100) (lf 61030076833839) (lf 61030076833839)) (lf 9328869404)) (node (node (lf 22542605918217) (lf 1117018059967332392) (lf 22542605918217) (lf 22542605918217)) (node (lf 1712331) (lf 1053959967663194198) (lf 1712331) (lf 1712331)) (node (lf 16712130793) (lf 114362497499206) (lf 16712130793) (lf 16712130793)) (lf 1080963975187660854))))))
set_option maxRecDepth 524288 in
private def p26535 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c6a190cd431a3e01740be8da905f2036412d83210d261d1c3308f651e35001e0038dee897b18c43ab868f046e084a003c4bd1b5a36a463a8d431a3e3d9400343218102021410b8215036208c476f8d7e81471a4c34887470eb2198432580a3024d001e0be80cf00b60be4040825b1e36197433186610eae1ccc3a38631000e1a5435b821505160c82003c05b0102199438a8697000e085a25ecf65097931e61a18322897b099425e8c691a8e343c06782011ec512f6132807f02fa31e40be8265097a371a1dbc069076d31e617c81b3064b085c34887590d6a0c9225ecd2118f208047b441cf847e073a051c4bd01453dae33782169ed3033c3444f118b121842337cf110cdd3d9e6ef8201190d3d966dd82db1a553d8e0c086888dd71aec37546698eae19a27b0c18901813d7e0db81e29def3bdc10b4e3d811238f27aec063009201ea7adc4370a653d6629e807a8c9f193c0514f2d80be3cb27abc3d900f53d560758f53885a03027a8cee30125196e399865a9e9f0efc7a6c5ab089d3cf636886308c4b016c04186251e793d2e7398532800f001c0364eb784be3ada371c7590dc53d2615280c09dab028c76a812687f7022c1fd4f47878211327a2c2170026054a7a1c0ad055d3d0601a80929e7f3bc43494f3d882a016c1b083bf07393cee376844e8ca7194c0514f3980b6049a79bc315034139262648e489e6b3bc43784f33870a140a324c64901451cf63ad873d0b893cc62da82ae9dbb016c0ff803900d90c8617c83209d7f1324229468980b6199438a868903da004c0038ebe8ccb016c31c86651db91ae639986b89e5f16d4156461f8146187c0d24f2d81ee05ec04082f905b6054c78d8f2b9dae19b2794c35b082e3b0e00b80a31d861862793c7150d2d3b160448ec48d9b1d1c36646db8d761b6a771cee301453c9632580a29c93028c2298e490c913c8e01b805b019a058c03786578cae045a790cf0706993c7e02d80c5011e01bc78ecef10c813c6e07b812484230be41084f1988da12cc2564eaf80ce3aba78bc08104213c56102868d0ea13c4e145834c8d5b1d6c3564f118e661a52787c6f70d76191a786c6970e2a1912785c0dd04960aa2784c08501ba092c76f4f078e9a1b02782c26d03e91a3639c868c9e0704e424f462b8c561c02757c26d1d5d3c0673c84cc8e171d6c38546bd9dae1a4a355c6ab0eba1af23a6c74f0e99194632880a29dff044416746fb8eb61bea317c3450c5e1aaa77ec0db1da5195e32b87590c653bee21780c09dc303647704eb3815202bc7594ef984263bde0518ec30d213bd63ab868e8d0f1d1c3434ef38cf63bc63a386349ddf058c0d04eeb80be08047754eed8eba1aaa34ec6910d3a0a5a775c03700d918fe3ac863e8d371a6c14b4edf809e0262342c08100be06cc76f82130d0a3ba63ac86909dcf017c76f4ee582e6059405180911dc719243ab863c9dc3021402380988c4b1b6c05186250ca5193632680a28dab1d1c36a4edf836607ba76ec06d000a049272ac0491ca91a763ac869c9db7022c214c42901813b6676a80a28d431a840514ed78e8e198276ac6610e8e1932350c64f1cda0492311c6230d413b4e0428eb29da31d5c32e461780ba185a767c06d1d6b028c75a86309d9b1ccc3374ecb86820682764c17b02491a0e3ab86829d8f1d643354ec5837208ba368c7570da13b0e3ac864a9d830d0420981a10146187e75a867682bb021c0ae461b81520aa230bc0f701461924325864d0c2e186c30f86770cd619840d181550966049a75fc12500da19743ab86309d7b068408b86791d771d6432b422b811208aa75cc6230d1108ae13a822a82c3021c0b04eb7836607b20b0c10702c11a6e051869b1d6b1d5c3244eb3809a0262758c06704f23abe0db81f48e6f019c13c81b703ed18a6314873687bb012c1ee4ead810e0582354c58f0c1918b631686a8838707040e185d29d5711e42fdc7010bf618ae31587528d7b1af41a34ea9825a0bc2753c5d70bf13a960a6816a9d173a2c35546278e9a189c36083449d47066c1ab44878bba0e4c2434ea1857a0b3a74fc71f0c561b0c1a34e9d9cc600ca317c62f0d793a6e26684670e3a1bf423c4e9985262a2a74bc1b9009e078a74ac34705be3a4e35e86a38eba1a8a748c2bf059d1cfe39f85c49d1f117c2dd46fd8e9e1bf2746c5e30c191c263ae87089d171d743a44e898c4e1a9c16f4e87895a1714386874f0e7d3a162438e838df21c163ae8704853f0a9c14f80c09d03071c13b82289cff09d41134e7d8bf239ee2658e798e9a1d3c38e4e7788ce11da73ac30d062202240dc8275045139ce045843106da0fea24ec437032e12742634e7180d20ec42f883ae9cdf1b5c736c7330cc539ae1d88e698a2a14742e94e67857e0b32732c0b3017200ca731c1bb037a174a730c06908620eba72fc43b0181397608284749cb710b472cc18d098d1c4e3ab87129caf029c05a81aa9cab018c1f4807a9ca710b42314e51855e393e05d81aa9c9b018c071807a9c97018c1f1807a9c931d5c3764e47823607540194e438856390a1eec06301ca0f7403d4e4588560f4c1d74e4387a6118a720c47108e617441668e3f83c207640194e3d84ee08aa71dc1bf044d38e62ec85fa821f043c0ad4e378bb617ea71ac2b5062a0bf2719c4b308da12aa718c1e90409) (q (ReplayFast.packedGroup 6 0x34c6c48441015602a406f8e071c1619ac036807500760efc6fa8dfd0d0b13ec740466b81a6020412c805f0d391106100811f097a01340b984411df61a12220c201023e3bec22044bd897a33da1f1ce0707a637f21cac3950282011c06c8cf7008a01ec70583e31be90e563358f391c8a36ec1ca82311dc119ae02380d91c8a05cc0698dbb0366020412c805f0cd633dc0fe80f100f6362470583e91a420f647038df51e5237f279cc1331a550e5602f80d3010205cc12c81b304263ba479284130d263b5c07b81270c3a11f41ca83591bfa347c79c83ae9c8708e47214f4189ee174a72acf41022d38ee01a80c51c7538a638487190995387601a806c9b5310ac1d74d359cda005a342c0d30366017c12b808104261a143498ee90a0e3bc476b8f2500da01d4209800500760ee41c8840b1a6a38746d4872e8d3b18c431b86390c9207b433e862306823952220c17301a606cc02f82570102084c34284410d263ba42838d391de23b5c79280f700ea1cbc2098391077211f41da8e288883095c04082130d3a1a4c7748ef11e4a110403a4f419da2195279dc6491e753cfe35985c49e73034c12b808104263ba47928e07082e37f41ec8e0a8cd7011c7228dbb000e3bec06981730366017c12b80810d0a084c34e86951dd23b3433e8f2519ee15ec0b180f11c1a068c0aa86090cd53cae0938f2b02a93c8e38a85829dbf3b7c19f4eeb8cb6005a722cdbb1c8a3bac6b681b31e4604f47b34f2384ae331c67b82350192059c01e8e3a9dd735b406d81fd0366017c12b80811ece36247058047027a04dc03d8c791a4233dc69583d91c0e37d4078817b1bfa035c0228f289d6f0afc18841ed83661a0c77a81ed042e0b5c17b833e9c8b3bac75b80cf1b7606cc12b8cc7046a00d47224eeb9dd635b2337c1530cde085a78fc2f702a53bae75b8eeb1b753c6e77880709e1b10e4782c36507613bae09f8eeb009e036c0d9825719ee1adc3188ef504263bee11880989dd73624772c0cf04ae08cc7234edf84fa182a75bceb71ad93b2601e8167011d3afe22d85be8d3b095c34e82129d6f050c6434e8186ca0f2c1c64e7f8dda1132735c4fb07191c1e38387409cc3023c3208659022d39560d284430531394631685c49c9b0d941c64e47836200e4722c2131e7e01b2721c03f036238ee0478f0d0425371e1b583690ba536b60bf86488caf195c03642f382ce0bca6d4c47d07690bce078832485d70bac2e582f28147060c051461782fe185a347c2610d1d1d7603e8f508eb7031c772475980d239aa3abc0d71e9d189620e86248e9f0474723432584c20c92108c08104211d1e0688f468e8b106475f474381e23c8a39fc07d1e3d1ce60738e508e6b018c7ac473380d23d5a397c1751e711cb603e8f408d0b097c342407180b601c2036c05b00d901ce02d807280df016c037407580b601d20a9c07f02a507b602f81ec812701f404942138102084a0aac07f02a9056603f8158873b01841ce408f80fa023a1f9c08307e50e6e030839a874301841d0439f80c20e7a0abc07f02ad07be02f81ee824f0174093412980ba04a2092c05d02490fc604183f087eb020c1fa409180fa024204ac07d0129085e0408216842b020410a472b8e9e1cfa390c74f0e551a9e3a786a68d331d6c34c46738eb619ca30ec7470c3919663a386588c931d5c32446158eae1852370c7570e5d1b1e3ab86e08d8b1b1c36246b38d8e1aca33ac6c70ce91c7e390871e8e1f1c8438747078e421c1a380c7210e011c9e39c872c8dbf1ce436f47258e721c92310c75d0c411c5e3ae87268d771aec38b46f78d761bda38ac7150e691a0638a86808cfb1ccc33e46198eb21862365c7590d9519fe3ac867e8b8b1d142e247418e86171239dc7410b89188639d85c4802f188400b461d8c3a005a30cc619002d185630a80169aff017c75b4d5b81ee0174764466582e619926a3c0671e09350e0448e809a4b022473f4d2180ae392a68fc0691c89343e0728e4299d703a472941f580ce07d20fcc06703f107de03381f683f7019c0fd422f811208ba113c089044d08a6044822899c7022471d422d811208b21d8c069076104be032812e8133021404c407b80c601ea087c087021d056e043815a82bf021c0af43b380d20eca1dac06907690ebe03483ae996b0db47304cad8092393263cc0e51ca931d613e8efa800f001c6f746b58cf6068225ec0d3036601fc12c84bd1dd51a4662d816718a5001e0038dde8ccb01fc078816302a5001e0038dca8c6b13a40194007800e36ec6a681b30102096c0be82f9042e1a443ac86b518f235b2003c08104b619940038dbb036604c431a87470d26085c17c8d4c8c6b18d46438cf70d6f033c77546659bbe001c6dd8dcb026e199234bc69702ca058c6564697996a059c671468f81020be410b86970e2a19141928005011d19966a681b304b6199419280f10ce304cc67b466b896a3822332c1330cc735b40b18cf6864b02040be82f91ed6054a190c0810cfa19e439987590d2a19ac7a24007800e37bc1908d471b5a371c692807f02fa0be413281b305b60c92190c3210cc6096c6d48d431a3e32ec040817d05f203dc11a82150d2e1c54338815302ca059c6ad813d19d50c8619086639b9635340d9808104b60be410b86930cc31d1c330865d9a56192e0be805f05b6) (ReplayFast.packedGroup 6 0x367c09e8da28147028c6a642f3806a0f0416bc06f02933c7404840a39bde001c6dd804d014607fc08c825f03660be410b86951e4e3b34322814905ae3bec0028091198d0b5e3378cc6829336ec12f81b305f2085c3498ed70c96001c02680a303fe04640a481311a5505261798cc682333c246c440a3809a36ec12f81b3000e0b5c08f83e302fa028c667803500da18c43198ef50c7e085c0a48090814705f46bb825f0366020402f80a31dfa33ec078803700da18c431986831dea185475d8d7f1dce085c26b85df05f6052408c846b0b8a18b416f43e3800e36ec02682d704be06cc1f48697042e0be4667803500da18cc31f83e319f604c46ba816501211a5e12f808100be1a4c7748ef10d0e3c9403680751dce104c01d803507720e442838cd11e0a334a1f4c0071b7601341f48dee8d133a4c1a2465781e200dc0b1865687d3097c0d9808100be0be410b86931dd23c2477886871e4a3b7403680751dce104c01d83b90722141c6cb8f051b310f8e0b3809085e70bcc67b42d784be06cc1f18d3305f2085c3498ef11dba01b468d803505ad0f8e12f83e90d120b6c6f742d79e1232ba051c2310496391c6c9404d9b76001c0268d4d0146038c64340a38146321a09ecee908363c92051c26f014604f416b81950cde04cc1f181731ad90f8e12f8e4300c606cc040805f1b1201246b683e30cee06841a082a904623a0410987831dd203042098f2487c7020477a86490426104c11880c100521e0c1ca81e285af04f412f866f1c860b5c0cc8d2b1b1232b46b6825f01020f8a16bc13d0cde018c16b81410d710b5e34b826f04be06cc040805f0182104c3248f250cee3ba410b821305ee08c416b82a91d96345a35cce810f051a3e26e84fc8cdf05946b6413d869e09bc12f81b3027a0aa411882131e4e19147648cf682af059c09e8cf681471a3c0518157198d185e2c4856482af0654137825f0366017c6b6817302ad028e66386970d7234ac6b6804700f60214031826f04be06cc040805f01ee19bc17b82d703323824051821304620ab422d87330c2d0b5e12f808100be0304209864d1dae356c16b8c531ad90f8e70486170832108c1f14c5381823b0419f46b99ada058c0a08cf681471a5476680f70146055234bc17302f6345a347c1370d1d19c6695818b069e09bc12f81b302f603dc33782f7067e0b5c3388d5a8d1f062c1378d2b04be06cc02f817b02ae331a338c65f05523ba4118821282af018c04080851dc2030411884131df101366dd825f0366001c02680e301ba039c6348c9118da314c6bb82f902ca19bc79480050c7a0242026cd4d1b7606cc02681570d2219c4648823d0d1d19c66f781b305e63cb43384691811a097c0d981650d2e31b46ba82f9042e1a4c76b864b0266345a0abc1b3064a055c64882f31e5a1ae20abc1571bdd110e13885b10559055e0d982f31e5a055a192c08d04be06cc0b3832119221a4417c82170d263b5c325813118c50c866f7825f03660be410b86931dae192c0abc137027a336a026cdbb04be06cc040805f000e01342218d77064a32446298c6d05f23cb40428321042e318c0d186951dd201947668f2502ae104c25a8c9d032e12740608c9704e2109465043259b7637bc0d983251e5a03c4338c6711a55110e0268dbb0366110c64883251e5a03c435ccc630262316a191cdef03660c940788cf6809b001c6dd825f0366020402f804d19ae35dc1918c9118a60be404282170d263ba476b8f250c96104c63180650182065c64e8419081a326a191c25f036633546bb825f0366020402f8ee10462084c7748f25064637bc0318085082603040d9825f1dc208c410986931dae011c35c82af08b601ea35cc64b0d72065c6838133083234240b18d788e67106470346b9808e34e420b8d370e6634ea191c1b304be3b8411882130d2a1ae46bb83411bde097c17c832299af01346dd825f0366020402f84431922314c17c817d010a085c3498ee91dae3c94325841318c619760328f60888736ec12f81b30886333c17c82170d263b5c3258137195d110e12f81b31dc208c410986931dae04dc32e8dee87d305f40bd8d32809b36ec0038ef7009a321c12f81b300be110c1f48cd59eae333a1f4cd7704e20204770804704620a7403d8d0f04260c3c2b283e91dd23c9466a82f91c36109470b4cd595f62ccc0cf8d7a888709c412f81b300be110c66b8cd4888735dc138825f0366020402f8ee104620a74109830f0aca1a4c7748ed71e4a110c6834d7782fa05cc6ba44438836386c17c8b4108862cca683ce191aee192c0b18d390266341a026c25f03660a6c0268ccf18a63d5e34b82f90266085c6578f518d263b5c325404d9dc20264636804d02c6316a77bc0071c9e0a6c6638ee1190d335e0408ccf19ae0be40be841b1ded3d3e131864c9e8f16d42314f4583320cfa794c2f904c219a477a8efb0026085a77dc2f902fa054a772c32b01813a062b385cf059d397e13781991ea911060cc84409c8b138c2b34ddf86b60e6a63ac58b0181001e0038dde8d3b06540328c748cd7068c048863f0cf1001e0038dca897b371c1c6444184fa397a1cac4dd0acd001e6a68dbb03660964003823504263c9c32280c91c8a059404a40079a9a331c7228dbb000e0e5464384bd088204d46954441897a01341008ee502e6))) (q (q (ReplayFast.packedGroup 6 0x1cf426885670fae155c2ac8dca8f0711a43e44771810a022469d4651811602242b78575103a0e5440c45858b0a1c54328476f8ee21e0a2e0c46908f1047e057876f023e3d84013812f0bda128c3c4880711360ad40a682ff0d621c3c41785c10bbe12b446084b10c16165c2c788c90ad62332417c76f1ec2047c0578027025e128c3c48807056a20bc44d4f618626009c0578f61025d047e0578027025e047c1898f618bda124c3074f49849e02c47a44f59810a093c7a4c0a5055d34ee0ee82509127021404482a3049d047e09a811e8ee30534449411f8ede1dc408f8d3b0bb60ad47a448c78116022430b47d98fb2231c2b987d68fb315ac2b787d89a77022c042808910121ecc12782a310063a042b587fa826304c41aa47e38fc615c42b688c68fc722c42b588b68ee31dc43f18085011220243d9824f04fe33061a28cab8d821dfe3a685fc8ee31dbc08f808501120ad42ed877f0ee20b7c35286a70d5a1b0471a834504fe08dc127876c8eff02bc058833f0ede32ac660877e9957176c15a882f823e34ea3f6c3130c1d1f7e2ed8f488eff1dbc3bf87ed0bb60ad408f80b1015e021419f882f062a1f7c16f8cab05fe3d5e35686a49e930b7c2fc862d8c5a1d52744ccad06ad34ee0a682ff1d121aba404c08b011215bc2ba88090ff5330609887ed0efe33044174809872a1fd23efc5db056a0c5474a476f8ede1f7c01380af025e047c40484a31046176c09a81390bf21d243518f491a760b7a7a4c2b3059d35262c485ba9957058c0b28caa901320243ef80af01620cfc66080af014a06aa660c0851a92330418a8f48998333040b28d669e9335240428817033e32cc0b3813519c135260438d3d1a92067c18a88169e7309cc0df81f69a8f039c79c81b71a8e17cc13682a9069e0af4167813105dd3ce61368f30838f07140e385d29e6306dc0fb4f2d80be06bc30a45c586ca1712794c0f71c113c2e041841f0c913c1e0c88f05860e3ab277ec55304513bee0c580c09df3039c77bc18d01813b8621c83b49db309ac1228ed58372089a769c05709793b2e70c80c1010e0c42337c66f07353b2621c860a9d8312441b8860b0a420ec275cc035012139e625483f09c973b3432180909c8f09bc19f4e4384de0aa271dcf1d011d386e06884151c11386604482750181385e13c81f4860b04341828eac9c1b18643194e0980ba3b526fac057006537be2728da38be6174a6d0c2a1012e093a6cfc5ab0531366624b8d97831e041c0974d93892235fe21b83b49a7310c469c4d7b82ea3b6409442b199a2132a155c2b101560aaa6bcc46708f135de2f485410c0135d60808eac9a9b19cc38d4d3b86260d5269cc36d076134de2e785029a6707741694d2b8a8613f268dc2bf05a5345e2fa82ee9a131bf423b4d07857a0b4267dc5f5025a0bba67bc2210621336e26e856099af1c6c2654cd59cf217e2669c4e10065334638d871d0df61d3423c85c10bf1333e27084df0065331e14e8f48995f16540604ca19e0e0d1a64ec2a306ad326e1108562992f0884648c2bf061531b615185ba98d306e41144c6380fe01f40b6c19f02d9316e78c870d18a71d342fc46d988d212ba0f7c5ed0c25003e02f86d90daa3ae4326800f03dd1cee04184210c911cce04280db01811ae61b283c9075d1a5e28787270e751a5607481aa8d233b4431e468782d2023a33dc4e30ac119c601d83bd073a19be79e806e82c3063c0b04663898e19862f6860c8caf043415f8eac8c97038c31ac04b1c9514960c082db02490e3e249812e864b078c16082ce8647032c0208092864301241f5807a842f13ac31a4157805e040c08283b70233148429285d2813717bc305404d86e20dbc2e940079b9635340268157018a331c0268157019a001c09f8d6c800f01340ab8007013603346b6818b069e030c0d5409b82ae36ec0038119009a055c068809b013e36ec7038cf701e200dc6f781b300be0be410b86931de21a1c30e80731dce0d641dc838f0a0e37f421583b082af35340268dbb000e0c841918c8702ae331c0638d6c82af04dc0618cc702ae19c2191cc870186011c0a18d6d00f603541f38e0686430c841918dbb190e37bc7968f38864336ec0268323190e027c08883210d2204cc32543218642321a191cdbb009a027c1918663064a192c09b8c868c9706cc32b81b31922318c17c864b0d7a085a32bccc71dc208c410986930cc237ba09ec5930c15028e15e82cc809b372c6dd8007009a04f405143e981d63cc209ecd4d027a05c40b98d6d01ce07b61a781aa827b097c0d9808100be04f40f681ff198e3624705803507d202b407380eb1ada381c0b282f31c7637d4118805709f6078c018875b0836105c7068dfd0a3217161e583b087d309bc04083e90ca2193c793867d042608c41548341069e35b4235c16503410fa613783e9055e16d42d88e07083638321f4c03504de0d041a78d6d02ca38ec0d082310cf60ab477885b500de381c21f866a83db04f40f643e3883219220f6c1b304be1a5c109823d198d04f609e81ed023307fc08c41ed84be07b431881b31dea084c1188d6d07c6195c67b43e381ba3b4a17dc065032a03020f6cedd023104f6137825f069e062c17d863103da07fc09e42fb869e09bc76e813d81ba097c0d9808100be3c2c15482af1b4208c42da85b10426) (ReplayFast.packedGroup 6 0x1f40418c51080a321a091c26704b2323c2d88c7c824333740918f6d02421d041dc80b7014e01a40338063004a00643dd8c851b723dd41c685410a8a0abc69d47bb877202dc053806700c6009400c83bf077631cc641838d0a82151427d82af1ec91d061dc806900c6009400c84a310fa1eec29d85410e811eee3cd8831016e029c0348063114e0abc1498c7d077e37723a0c89f071a0e4c380cf751909048674a87bd1eda1294251884d0bc2211c23388530e021d8c66e806900ce01940318059004a00643c987d30a7615043dd8857071a07a42698db918e634746db839701a204843a0803b056e383403747d382463db474a87bd094a1e4c251884d0bc2211c2338853104a1c042ff8cdd016e029c034806700ca0abc43082931b56348c6f187ff05b20b6c3a0854b1bb2134430485328f87018c646470180ca018c380871f1af21334088819b0289048e0918f6c8f7b12943f247bb894a21720e6c03b00de0dfc3658632824732f40918cdd094602e405a80670ffe131c6df412399ba1294405802500320e3405c80b500d2018c25181230a76218443a88b506fa131c64983bf1c3d048e2518123022212940e68857115a220467e886e839b048c09f84a5101607344308c9d0aea1eea0e6c123027e128c0888cdd094a202c0128019071a01a403180230f8621c44338875072632743cb81e30f7a07346ca83c118e11f0e443837d08f61be43828c9d0fa615d43e18467090d1f4e2ba87d29017337440588bd8ae22272405c4a5088a202a091c4a502463374012801918b2315c1c685370a82128c45e8445110e21d245ec06910fa227c1c98cf4910f22f44438cfd88ce121c7418d7898b3048c032806310a6211c2518145109a066c74d412398b2129466e8069004a0064091853b0a6e0e347ba8861101715c442b41238bfe316409184a519ba01a40128019197a1ffc1c68f751e35048e03284a3094a00dc66e80d100d2019c02c8d1d1b7236fc20b83bf0ec6211c037884d197a3bc423384850fca048c1678e910c9a0acc2e7880b063e36d416e86090d4a14cc6e1873d0a12217262cc0b9016a018c25184c71915315e0348c57077e0f0467e4c5780d2018c62c83bb18ad3dbe7b787969eeb0efc1e08df28fff1ffc2a2879a9ee717a43004f71877e38027b6c5e30c0115162a285410f2611143d44e958bd239123ffc5370a823a547b684450ffe07a445e467186b619c274ac5370a8a3a527b7c87103d21f9a7b6c7ef03d2227a7b5c7ef113e07a43cd4f6980d2019c2c785309ecf09141544f6598de07f463e4f6380ce018c6398dab040635f27b0c20103fe360a78dc7931d2b1f940f4885c9d270774743cd37059939160338065057a0bc266ec5e3094a128c3008dcb19b937ee03480671b9f136c2974dcb817202d42634d4580d2018c64281ff1b0d34ee0348063190a08046ee4d0988ce338624384cb0e0a1c6266ec60b1c1e1f3605c80a70f9932f60338065065e0baa004c6370dae0efc1cd800900dd003e12c800e919b05ec0be8e9491833a4c1a348bf889a3c6c37848bb8d9a1b92458ce65076122be21c83b09137138c2b448978bde1832446c03f04c606c411c861d0d26084a43dc25d0192193238ac1c303e91ba61f985810e2a1ba2434c47106eb0dd42e9482f81b201ea40ecca10bf91c3e37e86c08d631ac438784ac90330ad40a68e869013163c403c5eb0c15200e2fa85d28ff717bc197860e8feb062c70c47c589b61f123e4c383071200ca3dfc08b011239123d5cdfb191e0ef4702479f8ca21dc43cf47a798e636dc1de8db88f3f19443cf87a70bc61e7a3d3c8930c0212942a5479f8ca2224c3cf87710a911e8e6d38dbb0ab6370a3cfc0b1005207d432888930f3e200c3d587b5117d1e7e3288893011602243df87a3072a15c43cf47a38f4602cc05887a70b4a15e470a47bf8ca2224c05980b1011602243df8dd11c161f242d288bb0ab638523e4c08b01120e542b888ae8f7f02c401481f50ca2224c059808b01121ed43df85a5072a15c43fa47bf816200a40fa87b51c2a022c04485770af215943fd47b583d237023b7c5e50a7e18023b6cd231b560b6c6ec46518eda19443da476d8ede1db43ed87bf0ae623323e2c53909f91efe3b7876d0fb615bc3df46a98bd61aa23dfc8c711911e0627f85cf05991df611f8cbc8edb1db43c084a30ef91e063df876d094602cc057808710f6131c3c047bf8eda178c3df84a3011602240428601096200ac00d8885094a0e541c6860b0fae10423dfc7bf0f92128c3e247c98112021c10784a30efa05346a247bf894621ea3d9c5a50c151de62f286008edb178c23e80b3015e131c043876d0ef221b43df88688f0305346a8476d8f661db4252860108fa02cc05784c7056a022c04284670f92201c3c0888d029a183c30583130fae0bfc20886af06f23422403c47d016602bc26384b30c16201c2b98896900f1f5c04580850056006c2a0838d08211f5e05980a50f9b16bc23147c9810a332c05280891b9e08d46f184430c151db623e80b3015e131c04387cd0eda1f243dfc14d096635423d9c8090f651e0e269850c8edf1e0c3b785730ade15d445b88c711611dbe0458089072a0214043856f0ede351411e8cb08f071ecc3df82b50bb61e0a3c4cce119ba05946544783811602242fc874b0f06)) (q (ReplayFast.packedGroup 6 0x1094285825d04020a5c773858104623bf46e441d380d2380c62e80690772003c01b8cdf00ca34a414c8dff01a2019c6dc805903a638040c1841903da377467482590d6e21bc31841ed98ba003c03280691a5203bc1dc803719be0a646ff80d103a638040c18419069602d405381ec869701940348d2900ce36e402c82eb1bda099416d87610d41074e03483b918ba003c01b8cdf00ca34a414c8dff00ce36e4258812103a622ac34a834b06260b6c17587ee869701a46ee819b1bda0d3c4188cab06951a5662e800f00d20ee401b8cdf053237fc25881d300ce33946dc429980d202e405a80a7081a118c3e68cc50b4e221c2da8e05018a01b46ee825d0c72188c14c83410d2933be71083c11c5933b60ba8d2899d301a40338d3b1b71217623385d910ba17e266fc00f0222337603280630289099e133825f1bad31760348063190921d60b48874916b02040d9861890eb031c048466b82d219aa158c5970a65003e05c80a707723174231800f10ea0ac4034806700ca018c02c8c8518e6317c6418423191a060c241835b0f9a16d43d58c7d0a160e8436d88b5081a314262ec00f10ea01a40318c8519060eec64448b580fa09640648652801f01a4033800f1b7222d4007806919ea04fc6b548b58172337405383b908c6169c62e803b001e21d4158806900b2066c066817918b2221c3e685b500da381445a8631084e099c3b3864899bb31741e0800f00d237fa638c23f01253176007887500d237ca27ac4db09f9003e1df83bd0562108c43a83b90172029c034806700c6016462e8183090622b462c8db708c61f342da87ab1bb6142c0678201001e13d262ec0651a4d315e032806302f2060c62e488b9116194a62ac20f1c69225631585fc8ecb03343b2488b8d7612fa43ac2b100d210242018741112a21d467a8dff1bfa352c254813f111613246b5489580c61d042018409191231546438c67095204fc44584c918d521d61dc87410806102415884b100d201941df8d2d1c0e353c70884830952232c166887910d717442e5849e90bb18ac23b480b833e133a3b2c0f710e91a6e21180590306120c3b284f5819e080412c86491c1218c4002806c889335bc1df8d6a85630ac409088ab112a112444f85d70bf21d2c37d869b077a13d234dc063191a0ac409088ab0892227c2eb85f90e961bec44a83b900ce018c639850b191e1f3464483bb09eb11ec4354449912a0ac409087670d360ee405c80a700d2019c032806300b2009400c885d18ae33746388c8b18be129c09f838d08fa17c4635853509ea118c45385331912112420b880b0c12320266ec2b1112a315c42e83b90172029c0318c83077632242318535113a0df44354c578f86217609083b90172029c034802500320efc62b8c591c22118c253885d0719315e1df83b90172029c03380250032315c1c688cb0a6a118c3cd8dbd03fe362a62bc3bd077e0ee405c80a700d2315c23188ac98af01a4033879b115a36dc2da8c56912b1a6c66e8121077201a403184a7027e32147ba889499bb0ac41dc806900ce36e470188cb1a8a1e6a34dc69b00d233d234dccdd077e0ef434d8d0b0812340a34dccdd077a0ac41dc869b19bd3396100879a99bf0ee41de83bf1a02337c4658ce499bf019c67681ff0f3521d60b2887499bb018c62a4cd98bf2188631087488ed313d4271889d0b0b15b445142b180c60ac42c28c54801b1b5c36a8e6d0c9a00340934585856201a40318c8503a639ec09081d30562336403180b9014e0ee46448463191a16d463e80d300ce31cc3e68c8f0a16109409185a700ca317c0ba80590bfa1da42c24cd980c604fc6354c9389b613fa638c06700c631ca3adc787033e2112374c5510a9e136c281453180fe1d6a296c5310b8e14b234dc0b9014e118c2da87cd00ce10246748d0519e2033c100869b07fe33fa34dc06719d2142c133842500ca336405c80a708c6169c05b80b500b20084011808306c21ba42a9855b19de08a4118869b02f6056c66f42b183a601a41588cf919ea0ef42048cf2856304fc15883b90242129a62ccdf9077a380a45ac06900ce019402c83bd007636e46948d6b1bba099c066817500da18c431986390e7618fc3118dfd053210040cf8091198922b66ff8871877a37da158c1d30772019c0128019112a0ef41588dbd1ade37dc70880cd071a232c2778d8b007221c2158c3bd077202e4053806708c60ac445685b5116a232c6db8c578402376a465c025003239aa45acf611ec522b62048df88563074c09087ad05621e5a007c00f00220e8244ac47d0172029c03480651bfe34a46b58463019a1d046a580f70e5e39b431b888700da00d401d8cc5081637ca443c06900ce36e469d85b51c05074e1dc806900ce018c0128019088e1ef46428db91eea380c1c684ef09f635146c380391dba06bc0e9488188fa129a43ec4fb0496078a43ac07d006a0244320863d1de23b5c324806d03ca0492438c1af03fe3b740e9c6330cfe074a437c75f0c91217629a85f11bf5202e16d82651af51ef6222812107761ef446585fd0e961bec43a847708d222523dec3bf00c61ef464647ff8bd63da23dec3bb077e018c3de8c828fa70d841f847bd877e10fc22383b90242019c0328063094e11f46398c5f0a8a048c3a08c670f7705ec7944741816a00840ad454580c6) (ReplayFast.packedGroup 6 0x11c471f4fcf817e09dc7e5477f8efe1c327e6c43b098d3f2e33084c70c213f261498a349f8f11c47414861801e21827e2c3130f793f0e38686fd03d93f063e484fc8a030e242804fbf851e0a344de4eeb9dd6045a7dec59308b216da7ddc27b03e91b2630a86c906fd3ee6258860e9f6f12c43054fb588d212b26d1c4db1b451eae3d5856b0ade2992310c6211d4d2b0e2ed85d715853ece14583449f63011c0a24fa1805a11d47d04faf875e14b2714cf19096638a27d6c433086a3d1a187c08701120c3a7d5c0ad098d386e0418e1a9f5302fc05682ac9f4f0cb41aa4fa584ee1832465c30b1196174a7d1c32d0c1d3e8616384e10ba53e7e2598e291c6529e67cf8c250ade29e27cfc56b0ae629da627cc4f0ade15ac54b4327864e21f27cec56b0ade2a0a7cdc439075d3e66162833506193e5e16283350615313e627857315293e567ca85730ae22a227cacc430aea2a4a7c9c7551c6d3e460cf828b1ac13e3e4b6857511f93e36188830d04ea08a27c5c4db0a6a13f27c4c5f10ba53e1e2b6856f11f13dde2b68f769f0b2f742ba8a5c9f0711b452c46278c4e17e27c0c5771eff09fc2dd4bfb88ce2fea7bec37d08ed3dee02b838c9ef3036c04c4f778ade28fa2f3c5e70ba51c5e38b874899a7141427f838b19a53da62f982f082df02340b74f658a7618027b1c45b0a7a16da7a3c5e30c150dd61b983749e5f03ac1544f2d84fe0932794c6750d8a067c188830b028e0c4c0b68349011a09fc1274f2189b614d427f4f1b833e37ea77ec3350bde183a773c46908ce2fda760c46919b13a6e00788529d0717b42e94e7b8bca14ca735c5f10a6535161498d449c7733542664e21862a3412432c00f10c92096007882490bf003c42f4e1f86260b72706c45d0181382e23880329bf73c842fc4cd989aa175c66c4df98bd6136c2994ded8bd614ca3e2c3870f89378e1778dd7831e041c0ad4dd18396140a6e4c3790a05367e07484629b2b21a41fd44f58a6e13d26bdc0eb055d35166f08d610992378a164c0330592350e23985d29a63178c09e4d2981ae3cea38cc7090e31349e1be8e768a7f14cc295853f075d348e1c385028e1f1c3c6bc4d0b833e34166508e369a070e2c0ef85029a03116c2a1838707d933fe0c380c099fb1ab471a4cf38ad6311a3b9c00f0ee5211e007884699e3067c0b54c538bb2314a677c19f099e35340b54ce98bc6183a672c19f1721338e2b5856d12dd337e2b5856d185d2fa62b5856d17d133366278571188922fe06888be911b01f44464cbb892a3b021c7c197071d048e063812280130344004487b80fa21ea655c0d71b3d198e0c9866282af10e40ab475788361d5a312c0d10c49122e2ec848a8ed310f43b44c71807e31c245ac05f11693176065809098b303ac7974687807a1a1a179c0cb05e5084613082108e8b03543a2473f806a1cfa341c4150d0521d60c9815a905f00f443a472d818a1cb2023c047105d232e2ae8d42915b09cc67146b9886e124435c462b8c5638e2443c5370c0121f616282ec90df0cbc44b426d84da07ea3e6c1b703f11f0e26e84fe8f7b0afc18647ab94c615cc5f8448b88ce122a3b4c3bf19dd1d8607182ae8e830c441228e748c0f00d430346e18372078a350c4e700651a561b28da88d070d741f8466b8a3222ba303c0c51c7601b204dc09b067d160627483f90ac115162698cd883db11a423b41d38bd637ea091c03d0cd5010e0ba80d31c11008e03e80831975006623a85d2801f074c007806500c6006401181ed18be03bc0918c890776105c3e18c830b02060c241860718fa151401e804318a221f463745458a8a018c0f683b9001e019462f80ef024632240e983bb19061a0c32f87c300ce31cc02c88cb18de06bc30c83610806321a2a2c1ed00c6074c0918c8907761514641460780c6019462f806718e6096406b85451c1116060f6806303a6048c64483bb19061f0c0338c7300d2019464587bd0b021fbc17586090c0e323c178850b0b9e14cc44f458180c6322c0328c5f00ce31cc03482db0b023202341c1ed00c6074c0918c890776320c3e1800f00ca317c077806718e601a42928c810532322c3de85818c12181c647850b113e1da4299412380c607b42068c5107fe074c03181ed190e1074041800f0812320c022835b191a019462f80ef00ce31cc1dc80b9014e01642c08463024616d43a08c7d18ce03240bd8f248b0301f4033806318e602dc02c80230dc618fc30c88b507e606bc63b855318de08a411882450126032463e434b9dae049a0f6c1d300d20efc0f680c506963164708840b19990d2e0f680cf018a074c1df834b1bc2103465f434b877202e40538f4703da03140e983bf00d222b42078cc883db074c1df83b900d2019c0f6834b115a36f47088edd0b010d2e00781ed03a60ef41dc80b9014e01a4033840918b236dc35b8f471bb507b60e983bf001e00dc05b806900ce019402c80230c6218cc363863f03da31646e08d311c2203bc1fe840b1c16333420e836107e6024c45a8553046208a46e841ed83da0d2c201800f03a60efc0328d2d01de019c6de8631006e0ee4703808306c23cb42c0c8cb1b150d2e20481ec8533060c241812683db074c1de80671b6e0efc6fb86390c4618c43708683077202e405b80a700d2018c01184630f9a169c2da87ab1bb6)))) (q (q (ReplayFast.packedGroup 6 0x36a400f807a996332cc0b18cb09a7b059c69e4fd380723f4a828c03900dd1a7e33e869e872301841c88648a09f03dc093504d838e089a17ac17505e940ce0e38d248c3f096c30f4fd3840601b234ac3c70d293f2e1b0841d07393ee601a806e9ed715cc2b88a508217042c09744ff856a0bfa01fc165007e0242139c4db0a6e13fa0dfc1bf04e607d21dbc43106da0eda7a9cf5f1e2f0af402982ce9bcf017402f82e09a6b0b846f3805d1a693bce13d81fa9d3712cc2664e25882a113a6f5d0190066046c16741318bde04c268bc2bd2066345a098c2bd1d420cbc09882ee9bcf0b741708181024d3746271852a9b67015c8134db193a2274c2bc89d49acb12a46a04d638a16380a214c187010e03a42144d11830e3ab2375c361083a0184041817b0ca63c943758ee90c7e0fc478b814d012932960e181f898cb00dc0788163019a0554270806e98af039403181991ea522f620e8361073522ae078817302a9228e6b28d630906344244fc4dd0ac522762c485b8911716242b146dd8df61b72429c3131f7120c62718c9a902b178c422446f81de11bc24447ef801e21323cdc14d1e311d9e07d80ef08f1161615a82dc85eb03340d08ef300dd079e1de8e2483a71e6c0e981e71156003c42985470c02079c2f188aa83cf22f444f85d703a6079c17a88310bf21d443a4868d0d46161413f85b10ece1fbc7b58e310cc6072c73388148ecf175c2fc87550d8a36c22c2c1d30b0a1d9c2dd47cb890600123b3c00f10a6116c0e94663856a0c5416e4585801e214c0e9858503cd0bd60e981e705ea003c42985858a8622742c4858485eb0bd40e9800f10a6116c63642f5801e214c0e981e70a8622742ba87ca83cf003c42981d303ce0bd41518ebe85eb074c007885300d2018c3e585751a0222720f3c8bd113e175c2fc87550d8a1d44393883103a61d9c034806700ca018c02c86630aee162445184d50a1e14347b581e70bde0af417a83130c120d141a382910402066c6528c5718ca108c445466383a622f444f85d70bf21d5436288310b7216dc13f8db10fde0d1418983150c1a20542e5830d0cc618426d8c89706260d1263fc2a30b7122f60e9800f10a6229e29e87fe83a7229c45e8c7f03a614e474d41d383a631fe4538c7f017202dc2d2800f10a615cc2b887cb113a0e1c26e8ee498ff379c63f80b9016a36c444f85d70bf21d24351886f0fde3dac6d982dd056a20541968fca9b6702e405a83131f9536c6453800f10a6019c034852d0a7222f263fc06700d231fc6fc904d113931fe45388310526029c05b82af113e36c46d98dd1115615242a785d709de17e43a8862918fd36ce6d98de7915637467e981209b67227c45380a7016e0abc0338831052636cc2bc88a3114e20c444f85d70bf21d44314868d001e214c05380b7055e0a4c6d88571113a137463f820507be374263fc29300d237740078db100c6142c2d68c7f07be03446f38de986b607326d8c06900ce37ac6f4850b1b6141362b888a68013105c0044cab84ba32aa331c42d0cc531c60648c708d0f031c343476580ba1d92466c17311993a061228e80801b0174006504b8bca221a824c175203919be1e0803b00dd001600483bf1cda1cbc00a80050cdd1eee03f87ba85370a8414d80c08c5718ac23c50478bc6182c13e8ce8a08b20242c786a90a6a397c2dc50439fee1aa2820c5fb1ced2676789899c995f164c657503f86a640f61388ef8a0770ccc19880c0a073067c266502fa05e0ab2270cec70c65075e27081d709fd32066da81ff190140de2388376a06b13ec1bb5033836e3aa26f7c2bd1bdd37162c6902f0b7508ce11983449b03161c2b14d438be2350a3becdc50efa3602813c08b204d40c60cc830c9f5f36447d7502b817e40aa817c26b04e2158a816c26b044d186e05d861aa05702b41544c5d80823172814c1b90459409e1b38032a04b27640f48bdea03b03bc0934fd1a03a3f4268bc12d1d52345c811c27903ed401e21b83b090070af44014449889231aa5fdd00717f62f6a810d0190ba5407e01b806ea0270d9480c4f61a02631bc7b08d7ca03b17d46a1501985820b0c0195013a032404a632cc650906326280dc00f0f252fd623b81ed08ce2fd280cc20303fa31ca6f2cc8d1bca405e1008dc0a02b07741294ea98bea3aa2809cdab1ec231f258fc467163d404608181050ba53b960ee850286530ca4772500f84d60ab26c8c5f10a55181e11f86069b1336046c8855b1b1140361b283b297f311a42338bf8a01717cc29550099e1e114219bc3370b2a18327c1c4691f05401e234846d17a93e9619b8fa50615401614f8356a00717c42e986a189ca1a82800c4b10c213ffe01881e28d7f1a6435f4f8988e213947c44ffd88e237ba7fdca5f0ade2f9a622ca8d0ade31127fccf0f08993fde2c788090b72397c2db4ff58d8e18f254ac5750ada2a527f9c5750ada29da7f8c5750ada298a7f7c56d17c13d962f28f649fdb33a47f384c69f2b17a47b24a8b9f2a15ac2b7856d15153fae26a85df0af23fa60f4850e9fcf3a3421d8ce89fcb10cc2634e0d886a0dd41fd445588aa38327f1c03108e93f8619b8e8d04ee32427e1cfc31f693f7e02683b69fbb09dc1144fa180623e827edc27b0e29316e2ec8c5a9fb31b642aa850e9faf0a2c7184fd58aee3f4e2588f469fa3) (q (ReplayFast.packedGroup 6 0x22547be50e3862a1ac20efc4fd199e077c2824fc183ae3f02358c14d08d21a7e35884fe8d0b015c342429581a60a5434f81a49c3b031470e47178bae1c5a859c31509fd3fbe7f78bdca1632b9c2b68aeea1232e0c672c56d171930f661e8ce512f9071e2e585d1038d3b262618ec8a1170424855415f821a057a7d7c1731f5d418e074910498cb05cc63245358a6a424281fceb7207d41760409062807f031c01f47ff8ffe1aa27e7c0bb1f9d1f4e20e87d2a09f03ac8584f51882e42ca173c2e71ea114a62f885289d2f092474b4dd18a7637426d2c4e31b493ee60628fb89fef00d482e48ab82c622aa735c5ed1cd53f4615e8fd08a7f179429f476582ea1d923ffc7ff1fed3f3e1988fce9d3b014c74e4faf818e422a0f5c17b209d0036241805f001a438c0f481eb1d9d003636d800d0c760794036422d844e436c11680bf1f5e0ec2887c19321bd443613b855f18d11c063808dfe83f709e40fd510b89a6136436451098bbe1612780c19b1e0238e235ac4670bb217e471d874b0e921d4c37d87050e3e35e473b848908de132c0228175022e035432c86b49bc716ac6b942c58bde3e6416283351bc5441e2698fe8a20b10bc13e50b1885e42c2116c22d044e138c05f83b0a20715b42ba8a42a1ff3c5c6f550f9925e15c449a4ea58b2e19ea6a6c3871a5528d602a838c8e233a946a68e9a8d67293c5248a4d0946292c25990ff0222440c51188ef029a3c64388870b0d661c6c2669039033628d4750835521f2283a881d0ff2203044474850ff896635e437c86fb0e121c6c78c84cd033623bc0a6903914463e9c51a42ed865e0bb287ed0ed0c1d43ee68b80a29f470cb48768fa2a1f30c4c27f50f7856a1cf287ac417089d001620b8004a1e740ec8338caea1e3146c77950ef870e1412876c35506a640f4306501380d2404a875c04d075d43a613c8f44a1cf015425e50e587f61042871c42309060e82870c5eb0c1d3b7e76f860e9ea3065413c833e9cf3107c73c425980b6080412c8ece842306cc7a882109c17062c0d580ab067d04160828e0a9dcb333c77250df8202056a86ec5890cc109462b3840504a1436e0188227045a09dc2c050438bd6178c2a64e4b8a76410a0aac041018e05947258154a1b300b400e81e2a1af06643544f8183d23fa47c08204a1ab16243064f158bf20a4c78a4c75854616fa2c6c58d18e9434e80c82d28a03136c29c85009e2f3c5c0514cfb857a33ea294c4e5075614a2754c03302363a826a3c2bd1d510bb615e80a306a60d546a382ec9def022c2198ef69fcb064c7f250d18b92174417750cf85460d4a861c067218543360758e529df710640c2864884fb09f477d50c181a643021f1c0d507c5432e7508eaea19339cc20850c787aa19aa862c0ab03e9430e0db8df49ecf13ec1ef854a80e300ec1e080708d033a843e6426b84d63d9a0fbc1bf1d5e09420e8c3bf00e106be0ff81af007201c40e886810c71070e0e181f6a183097432650bf89ba140a856c0e90b5e10bc8564cb186ca32c2785c1791e1539662198e58a17b157c82c4527885a131a291c5230a4e174a2aec6050aba174a85dc60b0b8e1582724c1791c9142e61e88da8a16f106c134864ca16b00341cd44bf899212fa859c3bb1bbd42c62d98462838f071c117452b89c6157c2954fd3819e3f4a857c6670db60e7a856c3e508c542ae0ca812e8cbb039c32e50a9882a0d741f94d298b5634a2724c4191c9142960bb825b0c91098604082610c99347e1b68d1e9beb371c6fa407181a201c2095c12b05dd32c61e5866a827b0304657813d085a16ea38bcea70e2e42923c4ccb10f11429e24a848f0ba542962698510a14710643ae50a19e1e113a6e8c5e50b0e374284fce09001a427600a839a9b1f363c6e081ff1919426e13681bf1a791f2e6de8d591b7e34746dc8c7308321f2a185c31103220c2a84cc19302b93cde2ba8a3482a703dc320863d0c863b5c334867d1ab63cdc0a94c95877e0eec64a509781c6012e025807aa12b067c75250918b1e4242745ce371d1638d2849c45b0b6d42467c584090b6d02c605880af067e1aa244dc08b0112226a847c5cb0b9e14a2846c0850112093a845c16503453ade04480871d6d42262e582cca10f02240458394a0eb399c748805320e9421678e872ca107224c328508181de060c0934f3d9e7a22f283fc1991c3141f631f882ea0f718fc048507983024072337c0d10cdd39ae261813c9b23136469a43a79b2239ac1d38550a0ef138c2b15075844208940f14fe98bbe3fa281fc32d1fce33a4746903f1f4d41ce27185970ac53cb618a8e35068a082479650718332131a73dccb51cf5070613c8eb103ea070416642e38ba614cc0e1827905c607d2837c491196941b616082cca0d7077464950458b1e14d482285b6a07b10ec81e50698b2e3d1a833c5ed098a183a832c43b086619ea818c193206136962f585970a5516160f4858498c3016c6304d9d930e0a4c5324c6180ba01846304d9b9b4a367420d8d9a9b4b105c2128da4a0c7016c06782570c9d417e7a38e5f1d193a162ec84b31cf922ee1ae83f311760dfa6c0ce7708ce3a1269ec4e31b0132c682f8d3d196141862c3867aa0bf05a4658505d818a01c282dc5a50876183a82cc277045d415e2ef81e90cc5415621583b48c5f38d418a862ea0a7) (ReplayFast.packedGroup 6 0x4dc2a188330f6a20542eb80a704d620b4414856d0bf220f43a585630df6173c77f85c0826f1ed40348067026d1ed63da87e100ca019c17586051c891ed62c4883d104a019c3c887b50a8615b44194815904a21142a388150c013386034806709c6165c6f64ccb8a7215c44194cad89ae442a193c161064e365a184c5d306124132187c32d061e3e8a651c5d90bb61fa23b4d03b21f9079e3b48ca303ce38b264cccad2246051264ac5cf0b9617442978fdb211d31162a8852e9263015c19241c784ea071a3b4c769192a3262496c7271fd124ae2f683370cc216dc2dc860b06723d52494d0f320761982316c3150b0a18b4753492788823bdc2b048b58332201a084c0491a0d01ee0438cfe8093012408481b700f605047504011a13e004485a4681a15e049a292c4c90a4914a66b88ccb02ca354213dc28b05262a5a0fac415089a3c3c049413385260a3c4674109836e012403188b5124e04cc34082cf1d22042415e81f5023e37ac05d827b0a5204ba340c1330d01249e0db89270f9a408c2f78912924f06dc45a83d702820b3c15e8fbb211d244e15e82ee916b01e4190474381161b7c87f47259bc63582373caf317220c545a246df86e637ba35bca0913260a3c4e344f5883616ac22944f39af602fc3fd43c5925a128c4948927094a24941e289311f2a24d422284f31cee1bec38d8f6d099614dc258892f20d215b449944f386f20df427a43c5894624a449384a5124a17741c986e7126a35dc469892f0d6e0df426986ff0e4a1b7c39384f3078a07fc28846e7925a128c4948927094a2494233844519c212cc49544f589ea24ba35bc927094a128c4928d27125113861108cf70616178c08785d284bf2d544a1819f177506ce0d9825f042501b645584e100d9196e0b9817b1a29087e275821f0ac5195e110824e8cab01fc6d64525882a03547858e7e85f3064418242e78b6a03ac2178462842b02a405e846283ef0d4c1ab81a904f906ee7138dd30ab6388a03dd0c500f504de70a8d631b81043620d8d28802f33e4748810d02c2353c078807f00ca3a8416a82cf023e06ec16180171bc23c2476c8eaf199237346de803d02ce06cc02f813703ee0d6401980571bee0d6c6ff8215092e04ba10ac19503120d5430d41f781e201fc7754137807a019411881db20320d6430e8641011e1a1c0628136802f0b3c16a810d1d223a8408f81611a9e019467c81f71be208540ed8eb1203236f41ac82e7002e033c0698137826e3222173ccf9007a00dc0228cc9191237dc173838100f5005e02f823101e201fc17c8cc9049237340d988b5002e18cc32d86b7022e32243738137826e35ba17cc0f102ce398210ac2cf021a07dc6f885cb0ba20b5467c8e9102c2353c0789121206633246e6803d02ce032411a8e6083ef0b5467c8e91021a05846a780f103ee4484664803d02ce0324108c1170cb2190404841f785aa3a440868cf90caa05846a7817d062609fc07881f7191204dc6b7835102c6034c1a189131d7a0be401e8dcd049233220fbc743188904367488cf91a5a0174077810d03ee378475082d5059e44842e781bb058608c4124815f1b9a353c040825702f636646448037019e149410882f91b7a019c3e681f50a0e09ec7098563042a18cc32f8f2500de049c2128421077211f46ff8cb51c0d085677482150ab6381c7398db31bfe37dc21286708a4b033c12b8df11d6236f40d986b7040218c431c8ef50c46084c2b5829683ef043478482d4830f183481e860e821b0b5467c8cc9007a447c69680ef1d22043411882cf058634446a78167030e37840648e60830f447c748810d059e0b0c6888d4f1d4208c4696824503ee37346de9123042237c2086ccf9199200f488f8d2d01de3a440868de1219636f48918df10a4a197c75d811702ce353c0c38656a247062c1a7826f067e0af42f782f0821b33e4664803d1a5a3a4408681b9115a3b546928dbd017637c416d86571a9e059c0778e551ab5195e32b82ce821b332467c911f1d22373489181671a9e344408682cea24708d40648cf9007a34b40778e60a243013c1738098a23f33e46968d6f05aa43b46648d99028943b6077803d02d2045c32c8641105d0b9e06d8d6f19f20364644803701ba37840618e9121da34b40b08d4f01e2058c0b981171d7a196c1a083430c6e37c435b82e71b7943b606d8d6f19f20364644803701ba378406180a9015605d467c80ef1d223a8416786571a9e058c75e834106860cfc6f84d9981b20c8470846e782223a440b18d4f02be0b3a036c037019a01b232ac6550276322232ac00f059e0b540ed8ea11d22047c80c83590586075467c80370dce37fc1de8df7204e381c0b08d4f0caa311609c8d6e8cab33e40788163071e045c70786550d8e39e2373c037001e40641ac82c3092e36641b6812f0272353c70381971ade03c470781631cf2045c32d86e6952b020412b864c8ff703ac23141df8ff60cbc87641d78a86077c0eb87c88dbb2a5462243c39cee1b741e1511da1d614ca3e1c7c322370e1c2a74d3589b2135c69a46ab833e05343554689862a1a2482b5119862a23064609056a22f16247a34f57a1663d5c82b46ab862a1aac85951158bda0d9476483b08fff14f43ff51138e3e12c481c47199f6a1c6481c511181c23d72649c539192544166718978912b))) (q (q (ReplayFast.packedGroup 6 0x77c26b82bb0ae22ecc431814f157a15ee2ed84690bf21d2c37d8529a1ee13c40f6450d8bde0bb226bc1df175a2c1c5e28bc30ad611a442d814f156e24f45da85db029a12ae75585f9022a1d2c37d870b03da3ed436c84b51175077e0ef8489973e15c45cc426b84d62eb223fc571179d077e0ef847f091215b45e5448983be15c423fcbc30ad62f0215cc2bb160d077e15c81df04d715c45d941df85720aec2b88b550ae22f3c2ba8a5508d2077c55e826b179200342cb821f1d4a0fe443190fe84d711a4753826b0e95077e0ef85db179217e42cb90770e96082467e43178ae22d5215dc57116190ae65d68bc5169e0ae45df8ea507de11a402c84b10efe12aa15ccbad160e11fc55b85ef17862f14234885910aa154c2eb82bb1d5617e43a585730df61c2c15c81ed0af6011445d8fb709550aee5e28b07175a216442a85530aee15cc15cc5d708d23aac2fc874b0ea21ab437d872703da011415c85c309b2135c1bf910b0d9e03c479382ff06020c5c10942b98e7a143415d82b906b61b2223fcbc5056a176c18a85f90e961ab417f814d12790bf62b68bb085eb128c5d1426b8df6085e23c81111d41077e2eb84d3056a18820e9c56d1799065600685890b6e227446390bb0ac2397c0a8c5c721a9053e00685ef03bd04860a781511d8502e671b8ab6816f00b47f140b5832a3b7a053c54b1ed901a6006821680cf01d477886e480cb165c4184063801a40fa02cc597100d0086183815c801f07c4805400d801a12940078121001b019c006802100b20ee4253402189420192006c0b5016e029c032800d00420ab40ee8780804301a40318d00801b003401080b50f3a15c43d482a30aea1e2a05ac0212036074c01087ad016a003421e84a10f32176466a8ea3099d02d603284a100421e6403385d9016a0de401090410f2d02d60338065077201a403183ed0942016601080590ebe1e5c3cc876b0bb2119c2fc874b0df635e473b8111008a044c7508e910f1a1e3c87b84f106be442c3c9879c80cf00843d64065a036008601088650042220401087ef00420034007806503a638dc3a586fb0bb6211c00787b5022233740cd8e3b09621f841674065997a1f92010c26b001a1dec3ad84a103a6008440787dd102238dc3a586fb1af204443bb84b31025008605a80211d5a12843ad8ca303a60ee405c806710ce019471d8e7d033610f426382f480cb1fa471b87530e3e1d24351874b0df60ad4651800d00ca018c25882fd028a0b3c0cd85cb099e183c20c8313069e0b743ef85851a76060c3b3868085fb04442e0887880cf02d4010800d1d5a12843ad8ca303a61e1c24485f90ee61d2c3a486ad0df61a8c2948111027e35e41aa80670fce3dbc18982b505be338423f82fd10e6156439e45298bf21d2435184b3001a01940318145059e0acc2e5860f06260d3c3f582df05ba120c69d448989421d6c65181d30eee04fc73e843d05eb00341ab84a103a60ee40318c8b09123c2429482f48f0f12846e547778eb6074c03280631e0205123adc4a1001a074c05c80b5100a21dc3c3875b0ef620843c884c70eed1e466bc86f90e121e6c44c477b9d2204fc7d3477790ee1d6c0e981111d220b3c41085cb0c1e0c4c3bb84b311311dde3c386b111311226031882510290bd600683410f0e1ddc3bd85d90bfa119c3c8874b0e921bec3828d79091200dc17a406780ce3564066806900ca018c3e5882987ca3702412c06900ce0194031882503fe356406687ca904b355c6c684c91b1520566358c8b099232223f0c06900ca21aa0f2c2b503ca0c7c16e47a58a8e3db23d0c41707351e4e3d085390f2508ce18a82331c691d6e25284a11111027604e806e8e1f38ec34dc8531a0904de258802586263c42006c70f026e00940e9800d10ce176471c87530e3e1ddc0cf869b20710036250800c804b1c3c01288768e1f00940e981370f4a1f84006806500c6395c3ad84a1028a0d1c44481110e1d1f8605a806700ca0c4c1758805062a208474890df0f791e960e9826b001a1e942508ca30d361e423dbc315068d1a6e09b806900ce01940318e571a2635ac6ac8c6b0d3637ea3d2c7a5026e00340cf84a10ef51e962338e390e961bec23c8111016a029c0328063035605123c8cca31c751dce034806500c6317c2418c848ec70c4c650400d804a04dc3c88e5719ba0444432800f0ec601a4033806500c6211c0e98cd10ee6067c81c8d131ad6356463587a5099e108c0c1835b00761f94068800c8f6b170442747a580ce0194175831310391e461358847004a219400787e50bb617e43a586fb03da213a012ce9500490486251884d03a60484259884e804b12947b680250a6e02dc053853b055e33842f180b9016a048423184b11dbe3a4409f87910f4900962528f6d004a150409084b11e8e1624007885f0ada215a3d2c79d0ada1e92012c5e3004a182c2588120804b128c7b684a50a9602dc05c85a509ba178c05a8025004204842588edf057e00623c8c1d3026e35144304137826e2092135c5ef1c8904de13584a5026e1ed42a488430f2202dc05382af00ce018c7b081dd0ae61eda135c26b0f6b04dc05b80a700ce018c3c882af1bc909ae09b8ccb108504de09b8839114e209209bc1370f6a02dc05a8e6701460b3419f85cb0c1904de09b88250f6a116c2dd4137904a) (ReplayFast.packedGroup 6 0x3aa23c3c00d1ded041600681048d4300343504781801a400a3bfc00d20411dde0068e4a8b1b00342c6476b801a24a23b1c00d1db51d6e0068df48e9f00346d9427d801a09f209ec00d02791d360068cce859300341644733801a4112395c00d20bd0a6e006829a8e3b003481d4429801a10a238cc00d1bd51c460068cae8e1f0034813470d801a3f42194c00d06511c0e006901888ab003422a46fd801a4012364c00d19a51abe00687c88ceb00343fa4621801a3be230bc00d1c31170e0068eca8b0b0034663457b801a1cca220c00d08810a7e006829e89ff00343a744e1801a38fa244c00d1c81030600680c0806700340194349801a0cdc2c490d506260ce4765834908be3dfa176c57703a70c4c33040b984be02c425385ed0172122417682a503a51226058825f094e17b405c84890aea0ae44778a4f21aa067c18983351a0a283a244c0b10bda02e475b8231054a122427086fb0ada2ec488085c089c300342f683371cd61c6c3a58e371d4e13fc25884c5207203046638bb708be163c2dd44898ada122205ccbc5176a24f45d6819f09c212c481c87190e3a051c3a68f99017113fe4048efd157113864048efd177e2adc2eb870e89af162464d82210b9e171c30b83111fca182a244c8ef054a250218bc19f1d350bb62ba8a5684bf122412f8317169d097e12f80b1057e3adc1768bc31d22046c08e856d179601a427085c285db15c4176447f857e0ce48188ce885db097c251893d176a02c415f8ba31d2204446bc87031ed615ac79482211781097e27f831709fe11fc27f84a7016215ec12f82ed09ae2af2176cd050626170c64b82ec8af715c427fc0b1178a2f0c5a78bb5127a0afc7b5856b178208847cb8f291f262ada26bc33519f512ae0cf82f59d36314c38e42ed8ada15c45e5426b84ea43520efcea509c6053e65a8532826f176423385f90e961bec87b84f11ced02c600681df026e178c05882ed2106392c0a7826b172a2e644e48937155e2e6c0a681e90e5611942368ca5172639ac49480a902ba3502135c14f03be04dc13580b085db3dcc197886f0b620d4a135c5e305ea09ac19790cf05d909ae0068f6d0a76178c3cf90fd062609ac2ba86af149909ae7b6853b04d62edc55c893f0cea1ac2135c46909a612ac26b814d04d61abc3b544d789a6240c2ef90f70d4a1612255c8d5132e0534135c2b50bbe13fa0a7c1df026e02c4583800d101a178c4d2814f21fa0704135800d101a43f419883330546054464e813d01c236847628f60816304dc0ef80b1172a2bfc5cc8b470eb6003449b814d1092392c5cd89c91eae2abc5cb819f0bc63a842b68111173a1c44677858921aa2e4c21e85bb067a39ac663421789661c62058c13703be12ac0588217175a1b240068851014607542b686211761085e23484d70af62d3449284a316921e6c38686fd042d19d625184b3174915ee3b1814d08d2085c75086f90e06044438486750ada12b484a857b17711d8e3b3800d0eea028c0ea856d128218862c4858121fd02c60588621169624ec5d58baf139a2acc0cf91188c4311a426b862116a22a8c4da89250e57134c15a85df03d220647ea86968c43188439540b1801a02c4725472b976e2ae4355893e8c4311a4269872b029a1d8c55a84a30c421c623b1c2b50bbe1d7e79f90b28e57235448182b50bbe394482b44ab801a20345838b0315ea2c1448a8e4b08d22c242558a99042e1bec38d856d20722c2c2bdc4b1222d12ae269819f08d2177c2518b011d361c6c37d873d1af20acc77f41378ebe04dc3ad8b98826f1d7c39581df026e1d7c3b184ab14ae15ec2b78bcc8af7003428686510b1216043b982cd059e047408d8deb00d206e444544ab8a1a12ac2bd876a8ee7172c2e782c121aa3494445476b8aea283a3b3c57511dd12ae234885b14a224f45da814f029a2adc2ed856f09551d8e1358b068ebf077c357813682a3003444982a30b1216ec22f845707fe40ec0a885608d5f003444982a3219e327419981a9207632bc22b85ba826f04dc5cc86af0eb715d452446af826e077c5cc856d05fb0a945ce413783be04dc17e86af0e572eb4364c57514991abe3578f370aea0ae44778a4f0b12053438c84b10966182c2f68a4a8d5f2d3c5288bb5127a053438c84b109662e8c2f6860b0b121a7e2b78bc085fb04dc17e81de8d0308bc82c82750c190bf634082a505fa15b45dc8941179a2d4c0cf814d0e3212c42598809174e2f1c2f68ea70ec6183a152c589032a0a942dd83ff20c21532152c00d054a153440486a920c234f4219907e832b16240ca83ff0b6d1a065d68bc5169e2ed449e814d033e1c6425884b310122e8c2f6860f0626341487d8ab6857315d42b68a52826f077c5838b0f15ea04dc135c575144504de582800d101a24540cf856d1616162410f858121fe2a642ed8d05026e38ea0efc48904d6077c15c8bb3161a003443185e312862eec2518ba921fa12cc189832f0d622af227fc72b0d5e13fa15cc1df04d60ae42b882f48c4312cc55842f5801a178c5d6885b127a2ed4234814f21fa053455b83130d3e12cc17a42b98ae22c1a135c48903be09ac15c45c38ae215d452a426b84d6135c2b88b5512862eec0a684a30e3212cc5d444d7969e24f45da814d09461c642598ba283bf122426b81df08fd0aee2f687ec83bf)) (q (ReplayFast.packedGroup 6 0x399c2b688a70bb615b42d385f90ea61c7c3aa824b12ae2ff443f888313c22fdc0cf8f29207220746fd84cf048a12c420c84b706260c6c148843d0b7e183c79d83b92085092e2ed81cb0ada17e43a487050ea21c9c346874b0df639dc1bc886713e6223c03182d9185620242c7871d098e10cc21685bb04961042447c45b0ffe30ac26a8f8090cf169c2ed85f90ea61c7c3a5870b0eaa17dc454888f12be22444f5819f1e5240e440e8dfb099e091425884b909760c6c148843d0b7e202443348a998b638cc742814707de10f418882490821229e5e88bdd1296067c74d8bd69113173c16182c10a060e141c58032908b3a2c2acc55921ed204e2e59059038e18323e2c31b0eb91e5e0cf8e208e1b321c647855b18ed192e0ac816c8713011c3258252870707743b88e93059a0e0c1c48702857339dc6bc837902220ae428144d1823611ec1bc878c8573173c69941d783ae08162fb84a683af08142ed85f90ea21c9c15c81d716d61c340ee89b9192622220ebc5db0bf21d44393874b0df6122c3b881dd03ae34cc2e782c30f2d075e088811d023635e40eb42b98bb617e415985430ea21c9c3e28d4d21261fa426882b910dd0ace3b88812840b1ba41dc85db0bf21d2c37d856d106e2d944228b5b0222217423382050ffe2dfa102c5db0bf21d44393868d09aa336415982d3039626fc0f48207040a14440678de88e2f07a438b42c7858e0874415c3110616437a19ec3850e05064619e84e103211ba62b6856b1705141637485048f2f0b04357850283af20ac3a681d70f2e2d844db85391fd62d7244cc56d16b522267f58b66910327ec2b88a048f0b22a4631878490f30a2c5374877851a28e2439c56f119d21be2b7898290d713540f483930a21074e13f85b103a60d12433cf3b07721532432ceb1037e3242245c56b0ade291217ec4c505f90b6623385db09aa33641c9851105b2122a386c56f14711b262bb831320010cb63868cba827b0cb409e44f581ae13d2316c5d70c59139e88a900c897f106425f4005819a00120c8c33d0d91003e273800e80430644010436986d23972386c5ed1d910cf626f833c838f0c0c0e342e585ca422a116c8ad0459096602d8ece82fb033c12c410d84ba04320a9c17d02a517362e6870c90c7034c85243e382f20f8a25fc179097d1e363b8878c90c342c42b8856b15c9217e304879090b72d7c6bc8b6890b3253c6bc895a90af1724058485586ee172429748538b421da2428c37d17e1213e2318410909b11b487b48498c12232a38ec33920624382330cb6910ba2d7a261c66109861c72423d0f70e9521165b28d7916b5210e2e08bf6907b2d846bc8b6a82df17e46fd874b04fe19cc0b78252907324444bc88ff126a3154491450183c21402419c42d085e201a418c42d085e182a405cc2f101625ba2ecc5d90bb62b42416c5db0bae2b8a412cb2b09662c8a410c4d512d5204e0eb81dd101a046c169481183b6047468d476b857e1dac748438788b643bc1c38d4d1d7e3c2426f90e4901f0ce483347eb8bae1faa406c5cf05820b0c3578d2a900b0be40c88d75059d1fd63fa8a170ada286a3fac56f0aea2b922ded1031eee2e021d2cf871f1d0a7e19884590b7a0a7c0e083a48fdf3fc47fd47ed833e3c4a3f5c5d90bb62b323f4cb870ade2902239c47309c10cae1958bcb0ade2952195c56b0ae6294a194c32b06521bf60d486fc8fcf04fc1aa433d870a13f2095c33d0255165646989a3029a26ea19dc33b0b2a225a3f2c1011ce91e4e63f8c750f26433a3f0c45f08ae03023efc0ad017a06aa230c031003e078a0e1d0d10385116622c846101811f761d184750a451f2e09c82f08a5b04740f143a58b220e9429647c9885643aa3dac1990181168e2d185a101811eb64b78b3b180e184460e47a9857a3a843b5c4ff05991d9e23887808a5311a4294475982c635e22cdc5990b3603020a7c14f0cf51b0e25988188d3f01343ac4657898e3b7a309c2a71d1d18460a68c5a8b8717ac35085d286930aac6b0432f8156393a187c5eb0b2e184a17ec4c3018104f619786510e3902e62d28610816317342e8911c80c702c405c806302790a960ad90df21b2346a12fce6b0ed504f605880b9094e17b418740b981720a945cc825f016215d4524813d0ada2e72152c25f01722e642ba856d05fa292205cc2a501722d3c12f80b10ada2d4c79b813d88fe0afc2f18337027a435473586570b850a9605c8b4f04be15b45a982a51e6d0ae62bb8fe8827b178c19b8589118e135c86a8f47067204f205cc25f01721ea473580b10bc611fc75b83370182195c15f869f05721b0c1a487668d8715d4527469f8162178c23f8eb7066e030432b82bf176a24f4528869f0693067c2f1858906923d1c88986c28caf117c75b82bf0b0a025c2dd82530cae38340ed84bd082104f609e84c68f53097c05c80b108fe3fb418987ad1d6e178c19b87a9027a131c7a38589057104f6056902b02791ea6058847f1fda0c4c3d684d70f6a15b45d38bb90f522ec23dac56d12811eb65da8ba3127a2eb43d4c19f1d3e3a6a006c00d124d01ee006807a8ed300343b4479d801a24aa187c00d061d1d0e006874283ef00340fb4799801a3a720c3c00d030d075e00681d68f2f00347e04793801a418a3c8c00d21f91e3e00690d28f1b0034772478b801a) (ReplayFast.packedGroup 6 0x1bec339819f18c60d346828313063a0c6c18a8b191036133c71d80d71df612c420c863d0c9e3b340b582d9164d05ae0cf84cf10ba35e474d83230226192a09bc5db0bf21d24351874b0d5a25b44a78921056a0c548598e350cc604dc16f88cd01ee06cc35e812680bf074c07e81d710223adc02f8c2d17c227d42b88c3903de044408a81131a36072c0b58571114222942ed85f90e961bec233885d1a4e0dec2788bb90e7a0adc30e87311872176c2fc87510e4e1a343ff8c330e2e3fa4718839904ba160a0f7cc3917c2176c2fc874b0df635e40b5c2c917fd017e2ed85f90eaa1b143a58673033e318c1a68d0506260c6c3de814702d605b4088803d1a36072c02f85a70526220202fc2310192024c32286230c7a17e43a9871f0ea21a3414b84cf1c763bec02f805b040d075e15f88110bb617e43a5870b0df625b44a789690ae225e4164895b10b239dc088896306f222a468d41d381fa176c5c081d315f62d7c2fc874b16e21bec29441d381fa2e045bc85db102217e43a586fb0e1615c45c681d30222346c15f82c916d219845b883791151074e40882c910b503f60eb848b03a603f42ed82b90bf21d54362874b0d5a07bc2b7856b107228c425b8a8283df15ac3d585db0bf21d5436287530e3e1d2c37d856f1f3a23fc0cf86c920720d1c0ec84b1062632447ee81ee891703f454581d381fa176c15c85f90eaa1b143a586fb0d5a074c176843303ba3cb4268856b1635074e07e82b903a615b442241d381fa0ae40e982310bb617e43aa86c50ea61c7c3a586730ada15ac66f8ce30f0a22cc0cf903910160d1c1a680d706260c6c77d87bd0c7a051c125ccf102da045404941d397d203f62ed82b90bf21d5436281d70496074c245856f0972176c2fc87490d4611f42f6853501fa28ac53f9057131903f62ed85f90ea61c7c3a486a30e96155407e88ea897323c452e8a25096f067c3db40fd8d5a0c548598e2102e603f2245c24b05670bb43b881dd023a046c3c683850e060b3207ec6ad0bb60ad485984b705be03f42348f2a83a7075c15c824b09160acc75b82bf0bb617e43aa86c50ea21c9c2f68535101e3e943f0856f0972263453f81e909aa143c2bb879d03a616ea25cc5db0ade14d415f85f90ea61c7c3a887270e961c2c37d85550d9221cc47a88fb1cea07a426a81471fb10ace2ed85f90eaa1b143a887270a6a15bc4788a5d130e29840cf81e909aa0acc1a3448b8866092a19bc04718e5092e15c81d70496176c2fc87530e3e15b42b78f8714fa17b42aa424b866e075c15c85db0bf21d4c38f874b0d5a17b4245856d09721554597824b182915560cf869b207112e62b6895f123a11a425b448b8bb617e43a586ad0ada252c58a824b17ad0cde0eb881105930afc75b85ed1cd6203c19b84bd0b0a0e0420787ff0592093a15cc2b90972122a276c469108d12e615c85550ab213b42b78a21056a14d425c45558572122c27682b90bb6156415f85f90e961d4437d870b10de1c9c2b786c91cea051c51d8fb50db212c42aa855710123fa43f445598ade28da276c5bd0573075c276843305da07742ed85f90e961bec268856b16c23c8415c42ed83ba0b4c17685cf1e651346088811d09a10bb60ee877105a61e3c2e78d028573176c57b89b716ba17e43a482ed0d460ae2276c6e903ae22642ed85f90e961bec356856d106e24bc5b7846903da0de419b8af9056a05342ac8300866f39ac2f682bf101e0cdc6ca80c10fc2025c20844b98ade1fa47608a3a85db176c5ae89b70bf2135449687508593087427682c8857712c415d42d98bda183a15cc2ed22110ace176850e8497053485941d783ae092c15982b90bb617e43a5856f05b21f0425c85db0bf21d4c38f87c4897315bc53484b914551f160cf8e21144e3a6c51447c18ade23ac47984b988ce12da16cca2511e21e5c52e42b9857e075c12582b30bb617e43a9871f0e961bec2b5856f05721b240e58e75028e1f0473b8d7905b2011447f84b91f391f062ed85f90ea61c7c3a586730f8223cc5348cf1033e40e40b68115103a37ec26783978832032418e87c485b3176c2b784ef0bf21d2438287510e4e1a343a5870b0df639dc6bc8379008a3e2c3e784b9131a29fc26a81e905b238c4288820705220e5c0e644b98bb617e43a9871f0e961c2c339819f20723c640b6881d1bf612e425d80c906361f1c3ae47cf91ee3c6447a46c99d6e346c088811d023611ec3a68dc8857323c452e8a59033e3a6c52d42b38bb617e43aa86c50ea21c9c3a586fb0d5a077479684330ad61f3c15c8b21165207742ed85f90ea61c7c3a8872705663c843e889a9164a067c81c84d51fd21b2440e42b983ba0ae23e8c5db0bf21d2438287510e4e245c48a82d9123d1f3e0ee8b1b16220acc7908aff134e21ac58b443383ba1dc44088d1b02361e341c282c70065092e12585db0bf21d4c38f87490e0a1d44393856d0ad615bc3f78a8b1f0e29ac53e87d10f9e067c81c881d1bf6133c25884b909760c6c06b88091e760b64543424b849610ca422c56b19c6337c3cb8b3a8867176c2fc87530e3e1d2c2b68433108a2c8c4ab879717f9211623384b7123a2cbc4129038896f176c4224433962a3fbc3cb894a8497176c2fc87530e3e092c2b6856b19c6337c603819f1d363072125c2bf1d6e176c2fc87530e3e))))) (q (q (q (ReplayFast.packedGroup 6 0x104215cc037006a32a214bc05500ae0b52136c14105a9092e64f8c7b0ab6329a120ce2f1c56156c6ea411f8e02047c4388c888467384c703855b1b9908366468e11077e380a105cd7f1dc23d1a0f7c971167a2ba43588c1e814f029c25341ed906606ca053c131014d06ce3fd8d9f06ad061629982e31d5e1744166411f9eea0eec64140a78bc61dec053811f026a1e4417282ce814f06147b6877b0bc607b46c980a70f3e1e44198833303660d5c7d581ee840f2f4c58d879b17b107b67b685e3208e182c2d280b303da152a0d9c13f03520b3c16a8787036507be15982ac83db178c3c883311eda3b842d280ad1f5a0acc2218357027e0b3c16a81b38ba2173c161903509c106167b6853719c63db429b8cdf1eda14dc3bd85e30ad60614258856d17d21f8c4308b3b0f22307418986b0830b15ac7b6853700c633a440381ed0a3206140d941ed900e168467483330382411c3bd82cf05aa3264160881306ae06a42bd824f027906ce09f814106ae0b9c224418583360d5c0d982e7028220540c28f711c1d06162648d2d1bfe120c2b68c068243061409041d78f2218241714185894a074c2528ccc82972b144ee81e917d904860a58121030a074e1598c4e83673a4416a88051e121e220c2cccd02433db40908063026204842a585ff0946061474882cf05aa17442e782c303ae005c0d98c3912f2303c6218bf11682349c37c870903a506ce22281b283af085463c812f028a42b46cf80bf08561c542994185894604440c28c3912f2303c6218bf11a4e1be4384877b1682074e3cd8c24830b06140d9c5711859061625184450ae22f9c6028d79183605be37d84b319ad04862ff84a30a6e05ac0908ba7173a2aec5e389d308ce05bc16a81dd065505be08887e708f20c4c37c86a322121dec585416b81463a8415e81d9026a1f9c81182f0824314dc251812112d225e44ad894f12e611141c983c306f23a4c2b988fc824314dc251816b1d220b3c16a879f0ba2173c16184fb03ba1f34270902906b205bc00b8185187223144618aef189228145f88a931682111c21f81e919ce369c0af8115041a082c61281211a81061622289f518662b7459981e902be35040a68c1682df41541ff837682d714dc09f835704da0504251816b15de303c6248a0503d20e4c0c28c731b720f048068db682d71f9c09f835704de050429b84a302d627d44ee8a0113c611141c9816f07860de4743416b8fce04fc1ab826f0a6e09b4251816b030a11146198add072607a41598db9055a02b41da41858fce04fc1ab826f0a6e050408e84a302de0b347338e8705821e7c1c2871882df14dc2ff82cb09f613dc0ee8f090ba60ab462c8cc9015202b46fb8c891ade059408783b5077a35520b5c26d110a2b3c5ff8c0b088a07a46de82e70e55052e5c6814b17020acc2b98a42829715c45c640fd87260f0a06bc92f029a2dba02fc05f01fa2aa44878add033e035c56285fd0e961d5437d86c50296267450d414b89a20bb206bc05f0fea017c07e8add1552243c5728ac50462067c3fb87f90bfa20743a587530eaa0c4c33986fb0e3e1b1426784cd069a10640c2825b01ae3bec329863d0dda1aec12581470f7a2a7c2b8814d089e349c26040fd80be03f40a585fd0e961d4c3aa856f0ce61c7c3628a11141a1ebc3d88a1511d225fc0cf9039099e0d341a38419030a035c14283130c9218f412581470f7a282c0a68a1282970bb40ee8111023604743c683790bfa1d2c2b586fb08f62a9455f8905158e067c0b78f21158503f602f87f50462017c2fe874b0ea61d542b686730e3e1b1455387f10fe62b6c560890d033e40e4267834d068e106406b831304b60614324863d0496051c3de8a9d029a2b5202fc05f01fa052c2ed81b30bf21d2c3aa86ad0d8a074c0eb8b3302d62a020ebc5db0bf21d5436281d70ae607b40cf8f131c4226ba0f6c5db0bf21d54362874b0d5a248411981ec83af28bc25b88fc83a7176c2fc87510d1a1d2c37d81d3150227d45f086c903963f5c2b98c330a6a30e20e9c2bf0bb617e43aa86c50e961bec33981d30d92072c73a814703ae15cc0f6819f02da09041a641ed8bb617e43a8868d11c625e47eb853512e5075e2ed85f90eaa1b143a9871f0e9619cc3ea88fd033e33c481c816d069a34142678115072d074e4a78a630fda27720d9c14b00be03f42ed8b79126606cc57d82b516be17e43a586ad0e162dc43cd814d16d20bfc15d8fb4836724cc521883f1076176c15f89c30bf21d2c3a486fb0e161a8c2b98b8d16be1b2473a814716e2316c7da85c103da1b645b484b1096a0114089835d07e6202437285ed170e187430781e9056e387a0a5c5db029617e43aa86c500be03f40d9896d151230b40cf8f1313f506ce0d98575074a2a043cb8a2e8367176c2fc87550d8a1d4c38f874b0ce615d41d287d51502067c1a68d0504b60c4c18e87bd028e05b46788e3b099e00f406490a282d70c5471a82370689052e2de805f81fa176c02f81dd05da10cc088811b023a1e341bc814b0bf21d2c3aa86ad0df61b14796847b1631052e5af85fb09a104de04480851e91017e11880fd03a6017c09b85db0bf21d5436287490d461d2c37d86ad02d62f8459982b5062a42cc71a866305be0d1c466814b0366058c3498d79069505ae2ed85f90eaa1b143a9871f0e96) (q (ReplayFast.packedGroup 6 0xb342e582c1052e047438c83a90ff6104406e87688163003400385f1075a0eac3fd81211e12014c16580b103aa07741b984bd219102c616580530be202c486c86a1214d0486166811d0e0500360038185001a04841ab8353078605ae3048613098504860c2800d0732001a058c2cb0912046c09e400d830a0484003854f0162003402b81e103b6018c0f381d7048100360c281210a9e001c0db82cf058606440b5800d04830d5c67583c2801b0614090854f016206dc74882cf0586064416081e302d6018c00385cb0b9e079c3c882c906ae0cc440981a9001a0f0a0b5c2cf0b96153c0b590cd209e182a0dbc1850242153c0db811b032106de00385ed036d075e7d487fa836f02c416581850242153c00390e7036e13fc21f8fa90ff60caa0dbd0e708e221a409f847b06ae3c24866841081630614090854f000e399c16a82cd0ba2172c2e782c3058204fc0c8811d08f61c0c1ab90cd01620a8442f84c28163153c03181e721b602c45454185803600ac05280b31d6e1944841877108c615441c6832a8243001c2f881b7030a0b3c1668053024212dc01681bd054e14bc2d8859103ed061600385f1030a06a412f4185992a173c1ab83550b6206120dbc0070be209040eb82cf00a612dc0ec81bd036e31120ebc241000e17442e782c3057e325416585510566078427d84e102be40dc1fb81d70ff6110a0ebc0070be2075c0fb860a8887173c64a855109f640dc1fc8eaf1e120a9c22181a9023e1e24477856f128109061668241192912de165810502361e02245c2cb0099121e85383710e3111ee09a849e88e73a4416a8007092e124464c90e0888f3adc3b5443f827e0d5a1e1c13f059e17442e58f02854f17c43508532852f0a5c80941ff854e001c15181ff04bd0e66153825e840b015c10243979d063f1c239437389c60dca1bdc1d909b60dce6a1876700650ca669c88af19b50be620485bf196216ea171c56d0ad627f216cc02f07190aee350854a856310ac23142ad886e201a0d8c1b11939099e0df90f1113d08361568c7283ff3adc328416b841a018a058c70f0acd001e16f81ff073202c40ff82670236047400382b10352069c0d8816b0b1a00a484381e2856302c40ff8267023604740038c9d06ae0d540b5858b0b66161c1da82bb05620b8c347832a857702241948ed88563159c1ca84eb03c505ae0b5808903221b820ffc0070162129c0ff82cd05aa399c2e782c1027e0d5c64e85b1205a158a0ffc1ff0352069c09f8ea1059e3a4484185cf0b1a15842b183ff1db216ea0ffc54106ae07fc64e85b100a6046c370816a8163129c05882d5023a0b3416082c30b96399c05180070c020ac42a5879f217e0e1401942b181620b342e586010b9e001c1588cb50a321582158c0b105aa1f9c16682c10146385c2e585cf0562001a156cdb9077e36f213eccb50a32336a058c77b016109de073902e830f09dc11340b18162061a0b5c5630aca022c03440b1894e02c40b58353000e09f484381d903ba13dc69285630ace10d40fb427d8bfe05ac003854b09c60d4c0d4813f1d420b3c2e882bb04fa19d40ed908d0537159c1fc870282d7001c0738ed9053605ac2a8429b83ba0a6a0b5c0e7034e04fc0b5429b8886227a0b5cea1059e3abc2e7816b0886227c2b48e7b0a9505ae0ee8e810ac6152c0458599053502c61ab8ed9000e02c42a8854f0b2e227a058ced9000e0d542ff81ff02d609bc02982cb09c614dc2e982d9055a3d7c056859701610b6627187bf09fe0dcc2b34267872e0b3a0ffc2d906a906c64498792800f001c0c3cf6d094d001e16f80068297361c1df8d8a827b014c73185d30f32137c0f14007800e129a053c4fb0409001e053853b0a8204f405182cd1cce0b542e885cb05860b048418111023a04fc3f38135194a00cc64e8357038e0be415385b10b6a0264105818700c631841ac811f06f20d9c00381b1029611ec37c870504ce11240ff8c5f18ee323c6288c6718de03dc44641ff83fe346469f8d9b0eca32da133c9e313ea28044f684670966121a0d8cd7d1ab2370c65c8d1d18e6369c6dc8d41019a08e40d882630dd5061e105818700c508ce6be8cb90472369a0c3cc61023e0d9c3d18d89089208cc06a870d1dba0efc3188e051a9637f4133865b0e7504f605385410a7617fc1e1837b087e3a4419290831262007c1d9818706ae0d4c0d381a90e22018c09e860b085a047a17fcddd1bb60ef463e4187814e14ec2a083c3087e3a442ff837b2106048486c82ff030e0d5221fc0a70bfe150429d83c300a60b2c0f18031037a39742e943c3814e0a8c4498c9d03aa076c867813f0e320b3c2e885cf038e0b24127840d080e31b47708376848309042a84399859a0e5e2e58601094d08167ff838c814f0814053437b9d420af47a9834b826a0bc217fd0ab193104867578eb106a5029e05383410241092e28e90ea84830b5408e82cd0582399c05182fe8377092c0dd83bd04810cae0f38062864710ac3fd42ff8a0a0acc1c286510e310b9e0268e6521d50b8e3a7836703b20e3216fc26d22223a2216cc2cf05ca0512164c40f049d0aee05982ba84fb3ac42f283250ca2007c15d827d0a7d0aee4298807086e0b8a0b5c54b03b207840ee826f055a029438c802f015231641a78f0909ee13ec2ff816b025e051416585d306e6) (ReplayFast.packedGroup 6 0x134c42640d786620ccc22c8c6c80ef1fac0348077030e035c15a8af9078634120c3caa7030e2b6a06bc0d70bf21d2435182dd03d22dfc685896a81af2ddc615862d165d01de3f5807701ae2a9c0c3c90d15aa12ac56540d78bf21d24351818701ae2d9418a8b2281af1d4c38f874b0e1612cc78c833d062a035a0c3cc191656415c5b7407786ae2dda034c9eb11be26b44f0861113e500c601885cb00d206c432880770f220c4c0d4857514ce29ec50f8a33120229c40c38a8483a7074c56985dd15d9074e2ef85e1181906a66188c09183e12cc0d44077806206c43288069001a01dc2e587910626074c2ba87ef074a1fd42b68a7714da28bc0c38a8083a7074c5398a5f14d628b450b88f9030e29f20e9c3a50ade2ce460d8c05034f1844616418789661ac203bc2c10b9e1dcc0c381a70a920edc1ff840300ee0fb20dec82112d906c60d880690a1906c603480310ee608b2034c03105860b042e581bd001a194440686af03a60784270879106620ccc0d38069015a02640d841d380620b0c0de800d058219443578d36837b00c40de81e103a6017c29f8c4e83a7421c0d341bd85860b042e785cb0a060e2c1c287031cca02bc32b4031859e04440e9800d059a014c018849f04ee436423081e308ea06f4731888b0baa0cac36e435388860eb2195c7ef0bf21d2c37d85450b823fca13bc32b070d00c616781d3059a00c400d805303c61b8423090d9037a044423a82771cc6158c30287e680630b3c0e982cd0222127c0188c4f04ef1fac2fc874b0df629e42e087aa80630b3402984dd0062404444f860506a609dc1aa41d383a6143c0e985570a5f017c29784eb0ade1392275c05f15e22e3c275897a8aaf13746a684a683a708b4167811d023600c40b5c05f03a500c6843816b0062138484444c18982254a272c4e5148d15565228a31151e415c50e4545846e1fba116c22d003514fe1c384a6804b40e40cf84b1004a0d1a297c05f140e15bc4c9450f8a1e1432294c4d30d85143e2c4829b0a9a116c2dd902b0c36131c788826f01350a6e2c4889d0b6e40ac30d80eb1c860a6a286c05f0db90e1e2a18fbd070d14164f889f913ce12cc28244eb89d62d0a282c9f113be239c4d090e3136513ae61384b9189513a62b98a4689cb287c5488a33120212e453d43f795060fdc7d944d18ae6264a266c19f11fd130e02f8c4e89832f6c5648bef13be2c7425cc14d1ead12de488897511fe3f5c47244438df22cf43848442840f284c0f48a7482bb081c5f140b982ba426405d80bd066602e224fcfcf1da90cae0ec84dd065512261498dfa86570cac4458dc51da9121e02c8da488e7067c491435786ae2cba238cccd0ada33ca095c5ef02550ea660f8c09075212cc618446d8032140a22bc977181a308c3cd8c36888725c460f8c090f3630c21d4cb85075206a221fc5cf0e060e2c281426b845609ac0e843fba08e16921fbcb3516f60c5456f41d18b12074486a43c395f22cbc0cf891c875b30246bc8bea87532cf418a8ae8873315c44be43778ace15842cf8ed4865b0cb424f422b9c7a08ac3064373a02200ca0e8cf450c1500e601c81d08033371c00c432b8b12115c195888b0b8e4354838860a86573b5469280bb0537131c78842379af2210a034c4c70f6500c603482370ba600c472e423780d200cc1ba818680b3165c2f5805921d21832116c377053617e43a5875506461ab411686c506e608dc1954377864608b41bb437b95aa1e6c5654237862a38d47108345033e08dc47c4377945a15cc59d4373985e15cc53e4357862a2b6a19ecb2f123a40e457c432b942e15cc57343258fd615c45558b7317122dac15a846d0a8908b62b88575045a28c47108a1c8537175c2ed8ae30bae176c2b88aea845b08b40cf829a86470c8c2b9857517050c8e5228571147d0be67c690df045302ec114830a85bf0534610401b80362a5c2b88a8c85433b8482a85b6853715d42b88a82852f0e2c19e42418fbe367a116c5710aea23fa107c04d1cca3f7a0d9cc6b036635a20ffc4710bcd07be2e485c706ed05ae27490db02d507b62728854830f159c0c3856083af1f6c1078822836f147c08f41b3877a35aa0d3c2bf0e06436c0d341b18ed220c41fb8410835307bc5f541a78b9e0a6a0c2c1831aa105ae1fc8566803715cc2ba8c46801b0b7c00384a3000e00340518f17003607540ee8185112606c40b5854c830b0034051801b03ba075400385f5057a3c5c25e80b11a2e05ae15e8ffd0f1504863df83728163021404580a50166213a00dc50d001b006c0588121000e003417c835702d634e412f845f01b610420b5c007003602c41a9812102d62022058c1ff00370034003801b024202c469c8185087e0b5416785cb0b9e0a5c208804f0e060ea42a784fd064a025c3b44185885606ca058c01b0242003400383ab01620b5474882cf0b9e0b0c16082970e0613840ed804f0aa207b41d583ad0822125c0a281a703520fec2cd822d0ac5048604480851d6e093c32840b1800e0034058805305960dec165805302420754243412183c606f485340b1800e0eac090401b801a0c8c00d80b105aa0b3c7578f09052e10442398d3881630034191801b016234e40c28f0900a606dc208401b803602140458eb70ca210443b88e4c836f0d9472683b103ba3ea20c2cd39000e))) (q (q (ReplayFast.packedGroup 6 0x153200dc00700361284006402580be11c200dc01b000e01a4012847109c6165c02c83a6804b05ac00d84db000e17b42cb8059113e336c012853280d3006c00385ed00be138c2cb80590a660e9c44f8cdb004b009413a833f01520abc034848f206501a60ee8503080a4052012c3ab0b2e226c27185ed061e1264741877f03c210fa00dc02500d2009400d81b508e2006c01283310ae206c2012c01b00be00940898331021a2e245558afd17062dcc5b085d71d4e134c276410d821a2bac55087fd1222200456f8ae715ae2b1c2eb8ea7033e11a444a8dfb103a1d4c71d8291050a0c6438f84b51e76133a086c5db0bf21d2c3a486ad0d460454086905721660b7c4ba410d8bb617e43a586730f0a1d5436287530e3e1d4439386fb166a2cfc491881f16362cb40cf910708d23df4682834d099e0c740864115987e18b459d4113804a27144d8899f11ca27dc35589ee804b017c00d800708fa00940a783310ae243e44168af916de2a9c41a8b7f16b60ad42fc81e908d23aac3a587490e7a045408986a31a69053e012805f00360cc41498571105a17e43aa86c5068a0d341ab83c3033e0c54486402580be006c01283310ae226fa012c05f00360cc42b889ad133627ac4f986ab11bd006e261801b004a01a63738c4d15e62d145048b91187a2302012c01b09a215cc272401b803600940348b8906462d845558b73126a2bf4753814d056a1d2c356870b06021b6410483ef072901a60348aeb143a244456f85d705163c6a034c5db0bf21d243aa86a30d8a15541fb8fb31e260c542394025938a26c44fb899f0f2e239200dc01b000e11f42b98025142a286450688e9033e175c24440258bb638dc3a587490eaa1bec38586a30d8a00945108a3b146e29043dc88ed056a053423485c103d21b6439e811502260d8c6c8402585260d341a283151456067c475401b8ae6260c467897f13021e5c4c64007804a006c00388090d52163c0cc80d7067e420c03440d7853a09d4127840d0b75001e003802501ae11c42f584e30b2e158c0df815d094d035e00d8025029e129a003c0250036001c06b8187034e17640de91050bf21d2c2b6870b187230943cd8c0e837b15b45a041a78f5a30ba0c3c5710ad6306c4b68c05034e2ce206bc0d70049001e835814f000e017c018c5970062099c6fc414f8a7241aa06bc5eb09c6165c2b181bf1b4a035c0a7401b804a006c0068651030e2024354858f0a7a066414f4187830e2a2c01285eb0036061c1158651001a136c29c85010f2207046e783a30e321c0c0ec81c8830f006c01285eb0b2e1834271800d038205766d280d787aa14ca05cc89f19b614e40df852a803700942f5801b04d6194469e87330a19006e2618025017217ac271859700b2121c29980310a72006a05cc5eb00be138c2cb8059090e14cc1ea803184fa1542012c031030e1e7c01282a300d2164c0fb407793fe15b4503406981ae433a012c025043601da012c02504362184012821b0062061c109806917d215243f583410bf21d2c0ae80b91dce43dc26a81bd1aa6053460c4069843600c40c38213001a0ee41a0823102ba01a210dc187001a0e0c01842138fd60ccc1c1800c83a70b8c4404187804a084c02f84eb03a615b40c341d3804a14fc0e9421380be14144e341f98ada06c20f2c05f140e280c4d089b311ce271c4f884d5056a05343af41d3804a017c0188471036b1dc4176811d02361e3488d8190836308b459e41a99dda42ca0cac1f90f9a41b206bc0d7001905460cf881c804b00c40a88331004a01de0c38077032a2fec1cc81a90d4a1ca40d8857115e506c60e981b1036a07942b88c1283cb074c0d8814d096620642788fc2836b0ad44fc8c37180607a4269851105c2120c40c41b18ae230a20d4c1d30e16115c26990f715a62b643cd8ae0832b074c5fd8bef17ca254c5648bd50a522f6a0c3c35311720ea40d4811106260b3c2e5879080ef2cf42b88b44804b00c40a883310362009403b834102bb1fac2fc874b02ba061c0ca84d3036a43dc4858909074a241a0dac46908ce25520cac96712b20e944b041878fd617e43a5870b0df615c45fc847709e243dc56f8ad70f362b420aec15d129224144a3818712990576385857102b901de00683b90682154c11880698fd617e4034874b0e921bec38586a300ee08dc0ca895f12ca0e944ab41958df63b9c23b80450e16044c0ca837b15b5065615a81e51bce0ad437d86ad08ee43dc1af837f0d9e3c9c0ca814d060206d4109419598322244656407797ba2f5c4a5879b17a1009603b87eb0bf21d2c3a987550e3e1b1438586fb0fd606542b88bf9064a11dc27890f715be2b5c0128910832b15c40ae895082a300c42c48151032a086c19e854d08b60b0219ec1dd19b6100c85f41b18fd600c419881b106670d541a085f90e961bec199838b08f20eb42b88b2d166a2ca419e82f4875b246448d8917074b12cc35a438b88d22c7a1aacb15165e2cac591891d08ce209471d8eab067b058c62d41b180620cc43f580770bf21d4c3aa871f0d8a15c45968b35124606c457e43338ae22c6a198c1dd0f8642fa195c4c116c5086e2e785cb03a2086c44542c18b760a740e885c711160914166427783ba0b32116cc1f13fe25c46208ae909722e12012c79b004a2b420d8c19f004a15c417a8b28830f) (ReplayFast.packedGroup 6 0x17a47ca813502a905c6252800c82ab0af40aa891282db151c300416b8bd2070c175415f86fa0e4c2ee8e771b021bfc258872702be182a0a8c5ef02a1057e2bb878282bb1b7c33d41558e6e0bc20a8c33510f9053e0a781851a19053e0bd817f1a5d04f60dc868082630e4c547412d838a204a090c2bf02bd045623f800682273f84003410f81aa3922086c17302a904160b884c681af032c0fa40b98442094204cd0851c39013e12d8343052900662fb8006801f32046c24007800e0b140038131057a006404c8d4719f639ac189804f101214d42c78f8903e2003c75087a9023a0b343a181210112021484680491ec609fc0318f7b092243942da81bb11923304420400f9a8e2024051800f0a2e123440140998032013c2c781bc801f163c29a82bd001e14b4167407985e201de09a8ea0809f006403b804f000e0af42f7833b1e620d2a00cc00702620af404c80191a8e3e240f980790f5202247ac4079813200640038d47025a07c409882bd00f201dc02481e3023a015c0a284a10fbe367c031855103ce123c2914079800e0af404c80191a8e22b48398da301461f642e64019800e0af42f7813100ee0064750811b013201e405c81f303aa1d0c752822f020a076c06b80490256129c1f68f5908a904167ac90c281af1f7417340b9800e02e47504079800e0064750807703ba02640ea874302220af409885ef00f23a9428b851b0ba6119444b831308e2035c8829091103a067c66f8c3881af15c42b58c050c562f9a05cc2bd026a3da200cc007057a01dc04c85ef00f202e4027811b023a00647af40b980ee01e400380991d4204747af8539094d006626d801909f9026600385ef057a01e403b8737122604d41674079800e17bc15e82f1026a013a03bc0a3000d013e7508006803313e400c4031809e0262012d08700b1006e0548faa800f001c00d82bf10563a4200dc01b006217b400382bf1d6e06fc110821d043200943bd88110236035c02f81050b863f1c434804d1b8e137c23d903105fa437c1868e6704920914208845f18ae15246f28076804b001c00d8219044200c42f682bf1d6e346c69981db049200944078e6b1b2a01e46e384a1071901e63f08410804b001c15f801b1a6608843bd80248037001c3bd80b9057e01e41858311006217b475b882b022a375c0878d1b003613dc261879d10920e1c19640b9800e01e401882bf1d6e20ac08a84dd003501e600380310bda0afc75b8e671d22014c0dc81050dc2174c09e84dd0fc900c6003877b0226001c0188079057e20ac086805f01723adc7338e97048a13fc15f84a708b60e042dd841106ea18140d881508173001c0188113057e20ac03c810d030e02e2086c0071d6e1624112858101af046c08e803280f3001c21980310a7e05b4018c007057e044c41581bf1d6e00c406b85eb00f20b1c10c810d1d2e046c27f875b009a0dd40f684110aa21c7422a410d9cce001a06bc031000e0afc089882b037e152403c822100be399c122814f00ed01e60188007057e044c4158a8b20ea001a018c113000e0afc03c85eb02d600c203cc1b500f2035c2748b9081af06d403c8007057e044c41581c103720be4111805303960aac0df82091d6e046c38c8191070a16041fc854f03920c4c19c855d2156182422a836f082202347bc810d04f6035c0ae8daa80f3001c08981b5057e20ac0e081b905f2088c0298eb702361c640c883850b020fe42a781c906260ce430290ab08aa01e20e4c7bd21be443c759860f08220f440f741c19d6e046c08e81910e9a348c2a741bd9ec6129a0d8c4d7061a051c0d881bd0ada30c44b88c09042e307a0dec97b184e304410b8c3a83632fcc2b68bea82db0a6c2a184a682a32e3c2b68b84821b0aac47389c713ce27e435b819f1145035e06b8b8b17222ab45b68b7516fa07a414684b31b5d035e13d8fb30d7e090a03cc4dd0ba611943f585f90ea61c7c3a586fb077207640e5820f09c2160402c807918c2035c0a8816d021a28f451d88ed147228dc3ac82f482db26344c4898313160c5c46741518eaa1b143a586fb02a215cc7d98b7316d624d45bd883d02c60bd20a8c57311ca27140a889f681af08243f585f90ea21a343a586990ce6072c2bb910d082202340d881bd0382035c25b816d1505035e0e087eb0bf21d44314874b0e160a4c78a80d70c4e16b4103826509123e0c29284ac838328f451d8c5b147106f64c6898302da233a0d8c1b10ae6090c1458b7316d6316c5bd41b18ae627bc4f28c5b13ed05ae0ee84db202211b2018c5eb000e0afc75b873309b600c42e983691f4242fc17c40b9857e05ac7c64031800e21942f582bf09b607642e981a70b2e369405c8030834f3e34114810e830f06e4733416b84520a920aeca9103d2287a0a7c1411bc9045615f831106160a92089ce91000d04363f585f90eaa1b143a8868d0e961bec7d98345068e3674149847902c612da06bcf150ae6081c7c184ae80d30c34887860e80b3167c2ce80c080370e5c1694007800e006c02c8e6b2106097c05486fc80b3006c003805900be01a440486a90b1e14d4262833f01ae1b72034c05900be0cac03484eb0a5e0acc0fc406980be280c4d089f10bbe11a40f240598036001c2f681d121ba016413a8d3c80b3006c00385ed03a243742c4826f04ea227c44e85bb08b6)) (q (ReplayFast.packedGroup 6 0x2b405586310c663bc4363863f00260ee412c826719ce09f46df80c91b8216bc28c866b1a7216941ac8dbb0aa6107c1f940c998e6016c01a87a7038601540648dc11b4e061c27d826b0dc109f6639803503be1e9c02a8dc118e2024c6be8231046a13ec13dc6e11b4d077e1dc849102d637020e7cdc1196236e20abc16521be350208cd10d1b4d014e2778062802700bc6e180e91ab2037c65c80a504b2099c6738053079e004c6dd827b1b7e1ae4248816b1f36055c00f81df00c5004e0758dab01be32e40748d5901ca31cc0178dc304b2099c6738053079e04d468e86330cfe18c47688035015a02941b68cb51a7219ac738847d091e04646f281270206004c3cc81cf1af909ee0748d59005e370c12c80c301d636ac06f8cb901ca31cc1338ce70c6e19f4318805b01523c2c12d82571b6a369c13d81a102ca35040808f0484f703ac6d580e518e6037c65c828505060262133d07d0c6509660bc81771b7e09463048db480a736e431b867d0c623b440178dc301ca31cc02d80e91ab2037c65c80eb1b56030c029841d038636ec128847d092634740f581271a8203b443a42518c123f946da8d41068611aa029c63100fa218c6da86091b7e0824021c1351a3900be0728c7301be32e401a80c3005e014c3d3806f00a636e421280431b7e03ac6d5825d01ca31cc02d80df197201f40748d59018618c4128864902e63502029c0431b7e02a42488526808703ac6d5825d01ca31cc02d80df197200d403e80e91ab2030c21381791e4a192431f867704b2010c67381690d0e0a2c0d0404381d235640bc80df197201f40728c73084e030c0758dab04ba00bc02d887b1de237041f282750f4e099c0528053026a347413d847d091e12540218e6301da122c019427ba17241541b782cb1cd109d67dc8c7284a318cc31f863101d636ac12e80e518e6016c06f8cb9006a01f40748d590186094443186491b6a05d468e810704cb024c11a8f071b4d094607580df197203a46ac82510c6618fc05680a5084a10846dc8dbb06da39cc22e882f003634e47388ce70932369428a90110f310946319863f1b56061e6388d7c805f061c6dc842501d636ac12e80e518e6016c06f8cb9006a01f40748d5901860f6c01782651e4a18fc1338259006a405c27d825108c209ae118809284cf01f463980351ec20962132c0e91ab202a40bc85271b7d00be0748d59005e05e40ba8dbf04bf124c68e402f830e36e421280eb1b5609742bb80e518e6016c06f8cb9006a01f40618f250c7e09641ed80e518e6037c65c80e91ab203ac6d580a5202e3d8427d805704a200bc15384a30a99094651a8245905e339a0c3c0eb1b5609740728c7301be32e401a807d01d2356406180ad014a0f1c1b286951ce211f435c8497091e36fc68e842702f209640218f6101da398c0c3424398e636f410683c10b8a36da0aec5e31e8e3d143064065800e178c83490730b2e0194832860d02ba22d40ff8616846f33b46b5422d8ede0032115c95d072625d2012c0250b4906fe2f18f6d037e152a114c42d0f69087e0408f4e83bf1d3427e41cb82a2001a05cc4dd017242fa0a8c0630bc6221c0068b5513aa077c5868113057e178c0318bc91cce3a447b681cb03ba13dc798811114aa174c0a8828b08ca2af47188b9f08f21bec34541df977600345aa81df157a0c544ea894300c6067c10f834714aa1b040ee86a704e608a210fc00d16aa27541458689043e2f22114d0571791077e5dd806313aa00340dd8ea116aa250c52a82ab027e3e42007c063000e00345a489cb04522e947b6854117520a4c0ef8ab103c607a46d582ab03ba3a4c7338389160207dc18a800e83bf003400380631eda15040dd82ab13962d245d4829312723a845d0813f033e35820dfd077037e077a114c007043f412c031415d89c617cc750821f02ba028c0298372844b06f45c189bf051a28fa111c2b900dd01d6066807484430184041841d0c9908765c1896f033e30ba10dce0d1e9507fe05580a9067d05ae28c8ee08193032454a406782d63db425189cb00ce273a0d8d01109c20b2c0ff416b8032275a033c47d00ce05ac0d88d7300c6412c4e883b51b6235ac44f850b1e7235620b5c5ff00ce182c2168d6f043616a46b9406782d610bc21c8435087635bc6b58d6d1ae2120c2598d130b26275409d844b18d6019c3e9416b82d6086e4ea81b18a82018a0b5c5a7036211f4031853702d6169405d821a82d718246b3859f1fda065c689816b1de6265c16d8d58836311f40d8421b88fa131c0d8c1b11ae1086620a8746842f04841664213877643d2107c6c70d05082676886d10906108c84e8298840f00ec037866f019a357205bc0b71cc507ee2528fb08317062c0c68ce883eb02ec0fa41f983f20a4c1468a3683f329941458b6083ef391c13781f581520aba0f3c1e710ee2daa0f9d0f11d1a43a47a341f1817e3d0a00ec01d05b107be10a85271dbd07b6114815b1f19079e149887883cb27542b9898483c707ec7798e8c826704cc47241e1998a31441de8cc283af331462883bf199107466bf8ee10c15072621d8f5a838736e42118dbe8383075c46441bd837a0a2c74c41bd931e0a3c4fe41bb83ba028a0c2cea1030a028a0dac3fb1e8d03f64e089b701fa26e20d8c9cb096627320c8c4b31a11061e02b8032830b) (ReplayFast.packedGroup 6 0x114c0648dc081b711f424980051a39032606d8d5901ba36ac06c80131b7a105c03080df01860f7c0648db50c12370c0b084051b75058612e80610e7606746558063023313ec7b040d78002000c06d80951b6e356406e8dab002636f46dc841700c2037c2d58dc31b820f7c12880c986260d0c4318351104d025606d8d5901ba36ac06c8c73002636f46dc841700c2037c06180ad015600ec338806f0a0e18c431d8ef10d8e1bdc04a85a70b56370c30485a51b6a154c0bb82612152369c2af8dba812b004c6de86d11ea211f406d8d5901ba36ac20b806101be030c7128dbb1fca350403f817310c643046da80218c12370a001c001015a370424883d5049635fa000c0ad0002000c6dc8dc107aa002c0b583b510ae39a2005c3d5092a123c34f40039b7e000c6dd80a9015602b40098dbd099235642bd8cb901c231cc0738dab0832002c118823f046a35f46d3910d18d2370c2a9825d0b561d5c79186f4801702a405580ad002636f42648d590af632e40708c73006a016c0738dab0832037c061872d0c82191c36a8ef10dee09947fb8039089e169c143875d09763d441cf8db70a0e3d9a001c0131b7a13246ac80e71b5602a405580ad0af632e40708c730832037c1b080030e5a190431e86d50d8e22f425983f08007004c6de80df018602ac118823f046a35f46d38c690aa60fcc37286c71de21bb47fb828d089d00060098dbd1b7e106406f80011b72000c65c80951ab203840738c731b5600d40108dbb0016035c14088be80430384639803501ce36ac01080131b7a106406f80c3089a22fc3778f610c7e1cb411882350231025603e8061002636f420c80df018602541f18e7e812b00840098dbd0832037c1228c7301c636ac12d82571b6a369c0ef86f10dde1b54371863f012a36ec1b088bd1cf2120c6a08d1d060e058204ac0c30156157c6388d7d037231a485e8231060e096404a40219b8600846d580e3048a31ca038c0df1de23ee2010c07d00c2004c6de80df04ba16ac27a810f0de2356477880e104e9000e0008db900c236fc06f80131b7a037406d8dab1ab2000c6dd80830042370c12e85ab021d00866dd836101b231cc0098dbd1b7e037c03880211b6d01c601d82190de21bbc36686e3048500866dd808301b635640bc80dd1b5603646398061002636f406f80ad015600846d382570c4a043c28385a70b4a37041ca83df00c500860288dbb01b6356406e8dab01b2004c6de80210072092437084fb1b8100e66398f61007235f2010c17900c2004c6de841901be030c31886370c763c2c33e86f70192114a001c0030c761bdc0104003802636f420c80df0186000c226402181be004c6de84190361000e06d8d5901b231cc0098dbd01be030c00180dd1b56095c6d3825d1b860364639801300e236f2000c0131b7a36fc20c8001004236ec1338cb901b203746398dab04ba095c0ef8dc31b4e1bc47788071812e10148868db71ec201c2133cdbf000200846dd824518e6038c6d5825d04ae370c6d3855f1ce509160098dbd0832037c06182450c761bdc226425982ca3502122c0df1f7100860098dbd0832037c0ef86f10dde3bc436686e30c7e00846d580dd01c609d465c402181be004c6de825b04ba095c6da8dc31b4e096465c8c711afa06e40108db71962015c1328c7301c2099c1228d5880431a0c25480211a81099e05680a506ca0f3401983b11ce214848084265a02e3fda12cc0d918e637046e180df002636f46588db700760d74121d0a90ada0dfa000c0131b7a36fc20c80011972036406d81df18e635640098dbd01be030c00141df81be004c6de81b181861132001c05b0de21bb477883e3000601ba000c0131b7a36fc20c80df018601f40008d1d00ba060c0ef400180fa004c6de8dbf0832030c05680ab014a00046ac80e10cba31cc02d82430caa3bec6a08db5020e31cc01a8dab01be030c7dc86330c7e0992005cc73006a016c6d5807d002636f420c80df018602ac06b844d117e08c411a86ed1ec2369c32a8efb1daa35041838db4800301f40098dbd1b7e106406f80ab036211f412186c707c6016c000800b18e6038c6d582591b76035c1f98231047e08d42a98d7d18d2369a12cc05b18e632d41ec8dc08487037c0098dbd018639fa0d8cdbf02f201f40098dbd0832037c06181b103bf192473f41b181be016c63983d7092e212a0c3c15719cd037e6e081870772004c6de80ad036205ac28c847d0922090c6df80d901c232e46ac80df0c7a1c4c25f41b1830e02b46e181b103be36dc2e2851d0c15077e0d88dbf002636f420d80c3078231cc07180d901c236ac65c8d590b56037c26490088363004c6de841b030e0ee406186b920de36dc6dd83c1010631cc0a180e301b204ec6ac8dab1972347406f825d00ba05d47714187802600bc10640eb9e4a03a60ba80e58276347206fc82f0282339a017c0d9197203840178d5881930a240d2402f828204ec67390ed1a39004e06180df01ca32e46398035002601bc01784090f4d00be0178dc301d636ac0728c7301be32e40098e1d202e16bc01a80c300de03a46ac825907723f4c6be80ad015602940ef816b0a3219ac6df847d092e125469c85a50a9e152c1ac83711a3a36ec2a9841f03620fcc67386e51dae4072009c02f1b8603940748d5901be32e40758dab0186)))) (q (q (ReplayFast.packedGroup 6 0x31cc1dc8cb508fa008467380371a820ff42028dbd00e632e40658d1d02ce010c04840db877241ba00fc02119ce10f40008d1d02ea036423e882f024618f436383e7094e38a43e98db91a1e36a482a801f0e6a1de206cc02119ce03bc0b4803d1caa4122055c02119ce0fbc1fe8401013236dc65c86410c8618fc03e80c71dae19f406c8d41015604ec68f8d1d08fa412206cc02119ce10f40788faf021a3e7c0f580e48157008467380ab0326149c23e849320923472055cdb900c2008467380011b7e070c0bc80931e4a407412a8d1d031e1d8a04cc02119ce100404ac82f1971024e24180e4810f050c6394081802632d203ac66f1e6a0862039c497041901c66e1825d1b5500be7dc80c50291008601788290041017e63980731f7237946c78f09197101563688ed107360054093403581aa00d416b40438d2207aa017c02100ea0084013802e807f3c246c7402f826a347409f8d591b7a05046398005090636fc20b80d51b6e00ec337835b0ce218c43198ef11da200bc8878d40805f0014240848502ea016c06a807f01ee356c30c82b709b21cf434b86a5216e0b72016cdb7004f0f7c6e0402181b6050401380211b6e00bc03887a7005a37046de853b09464152017c0270946050463980cd004236dc2f1806309de221c0e681d106b636e2013c0211b6e129c09f847d028204d46ac8c731a3a033401d80270b4e00fc03786310c763b4437b81eb005e0444006801916ae2ef46778944807f009c09f8d59026a34740a08c73019a129c23e80211b6e01c43d38dc11b7a10ac24885af0b6a002c6df8dc31b56109c12e87bb02423502017c0950e8a36fa013c0211b6e0504639803b027e356406681351a3a129c23e802d00de18c4768872f002a00bc013402d804236dc00080710f4e0ac46de40278aa23702010c409004204fc6ac81351a3a05d40a08c73004e36e46de820d000a120c6df80631b7236f420b80cd094e008c0a88f6d09f614dc2ff8d7d20a218c43198ef10da21b1c31f80291b7610147f28cb9007e3502014c36104423f2c1f982550afa154c6e1860920b5008e2a08f6c8043050423e80271b7231cc0148dbd094604d468e80db18e6102c65c83fd1b7600846e0841d06c20314011802d0742141c0218e1d02ea18c41c88ed10d8e1cbc09483f301f203ec2ef84d50afe1a5a021c54f0a9a16d408c402d98e6031401a80550da618fc39680910462059405382171a8100a623e80271b7204fc6ac80050085009e02a8e4d010e3504013802d01da040c07f8d1d0052136c6a190110bca129a014c17b06ca34e41d983b1200e3c341948dbb08fa02fc2098dbf03d612a432f8ec70dc605641fa82f7045e1e8a013c02700aa0204726402780aa0d9472680290112009c05990871162369c1d78dc10a6e00341598eb71a8e017c0e0408780aa3934080808701030d9438184e1059901d60098db880e30f040a08c72809f08fc04c40219e7a3ee2009c3d51b81004606590a1012100060388cb901b231cc02d80dd1b5600446df80211ab205e40098dbd0992106400080df018602a40408da7012608c41248f6100ea013c31886370c7636d433e86f7060a06943a28d4105121952040c05b02f2132420c808104ae417454a810f0cfa3bc40d2829300e9024e0388cb901b231cc02d80dd1b5600446df80211ab205e40098dbd0992106400085cf0b96174406180ab038a089c18483031a8236d403f83430c3d01c60088dbf004235640bc80131b7a132420c80df01861134379867d034601c467380211ab202a40ab4071802636f40088dbf00423564264841901be030c01e81691ff20242010c0111b7e000405680a9015615ec0738cb91b56038c67380710cda024c11882350042369c6a0817f038a089c0b380f11e3d024e0388641015202ac056857b1972038463980350186024a038c0a9015602b42bd8cb901c201c463940e380020b2c05480ab015a15ec65c80e118e600d40738dab01be030c7b08d7d1fee08fc319863f0125036e09f8d5881af04e468e40c982ee05d46da82e51a39025e6328d40805f13bc0e640118022006a010c0010b9e172c2e880ab046208d40104011802636f423e80111b6e00bc639866f0c621b447a88096805f00bc04bc4911b7100be0088db701b232e402080131b7a11f47a886d30c7e00ba008c0131b7a004420d8417039e370a010c3091b4d004623e8001002636f405480970922124c6dc8d1d002231cc0048e6d019100466dc80df0186038c0708dab1ab205d4008825d004103260f583051a81025e6da80a5015a02ac04b8d590c4236ac12d847d01be030c24884931b7234740c08010812f36d423e80df018605dc04b8c7301c636ac12d8491092636e40088d1c812f004c6de80958922036c6dc403987963702017c0d91972038404b8d588007014c1bf4001805e025465c80131b7a000c6dc800101be02b405580a518e603246ac86211b8200e40b080d71b6d05860098dbd082e037c061835b1f7200d4319863b0d961bdc1bf8571089d00e66d58d7d00723c7463840d787be13ec03140c998e6004c6de80db0035025e06180a9105e061c0484095800636e400080131b7a036406e80951b6e014406480391b820f7c04b80a68193004c6de8001000636e404a8db7082e037c06186310c7218ec31186f701ae) (q (ReplayFast.packedGroup 6 0x1e9c0748dc10b6a16bc6d58dc301a60974792863f105e007e0238cb8800736fc0108ce70006007c6398037019a01bc319863f0052102c04a40298042339c6df801f18e600dc066806f0c761bdc31886691da200146dd802f1b72107403080831b7a002465c80291a3a03bc0ba81250c9201540c981991a8236d418f8664805336fc0018009197201440428dbd004e00a4007802f1b7200146dd841d06c20084673801f18e600dc066806f0c621b441ce85dd0c761bdc03080830002065c02a8173019205dc6a08db5020e365c22082e91b86371c2848033035a185407980f50e0e11ba02ac085000a36ec20e83610da20e7403080830002192412a80c10876370c2be844e803f000c0138001009500260108ce702d20022001c0270006031c06683371971000e02a842d000a36ec0178db9083a0d840138db7000619e432f86330042339c0228061010600040378c7301d23c9412a813b1a3a03bc092801f010a030411481931b6a350418d8eee803f0154216802119ce36dc02280051b7600bc6dc841d06c2009c001863300de31cc09d8d1d197205a400f8775012101560028dbb005e36e420e8361004e36dc00186ef0c6601541ce80610336020c6de820701aa389463980eb0b4e141c0108ce7008a00146dd82550afa370c21d85a50aa6018c27788ba80ab009c0028dbb005e36e41b086d300071b2c0108ce7008a000a014c02f1b7200146dd802100aa339a013c02f1b7200146dd802119ce0ee4013802900ab11f424988bd00e63472014c8291b6e0ee40028dbb005e36e41b0841d1b7a03546e083eb18e619bc33886310c763bc428386d10d8e1bdc1f982130b4e15e46e1860308760414014402f8336004c2488001004200bc35c80050822129c24e81fa805f124421b83cf0116118a002c02119ce01546ac8407197205a40048005079e01748378dbe800b101c65c80551ab200846738169001200146db8045015600bc639405d80aa35642038cb90042339c0b4800900ba005432f863f013101ee02d8d1d027631ca039ce6f2091015602a8cb9080236f4039807b010236e203dc0d7082e01cc03d80051b6e050c639866f0c623b4477880d100b6000414c8dbf1fca1e1c6a0825500fe05ec326407b8042339c07780d680e700146db80730c6219bc043407388fa00146db86d11da23d446dc8491002a36fa02ac14300aa11f4046807d0042339c0008c73018a01cc0b38d41012e10c41b68491092e01ec6df8d1d04aa03bc0c18e09084e370c8638dc0812f31cc23e80051b6e00846738db90f4e088c31886d11da2377c05081c3203a097a039cc73018a008467380051b6e0114039802f8f4e00ba039c0550042339c0028db7008a037a02ac005028601541dc8cb50f4d0156010800519ce01546a08167028631cc6db8045005d015603e802119ce04e468e80ef1cb236fc0c180550852095402e8db90386120c70480c5010d01761e78cb480ab04e468e8e591b7e060c0108ce701de017403e80051b6e01140008dbd0196015420c8db9086232d403d83b907ae0f5412a8eb500bd01561dd841700870a6424186670db6377a002c02119ce101465c800500aa36e41fe8dbd0012032c0b48d59028631cc10682230c6204e468e82091cb236fa01ec02119ce06240c780971ab1004679e806e801337040088dab01c231cc021800900ae13ec01e873f046208d413d403d8d0a0832008c0e10042339c06e80ef1a3a010c00880e3046200f41dc820d00e60d947d483ae807b0384639802119ce00f401740e1808600240008d211b8100266e080090086000431a40098022002407080e398e6008467380dd01de34740788d410086004439f83b9041a01cc1b283b3075e365c2f9832703e10386118808d00020024807823281bb36f401080dd19cd024602e802119ce00f400080910a62054c12a87b51b690376065803d0421010e6de8db718ba190432c82f318e60084673803d022e008467380ef01c900466de80cb0042339c01e8043002211f40a18d590276347406e904881bf12446df801501bb41ec32f40118086169c6de80cb0042339c01e80111b720f5c65a8dbb082a024432386f708a20f5c6de808b1b7e132406dc1431ab1022e6c9843721ae131a008c5a71b7a0084673803d082e022c6db83bb0021022e021800107c2012a021c02119ce00f46398043005d01561e48cb4808736f463982f31b6e032c1dc820d0d7237046df8eb90c823b5c00a900d006b14ec25340158042339c23e849721023472004cc731afa36ac7b08606800b009c23e802119ce0014021906f092e36fc68e8183203a197c736863f0c6e3ee4639814301b9001600283fd1b790016002805518e5001606d8009000a3562004c02119ce05a401a400588fa36e406d80cb0042339c01e806f0c761bdc20b86310da20e6c00a80d7001239b420b808b0042339c000800520f20a646ac8db51b7e1e1c220826f1b863d346d54055880a32e406d8db9082e11f40108ce7028604ec6ac8d1d105e05d402a863c81b710f423e802119ce083420281431972356409d882f1a3a190476b90488087036c1dc80011b7e037c025804281bf0ee465a847d086200041fe84051b7a32e4065841901be3474025807281bf01f40108ce7000203bc0c18e09203a095432f807b0c7e03764178d588087) (ReplayFast.packedGroup 6 0x6c7ae4017807e005a005c011000e3d947b687a5004634c401e82bd0016005a01ec0071eda34c40088f650f4a008c01e82bf1d22002e005803f8282047a005c0070bc6002c0e8403d800e178c01c80230f4a3d940088ce903fe128c105811f02823d7416a403b857e3b4c7334011800e3d943d284e71eda15042f18dff002e28d40a090e706ce322415e81211c0e04d409f80111a9e10746968d6f081e1d94664403982da003201bc995033e234201ac9c1033e2382019c18b0355006600c8a0902e2271401989e50032128c504403391ca27bc4fb819f1d361c6c391870b0d8a3c643cd8347028e3f144d8402f8f7e0192011c7a50045000e0cb8002805b17440d3402980ae029a012c00d139e23544da819f00c600943ca8067027e009e44482d08047008c031402580c607740f280630046001a010c14b18dd001600384a5004200140138029004a2cc2014c507000a009c2a08b0509462c8415083931c05009e59a80270ae628aa013c2b3000b001c01380290009009e5978185004d00ae2518006800b00144d54029a0962cbc014856d166500a6014853b0b0e374484d85b88053412c59780278ae22cd2002ca9b166207a40024025902e1cca010c019166d007e0008dfd190a38046ee8df3046e020c20f803b02f9005630782e50ba5004e0f48000801f129415e81bb1d4217a4873811b0146076c0ea8141094604d4173815505de3da413c8f6d066a018c095851b023e149c04d4009800e00240c28be3001e297400481bb0ae22f72004cabf00124094008c19500010026003822d10da004c5f180070eee2f7c008800880272afc5ac857117ba001c0078a5d13b20a4c00981dd04e62f7c1a286890d822c4c39080b91fd62f82009c00f14ba001c18983151626178c0ee82bf00d20b4a008cabf0f9a4094000400f800e15cc5f18f6d046215047c240098a0e001c0518abf204a00160f180008007126c08540018002004c0084001801231cc00880051b76020c0108ce70002000c6db800f08fa007c6df841f002a0f046e08dbd092e10ac68e846301de060c01385b51c12033c6d54015803e36fc00780031b6e0084673800918e600dc0088001002a39b431b866f203e36f4067842b1b56118c2da805e803f003c2488010801f007c6de8011001e0ed40008dc1006a118a00fc0051b76000c6db835d001231cc06883c100a60732007c0031b6e00246398011000a36ec21584371b7a36fc1e0866f00ea003c31884b3041d000e0088365000611f41d78f9b201a0ab400840038042339c0048c7300b600440018d59000a36ec04180011b8232c46e18421081236f4068801f0d72125c6df8d1d002a03bc0c1865f1dae386c85b821f0c7e095412e8db51b4e36ac1a782a90462091c3968cb8803f00446e08cb106ca0ebc21b8f47094d00460018d590272002468e8db9000a36ec0108ce718e600dc012801f002222f200fc01f08120832012cc731a3a36e40018d5908fa120c6df80251cb60832012c0031ab206340108ce7006e00146dd8db906c210740148dbd01a201bc318863b0da21b1c37b8fcb07e6009422740298006396c6ac401f8042339c6398d1d01de00146dd8db9083a000c6ac8db70f4e010c00f8dbf08fa00a472d8dbc8053000c6ac818d000a36ec20e866f01a218c431d86710d8e1bdc8548e25004b15e47e68dc2803f01146ef80118dae1b6c736863b013a4072004c0db000700440048cb90006103c6db4003803e00440048cb9000636f426480051b7601d419b401f800600446de84c9000a36ec00f8db9004a36dc03a83d718e5009600f80391b71007e1dc802d000a36ec1b08003002236f426480d5083e01d42268c730de200a436a87a0802300440018179000a36ec0108ce7003e103465c80c7105e048c320863d09663b5c785904900f5007e0028dbb003e36dc0108ce70006107c012840d197100961ae882f1fea0fc2008c001002211f40128c7307ce00a48298db88053024c0014025905201ac008847d003e001401287a71b8210ac1da85190a3a370c33d90eb04d2098c6da81c71b4d009600f806b002211f412a80211b6e000c0cd8001004a36e42158da9005603040148144804b00846738045013e01bc3188255000a36ec20f80010ce208242838d1d005e36ac0148033085e16cc01280628067370c2be8dc1004e072a014c0051b76063c6b2803c8023027c0108ce7003e36dc02280051b7600a468e803318e600fc0288db90f4e0042028c255000210ac24b8da9076a00ac17d8dc11b6a14641348dc2807f0084673801f1b6e01140028dbb0006107c1dc806f0c621b446ef83cf1b7100ce01480e4805f000412d825704ba36d46d38dc301121a72014c01f1b6e00846738003209200a463980d91972011c0108ce701de00146dd841f07720f4c0218db8805339b431b809f0042339c00f8db7008a0004035806f0f4e0ee46e0842b08c6009e2da85af00e1007e0cd8021003e0f740a2401f87ba007c6eb8d40803f31cc066802119ce00dc02d801f000a36ec001841f02f2020c254806d11563b3433486430c9e19dc12a81a106820a146d583e91e5e00fc118808f1971007e0108ce702d2102c65c40039b7e00bc01380030052002400f820c8053000c6df8027000a36ec0178db9083a0184041802119ce000421684630812))) (q (q (ReplayFast.packedGroup 6 0x73463e4009894a00340ee82ab09f60444251811f087a0024014847903f20bfa014c6ff0df618a438d85ad0ae6132c0f38293096628ea004c00908f21bfc31485ad051a00ec51e4017804a047c21e8017004f15cc4c64017806a005c0cf89b7137206444dd401791b2235c0c888da800b001c2f184a50946003c009800d007e3db47a3816b002a047408d800b19d207dc76f8215000a02bc166801709ee0aea002c111001a0b2c7b080250032047c1bc8005088a009c0cf88d911ae236c0b78d78804f26e42ca8e2913750016004800517ea23744f489bd0df205340d44019806e266200bc007094a002c00685e31dbe085405e80af19d207dc00a811b09463db47a3816b059a005c08f80632096077427081b506ea0dda00ac00719d2004c0cd84a5001a178c74880b50289004e00384a5001a3db40058013004a018c277801909f6005400080270286425c6ab81fd1ac1005600384a50026018c7b6801909f6412c2f181e31e7200540dd8d5f1aae08ec3594027804a00047b084f305561ce46b7823118d606bc6ab4019800e129400980632096002c00684a30bc63a4c15580451ac2062c09f87df002a00f200bc007094a3db42f184fb00523b4c02382bf0055004e00384a5001a3db42f180130032005c0c5813f00663a440138edf002a14dc0104027800e128c00d40199eda32c435c8f46802f004c00384a5001a128c7b685e30016005c2a58021008600fc1b58dc70a660afc2d081ef00461124054804a802f129400684fb1aae005c224814100960b440528296802f13cc1ee840b1ac231ac6598203009d004e00384a5001a128c7b6800b0bc6004c2a581d1003235a40d98d6b0282005c1dd8e91003a35bc0178c790fae009a00cc1430482047a009c007094a00347b6800b0032004c0a1813f04820cbc748811f0a320572009c0071eda14dc6b48013057e00bc28c81b31ad605041dd8d6f18f20b52017c00f000e1294006800b1d1a3d1c0ff81f71ca61c946b74013800e129400684a30016178c0178013059e0b340a0811d0236075417381b2805f001c6b4800f1eda128c25285e306fa00242228d6f059a31e43e481b28033001c7b68537001e129400685e300160af40288571001a004c058804c80270aac1128d60801f001c252800d1eda178c00580190396004c15e80310a6e008401780511ad2003c1be88b7009a014c5c1404d857a3a843d48141009a06ca029c2ab037a3582007c00f03f20d22028c1430f9609040db402f800e3db40188537094a0034005821d005e014c2ba805080a7001c252800d001e004a017c0071eda00c429b84a50016003401783228063004c00384a50016072c00c800d09463db42f1854b03a206ec155801500620f145b58b89072637746b58053028204d464281550406361a029cd0719ea05540b18dd71a9500c6018822b00a6067c6b081e7051604c2029cc3507263002028c4cd150500c66ee8d6b00760a2c2664015827204fc0aa8d068027002c00c8007094a003401f801500a2412c0188a1d00262a3a018c00b000e178c25284a3001a006400a82ab00a2412c0e8803f03963db40188aab00a60152018c0190026412c252800d0556072c00c8b89051600c47488e67028213ec17f40318032412c5c4828b05562cfc18a862f1bb208f411d81ff197e00c46c1405585163772029caeb07262b42028c01500162a2c023c00b000e3db4252854b0946165c0df402f805e339200ac2b3000e129400684a3002a062c09f87df007b3a440114015800e1294006800b1eda152c017803f039600642f18015057e3a4473384471da60504026811f036613cc10e80110ada214200ac007094a002c7b6854b000e1294006802f0bc60054023803d049e04f41294015800e128c2f18051059e051402485d10b9e0052028c007094a003400581370bc6128c0f7803f023a046c35080511dbe072401140518236001c252800d007e002c0e580191eda178c05d81f502ba3d8428c81d505961d6c08f4049859e0514161838e807b002c01e81130ec1011601281cb051a3f22021cf7b146a0b5201fc0071eda07cc4328e66807b002c003876103ee09c4746403b85260a2c54140399f7e2632011c5e30cad002e00385e300721e947b2800b002e00740118f5d028202a4748803d1dbd008e136800a803b0af409d82f0802f001c0f180490282341a005c0071eda15047b287a50bc6007401081e3000e178c3d28f6d0a82007401d8039007e002c21e8d49000e3db42a0801d002e010c7b089db0ada277200ec00b087a001c011811f000e3d943d285e30039005e0038f650f4a178c00b801d8946074200bc0071eda15047b287a50bc600e400b803b004200fc02181e31ec20072021c00b087a001c2f180391eda1e942a0803b004200fc6a482051da600ae09682c880430af48738ed31a0d007600387a50bc600e47b68541002e00ec015800b087a3d940118d4900423a840158021000e007402190ab071e33a2021c007028a062c7058fec8043001c2f190e7059604b4010824d081e010c0eb82390ef9010e00385e3131226440af898e807f16c4746826f02b9005e003800b087a047c011400b800e3db400585af1d1a128c7a381990a4d004617f80010402320a005c0071eca1e9401180110016364c00b403d800e050425187a505aa) (ReplayFast.packedGroup 4 0x744000800b002200940078009023d003e00384a5001a004c0088019004a00148258001007e003c7b684a300160de427d8e67002a10f410a84f31ca603f4159812f03fe005c3b64015800e00141bc84a5001a004c00880250946412c007800b002a0acc00d8445004d006e07e8de1002f00e40cf81328023001c25184a50bc6001482581d10002003401f80131eda002c00884fb1ec2005615982aa802313bc0068e930556002408f80451bb6377463e835b019a0732004c215098d001600385e3094a003401f800100163db42a58005023a046c00a800900c6128c00d84c71ca6004200ac0b30d420722008c007094a00342518f6d017604540ae816b023d002600480050016001c7b684a50a960004006803f0946178c87385cf057e0b2c0e48f6103ea008a004c0470016074a002c0010026066c0244001800e1294006803f0026003c7b684a30bc6002c7a3816b002a047400282bf022a3adc004854b00c6011c25e85130b46030c0e98e67057e046c09a8c610336086c0ad80b703da20ac3a082311d2e004417f82870002078400f814f040201043ae8423191500260038e671d6e045415f811b023a128c2528f6d02d615dc009800f001a178c00584ef209613ec0ee84e10e9a076415583590ba600b423280590186005c00480451bb6)) (q (ReplayFast.packedGroup 2 0x84031800b1eda152c15e812b0946147c28d811f0a4e3d1a001c0030002001c82585e300ee0552001c0a30003004c0cd80071eda178c000800500120b0c08d814505a2000c7a04009800a000400384a5001a002405f80bd1f5a3f9c21d815b067e336c15f8e6704ee39d2004c007094612942f180052096) (ReplayFast.packedGroup 1 0x814105aa001c252800d0bc600040a080031d223db42518321015202b432b400382120072000c0070bc6000415e8079000e178c25280010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26535 : (runProg 6 (evenMask 217) (s26535,get4 s26535 0) p26535).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4217 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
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
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h28 h46 h52 h54 h64 h76 h84 h90 h92 h94 h102 h108 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u110 := (R (R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126) u128 128)
  have u109 := (R u126 (R u110 (R u102 Z2382 102) 110) 126)
  have u112 := (R u126 (R u110 (R u102 Z2388 102) 110) 126)
  have u106 := (R u126 (R u110 (R u102 Z2391 102) 110) 126)
  have u78 := (R u126 (R u110 (R u102 Z2394 102) 110) 126)
  have good : Claims4 f s26535 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4359,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z976,(R Z5183 u84 84),Z976,Z976⟩,⟨(R u102 Z1954 102),(R Z5799 u112 112),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R Z7751 u28 28) u92 92),(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4598,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1183,(R Z5294 u112 112),Z1183,Z1183⟩,⟨Z2204,(R (R Z6839 u28 28) u92 92),Z2204,Z2204⟩,Z3495⟩,⟨⟨(R u65 Z418 65),(R Z4935 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5523,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2610 u122 122),Z7147,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3713⟩,⟨⟨(R u7 Z722 7),(R Z5059 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u102 Z1739 102),Z5639,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2848,(R (R Z7502 u28 28) u92 92),Z2848,Z2848⟩,(R (R Z4096 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4414,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1058,Z5222,Z1058,Z1058⟩,⟨(R u7 Z1993 7),(R Z5829 u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3323,(R Z7801 u52 52),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z315 7),(R Z4657 u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1222,Z5428,Z1222,Z1222⟩,⟨(R u108 (R u76 Z2277 76) 108),Z6873,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,Z3550⟩,⟨⟨Z509,(R Z4975 u78 78),Z509,Z509⟩,⟨Z1574,(R Z5552 u112 112),Z1574,Z1574⟩,⟨Z2651,Z7232,Z2651,Z2651⟩,Z3763⟩,⟨⟨(R Z779 u12 12),(R Z5100 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1791,(R Z5673 u112 112),Z1791,Z1791⟩,⟨(R u127 Z2868 127),(R Z7555 u52 52),(R u127 Z2868 127),(R u127 Z2868 127)⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4456,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u54 Z1092 54),Z5242,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z2036,Z5855,Z2036,Z2036⟩,Z3375⟩,⟨⟨(R u71 Z333 71),Z4704,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5467 u106 106),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2427 u63 63),(R (R Z6992 u28 28) u92 92),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3616⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z4998 u78 78),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1606,Z5581,Z1606,Z1606⟩,⟨Z2703,(R (R Z7322 u28 28) u92 92),Z2703,Z2703⟩,Z3839⟩,⟨⟨(R u65 Z851 65),(R Z5122 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1831,Z5694,Z1831,Z1831⟩,⟨(R u57 Z2940 57),(R (R (R Z7595 u28 28) u52 52) u92 92),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4217⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4502,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5272 u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2075,Z6757,Z2075,Z2075⟩,Z3425⟩,⟨⟨(R u71 Z365 71),(R (R Z4916 u78 78) u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1365 u28 28),(R Z5492 u112 112),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2542 121),(R (R Z7072 u28 28) u92 92),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3661⟩,⟨⟨(R Z651 u109 109),(R (R Z5031 u78 78) u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u1 Z1672 1),(R Z5614 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2766 u118 118) u125 125),(R (R Z7434 u28 28) u92 92),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3915⟩,⟨⟨(R u90 Z910 90),(R Z5159 u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u108 Z1859 108),(R (R Z5770 u106 106) u112 112),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u57 Z3034 57),(R (R Z7692 u28 28) u92 92),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4372,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1023,(R Z5190 u84 84),Z1023,Z1023⟩,⟨(R u110 (R u102 Z1961 102) 110),Z5805,(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,⟨(R u127 Z3257 127),(R (R Z7756 u28 28) u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4614,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1191,Z5299,Z1191,Z1191⟩,⟨(R Z2212 u44 44),(R (R Z6843 u28 28) u92 92),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3505⟩,⟨⟨(R u65 Z427 65),(R (R Z4958 u78 78) u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1490,Z5527,Z1490,Z1490⟩,⟨Z2625,Z7160,Z2625,Z2625⟩,Z3733⟩,⟨⟨(R u71 Z736 71),(R Z5064 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1754,Z5644,Z1754,Z1754⟩,⟨(R u127 Z2853 127),(R (R Z7525 u28 28) u92 92),(R u127 Z2853 127),(R u127 Z2853 127)⟩,(R Z4116 u78 78)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4430 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1072,(R Z5227 u109 109),Z1072,Z1072⟩,⟨(R u71 Z2007 71),(R Z5835 u109 109),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3335,Z7818,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z320 71),(R Z4663 u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1229 u84 84),Z5439,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2310,(R (R Z6891 u28 28) u92 92),Z2310,Z2310⟩,Z3579⟩,⟨⟨(R Z518 u12 12),(R Z4982 u78 78),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1581,Z5556,Z1581,Z1581⟩,⟨Z2660,(R (R Z7250 u28 28) u92 92),Z2660,Z2660⟩,Z3786⟩,⟨⟨(R u76 Z801 76),(R Z5106 u84 84),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1802,Z5677,Z1802,Z1802⟩,⟨(R u54 Z2881 54),Z7572,(R u54 Z2881 54),(R u54 Z2881 54)⟩,(R Z4178 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4476 u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1108,(R Z5248 u106 106),Z1108,Z1108⟩,⟨Z2049,Z5863,Z2049,Z2049⟩,Z3382⟩,⟨⟨(R u7 Z337 7),Z4716,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1280 121),(R Z5471 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2463,(R (R Z6996 u28 28) u92 92),Z2463,Z2463⟩,Z3632⟩,⟨⟨Z602,(R (R (R Z5013 u78 78) u106 106) u109 109),Z602,Z602⟩,⟨(R (R Z1630 u30 30) u64 64),Z5589,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2714 u84 84),(R (R Z7353 u28 28) u92 92),(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3858⟩,⟨⟨Z859,(R (R Z5128 u84 84) u106 106),Z859,Z859⟩,⟨(R u108 Z1846 108),Z5699,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u121 Z2956 121),(R (R Z7644 u28 28) u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4224 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4560 u106 106) u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5278 u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2089 57),Z6773,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3441⟩,⟨⟨(R u71 Z369 71),(R Z4922 u78 78),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1386,Z5497,Z1386,Z1386⟩,⟨(R u121 Z2550 121),Z7099,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3668⟩,⟨⟨Z663,(R (R Z5038 u78 78) u112 112),Z663,Z663⟩,⟨(R u65 Z1694 65),Z5621,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2771 u125 125),(R (R Z7445 u28 28) u92 92),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3967⟩,⟨⟨Z926,(R (R (R Z5165 u84 84) u109 109) u112 112),Z926,Z926⟩,⟨Z1863,(R Z5776 u106 106),Z1863,Z1863⟩,⟨(R u121 Z3048 121),(R Z7716 u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4334⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4386,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1044,(R Z5212 u106 106),Z1044,Z1044⟩,⟨(R (R u102 Z1973 102) u118 118),Z5812,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R (R Z7761 u28 28) u52 52) u92 92),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4627 u109 109),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1199,Z5305,Z1199,Z1199⟩,⟨(R u108 Z2220 108),Z6850,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3519⟩,⟨⟨Z440,(R Z4963 u78 78),Z440,Z440⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5542 u106 106),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2637 u52 52),Z7191,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3741⟩,⟨⟨(R u71 Z745 71),(R Z5068 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1771,Z5650,Z1771,Z1771⟩,⟨Z2857,(R (R Z7530 u28 28) u92 92),Z2857,Z2857⟩,(R Z4138 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4442 u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,Z5232,Z1076,Z1076⟩,⟨(R u71 Z2016 71),(R Z5841 u112 112),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3351⟩,⟨⟨(R u71 Z325 71),Z4680,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1234 u84 84),Z5445,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2401,(R (R Z6922 u28 28) u92 92),Z2401,Z2401⟩,Z3595⟩,⟨⟨(R u76 Z573 76),(R Z4986 u78 78),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u127 Z1588 127),(R Z5567 u112 112),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2664,(R (R (R Z7255 u28 28) u52 52) u92 92),Z2664,Z2664⟩,Z3821⟩,⟨⟨(R u1 Z817 1),(R Z5112 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1814,(R Z5683 u109 109),Z1814,Z1814⟩,⟨Z2911,(R Z7586 u52 52),Z2911,Z2911⟩,Z4195⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4484 u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5252,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R Z2054 u38 38),(R (R Z6721 u28 28) u92 92),(R Z2054 u38 38),(R Z2054 u38 38)⟩,Z3388⟩,⟨⟨(R u7 Z341 7),(R (R Z4906 u78 78) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R u90 Z1338 90) u92 92) u122 122),Z5478,(R (R (R u90 Z1338 90) u92 92) u122 122),(R (R (R u90 Z1338 90) u92 92) u122 122)⟩,⟨Z2507,Z7010,Z2507,Z2507⟩,Z3642⟩,⟨⟨Z618,(R (R Z5018 u78 78) u106 106),Z618,Z618⟩,⟨(R (R Z1653 u92 92) u94 94),Z5593,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R Z2718 u84 84),(R (R Z7359 u28 28) u92 92),(R Z2718 u84 84),(R Z2718 u84 84)⟩,Z3862⟩,⟨⟨Z887,(R Z5133 u84 84),Z887,Z887⟩,⟨Z1850,(R Z5755 u106 106),Z1850,Z1850⟩,⟨(R u121 Z2963 121),(R (R (R Z7650 u28 28) u52 52) u92 92),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4231⟩⟩,⟨⟨⟨Z164,(R Z4570 u106 106),Z164,Z164⟩,⟨(R u71 Z1165 71),Z5283,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2123 121),Z6799,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3447⟩,⟨⟨(R u1 Z392 1),(R (R Z4927 u78 78) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1391 u92 92),Z5504,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u54 Z2566 54),Z7120,(R u54 Z2566 54),(R u54 Z2566 54)⟩,Z3691⟩,⟨⟨Z705,(R Z5045 u78 78),Z705,Z705⟩,⟨(R u65 Z1701 65),(R Z5628 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 (R u54 Z2783 54) 62),(R (R Z7450 u28 28) u92 92),(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩,(R Z4072 u78 78)⟩,⟨⟨Z958,(R (R Z5170 u84 84) u109 109),Z958,Z958⟩,⟨(R Z1893 u38 38),(R Z5783 u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z3058 121),(R (R Z7736 u28 28) u92 92),(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4345⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4400,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1051,Z5217,Z1051,Z1051⟩,⟨(R u7 Z1986 7),(R Z5823 u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3319,Z7782,Z3319,Z3319⟩⟩,⟨⟨(R Z294 u78 78),(R Z4642 u109 109),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1207,Z5419,Z1207,Z1207⟩,⟨Z2226,(R Z6867 u52 52),Z2226,Z2226⟩,Z3528⟩,⟨⟨(R Z462 u12 12),(R (R Z4971 u78 78) u109 109),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1556,(R Z5547 u106 106),Z1556,Z1556⟩,⟨Z2645,(R (R Z7205 u28 28) u92 92),Z2645,Z2645⟩,Z3758⟩,⟨⟨(R u71 Z751 71),(R (R Z5095 u84 84) u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1782,(R Z5666 u106 106),Z1782,Z1782⟩,⟨Z2863,Z7546,Z2863,Z2863⟩,(R Z4154 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4450,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1082,Z5238,Z1082,Z1082⟩,⟨(R u71 Z2022 71),(R Z5847 u112 112),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3357⟩,⟨⟨(R u71 Z329 71),Z4688,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1253 57),Z5449,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2406,(R (R Z6961 u28 28) u92 92),Z2406,Z2406⟩,Z3610⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z4993 u78 78),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R u127 Z1595 127),Z5573,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2695,Z7278,Z2695,Z2695⟩,Z3830⟩,⟨⟨(R u65 Z843 65),(R Z5118 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,(R Z5689 u112 112),Z1818,Z1818⟩,⟨(R (R Z2926 u118 118) u128 128),(R (R Z7590 u28 28) u92 92),(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩,Z4203⟩⟩,⟨⟨⟨Z88,Z4491,Z88,Z88⟩,⟨(R u7 Z1135 7),(R Z5268 u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2062,Z6741,Z2062,Z2062⟩,Z3415⟩,⟨⟨(R u71 Z361 71),(R (R Z4912 u78 78) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1355,(R Z5486 u109 109),Z1355,Z1355⟩,⟨(R u57 Z2522 57),Z7045,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3649⟩,⟨⟨Z625,(R Z5024 u78 78),Z625,Z625⟩,⟨Z1659,(R (R Z5610 u106 106) u112 112),Z1659,Z1659⟩,⟨(R u54 Z2726 54),(R (R Z7413 u28 28) u92 92),(R u54 Z2726 54),(R u54 Z2726 54)⟩,Z3868⟩,⟨⟨(R u90 Z899 90),(R (R (R Z5150 u84 84) u106 106) u112 112),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1854,(R (R Z5765 u106 106) u109 109),Z1854,Z1854⟩,⟨(R u57 Z3021 57),(R (R Z7688 u28 28) u92 92),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4244⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4590 u109 109),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u71 Z1172 71),(R Z5289 u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6823,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3470⟩,⟨⟨(R u1 Z401 1),(R Z4931 u78 78),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1461,Z5515,Z1461,Z1461⟩,⟨Z2596,(R (R Z7132 u28 28) u92 92),Z2596,Z2596⟩,Z3707⟩,⟨⟨(R u7 Z714 7),(R Z5051 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1712,(R Z5634 u112 112),Z1712,Z1712⟩,⟨Z2826,Z7476,Z2826,Z2826⟩,(R (R Z4084 u78 78) u106 106)⟩,⟨⟨(R Z967 u84 84),(R (R Z5176 u84 84) u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u102 Z1903 102),(R Z5793 u109 109),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R Z7746 u28 28) u52 52) u92 92),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,Z4355⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4360,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z982,(R Z5185 u84 84),Z982,Z982⟩,⟨(R u110 (R u102 Z1955 102) 110),(R Z5800 u112 112),(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨(R u127 Z3254 127),(R (R (R Z7752 u28 28) u52 52) u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4599,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1184,(R Z5295 u112 112),Z1184,Z1184⟩,⟨Z2207,(R (R Z6840 u28 28) u92 92),Z2207,Z2207⟩,Z3498⟩,⟨⟨(R u65 Z421 65),(R Z4954 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1484,(R Z5524 u109 109),Z1484,Z1484⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7150 u52 52),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3715⟩,⟨⟨(R u7 Z723 7),(R Z5060 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1741,Z5640,Z1741,Z1741⟩,⟨(R Z2849 u63 63),(R (R Z7512 u28 28) u92 92),(R Z2849 u63 63),(R Z2849 u63 63)⟩,(R Z4108 u78 78)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4416,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1064,Z5223,Z1064,Z1064⟩,⟨(R u7 Z1995 7),(R Z5830 u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3326,(R Z7806 u52 52),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z317 7),(R Z4658 u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1223,Z5431,Z1223,Z1223⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z6876 u52 52),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,Z3572⟩,⟨⟨Z512,(R Z4976 u78 78),Z512,Z512⟩,⟨(R Z1577 u63 63),Z5553,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2655,(R (R Z7238 u28 28) u92 92),Z2655,Z2655⟩,Z3764⟩,⟨⟨(R Z780 u12 12),(R Z5102 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1794,Z5674,Z1794,Z1794⟩,⟨(R u127 Z2869 127),Z7556,(R u127 Z2869 127),(R u127 Z2869 127)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4458,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1097 u30 30),Z5243,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2038,Z5857,Z2038,Z2038⟩,Z3376⟩,⟨⟨Z334,Z4709,Z334,Z334⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5468 u106 106),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u127 Z2444 127),(R (R Z6993 u28 28) u92 92),(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3618⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z4999 u78 78),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1614,Z5582,Z1614,Z1614⟩,⟨Z2704,Z7326,Z2704,Z2704⟩,Z3840⟩,⟨⟨(R u65 Z853 65),(R Z5123 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5695,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u57 Z2946 57),(R (R Z7596 u28 28) u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4218⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4504,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5273 u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2081 u112 112),Z6758,(R Z2081 u112 112),(R Z2081 u112 112)⟩,Z3427⟩,⟨⟨(R u71 Z366 71),(R (R Z4917 u78 78) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1378,Z5494,Z1378,Z1378⟩,⟨(R u121 Z2544 121),Z7076,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3663⟩,⟨⟨Z653,(R (R Z5032 u78 78) u109 109),Z653,Z653⟩,⟨(R u1 Z1678 1),(R Z5615 u106 106),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7437,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3927⟩,⟨⟨(R Z913 u84 84),(R Z5161 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1860,(R (R Z5771 u106 106) u112 112),Z1860,Z1860⟩,⟨(R u127 (R u121 Z3045 121) 127),(R (R Z7694 u28 28) u92 92),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩,Z4320⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4374,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1025,Z5208,Z1025,Z1025⟩,⟨(R u102 Z1963 102),Z5807,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R (R Z7757 u28 28) u52 52) u92 92),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4622 u109 109) u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1193,Z5300,Z1193,Z1193⟩,⟨(R Z2213 u44 44),(R (R Z6845 u28 28) u92 92),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3509⟩,⟨⟨(R u65 Z428 65),(R (R Z4959 u78 78) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5528,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2632,(R Z7165 u52 52),Z2632,Z2632⟩,Z3735⟩,⟨⟨(R u71 Z739 71),(R (R Z5065 u84 84) u109 109),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u102 Z1757 102),Z5645,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2854,(R (R Z7526 u28 28) u92 92),Z2854,Z2854⟩,(R Z4122 u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4432 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1073,(R Z5228 u112 112),Z1073,Z1073⟩,⟨(R u71 Z2010 71),(R Z5838 u112 112),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3337,(R Z7821 u52 52),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z321 71),(R Z4666 u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1230 u84 84),Z5440,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6892,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3589⟩,⟨⟨(R u76 Z525 76),(R (R Z4983 u78 78) u109 109),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1582,(R Z5560 u109 109),Z1582,Z1582⟩,⟨Z2661,(R (R Z7251 u28 28) u92 92),Z2661,Z2661⟩,Z3787⟩,⟨⟨(R (R Z808 u78 78) u112 112),(R (R Z5108 u84 84) u112 112),(R (R Z808 u78 78) u112 112),(R (R Z808 u78 78) u112 112)⟩,⟨Z1805,(R (R Z5680 u109 109) u112 112),Z1805,Z1805⟩,⟨Z2888,(R (R Z7578 u28 28) u92 92),Z2888,Z2888⟩,(R Z4180 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4477,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1114,Z5249,Z1114,Z1114⟩,⟨Z2050,Z5864,Z2050,Z2050⟩,Z3384⟩,⟨⟨(R u7 Z338 7),Z4722,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u90 Z1322 90),Z5475,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z6998 u28 28) u92 92),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3633⟩,⟨⟨Z605,(R (R Z5015 u78 78) u106 106),Z605,Z605⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5590 u109 109),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2715 u84 84),(R (R Z7355 u28 28) u92 92),(R Z2715 u84 84),(R Z2715 u84 84)⟩,Z3859⟩,⟨⟨Z864,(R Z5129 u84 84),Z864,Z864⟩,⟨Z1847,Z5702,Z1847,Z1847⟩,⟨(R u121 Z2957 121),(R (R Z7646 u28 28) u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4226 u112 112)⟩⟩,⟨⟨⟨Z141,(R (R Z4562 u106 106) u112 112),Z141,Z141⟩,⟨(R u71 Z1158 71),Z5279,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2091 57),(R (R Z6783 u28 28) u92 92),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3443⟩,⟨⟨(R u71 Z370 71),(R Z4923 u78 78),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1388 u92 92),Z5500,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u121 Z2551 121),Z7101,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3670⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5042 u78 78),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1695 65),Z5622,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 (R u54 Z2774 54) 62),(R (R Z7446 u28 28) u92 92),(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩,(R (R Z4050 u78 78) u84 84)⟩,⟨⟨Z935,(R (R Z5166 u84 84) u109 109),Z935,Z935⟩,⟨(R u108 Z1864 108),(R Z5777 u106 106),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7732 u52 52),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩,(R Z4338 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4390 u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1046,(R Z5214 u109 109),Z1046,Z1046⟩,⟨Z1977,Z5814,Z1977,Z1977⟩,⟨(R u127 (R Z3263 u125 125) 127),(R (R Z7762 u28 28) u92 92),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4636 u109 109),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1200,Z5307,Z1200,Z1200⟩,⟨(R u108 Z2222 108),Z6860,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3521⟩,⟨⟨Z447,(R Z4966 u78 78),Z447,Z447⟩,⟨Z1553,(R (R Z5544 u106 106) u112 112),Z1553,Z1553⟩,⟨Z2640,(R (R Z7192 u28 28) u92 92),Z2640,Z2640⟩,Z3750⟩,⟨⟨(R u71 Z746 71),(R Z5071 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1773,(R Z5663 u106 106),Z1773,Z1773⟩,⟨(R u127 Z2859 127),Z7533,(R u127 Z2859 127),(R u127 Z2859 127)⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4446,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1077,Z5233,Z1077,Z1077⟩,⟨(R u71 Z2018 71),(R Z5843 u112 112),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3352⟩,⟨⟨(R u71 Z326 71),Z4681,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1235,(R Z5446 u109 109),Z1235,Z1235⟩,⟨Z2402,(R (R Z6936 u28 28) u92 92),Z2402,Z2402⟩,Z3596⟩,⟨⟨(R u76 Z574 76),(R Z4987 u78 78),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u127 Z1589 127),(R Z5568 u112 112),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2665,Z7259,Z2665,Z2665⟩,Z3823⟩,⟨⟨(R u1 Z823 1),(R Z5113 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1815,(R Z5684 u109 109),Z1815,Z1815⟩,⟨Z2914,Z7587,Z2914,Z2914⟩,Z4196⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4486 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5254,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2055,Z6725,Z2055,Z2055⟩,Z3390⟩,⟨⟨(R u7 Z342 7),(R (R Z4908 u78 78) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5479,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u57 Z2509 57),Z7016,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3644⟩,⟨⟨Z620,(R (R Z5019 u78 78) u106 106),Z620,Z620⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5594,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2719,(R (R (R Z7360 u28 28) u52 52) u92 92),Z2719,Z2719⟩,Z3863⟩,⟨⟨(R Z888 u26 26),(R Z5134 u84 84),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1851,(R Z5758 u106 106),Z1851,Z1851⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7665 u52 52),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,Z4234⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4574 u106 106),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u71 Z1167 71),(R Z5286 u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2125 121),(R (R Z6808 u28 28) u92 92),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3452⟩,⟨⟨(R u1 Z395 1),(R Z4928 u78 78),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1392 u92 92),Z5506,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R Z7129 u28 28) u92 92),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3692⟩,⟨⟨(R u7 Z707 7),(R Z5047 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1703 65),(R Z5629 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 (R u54 Z2787 54) 62),(R (R Z7452 u28 28) u92 92),(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩,(R Z4074 u78 78)⟩,⟨⟨Z961,(R (R Z5172 u84 84) u112 112),Z961,Z961⟩,⟨(R Z1894 u38 38),(R Z5784 u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z3059 121),(R (R Z7741 u28 28) u92 92),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4347⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4405,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1053,Z5218,Z1053,Z1053⟩,⟨(R u7 Z1987 7),(R Z5824 u109 109),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3320,Z7786,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z302 7),(R Z4644 u109 109),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1210,(R Z5424 u112 112),Z1210,Z1210⟩,⟨Z2228,Z6869,Z2228,Z2228⟩,Z3545⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R (R Z4972 u78 78) u112 112),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1558,(R Z5548 u106 106),Z1558,Z1558⟩,⟨Z2646,Z7209,Z2646,Z2646⟩,Z3759⟩,⟨⟨Z758,(R Z5096 u84 84),Z758,Z758⟩,⟨Z1787,(R Z5667 u106 106),Z1787,Z1787⟩,⟨Z2864,Z7547,Z2864,Z2864⟩,(R (R Z4162 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4453,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u54 Z1083 54),(R Z5239 u109 109),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u71 Z2023 71),(R Z5848 u112 112),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3359⟩,⟨⟨(R u71 Z330 71),Z4696,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1254 57),Z5450,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2408,Z6965,Z2408,Z2408⟩,Z3613⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R (R Z4994 u78 78) u109 109),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R u127 Z1597 127),Z5574,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2697,(R Z7281 u52 52),Z2697,Z2697⟩,Z3833⟩,⟨⟨(R u65 Z845 65),(R (R Z5119 u84 84) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1819,(R Z5690 u112 112),Z1819,Z1819⟩,⟨(R (R Z2928 u118 118) u128 128),(R (R Z7591 u28 28) u92 92),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,Z4206⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4492,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5269 u106 106) u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u102 Z2068 102),Z6742,(R u102 Z2068 102),(R u102 Z2068 102)⟩,Z3417⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4913 u78 78) u84 84) u109 109),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1358,(R Z5488 u112 112),Z1358,Z1358⟩,⟨(R u121 Z2535 121),Z7047,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3651⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z5025 u78 78),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u1 Z1663 1),(R Z5611 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2735,Z7417,Z2735,Z2735⟩,Z3875⟩,⟨⟨(R u90 Z907 90),(R (R Z5151 u84 84) u106 106),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u108 Z1855 108),(R (R Z5766 u106 106) u109 109),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u57 Z3022 57),(R (R Z7689 u28 28) u92 92),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4248⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4592 u109 109),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1174 71),(R Z5290 u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6827 u52 52),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3471⟩,⟨⟨(R u1 Z402 1),(R Z4932 u78 78),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1464,Z5517,Z1464,Z1464⟩,⟨Z2602,Z7139,Z2602,Z2602⟩,Z3708⟩,⟨⟨(R u7 Z716 7),(R Z5052 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1720,(R Z5635 u112 112),Z1720,Z1720⟩,⟨Z2831,(R Z7477 u52 52),Z2831,Z2831⟩,(R Z4086 u78 78)⟩,⟨⟨(R Z968 u84 84),(R Z5179 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1923 u109 109),(R Z5794 u109 109),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z7747 u28 28) u92 92),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,Z4356⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4362,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5187 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u102 Z1957 102),Z5803,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z3255 127),(R (R Z7753 u28 28) u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4608,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1187,(R Z5296 u112 112),Z1187,Z1187⟩,⟨Z2209,(R (R Z6841 u28 28) u92 92),Z2209,Z2209⟩,Z3500⟩,⟨⟨(R u65 Z422 65),(R (R Z4956 u78 78) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1485,(R Z5525 u112 112),Z1485,Z1485⟩,⟨(R (R Z2612 u118 118) u122 122),Z7151,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3716⟩,⟨⟨(R u7 Z725 7),(R Z5061 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u102 Z1744 102),Z5641,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R Z2850 u63 63),(R (R Z7522 u28 28) u92 92),(R Z2850 u63 63),(R Z2850 u63 63)⟩,(R Z4111 u78 78)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4422,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1067,(R Z5225 u106 106),Z1067,Z1067⟩,⟨(R u7 Z1996 7),(R Z5832 u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3328,(R Z7810 u52 52),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z318 71),(R Z4659 u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1224,(R Z5433 u106 106),Z1224,Z1224⟩,⟨(R u108 (R u76 Z2288 76) 108),(R Z6881 u52 52),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,Z3574⟩,⟨⟨(R Z514 u12 12),(R Z4979 u78 78),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1579 u63 63),Z5554,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2656,Z7242,Z2656,Z2656⟩,Z3780⟩,⟨⟨(R Z783 u12 12),(R Z5103 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1797,Z5675,Z1797,Z1797⟩,⟨Z2874,Z7560,Z2874,Z2874⟩,(R Z4174 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4462,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1103,Z5244,Z1103,Z1103⟩,⟨Z2047,Z5858,Z2047,Z2047⟩,Z3378⟩,⟨⟨(R u7 Z335 7),Z4711,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1274 121),(R Z5469 u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u127 Z2446 127),(R (R Z6994 u28 28) u92 92),(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3619⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z5000 u78 78),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5584,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2706,(R (R Z7333 u28 28) u92 92),Z2706,Z2706⟩,Z3841⟩,⟨⟨(R u65 Z854 65),(R Z5124 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1842 u44 44) u52 52),Z5696,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7633 u28 28) u92 92),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4220⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4506,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5274 u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,(R Z6762 u52 52),Z2083,Z2083⟩,Z3428⟩,⟨⟨(R u71 Z367 71),(R (R Z4918 u78 78) u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1379,Z5495,Z1379,Z1379⟩,⟨(R u121 Z2547 121),Z7090,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3665⟩,⟨⟨Z654,(R (R Z5036 u78 78) u112 112),Z654,Z654⟩,⟨(R u65 Z1689 65),Z5619,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7441,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3939⟩,⟨⟨Z922,(R Z5162 u84 84),Z922,Z922⟩,⟨(R u108 Z1861 108),(R (R Z5772 u106 106) u112 112),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u121 Z3046 121),(R (R (R Z7695 u28 28) u52 52) u92 92),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4376,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1028,Z5209,Z1028,Z1028⟩,⟨(R u110 (R u102 Z1965 102) 110),Z5809,(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R Z7758 u28 28) u92 92),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z247,(R (R Z4624 u109 109) u112 112),Z247,Z247⟩,⟨Z1195,Z5301,Z1195,Z1195⟩,⟨(R u108 Z2216 108),(R (R (R Z6846 u28 28) u52 52) u92 92),(R u108 Z2216 108),(R u108 Z2216 108)⟩,Z3512⟩,⟨⟨(R u65 Z430 65),(R Z4960 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5529,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2634 u52 52),(R (R Z7178 u28 28) u92 92),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3737⟩,⟨⟨(R u71 Z740 71),(R (R Z5066 u84 84) u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1762 u106 106),Z5647,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2855,(R (R Z7528 u28 28) u92 92),Z2855,Z2855⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4438 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1074,Z5229,Z1074,Z1074⟩,⟨(R u71 Z2012 71),(R Z5839 u112 112),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3339,(R Z7825 u52 52),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z322 71),Z4674,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1231 u84 84),Z5441,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6895,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3591⟩,⟨⟨(R u76 Z529 76),(R (R Z4984 u78 78) u112 112),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u127 Z1583 127),(R Z5563 u109 109),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2662,(R (R Z7252 u28 28) u92 92),Z2662,Z2662⟩,Z3789⟩,⟨⟨Z811,(R Z5109 u84 84),Z811,Z811⟩,⟨Z1808,(R Z5681 u109 109),Z1808,Z1808⟩,⟨(R (R Z2903 u52 52) u64 64),Z7582,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4478,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5250 u109 109),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R Z2052 u38 38),Z5866,(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3385⟩,⟨⟨(R u7 Z339 7),Z4724,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),Z5476,(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z6999 u28 28) u52 52) u92 92),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3635⟩,⟨⟨Z609,(R (R Z5016 u78 78) u106 106),Z609,Z609⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5591 u112 112),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2716 u84 84),(R (R Z7356 u28 28) u92 92),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3860⟩,⟨⟨Z877,(R (R Z5130 u84 84) u109 109),Z877,Z877⟩,⟨Z1848,Z5703,Z1848,Z1848⟩,⟨(R u121 Z2961 121),(R (R Z7647 u28 28) u92 92),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4228 u112 112)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4564 u106 106) u112 112),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u71 Z1161 71),Z5281,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2095 57),Z6787,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3445⟩,⟨⟨Z387,(R Z4924 u78 78),Z387,Z387⟩,⟨(R Z1389 u92 92),Z5501,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2556,Z7102,Z2556,Z2556⟩,Z3689⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5043 u78 78),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1698 65),Z5623,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 (R u54 Z2777 54) 62),(R (R Z7447 u28 28) u92 92),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,(R Z4056 u78 78)⟩,⟨⟨Z938,(R (R Z5168 u84 84) u109 109),Z938,Z938⟩,⟨Z1867,(R Z5779 u106 106),Z1867,Z1867⟩,⟨(R u127 (R u121 Z3056 121) 127),(R (R Z7734 u28 28) u92 92),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩,(R Z4340 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4394 u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1047,(R Z5215 u112 112),Z1047,Z1047⟩,⟨(R u7 Z1981 7),(R (R Z5817 u109 109) u112 112),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3317,(R (R (R Z7768 u28 28) u52 52) u92 92),Z3317,Z3317⟩⟩,⟨⟨(R Z271 u38 38),(R Z4638 u109 109),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1203,Z5308,Z1203,Z1203⟩,⟨(R u108 Z2223 108),(R Z6861 u52 52),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3522⟩,⟨⟨Z458,(R Z4967 u78 78),Z458,Z458⟩,⟨Z1554,(R Z5545 u106 106),Z1554,Z1554⟩,⟨Z2642,Z7195,Z2642,Z2642⟩,Z3756⟩,⟨⟨(R u71 Z748 71),(R Z5089 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1776,(R (R Z5664 u106 106) u109 109),Z1776,Z1776⟩,⟨(R u127 Z2860 127),Z7539,(R u127 Z2860 127),(R u127 Z2860 127)⟩,(R Z4144 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4447,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1079,Z5235,Z1079,Z1079⟩,⟨(R u71 Z2019 71),(R Z5844 u112 112),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3353⟩,⟨⟨(R u71 Z327 71),Z4682,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1248 57),(R Z5447 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2403,Z6940,Z2403,Z2403⟩,Z3608⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z4988 u78 78),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R u127 Z1592 127),(R Z5569 u112 112),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2693,Z7266,Z2693,Z2693⟩,Z3824⟩,⟨⟨(R u1 Z830 1),(R Z5115 u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1816,(R Z5687 u112 112),Z1816,Z1816⟩,⟨Z2923,(R (R Z7588 u28 28) u92 92),Z2923,Z2923⟩,Z4200⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4489,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1129,Z5255,Z1129,Z1129⟩,⟨(R u102 Z2057 102),(R (R Z6738 u28 28) u92 92),(R u102 Z2057 102),(R u102 Z2057 102)⟩,Z3412⟩,⟨⟨(R u7 Z343 7),(R (R Z4909 u78 78) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122),(R Z5482 u109 109),(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122)⟩,⟨(R u57 Z2518 57),Z7022,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3645⟩,⟨⟨Z621,(R (R Z5021 u78 78) u109 109),Z621,Z621⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5595,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R u54 Z2722 54),Z7378,(R u54 Z2722 54),(R u54 Z2722 54)⟩,Z3864⟩,⟨⟨(R u90 Z895 90),(R Z5135 u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u108 Z1852 108),(R Z5759 u106 106),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z3018,(R Z7671 u52 52),Z3018,Z3018⟩,Z4237⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4578 u106 106),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u71 Z1169 71),(R Z5287 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2131 u106 106) u109 109),Z6812,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,Z3458⟩,⟨⟨(R u1 Z396 1),(R (R Z4929 u78 78) u109 109),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1393,Z5509,Z1393,Z1393⟩,⟨Z2589,(R (R Z7130 u28 28) u92 92),Z2589,Z2589⟩,Z3694⟩,⟨⟨(R u7 Z710 7),(R Z5048 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1704 65),(R Z5630 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7455,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,(R Z4076 u78 78)⟩,⟨⟨(R Z964 u84 84),(R (R Z5174 u84 84) u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1895 u38 38),(R (R Z5789 u109 109) u112 112),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u121 Z3060 121),(R (R Z7742 u28 28) u92 92),(R u121 Z3060 121),(R u121 Z3060 121)⟩,Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4408,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1054,Z5219,Z1054,Z1054⟩,⟨(R u7 Z1990 7),(R Z5825 u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3321,Z7797,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z304 7),(R Z4650 u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1212,Z5425,Z1212,Z1212⟩,⟨Z2233,Z6871,Z2233,Z2233⟩,Z3546⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z4973 u78 78),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1559,(R Z5549 u106 106),Z1559,Z1559⟩,⟨Z2647,(R (R Z7217 u28 28) u92 92),Z2647,Z2647⟩,Z3760⟩,⟨⟨Z768,(R Z5098 u84 84),Z768,Z768⟩,⟨Z1788,(R Z5668 u106 106),Z1788,Z1788⟩,⟨(R u127 Z2865 127),Z7551,(R u127 Z2865 127),(R u127 Z2865 127)⟩,(R Z4166 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4454,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u54 Z1086 54),(R Z5240 u112 112),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z2030,(R Z5850 u112 112),Z2030,Z2030⟩,Z3372⟩,⟨⟨(R u71 Z331 71),Z4698,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5451,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2412,(R (R Z6972 u28 28) u92 92),Z2412,Z2412⟩,Z3614⟩,⟨⟨(R u76 Z583 76),(R Z4996 u78 78),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u127 Z1598 127),Z5575,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2698,(R (R Z7297 u28 28) u92 92),Z2698,Z2698⟩,Z3835⟩,⟨⟨(R u65 Z847 65),(R (R Z5120 u84 84) u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1822,(R Z5691 u112 112),Z1822,Z1822⟩,⟨(R Z2929 u128 128),(R (R Z7592 u28 28) u92 92),(R Z2929 u128 128),(R Z2929 u128 128)⟩,(R Z4214 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4494,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5270 u106 106) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u102 Z2069 102),Z6749,(R u102 Z2069 102),(R u102 Z2069 102)⟩,Z3422⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4914 u78 78) u84 84) u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1363 u28 28),(R Z5490 u112 112),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2538 121),(R (R Z7058 u28 28) u92 92),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3653⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z5026 u78 78),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u1 Z1666 1),(R Z5612 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2758,Z7418,Z2758,Z2758⟩,Z3881⟩,⟨⟨(R u90 Z908 90),(R (R Z5153 u84 84) u106 106),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1857,(R (R Z5768 u106 106) u112 112),Z1857,Z1857⟩,⟨(R u57 Z3032 57),(R (R Z7690 u28 28) u92 92),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4314⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4594 u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5292 u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2189,(R (R Z6829 u28 28) u92 92),Z2189,Z2189⟩,Z3472⟩,⟨⟨(R u1 Z405 1),(R Z4933 u78 78),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5518,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2607 u118 118) u122 122),Z7145,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3710⟩,⟨⟨(R u7 Z719 7),(R Z5054 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1726,(R Z5636 u112 112),Z1726,Z1726⟩,⟨Z2832,(R (R Z7491 u28 28) u92 92),Z2832,Z2832⟩,(R Z4088 u78 78)⟩,⟨⟨Z971,(R Z5180 u84 84),Z971,Z971⟩,⟨(R u102 Z1951 102),(R Z5796 u112 112),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z7748 u28 28) u92 92),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,Z4357⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4364,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5188 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u110 (R u102 Z1959 102) 110),Z5804,(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨(R u127 Z3256 127),(R (R Z7754 u28 28) u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4610,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1189,Z5298,Z1189,Z1189⟩,⟨(R Z2210 u44 44),(R (R Z6842 u28 28) u92 92),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3501⟩,⟨⟨(R u65 Z424 65),(R Z4957 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1487,Z5526,Z1487,Z1487⟩,⟨Z2613,Z7158,Z2613,Z2613⟩,Z3722⟩,⟨⟨(R u71 Z733 71),(R (R Z5063 u84 84) u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u102 Z1750 102),Z5643,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2852,(R (R Z7524 u28 28) u92 92),Z2852,Z2852⟩,(R Z4114 u78 78)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4423,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1070,Z5226,Z1070,Z1070⟩,⟨(R u7 Z1997 7),(R Z5833 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3333,(R Z7817 u52 52),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z319 71),(R Z4662 u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1228,Z5437,Z1228,Z1228⟩,⟨(R (R u108 (R Z2289 u106 106) 108) u112 112),(R Z6883 u52 52),(R (R u108 (R Z2289 u106 106) 108) u112 112),(R (R u108 (R Z2289 u106 106) 108) u112 112)⟩,Z3575⟩,⟨⟨(R Z515 u12 12),(R (R Z4981 u78 78) u106 106),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1580,Z5555,Z1580,Z1580⟩,⟨Z2659,(R (R Z7249 u28 28) u92 92),Z2659,Z2659⟩,Z3784⟩,⟨⟨(R u76 Z790 76),(R (R Z5105 u84 84) u106 106),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1799,Z5676,Z1799,Z1799⟩,⟨Z2878,(R (R Z7568 u28 28) u92 92),Z2878,Z2878⟩,(R Z4176 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4474 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1105,Z5245,Z1105,Z1105⟩,⟨Z2048,Z5860,Z2048,Z2048⟩,Z3380⟩,⟨⟨(R u7 Z336 7),Z4712,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1279 121),(R Z5470 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2449 u109 109) u112 112),(R (R Z6995 u28 28) u92 92),(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,Z3620⟩,⟨⟨Z599,(R (R Z5012 u78 78) u106 106),Z599,Z599⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5588 u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2709,Z7347,Z2709,Z2709⟩,Z3854⟩,⟨⟨(R u65 Z856 65),(R Z5125 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1845,Z5698,Z1845,Z1845⟩,⟨(R u121 Z2955 121),Z7637,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4221 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4554 u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5275 u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2086 57),(R (R Z6769 u28 28) u92 92),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3430⟩,⟨⟨(R u71 Z368 71),(R (R Z4919 u78 78) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1384,Z5496,Z1384,Z1384⟩,⟨(R u121 Z2548 121),(R (R Z7097 u28 28) u92 92),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3666⟩,⟨⟨Z657,(R (R Z5037 u78 78) u112 112),Z657,Z657⟩,⟨(R u65 Z1692 65),Z5620,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R Z7444 u28 28) u92 92),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R Z3947 u112 112)⟩,⟨⟨Z924,(R Z5163 u84 84),Z924,Z924⟩,⟨(R u108 Z1862 108),(R Z5775 u106 106),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u121 Z3047 121),Z7711,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4330 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4382 u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1032,Z5210,Z1032,Z1032⟩,⟨(R u110 (R u102 Z1968 102) 110),Z5811,(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R Z7760 u28 28) u92 92),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z268,(R Z4625 u109 109),Z268,Z268⟩,⟨Z1197,Z5304,Z1197,Z1197⟩,⟨(R u108 Z2217 108),(R (R Z6847 u28 28) u92 92),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3517⟩,⟨⟨(R u65 Z431 65),(R Z4962 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5530,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2635 u52 52),Z7182,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3739⟩,⟨⟨(R u71 Z742 71),(R Z5067 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1768,Z5648,Z1768,Z1768⟩,⟨(R u127 Z2856 127),(R (R (R Z7529 u28 28) u52 52) u92 92),(R u127 Z2856 127),(R u127 Z2856 127)⟩,(R Z4134 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4440 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1075,Z5231,Z1075,Z1075⟩,⟨(R u71 Z2013 71),(R Z5840 u112 112),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3341,(R Z7832 u52 52),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z324 71),Z4676,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1233 u84 84),(R Z5444 u106 106),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6911,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3593⟩,⟨⟨Z545,(R Z4985 u78 78),Z545,Z545⟩,⟨(R u127 Z1586 127),(R Z5566 u112 112),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2663,(R (R Z7254 u28 28) u92 92),Z2663,Z2663⟩,Z3818⟩,⟨⟨(R u1 Z814 1),(R Z5111 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1813,(R Z5682 u109 109),Z1813,Z1813⟩,⟨Z2910,Z7585,Z2910,Z2910⟩,Z4193⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4482 u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5251 u112 112),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2053 u38 38),Z5869,(R Z2053 u38 38),(R Z2053 u38 38)⟩,Z3386⟩,⟨⟨(R u7 Z340 7),(R (R Z4904 u78 78) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122),Z5477,(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7003,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3639⟩,⟨⟨Z615,(R (R Z5017 u78 78) u106 106),Z615,Z615⟩,⟨Z1640,Z5592,Z1640,Z1640⟩,⟨(R Z2717 u84 84),(R (R Z7357 u28 28) u92 92),(R Z2717 u84 84),(R Z2717 u84 84)⟩,Z3861⟩,⟨⟨(R Z885 u26 26),(R (R Z5131 u84 84) u112 112),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u108 Z1849 108),Z5705,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u121 Z2962 121),(R (R Z7649 u28 28) u92 92),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4229⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4566 u106 106),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u71 Z1163 71),Z5282,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2099 57),(R (R Z6796 u28 28) u92 92),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3446⟩,⟨⟨(R u1 Z389 1),(R Z4925 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1390 u92 92),Z5503,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2560,Z7110,Z2560,Z2560⟩,Z3690⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5044 u78 78),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1700 65),(R Z5626 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 (R u54 Z2781 54) 62),(R (R Z7448 u28 28) u92 92),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,(R Z4068 u78 78)⟩,⟨⟨Z940,(R (R Z5169 u84 84) u109 109),Z940,Z940⟩,⟨Z1871,(R Z5781 u106 106),Z1871,Z1871⟩,⟨(R u127 (R u121 Z3057 121) 127),(R (R Z7735 u28 28) u92 92),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩,(R Z4342 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4396 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1049,Z5216,Z1049,Z1049⟩,⟨(R u7 Z1984 7),(R (R Z5819 u109 109) u112 112),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3318,Z7776,Z3318,Z3318⟩⟩,⟨⟨(R u102 Z289 102),(R Z4640 u109 109),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1205,Z5310,Z1205,Z1205⟩,⟨(R u108 Z2224 108),Z6863,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3524⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z4970 u78 78),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1555,(R Z5546 u106 106),Z1555,Z1555⟩,⟨Z2643,Z7196,Z2643,Z2643⟩,Z3757⟩,⟨⟨(R u71 Z749 71),(R Z5090 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1779,(R (R Z5665 u106 106) u112 112),Z1779,Z1779⟩,⟨(R u127 Z2862 127),Z7540,(R u127 Z2862 127),(R u127 Z2862 127)⟩,(R (R Z4150 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4448,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u54 Z1080 54),(R Z5237 u106 106),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u71 Z2021 71),(R Z5845 u112 112),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3355⟩,⟨⟨(R u71 Z328 71),Z4684,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1250 57),Z5448,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2405,(R (R Z6949 u28 28) u92 92),Z2405,Z2405⟩,Z3609⟩,⟨⟨(R u76 Z577 76),(R (R Z4992 u78 78) u106 106),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u127 Z1594 127),(R Z5570 u112 112),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2694,Z7272,Z2694,Z2694⟩,Z3829⟩,⟨⟨(R u65 Z840 65),(R (R Z5117 u84 84) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1817,(R Z5688 u112 112),Z1817,Z1817⟩,⟨(R (R Z2925 u118 118) u128 128),(R (R Z7589 u28 28) u92 92),(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩,Z4202⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4490,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1132 7),Z5256,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u102 Z2059 102),Z6740,(R u102 Z2059 102),(R u102 Z2059 102)⟩,Z3413⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4911 u78 78) u84 84) u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1341,(R Z5485 u109 109),Z1341,Z1341⟩,⟨(R u57 Z2521 57),Z7026,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3647⟩,⟨⟨Z623,(R Z5023 u78 78),Z623,Z623⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5596,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u54 Z2725 54),(R (R Z7401 u28 28) u92 92),(R u54 Z2725 54),(R u54 Z2725 54)⟩,Z3866⟩,⟨⟨Z897,(R Z5136 u84 84),Z897,Z897⟩,⟨(R u108 Z1853 108),(R (R Z5762 u106 106) u109 109),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u57 Z3020 57),Z7672,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4240⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4582 u106 106),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u71 Z1171 71),(R Z5288 u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z6819 u28 28) u92 92),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3469⟩,⟨⟨(R u1 Z398 1),(R (R Z4930 u78 78) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1447,(R Z5511 u106 106),Z1447,Z1447⟩,⟨Z2590,(R (R Z7131 u28 28) u92 92),Z2590,Z2590⟩,Z3696⟩,⟨⟨(R u7 Z713 7),(R Z5049 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1706,(R Z5632 u112 112),Z1706,Z1706⟩,⟨Z2825,Z7474,Z2825,Z2825⟩,(R (R Z4082 u78 78) u106 106)⟩,⟨⟨(R Z966 u84 84),(R (R Z5175 u84 84) u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u102 Z1898 102),(R Z5790 u109 109),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z3071,(R (R Z7743 u28 28) u92 92),Z3071,Z3071⟩,Z4353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4409,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1056,Z5220,Z1056,Z1056⟩,⟨(R u7 Z1992 7),(R Z5826 u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3322,Z7800,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z305 7),(R Z4654 u112 112),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1217,Z5427,Z1217,Z1217⟩,⟨Z2241,(R Z6872 u52 52),Z2241,Z2241⟩,Z3548⟩,⟨⟨Z493,(R Z4974 u78 78),Z493,Z493⟩,⟨Z1564,(R Z5551 u109 109),Z1564,Z1564⟩,⟨Z2649,Z7221,Z2649,Z2649⟩,Z3762⟩,⟨⟨Z774,(R Z5099 u84 84),Z774,Z774⟩,⟨Z1790,(R Z5669 u106 106),Z1790,Z1790⟩,⟨(R u127 Z2866 127),Z7552,(R u127 Z2866 127),(R u127 Z2866 127)⟩,(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4455,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1088,Z5241,Z1088,Z1088⟩,⟨Z2035,Z5854,Z2035,Z2035⟩,Z3373⟩,⟨⟨(R u71 Z332 71),Z4700,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z5466 u106 106) u112 112),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R Z2426 u63 63),(R (R Z6982 u28 28) u92 92),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3615⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z4997 u78 78),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1600,Z5578,Z1600,Z1600⟩,⟨Z2700,(R (R Z7310 u28 28) u92 92),Z2700,Z2700⟩,Z3837⟩,⟨⟨(R u65 Z849 65),(R Z5121 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1825,Z5693,Z1825,Z1825⟩,⟨(R (R Z2930 u118 118) u128 128),(R (R Z7594 u28 28) u92 92),(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩,(R Z4216 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4498,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5271 u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u102 Z2072 102),(R (R Z6754 u28 28) u92 92),(R u102 Z2072 102),(R u102 Z2072 102)⟩,Z3424⟩,⟨⟨(R u71 Z364 71),(R (R Z4915 u78 78) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1364 u28 28),(R Z5491 u112 112),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2541 121),Z7060,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3656⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z5030 u78 78) u109 109),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u1 Z1669 1),(R Z5613 u106 106),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2761,(R (R Z7424 u28 28) u92 92),Z2761,Z2761⟩,(R Z3903 u84 84)⟩,⟨⟨Z909,(R (R Z5155 u84 84) u106 106),Z909,Z909⟩,⟨(R u108 Z1858 108),(R (R Z5769 u106 106) u112 112),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u57 Z3033 57),(R (R Z7691 u28 28) u92 92),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4316⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4597,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1182,(R Z5293 u112 112),Z1182,Z1182⟩,⟨Z2202,Z6838,Z2202,Z2202⟩,Z3489⟩,⟨⟨(R u65 Z415 65),(R Z4934 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5522 u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2608 u118 118) u122 122),Z7146,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3712⟩,⟨⟨(R u7 Z720 7),(R Z5058 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1735 u38 38),Z5638,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2838,Z7495,Z2838,Z2838⟩,(R (R Z4092 u78 78) u109 109)⟩,⟨⟨Z973,(R Z5181 u84 84),Z973,Z973⟩,⟨(R u110 (R u102 Z1952 102) 110),(R Z5798 u112 112),(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,⟨(R u108 Z3105 108),(R (R Z7749 u28 28) u92 92),(R u108 Z3105 108),(R u108 Z3105 108)⟩,Z4358⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26535 ok26535)
